import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s29864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981874338628845584) (lf 1062970465587003440) (lf 57349)) (node (lf 8486322024707295297670) (lf 8265006121918684200988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241853523) (lf 972882534281707562) (lf 6241853523) (lf 6241853523)) (node (lf 9298289549712696230074) (lf 828739302619283468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9597722763) (lf 123156577935456) (lf 891820483728162884) (lf 9597722763)) (node (lf 7852236851) (lf 8265006136212335362102) (lf 7852236851) (lf 7852236851)) (node (lf 8389369885) (lf 909834889686761540) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 1062950677062189112) (lf 17249050849) (lf 17249050849))) (node (node (lf 85771907383428) (lf 1135024764781297750) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557187741) (lf 122604942032908) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 134155384815696) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 97861903990820) (lf 3506479) (lf 3506479))) (node (node (lf 8117414155484147122316) (lf 92369445945368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14497120392) (lf 129752305074271) (lf 14497120392) (lf 14497120392)) (node (lf 13577380159482652917808) (lf 74772159791112) (lf 13577380159482652917808) (lf 13577380159482652917808)) (node (lf 3539297) (lf 93463857463338) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597579) (lf 107214597963800) (lf 9002893911361545863218) (lf 1597579)) (node (lf 8633913991695749628042) (lf 1135002774884286510) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426781003847) (lf 14965932080) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 107762072191012) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1206980094371930116) (lf 1008901980485607470) (lf 1098987168514834502) (lf 1206980094371930116)) (node (lf 93696104730989123407855638) (lf 8265069192104676802624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 909835982755938374) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 107762072485956) (lf 3227913) (lf 3227913))) (node (node (lf 14429642887) (lf 1134986279256260624) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 105012756348940) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 1062972122102333528) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 103361072824356) (lf 3506497) (lf 3506497))) (node (node (lf 1826971) (lf 123156577386520) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 122608163455012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 7969876220142187741192) (lf 2007157) (lf 2007157)) (node (lf 3375473) (lf 97863514603568) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 138551552344088) (lf 9002857885863061717048) (lf 13221666949)) (node (lf 96218744414351) (lf 1135020367070330958) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510288921) (lf 891817741525762098) (lf 6510288921) (lf 6510288921)) (node (lf 9445872510601273245884) (lf 846770198366617642) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11745239183) (lf 1135014320695902262) (lf 9002984000946279481426) (lf 11745239183)) (node (lf 12953526455) (lf 1004379691844468744) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564909216) (lf 1098987173548294214) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473689) (lf 115458653880402) (lf 3473689) (lf 3473689))) (node (node (lf 10537361555) (lf 963862688898400272) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 105014501736486) (lf 565315) (lf 565315)) (node (lf 8389501035) (lf 6567671468958578475016) (lf 8389501035) (lf 8389501035)) (node (lf 3244363) (lf 134148203872292) (lf 3244363) (lf 3244363))) (node (node (lf 6509830161) (lf 1135012667535654936) (lf 6509830161) (lf 6509830161)) (node (lf 129757137633420) (lf 120959097602084) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577880247) (lf 945837295004172300) (lf 16577880247) (lf 16577880247)) (node (lf 3539325) (lf 945859281344233520) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122313) (lf 981891931620196380) (lf 7748515319844572790844) (lf 1122313)) (node (lf 3959840787) (lf 8264979110216524578862) (lf 3959840787) (lf 3959840787)) (node (lf 138003407855819) (lf 1004423675531460664) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056415) (lf 828760197903614002) (lf 2056415) (lf 2056415))) (node (node (lf 82209907429036952849072136) (lf 981891934036115520) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9224227824150620029098) (lf 972882532000006152) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 115461539381328) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 93461709930532) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736280076) (lf 9297996761853464100880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504384708614) (lf 111060607295562) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943791) (lf 1098959682066612232) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 6936777503711955402790) (lf 3424599) (lf 3424599))) (node (node (lf 1466531) (lf 1008898685977493532) (lf 1466531) (lf 1466531)) (node (lf 5436465169) (lf 909832139229970470) (lf 5436465169) (lf 5436465169)) (node (lf 140753864687800) (lf 76972793561100) (lf 140753864687800) (lf 140753864687800)) (node (lf 734172510832263184) (lf 1062958370958917680) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 90119) (lf 1134996725959720976) (lf 6936804531906789441586) (lf 90119)) (node (lf 101166412513416) (lf 8043744272225569259548) (lf 101166412513416) (lf 101166412513416)) (node (lf 7852499027) (lf 105015977410608) (lf 7852499027) (lf 7852499027)) (node (lf 68727329366109) (lf 9002857861673805905932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11476885643) (lf 138549740724348) (lf 7969939303522319876164) (lf 11476885643)) (node (lf 7852204069) (lf 9298167919530025418806) (lf 7852204069) (lf 7852204069)) (node (lf 16980353243) (lf 122608700489796) (lf 16980353243) (lf 16980353243)) (node (lf 17248821441) (lf 909830488754569276) (lf 17248821441) (lf 17248821441))) (node (node (lf 85771907383428) (lf 1135026965952036954) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021021) (lf 105012756086796) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 115455701016658) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 1098976173398310948) (lf 3424565) (lf 3424565))) (node (node (lf 778273) (lf 864776894657298456) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 105014500835364) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332403) (lf 1062924286098276360) (lf 8255332403) (lf 8255332403)) (node (lf 3309923) (lf 1098971775351783466) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1089541) (lf 105557613084696) (lf 990889780731052082) (lf 1089541)) (node (lf 15906349197) (lf 1008906383364194358) (lf 15906349197) (lf 15906349197)) (node (lf 103367511432038939215052822) (lf 120959097602096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719069) (lf 118757188632612) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1155211) (lf 1135002771931029550) (lf 8117540281008563880010) (lf 1155211)) (node (lf 100617327796375) (lf 9298140903429819285568) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 1004418178912763974) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 945864783331737670) (lf 3195149) (lf 3195149))) (node (node (lf 10330428900450345598984) (lf 6862891436130552741904) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788228421268288241712) (lf 1004418175020449804) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7181262891) (lf 122610311299164) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 972885277557686308) (lf 3195205) (lf 3195205))) (node (node (lf 1564815) (lf 927837185984806936) (lf 1564815) (lf 1564815)) (node (lf 15906611403) (lf 122608834625572) (lf 15906611403) (lf 15906611403)) (node (lf 16980549875) (lf 990866690986868744) (lf 16980549875) (lf 16980549875)) (node (lf 3506545) (lf 882806686598234160) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4764803079) (lf 107213659275292) (lf 8707746009480191049784) (lf 4764803079)) (node (lf 855780147877691534) (lf 1008926174573494362) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843417) (lf 1004418177570586674) (lf 1843417) (lf 1843417)) (node (lf 1007735) (lf 101165002326064) (lf 1007735) (lf 1007735))) (node (node (lf 11745222791) (lf 927848738104918074) (lf 1062970465587101788) (lf 11745222791)) (node (lf 1531963) (lf 105012487651336) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 122609103142986) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 1062968269248233560) (lf 3440925) (lf 3440925))) (node (node (lf 12550627475) (lf 6715398548333900709904) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 14966489136) (lf 1614019) (lf 1614019)) (node (lf 16980484331) (lf 7305541231908302716936) (lf 16980484331) (lf 16980484331)) (node (lf 3408207) (lf 990910671452045348) (lf 3408207) (lf 3408207))) (node (node (lf 15100813469) (lf 1135020364117164056) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929432590) (lf 6980100132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896665) (lf 747674506507878412) (lf 16577896665) (lf 16577896665)) (node (lf 3473791) (lf 1062952873400696880) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1188963496369373188) (lf 1135014318951071772) (lf 8117459208518689669180) (lf 1188963496369373188)) (node (lf 133603213631667) (lf 8043645202929371578414) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 1004410481660166204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 97866467639346) (lf 2023615) (lf 2023615))) (node (node (lf 87970662154376) (lf 1135014321366990912) (lf 87970662154376) (lf 87970662154376)) (node (lf 1548349) (lf 1004423672310235144) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 118753631862864) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 103358119936036) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230805) (lf 8265006115321614434320) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503909063) (lf 14966489168) (lf 15503909063) (lf 15503909063)) (node (lf 1076488969238724782) (lf 891787497707962376) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3473755) (lf 846767994779959334) (lf 3473755) (lf 3473755))) (node (node (lf 10847144907794593103878) (lf 7084333436405832597532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 1004423674323501094) (lf 6107619411) (lf 6107619411)) (node (lf 8389615675) (lf 801717702841729036) (lf 8389615675) (lf 8389615675)) (node (lf 783715955024183312) (lf 1098989367538040880) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1204357) (lf 85766403489816) (lf 7231970451485188653106) (lf 1204357)) (node (lf 10994736874783047434250) (lf 9298167905236374257692) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852466245) (lf 122608700391472) (lf 7852466245) (lf 7852466245)) (node (lf 114852675792889672658419804) (lf 990868890010124300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1155085) (lf 878301994572759086) (lf 9002983993249698086980) (lf 1155085)) (node (lf 1387172460931465252) (lf 9298023806540972556346) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 15101304989) (lf 1004423676336767044) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 990895282047385660) (lf 3219847) (lf 3219847))) (node (node (lf 1677910023) (lf 783705503086870544) (lf 1677910023) (lf 1677910023)) (node (lf 16980091037) (lf 1004403881369075724) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 972878680487821348) (lf 3391803) (lf 3391803))) (node (node (lf 1319067) (lf 1008892084880637976) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 12818186276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 6936804508817045258248) (lf 16443662547) (lf 16443662547)) (node (lf 3309929) (lf 8117540263416377835562) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 113262784528408) (lf 9002983983354093436978) (lf 2483134469)) (node (lf 129754989936780) (lf 1135009371954053178) (lf 129754989936780) (lf 129754989936780)) (node (lf 8191327264458147414166) (lf 129749620613168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664527069) (lf 134150351650852) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1155205) (lf 878307492667850806) (lf 1062968266563715152) (lf 1155205)) (node (lf 9076653869361651826838) (lf 9298140911126400680014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106389051217826615441096736) (lf 990900776048754758) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3375377) (lf 115458653700176) (lf 3375377) (lf 3375377))) (node (node (lf 84628054252200188107210760) (lf 8043483056850111528976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557171361) (lf 990868890211549196) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726059) (lf 129755190755432) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 108857020432420) (lf 3162439) (lf 3162439))) (node (node (lf 2214830105) (lf 981884780365135896) (lf 2214830105) (lf 2214830105)) (node (lf 14832672909) (lf 6375997476) (lf 14832672909) (lf 14832672909)) (node (lf 7986896983) (lf 7969939270536971042824) (lf 7986896983) (lf 7986896983)) (node (lf 3187075) (lf 945857082320945200) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 837759151358033948) (lf 972878680488017976) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 7084369475098456277038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398212635) (lf 122607492726834) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138689183988937637950) (lf 111060607123504) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1187857) (lf 1008908582051905594) (lf 1187857) (lf 1187857)) (node (lf 94902964506261946789871642) (lf 882780300131205128) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 990902975072010314) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 1098999265290518620) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 8043564121643404345360) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 101165002645560) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 8117197971152999383048) (lf 1941733) (lf 1941733)) (node (lf 3178833) (lf 1098999263142838308) (lf 3178833) (lf 3178833))) (node (node (lf 1008911880453062800) (lf 1135030259721961496) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 131405532684431) (lf 860280998456541222) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248985273) (lf 846753699786424332) (lf 17248985273) (lf 17248985273)) (node (lf 107215269134371) (lf 945863679390810160) (lf 107215269134371) (lf 107215269134371)))) (node (node (node (lf 11342520453) (lf 107214598897718) (lf 103361072988220) (lf 11342520453)) (node (lf 1089973376620322978) (lf 9298086850338686091310) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 1004418178241675324) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105473) (lf 97866467835954) (lf 2105473) (lf 2105473))) (node (node (lf 10403094675) (lf 981897981551394894) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 1062924286098661384) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 122610311200848) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 5369102372) (lf 3162411) (lf 3162411))) (node (node (lf 121508719763613) (lf 8265069165716397735952) (lf 121508719763613) (lf 121508719763613)) (node (lf 13356277897) (lf 118757188690008) (lf 13356277897) (lf 13356277897)) (node (lf 8657936465) (lf 972852292208590856) (lf 8657936465) (lf 8657936465)) (node (lf 3342685) (lf 972868784883367974) (lf 3342685) (lf 3342685))) (node (node (lf 127005338443943) (lf 6863008536317934354460) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953375891) (lf 1099000915765919782) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 972854491231944716) (lf 16980599019) (lf 16980599019)) (node (lf 837759150552727568) (lf 6979977264) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1204359) (lf 11274838040) (lf 9002857882564526833714) (lf 1204359)) (node (lf 15772016811) (lf 927837192024866862) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 111057050353712) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 9932505124) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9887580933094851559428) (lf 963865988708352046) (lf 9003074065242245660740) (lf 9887580933094851559428)) (node (lf 30239992635415) (lf 8265123232001670463546) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1062957277017636932) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 107762072289348) (lf 3326211) (lf 3326211))) (node (node (lf 5838921751) (lf 927820693310210064) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 1004410478438940684) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 118754235899992) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 882808885621522468) (lf 3375425) (lf 3375425))) (node (node (lf 1826977) (lf 105564391079960) (lf 1826977) (lf 1826977)) (node (lf 15772377291) (lf 122607492284452) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 9002839845076273135624) (lf 16846315731) (lf 16846315731)) (node (lf 3244397) (lf 909824986230177840) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10000343173) (lf 119859854393368) (lf 7231970454783723536440) (lf 10000343173)) (node (lf 26941189316623) (lf 1008911880922333248) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777753) (lf 1004403883919212594) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131228) (lf 91269397872678) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5301739535) (lf 963877534855512118) (lf 1098999263142838352) (lf 5301739535)) (node (lf 3825655833) (lf 9298167937122211463254) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214564942040) (lf 122608834904134) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490065) (lf 129752305074256) (lf 3490065) (lf 3490065))) (node (node (lf 3959660571) (lf 819747500822282256) (lf 3959660571) (lf 3959660571)) (node (lf 9445602264933595545760) (lf 122604942589964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250155) (lf 134148204068959) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 118753162035236) (lf 3293511) (lf 3293511))) (node (node (lf 2214797329) (lf 1008908577555300376) (lf 2214797329) (lf 2214797329)) (node (lf 120959836651660) (lf 122609640030244) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023655) (lf 81373255991308) (lf 2023655) (lf 2023655)) (node (lf 3416479) (lf 1062950674377408560) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208417415) (lf 927831143905607708) (lf 1098979471933440056) (lf 11208417415)) (node (lf 4362477585) (lf 9297978763947629002798) (lf 4362477585) (lf 4362477585)) (node (lf 104576584825608357357895706) (lf 891817741928415288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 120956211920944) (lf 2105567) (lf 2105567))) (node (node (lf 44531361882121) (lf 927847087293972544) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648923) (lf 105012487913480) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 122609103339594) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 91262686642212) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569869) (lf 8264961079325340647440) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 107762072412228) (lf 1630279) (lf 1630279)) (node (lf 909391) (lf 81372987555848) (lf 909391) (lf 909391)) (node (lf 3391829) (lf 846767993437683750) (lf 3391829) (lf 3391829))) (node (node (lf 352291) (lf 864783497901375516) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 860290894061338662) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753999134904) (lf 76971182948364) (lf 140753999134904) (lf 140753999134904)) (node (lf 79167186206736) (lf 1062957271447273520) (lf 79167186206736) (lf 79167186206736)))) (node (node (node (lf 2885787659) (lf 107215269986368) (lf 9002983988851651575868) (lf 2885787659)) (node (lf 4094107699) (lf 8265123225404600696878) (lf 4094107699) (lf 4094107699)) (node (lf 68725718605853) (lf 122608163815484) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056865) (lf 882806691967041592) (lf 1056865) (lf 1056865))) (node (node (lf 14161207443) (lf 1135020368882270286) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 105013293711372) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 129755190755408) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 129749620228132) (lf 3326251) (lf 3326251))) (node (node (lf 121508719730829) (lf 9298122862643030704144) (lf 121508719730829) (lf 121508719730829)) (node (lf 118760544960648) (lf 122610311659612) (lf 118760544960648) (lf 118760544960648)) (node (lf 7047094321) (lf 1098953083654012936) (lf 7047094321) (lf 7047094321)) (node (lf 3440993) (lf 801734195516145706) (lf 3440993) (lf 3440993))) (node (node (lf 127005875364007) (lf 8264979100320919928860) (lf 127005875364007) (lf 127005875364007)) (node (lf 981902380672499858) (lf 846770194809847850) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315707) (lf 1098955282677366796) (lf 16846315707) (lf 16846315707)) (node (lf 927831143100301328) (lf 118754235842608) (lf 927831143100301328) (lf 927831143100301328)))))) (node (node (node (node (node (lf 90117) (lf 981891930814890000) (lf 129749620686896) (lf 90117)) (node (lf 101716168335497) (lf 9298023790048298139676) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973368901) (lf 105014769811498) (lf 5973368901) (lf 5973368901)) (node (lf 2072701) (lf 9002839847275296391180) (lf 2072701) (lf 2072701))) (node (node (lf 10403029131) (lf 123156577386563) (lf 972885277557784644) (lf 10403029131)) (node (lf 7852154917) (lf 8265105215404137693238) (lf 7852154917) (lf 7852154917)) (node (lf 12839492374438441861148) (lf 909834883244310596) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050817) (lf 1098979474081218616) (lf 17249050817) (lf 17249050817))) (node (node (lf 85771907383428) (lf 1008926174237950042) (lf 85771907383428) (lf 85771907383428)) (node (lf 139101174472891) (lf 860278797688422412) (lf 139101174472891) (lf 139101174472891)) (node (lf 134156258156740) (lf 972892981051457618) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522863) (lf 972875381952888868) (lf 3522863) (lf 3522863))) (node (node (lf 8117414157133615890572) (lf 783712100156669976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 129757338566764) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 972852292208689160) (lf 1990771) (lf 1990771)) (node (lf 3162467) (lf 945849385739485226) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1335443) (lf 107214866432024) (lf 891810588123512882) (lf 1335443)) (node (lf 12684976269) (lf 864791195288076342) (lf 12684976269) (lf 12684976269)) (node (lf 65426780905495) (lf 115455096930352) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067180253) (lf 108861583835172) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86321394720907) (lf 1008913530592428078) (lf 8117540278809540624454) (lf 86321394720907)) (node (lf 93696104730989123407757334) (lf 8043744292016778559552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 108864469598278) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 1062957274131955780) (lf 3293449) (lf 3293449))) (node (node (lf 14429905047) (lf 756690508969115664) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 76972189941772) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 1098997069152944216) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 1098981670956531748) (lf 3522881) (lf 3522881))) (node (node (lf 1237135) (lf 138549740404760) (lf 1237135) (lf 1237135)) (node (lf 14832722117) (lf 107764957872164) (lf 14832722117) (lf 14832722117)) (node (lf 8389566579) (lf 9002893888271801679880) (lf 8389566579) (lf 8389566579)) (node (lf 3408241) (lf 1062947375842476080) (lf 3408241) (lf 3408241)))) (node (node (node (lf 882786900221427845) (lf 92369446002716) (lf 882806687403638840) (lf 882786900221427845)) (node (lf 131403384971431) (lf 981902377785966678) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101272279) (lf 1004411580500721714) (lf 15101272279) (lf 15101272279)) (node (lf 1056891) (lf 93468421128234) (lf 1056891) (lf 1056891))) (node (node (lf 13892722831) (lf 864793393975787578) (lf 9003002015344788996178) (lf 13892722831)) (node (lf 12416639145) (lf 105013293678600) (lf 12416639145) (lf 12416639145)) (node (lf 843877) (lf 1099000917913403462) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 1098993767732379730) (lf 3490073) (lf 3490073))) (node (node (lf 10537361547) (lf 981877087407915024) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 122606687780902) (lf 581699) (lf 581699)) (node (lf 8389501029) (lf 6789032397843495747592) (lf 8389501029) (lf 8389501029)) (node (lf 3293515) (lf 972892974139195428) (lf 3293515) (lf 3293515))) (node (node (lf 6510092321) (lf 963883575726948376) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 120952655151140) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 81373256548364) (lf 16577781975) (lf 16577781975)) (node (lf 3359103) (lf 972880879511109680) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13745036271623) (lf 1008895937198424092) (lf 7969876248729490063420) (lf 13745036271623)) (node (lf 7718002739) (lf 9297996778346138517550) (lf 7718002739) (lf 7718002739)) (node (lf 9224371956933029675210) (lf 105015709335608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 846774596413128754) (lf 2056383) (lf 2056383))) (node (node (lf 720655664502898824) (lf 1008911880586788928) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227824150620029082) (lf 972852292678778888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 115455096930384) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 846770192460890148) (lf 3309861) (lf 3309861))) (node (node (lf 10478164998020038606860) (lf 7600923328666862616592) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14430101703) (lf 122609103700042) (lf 14430101703) (lf 14430101703)) (node (lf 16040911055) (lf 74770012209160) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 801731998506172454) (lf 3359067) (lf 3359067))) (node (node (lf 1315106069256880132) (lf 1134999475544096796) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6510223377) (lf 122606687223846) (lf 6510223377) (lf 6510223377)) (node (lf 2056315) (lf 1062926485121433612) (lf 2056315) (lf 2056315)) (node (lf 878287698908119056) (lf 111056043720752) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318145765392) (lf 828760193340211250) (lf 77978150488493595035746308)) (node (lf 12349415560) (lf 8265105201110486532124) (lf 12349415560) (lf 12349415560)) (node (lf 7852417093) (lf 103360468844592) (lf 7852417093) (lf 7852417093)) (node (lf 68727329366077) (lf 882782498147827724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13624369291) (lf 138549740404803) (lf 8117513256112264724548) (lf 13624369291)) (node (lf 7852236837) (lf 7896071256936496496698) (lf 7852236837) (lf 7852236837)) (node (lf 14832853149) (lf 945863680263340100) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 103364025778236) (lf 3162371) (lf 3162371))) (node (node (lf 10470203524) (lf 1135030264486920288) (lf 10470203524) (lf 10470203524)) (node (lf 12953559197) (lf 76972189679628) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 122609640210514) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 846777889042399268) (lf 3359031) (lf 3359031))) (node (node (lf 221207) (lf 927827290380009496) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 122606686879780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 1098953083654111240) (lf 7718199347) (lf 7718199347)) (node (lf 3342691) (lf 6936777505910978658346) (lf 3342691) (lf 3342691)))) (node (node (node (lf 872488965) (lf 107215269134360) (lf 97863514849330) (lf 872488965)) (node (lf 12617859212) (lf 1135007172930797622) (lf 12617859212) (lf 12617859212)) (node (lf 119311441748167) (lf 12818645040) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719037) (lf 120956211920932) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537279629) (lf 837769597188259894) (lf 115455700910160) (lf 10537279629)) (node (lf 7010591510958326464662) (lf 9298167925027583557696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 972886383981690950) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 1098987170662613062) (lf 3244301) (lf 3244301))) (node (node (lf 10330573015638421454856) (lf 7084252365015470014480) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 96718788228421268288241696) (lf 972882532268441612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 1062970465587028060) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 990899676335603748) (lf 3227973) (lf 3227973))) (node (node (lf 1826959) (lf 981880382318559256) (lf 1826959) (lf 1826959)) (node (lf 14832722061) (lf 111057050353700) (lf 14832722061) (lf 14832722061)) (node (lf 16980549861) (lf 74773770665992) (lf 16980549861) (lf 16980549861)) (node (lf 3539313) (lf 891813885987192880) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4765048839) (lf 783715955829489692) (lf 9002893914660080746552) (lf 4765048839)) (node (lf 1071961176664260774) (lf 1135026964140097626) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 972882534818578482) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 103364025614384) (lf 1007727) (lf 1007727))) (node (node (lf 13892706439) (lf 963872585778118714) (lf 1098999263142936668) (lf 13892706439)) (node (lf 33539064487979) (lf 1004400582565707784) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1004418179181199434) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 1098997066267263064) (lf 3473693) (lf 3473693))) (node (node (lf 14698111123) (lf 6862972500923845558288) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 105015307042866) (lf 1630403) (lf 1630403)) (node (lf 1941739) (lf 630578719991365640) (lf 1941739) (lf 1941739)) (node (lf 3457359) (lf 118754235842596) (lf 3457359) (lf 3457359))) (node (node (lf 12953329809) (lf 1008923970718318616) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 14966128676) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896633) (lf 76969035464716) (lf 16577896633) (lf 16577896633)) (node (lf 3506559) (lf 1098981670956531760) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9731907719) (lf 95668787241006) (lf 8117477222917199183932) (lf 9731907719)) (node (lf 133602945163411) (lf 8265006131814288850990) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 1004411581171810364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 945853788215459890) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 963883580894396494) (lf 1204243) (lf 1204243)) (node (lf 4362575931) (lf 105012488110088) (lf 4362575931) (lf 4362575931)) (node (lf 7852597349) (lf 122610042732624) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 107756703318052) (lf 3227943) (lf 3227943))) (node (node (lf 121508719730843) (lf 9298023783451228373008) (lf 121508719730843) (lf 121508719730843)) (node (lf 14430036103) (lf 115461539922002) (lf 14430036103) (lf 14430036103)) (node (lf 7449976937) (lf 909801896485879816) (lf 7449976937) (lf 7449976937)) (node (lf 3490139) (lf 882796793409601574) (lf 3490139) (lf 3490139))) (node (node (lf 10847144912192639614982) (lf 8043564128240474112028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63227757748243) (lf 105014501376038) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332443) (lf 828739301008605196) (lf 8255332443) (lf 8255332443)) (node (lf 878297594512916496) (lf 115454224498736) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1335429) (lf 107212852920344) (lf 846774591849726002) (lf 1335429)) (node (lf 10994736881380117200906) (lf 819750800967778350) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852499013) (lf 108864469516336) (lf 7852499013) (lf 7852499013)) (node (lf 114852675792889672658419772) (lf 1062926485121794060) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944059559947) (lf 837765199141748782) (lf 9003002007648207601732) (lf 15944059559947)) (node (lf 1387172460931514404) (lf 8043708259921224646714) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 139103322218653) (lf 107764958167108) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 103364025974844) (lf 3285391) (lf 3285391))) (node (node (lf 3691192343) (lf 819734300642705424) (lf 3691192343) (lf 3691192343)) (node (lf 1135012671898730652) (lf 1004406080392364044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 990910678095855704) (lf 16040911047) (lf 16040911047)) (node (lf 3440955) (lf 990893079265738788) (lf 3440955) (lf 3440955))) (node (node (lf 1319063) (lf 95668786282520) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 6375735332) (lf 14698537163) (lf 14698537163)) (node (lf 16443662515) (lf 828737103596027912) (lf 16443662515) (lf 16443662515)) (node (lf 3342697) (lf 828760191729549360) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630618117) (lf 117658683621400) (lf 9003001997752602951730) (lf 4630618117)) (node (lf 15839232140) (lf 927847087629516864) (lf 15839232140) (lf 15839232140)) (node (lf 9076798002144061571222) (lf 129757338239024) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527037) (lf 91269397610534) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286285) (lf 927841589735833654) (lf 1098997064119550032) (lf 1286285)) (node (lf 9076653868811560468630) (lf 9298167932724164952142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537184) (lf 1004423676470984774) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408145) (lf 118757188632656) (lf 3408145) (lf 3408145))) (node (node (lf 10330573028833030774792) (lf 8264843985735028801552) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 141300197728441) (lf 1004423672578670604) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 129749620686943) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 972886377069330468) (lf 3211591) (lf 3211591))) (node (node (lf 2214830097) (lf 1008906378532012056) (lf 2214830097) (lf 2214830097)) (node (lf 15906414733) (lf 14965932068) (lf 15906414733) (lf 15906414733)) (node (lf 7986896951) (lf 9002956938666584981512) (lf 7986896951) (lf 7986896951)) (node (lf 3219847) (lf 972878680487821360) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 878304192388087836) (lf 990893079265935416) (lf 13355786375)) (node (lf 35737416622097) (lf 7896026214343152943150) (lf 35737416622097) (lf 35737416622097)) (node (lf 104576584825608357357961290) (lf 860290895269298232) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105595) (lf 9932767280) (lf 2105595) (lf 2105595))) (node (node (lf 26939175854093) (lf 1008913531397734458) (lf 26939175854093) (lf 26939175854093)) (node (lf 94905178124558541550665754) (lf 891787499385962504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 1004423676739420234) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 129752305074280) (lf 3408159) (lf 3408159))) (node (node (lf 8043618171440365453450) (lf 8264925050528321617936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 105015978131516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2072813) (lf 630578721601978376) (lf 2072813) (lf 2072813)) (node (lf 3211601) (lf 129749620686884) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 783718704608559132) (lf 1335331) (lf 1335331)) (node (lf 1071978770998051014) (lf 860285396503117862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443449529) (lf 882782497342259212) (lf 16443449529) (lf 16443449529)) (node (lf 113260637044803) (lf 972885277557686320) (lf 113260637044803) (lf 113260637044803)))) (node (node (node (lf 11342585993) (lf 102265857007674) (lf 1062952873400860732) (lf 11342585993)) (node (lf 1089971177395601554) (lf 8043744282121173909550) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 972882535489667132) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056893) (lf 1062947378527305778) (lf 1056893) (lf 1056893))) (node (node (lf 12013707411) (lf 1008919577168183374) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 1062972116733624328) (lf 8389107771) (lf 8389107771)) (node (lf 7315693637) (lf 12818645072) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 118753161773092) (lf 3195179) (lf 3195179))) (node (node (lf 103914386137229) (lf 9298086833846011674640) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564253833) (lf 122610043224152) (lf 14564253833) (lf 14564253833)) (node (lf 8657936433) (lf 990866690986508296) (lf 8657936433) (lf 8657936433)) (node (lf 3318163) (lf 91266445082662) (lf 3318163) (lf 3318163))) (node (node (lf 100616656707719) (lf 7084369465202851627036) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605092909203) (lf 105014769352746) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599003) (lf 990868890009862156) (lf 16980599003) (lf 16980599003)) (node (lf 878304191582781456) (lf 129749620490288) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 1335431) (lf 13087604760) (lf 7969876243231931924530) (lf 1335431)) (node (lf 12550758539) (lf 963865989043896366) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587207) (lf 122609103093808) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792886373586534460) (lf 97866467393572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1206973497100812292) (lf 981880387217866798) (lf 7748542346939895201862) (lf 1206973497100812292)) (node (lf 65424633258023) (lf 9298140900131284402234) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 1062957271447494724) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 945863683820109892) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 963849490866044944) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 891789698409218060) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 122610042863704) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 103359462211620) (lf 3408193) (lf 3408193))) (node (node (lf 1269911) (lf 113260972589080) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 105015708942372) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 846751502105542664) (lf 16846315699) (lf 16846315699)) (node (lf 3309933) (lf 97861903990832) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221568645) (lf 123156241842200) (lf 846777890384609336) (lf 13221568645)) (node (lf 61026049810471) (lf 1135012670488936512) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510288983) (lf 1004406082942500914) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345131196) (lf 945847191145693222) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5301985295) (lf 1008906383028650038) (lf 134148204068944) (lf 5301985295)) (node (lf 35737953558553) (lf 9298167939321234718810) (lf 35737953558553) (lf 35737953558553)) (node (lf 1013431976714764448) (lf 1062958376529264710) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522833) (lf 134150351650896) (lf 3522833) (lf 3522833))) (node (node (lf 6107144219) (lf 837761899331797008) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151776) (lf 1062926485121916940) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15772246187) (lf 134155384815720) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 120952453726244) (lf 3342663) (lf 3342663))) (node (node (lf 4362346521) (lf 1135009369000722456) (lf 4362346521) (lf 4362346521)) (node (lf 129755929673868) (lf 118760074313764) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023639) (lf 81373256089612) (lf 2023639) (lf 2023639)) (node (lf 3441021) (lf 1098979471933243440) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13355901063) (lf 927848736091652124) (lf 972878681561825336) (lf 13355901063)) (node (lf 1369129474381430800) (lf 7084387489496965791790) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510733439179) (lf 1004411580903374904) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 9932963888) (lf 2105535) (lf 2105535))) (node (node (lf 44533509398541) (lf 927848738507571264) (lf 44533509398541) (lf 44533509398541)) (node (lf 138001394393267) (lf 74773166686216) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 1062960569982378058) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 846767993437601828) (lf 3522847) (lf 3522847))) (node (node (lf 10478020867438799962124) (lf 9297978747454954586128) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12027736550504854511682) (lf 122608701046852) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 909359) (lf 882786899952435208) (lf 909359) (lf 909359)) (node (lf 3424597) (lf 91264834207782) (lf 3424597) (lf 3424597))) (node (node (lf 417827) (lf 927833892684677148) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 1004406082137194534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153056760913395896) (lf 945832893064970252) (lf 1153056760913395896) (lf 1153056760913395896)) (node (lf 89619861536784) (lf 1098986069003108400) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 5033271307) (lf 119858043052122) (lf 990895279094595644) (lf 5033271307)) (node (lf 3825623077) (lf 9298140893534214635566) (lf 3825623077) (lf 3825623077)) (node (lf 8389402717) (lf 1062952873400983612) (lf 8389402717) (lf 8389402717)) (node (lf 1056833) (lf 101165002522680) (lf 1056833) (lf 1056833))) (node (node (lf 12013756563) (lf 981902377450422358) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 81373256474636) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 129749620613200) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 134148203610148) (lf 3359023) (lf 3359023))) (node (node (lf 6936696433977169445004) (lf 8265123208911926280208) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13289160840) (lf 9932963935) (lf 13289160840) (lf 13289160840)) (node (lf 8657707057) (lf 801715503818473480) (lf 8657707057) (lf 8657707057)) (node (lf 3473761) (lf 828755793683021866) (lf 3473761) (lf 3473761))) (node (node (lf 6715398561535624495238) (lf 9297996768450533867548) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1089988771729391762) (lf 882810541734133802) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250203) (lf 6789203536828359393292) (lf 16846250203) (lf 16846250203)) (node (lf 927848735286345744) (lf 1062968266563715120) (lf 927848735286345744) (lf 927848735286345744)))))) (node (node (node (node (node (lf 286725) (lf 1008895936393117712) (lf 134148204068912) (lf 286725)) (node (lf 12349415590) (lf 8043708243428550230044) (lf 12349415590) (lf 12349415590)) (node (lf 7852466259) (lf 122606955855914) (lf 7852466259) (lf 7852466259)) (node (lf 68727732084845) (lf 846753701128798220) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11476770955) (lf 123158389915744) (lf 107759119499332) (lf 11476770955)) (node (lf 4094107685) (lf 8265123229802647207990) (lf 4094107685) (lf 4094107685)) (node (lf 15101305051) (lf 107764957970500) (lf 15101305051) (lf 15101305051)) (node (lf 2105569) (lf 882808890990297148) (lf 2105569) (lf 2105569))) (node (node (lf 10470203538) (lf 1008926176385433690) (lf 10470203538) (lf 10470203538)) (node (lf 12685107357) (lf 1004393985764278284) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 1004421478253002834) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 990889780730806308) (lf 3244337) (lf 3244337))) (node (node (lf 270363) (lf 819740897712504856) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 134153237594228) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896979) (lf 990866690986606600) (lf 7986896979) (lf 7986896979)) (node (lf 3195235) (lf 972870983906361386) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1597587) (lf 105557411520536) (lf 945853783786258482) (lf 1597587)) (node (lf 15906349227) (lf 927841590071377974) (lf 15906349227) (lf 15906349227)) (node (lf 103366625961301253300994070) (lf 118760074313776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105067180221) (lf 9932767268) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537246859) (lf 1135002771930857507) (lf 1062958370959196230) (lf 10537246859)) (node (lf 101717107957927) (lf 8265105220901695832128) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 108858027147334) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 1098986071150985284) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 6420169578360718196752) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 122604942393356) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 1099000919121363032) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 107757508788260) (lf 3547567) (lf 3547567))) (node (node (lf 1564823) (lf 837765192095219736) (lf 1564823) (lf 1564823)) (node (lf 15906463941) (lf 122608700391460) (lf 15906463941) (lf 15906463941)) (node (lf 8389566565) (lf 945830694042075144) (lf 8389566565) (lf 8389566565)) (node (lf 3457393) (lf 1098976173398310960) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1105927) (lf 92369916755996) (lf 7969876246530466807864) (lf 1105927)) (node (lf 131403384971407) (lf 1008923975550238806) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101272279) (lf 105015306485810) (lf 15101272279) (lf 15101272279)) (node (lf 1056887) (lf 93468421324842) (lf 1056887) (lf 1056887))) (node (node (lf 11745222795) (lf 878307492936286266) (lf 9003002018643323879512) (lf 11745222795)) (node (lf 12953526441) (lf 122605479723016) (lf 12953526441) (lf 12953526441)) (node (lf 876645) (lf 111063492853834) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 990910675210174552) (lf 3375389) (lf 3375389))) (node (node (lf 12550643867) (lf 1008898685172187152) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 105014770171946) (lf 614467) (lf 614467)) (node (lf 1639378441399517284) (lf 6936606350433440595976) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342667) (lf 990907372917112868) (lf 3342667) (lf 3342667))) (node (node (lf 10805813393) (lf 981897974504865816) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 122610311200804) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781943) (lf 1062930885316018188) (lf 16577781943) (lf 16577781943)) (node (lf 3383707) (lf 990895278289027120) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13745036271621) (lf 1008913529384468508) (lf 9002893916859104002108) (lf 13745036271621)) (node (lf 92487031319406406267060242) (lf 7600923345159537033262) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191345281055680184474) (lf 122607895380024) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 882803393432158258) (lf 2023663) (lf 2023663))) (node (node (lf 79724123619464) (lf 1008913531800387648) (lf 79724123619464) (lf 79724123619464)) (node (lf 9224227824150619963546) (lf 1004421473286946824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 122609640030288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 972870983906312228) (lf 3326245) (lf 3326245))) (node (node (lf 10478164998020239958028) (lf 7896071233846752313360) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15503843527) (lf 12819005520) (lf 15503843527) (lf 15503843527)) (node (lf 16040911023) (lf 828737101985251336) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 6936804525309719674918) (lf 3391835) (lf 3391835))) (node (node (lf 1368103) (lf 6715398554930970476572) (lf 1368103) (lf 1368103)) (node (lf 1513262256791076880) (lf 1004418176765280294) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8389615731) (lf 1098955282677268492) (lf 8389615731) (lf 8389615731)) (node (lf 92369916657680) (lf 972888576092618800) (lf 92369916657680) (lf 92369916657680))))) (node (node (node (node (lf 1106053) (lf 85764256006168) (lf 8117396152626348228658) (lf 1106053)) (node (lf 1400875) (lf 8265123215508996046876) (lf 1400875) (lf 1400875)) (node (lf 6241853509) (lf 107764957872176) (lf 6241853509) (lf 6241853509)) (node (lf 68727329235005) (lf 9002893890470824935436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13624500363) (lf 138551552704636) (lf 9002956971651933814852) (lf 13624500363)) (node (lf 1387141674337452068) (lf 8043645209526441345082) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 139103053766813) (lf 972885278027612228) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 945859285773598780) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 702640708586242064) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 1004400582834143244) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 1062964968028889170) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 101160438923300) (lf 3424567) (lf 3424567))) (node (node (lf 778267) (lf 963856087935844376) (lf 778267) (lf 778267)) (node (lf 12175328513094792527882) (lf 105014769303588) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 6789203534629336137736) (lf 16577896691) (lf 16577896691)) (node (lf 3178857) (lf 846770193803214890) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 113254932439064) (lf 1062947375842721842) (lf 2483101701)) (node (lf 15839232170) (lf 864793394311331898) (lf 15839232170) (lf 15839232170)) (node (lf 118211661586583) (lf 6980100144) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653533) (lf 9932963876) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537279629) (lf 878304194132918326) (lf 990910671452045392) (lf 10537279629)) (node (lf 9076653869361651925158) (lf 8265105228598277226574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555800657) (lf 972886377539240006) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293453) (lf 111060607172682) (lf 3293453) (lf 3293453))) (node (node (lf 10330573028833030774806) (lf 7600761199080276983824) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 96718788228421268288176160) (lf 972854491702034444) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846266603) (lf 1062972122370768988) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 1062957271447273508) (lf 3293509) (lf 3293509))) (node (node (lf 8191210140627507527822) (lf 1008901980485435416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906463885) (lf 122609103093796) (lf 15906463885) (lf 15906463885)) (node (lf 138554908754148) (lf 1062924286098538504) (lf 138554908754148) (lf 138554908754148)) (node (lf 3252619) (lf 909828284765110320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 819744752848519196) (lf 891813886658396216) (lf 9597689991)) (node (lf 1071961176664260750) (lf 1135030262674980960) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 1004423675128807474) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 107762072191024) (lf 1007711) (lf 1007711))) (node (node (lf 13892968591) (lf 981886984287633466) (lf 1099008059235991656) (lf 13892968591)) (node (lf 32439015923739) (lf 860288693024784392) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 972888576562495562) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 120956212019292) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 7084333429808762830864) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 122607493087282) (lf 1663171) (lf 1663171)) (node (lf 16980484325) (lf 7748263089678137262088) (lf 16980484325) (lf 16980484325)) (node (lf 3490127) (lf 1062968266563715108) (lf 3490127) (lf 3490127))) (node (node (lf 15100813457) (lf 1008926169741606936) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 129757338239012) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577667257) (lf 801717702841630732) (lf 16577667257) (lf 16577667257)) (node (lf 89619861889040) (lf 891820483057057840) (lf 89619861889040) (lf 89619861889040)))) (node (node (node (lf 11342520455) (lf 107214062026798) (lf 972880879511273532) (lf 11342520455)) (node (lf 133603213598867) (lf 9298023799943902789678) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 105015977574460) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 972875385979732018) (lf 1958079) (lf 1958079))) (node (node (lf 5570453523) (lf 963883583041880142) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 74773770788872) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 120959097602128) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 108856349163556) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638229) (lf 7896134284241535614992) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489704943750) (lf 122609640570962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726417) (lf 74772159692808) (lf 7315726417) (lf 7315726417)) (node (lf 3539291) (lf 891803991053746214) (lf 3539291) (lf 3539291))) (node (node (lf 100617059377319) (lf 8264925057125391384604) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020456222074355730) (lf 122606687420454) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 882782497342357516) (lf 8255135803) (lf 8255135803)) (node (lf 819744752043212816) (lf 118753162035248) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1597573) (lf 11274575896) (lf 7969840214434912895026) (lf 1597573)) (node (lf 12550791339) (lf 837765199477293102) (lf 12550791339) (lf 12550791339)) (node (lf 1531287651155116114) (lf 108858027065392) (lf 1531287651155116114) (lf 1531287651155116114)) (node (lf 114852675792889672658288700) (lf 1098955282677628940) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944059559941) (lf 864786796906020910) (lf 1062957271447568452) (lf 15944059559941)) (node (lf 1499191) (lf 8265069188806141919290) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 107759119622212) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 1062952876085444668) (lf 3293443) (lf 3293443))) (node (node (lf 5838675991) (lf 837748699420622864) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 882810539720867852) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 990910671653404760) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 101162049536036) (lf 3506491) (lf 3506491))) (node (node (lf 1319055) (lf 100066832859160) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 14965669924) (lf 15772278987) (lf 15772278987)) (node (lf 16577880275) (lf 828737105206640648) (lf 16577880275) (lf 16577880275)) (node (lf 3178861) (lf 846774590507466800) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630814725) (lf 117660831105048) (lf 1062947375842918450) (lf 4630814725)) (node (lf 1433647) (lf 963875884648546368) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 134153237332016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664395965) (lf 846767999343362086) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1171471) (lf 927848737836482614) (lf 120953259130960) (lf 1171471)) (node (lf 1515577) (lf 8265123247394833252438) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095471648) (lf 108864469794886) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440913) (lf 120956211920976) (lf 3440913) (lf 3440913))) (node (node (lf 1269787) (lf 9297861653864642740240) (lf 1269787) (lf 1269787)) (node (lf 869299194305118368) (lf 105012756545548) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943787) (lf 129757338239080) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 972888576092618788) (lf 3227975) (lf 3227975))) (node (node (lf 4362346525) (lf 864793387331960856) (lf 4362346525) (lf 4362346525)) (node (lf 15906611341) (lf 115461539381284) (lf 15906611341) (lf 15906611341)) (node (lf 7986667575) (lf 9002983960264349253640) (lf 7986667575) (lf 7986667575)) (node (lf 3375485) (lf 990893079265738800) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208351879) (lf 864780749122306076) (lf 101162049732664) (lf 11208351879)) (node (lf 4362477615) (lf 8043600166933097791534) (lf 4362477615) (lf 4362477615)) (node (lf 104575551798932480008470554) (lf 1004406083345154104) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105591) (lf 115458653700144) (lf 2105591) (lf 2105591))) (node (node (lf 26939175854089) (lf 1135009371618508858) (lf 26939175854089) (lf 26939175854089)) (node (lf 94905178124558541550600218) (lf 909801897895477256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 111063493050442) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 134150351650920) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 9297942718657935556624) (lf 1286173) (lf 1286173)) (node (lf 1876165) (lf 122608164175932) (lf 1876165) (lf 1876165)) (node (lf 1957999) (lf 8707493781512778776584) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 134148204068900) (lf 3244369) (lf 3244369))) (node (node (lf 303139) (lf 819747501627588636) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 1004400584578973734) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248755897) (lf 891789696731217932) (lf 17248755897) (lf 17248755897)) (node (lf 117658683621443) (lf 990899676335603760) (lf 117658683621443) (lf 117658683621443)))) (node (node (node (lf 756683911430455428) (lf 107214867333178) (lf 1098981670956695612) (lf 756683911430455428)) (node (lf 1089973376418857106) (lf 8265105211006091182126) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389369947) (lf 990896933999181884) (lf 8389369947) (lf 8389369947)) (node (lf 8658067553) (lf 1098976175546335282) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161191059) (lf 1008919579315667022) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 1098983321566609416) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 6980100176) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 120952453464100) (lf 3244331) (lf 3244331))) (node (node (lf 121506572181645) (lf 8043744265628499492880) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564237449) (lf 120959098060892) (lf 14564237449) (lf 14564237449)) (node (lf 7315529777) (lf 74773770305544) (lf 7315529777) (lf 7315529777)) (node (lf 3375457) (lf 1098969576328790054) (lf 3375457) (lf 3375457))) (node (node (lf 127005875314855) (lf 7084387479601361141788) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361344659) (lf 93464864096298) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980598971) (lf 76972793659404) (lf 16980598971) (lf 16980598971)) (node (lf 864780748316999696) (lf 134148203872304) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1597575) (lf 95668450738200) (lf 882803390479368242) (lf 1597575)) (node (lf 15772115115) (lf 981880387553411118) (lf 15772115115) (lf 15772115115)) (node (lf 65426915254343) (lf 12818448432) (lf 65426915254343) (lf 65426915254343)) (node (lf 139105067245805) (lf 101165002326052) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1206980094371930122) (lf 1008901980485435427) (lf 945864778902536262) (lf 1206980094371930122)) (node (lf 65424633258007) (lf 9298167921729048674362) (lf 65424633258007) (lf 65424633258007)) (node (lf 778331) (lf 1062972120760156228) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 972885281584382020) (lf 3178761) (lf 3178761))) (node (node (lf 14429642899) (lf 981863889643962384) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 1004411577950584844) (lf 1581247) (lf 1581247)) (node (lf 1108016365720617126) (lf 1062968272133914712) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440961) (lf 972880879511109668) (lf 3440961) (lf 3440961))) (node (node (lf 1269903) (lf 117659019165720) (lf 1269903) (lf 1269903)) (node (lf 15772246155) (lf 122607894986788) (lf 15772246155) (lf 15772246155)) (node (lf 16309182643) (lf 8117414143935113560072) (lf 16309182643) (lf 16309182643)) (node (lf 3342701) (lf 945853783786012720) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10000375941) (lf 123158389325848) (lf 8117414170323392626744) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 981897979739455566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973401625) (lf 882810542271004722) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513899808129212) (lf 1098969578476568614) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9731956875) (lf 1008913531129298998) (lf 1099008059235991632) (lf 9731956875)) (node (lf 4362543129) (lf 12819005535) (lf 4362543129) (lf 4362543129)) (node (lf 9445746397716005191840) (lf 1062958370959122502) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375385) (lf 972892978165776466) (lf 3375385) (lf 3375385))) (node (node (lf 3959644179) (lf 864783497096069136) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231119008) (lf 1062972117002059788) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224444023324234301610) (lf 666609719791681544) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162443) (lf 6979977252) (lf 3162443) (lf 3162443))) (node (node (lf 6509830169) (lf 963875879145439256) (lf 6509830169) (lf 6509830169)) (node (lf 129757137682572) (lf 118753631862820) (lf 129757137682572) (lf 129757137682572)) (node (lf 2023607) (lf 882786900220870668) (lf 2023607) (lf 2023607)) (node (lf 3473789) (lf 882808885621522480) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13356032135) (lf 963859940924637212) (lf 9003002001051137835064) (lf 13356032135)) (node (lf 1466419) (lf 7896044228741662457902) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 122607895183416) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 129752305074224) (lf 2056439) (lf 2056439))) (node (node (lf 44533509398537) (lf 963877535526600768) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816351084699) (lf 122604673957896) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 1062972121162809418) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 91264834125860) (lf 3178789) (lf 3178789))) (node (node (lf 10478164982626875817996) (lf 7084387473004291375120) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027664488512300269574) (lf 108861584040006) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449731119) (lf 945837294735736840) (lf 7449731119) (lf 7449731119)) (node (lf 3359063) (lf 972868784883105830) (lf 3359063) (lf 3359063))) (node (node (lf 1368227) (lf 963862689703706652) (lf 1368227) (lf 1368227)) (node (lf 6510223439) (lf 1004410480183771174) (lf 6510223439) (lf 6510223439)) (node (lf 135256306548920) (lf 972854491231846412) (lf 135256306548920) (lf 135256306548920)) (node (lf 79169333690384) (lf 108857020432432) (lf 79169333690384) (lf 79169333690384)))) (node (node (node (lf 2885902347) (lf 119858042454083) (lf 9003002003250161090620) (lf 2885902347)) (node (lf 7852204083) (lf 9298167915131978907694) (lf 7852204083) (lf 7852204083)) (node (lf 6510321693) (lf 891820484734795844) (lf 6510321693) (lf 6510321693)) (node (lf 8657838145) (lf 945857086750343224) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161436819) (lf 1008923975214694486) (lf 14161436819) (lf 14161436819)) (node (lf 8389107741) (lf 105012755988492) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 129757338239056) (lf 16443613413) (lf 16443613413)) (node (lf 3408175) (lf 828760191729549348) (lf 3408175) (lf 3408175))) (node (node (lf 8117288054694580748428) (lf 9298140877041540218896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118760544960648) (lf 14966489192) (lf 118760544960648) (lf 118760544960648)) (node (lf 13577380159482921549904) (lf 828737101985349640) (lf 13577380159482921549904) (lf 13577380159482921549904)) (node (lf 3490145) (lf 846770192460939306) (lf 3490145) (lf 3490145))) (node (node (lf 8486285992611741450374) (lf 7600923335263932383260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1089990970752647314) (lf 891817740988891178) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 6936777489418304241676) (lf 16846250171) (lf 16846250171)) (node (lf 963859940119330832) (lf 1098997064119550000) (lf 963859940119330832) (lf 963859940119330832)))))) (node (node (node (node (node (lf 548869) (lf 1008913528579162128) (lf 1099008059235991600) (lf 548869)) (node (lf 11342758024) (lf 8265069172313467502620) (lf 11342758024) (lf 11342758024)) (node (lf 6241804357) (lf 105015306240048) (lf 6241804357) (lf 6241804357)) (node (lf 68727732019293) (lf 8117414146134136815628) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11476787339) (lf 138549740404771) (lf 1062957271447371844) (lf 11476787339)) (node (lf 7852236857) (lf 9298140897932261146678) (lf 7852236857) (lf 7852236857)) (node (lf 123709890977949) (lf 107758515519556) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105537) (lf 891816090245054524) (lf 2105537) (lf 2105537))) (node (node (lf 10000416900) (lf 1135026963804553306) (lf 10000416900) (lf 10000416900)) (node (lf 16980091067) (lf 860280996711710732) (lf 16980091067) (lf 16980091067)) (node (lf 7986815079) (lf 1004423677276291154) (lf 7986815079) (lf 7986815079)) (node (lf 3162419) (lf 97863514603556) (lf 3162419) (lf 3162419))) (node (node (lf 270359) (lf 837755296490422296) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 134155385077876) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896947) (lf 74773770403848) (lf 7986896947) (lf 7986896947)) (node (lf 3228003) (lf 990885382684278826) (lf 3228003) (lf 3228003)))) (node (node (node (lf 7158066364012550996100) (lf 105564055535640) (lf 972875381953134642) (lf 7158066364012550996100)) (node (lf 15906201741) (lf 963870387090407478) (lf 15906201741) (lf 15906201741)) (node (lf 103367511432038939215151126) (lf 118753631862832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719085) (lf 115458653700132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537246859) (lf 1135002774548742190) (lf 972888576092667978) (lf 10537246859)) (node (lf 101717107859607) (lf 8265123235300205346880) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 122608834707526) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 108861583917126) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846089) (lf 6715317483540607893520) (lf 48932092846089) (lf 48932092846089)) (node (lf 96716463925156082222497824) (lf 945832893937762316) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8255266859) (lf 120953259155548) (lf 8255266859) (lf 8255266859)) (node (lf 3178821) (lf 945863679390810148) (lf 3178821) (lf 3178821))) (node (node (lf 1826967) (lf 864786790262095896) (lf 1826967) (lf 1826967)) (node (lf 13624713357) (lf 108858027065380) (lf 13624713357) (lf 13624713357)) (node (lf 1024117) (lf 972852292208951304) (lf 1024117) (lf 1024117)) (node (lf 3482023) (lf 846777889042399280) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 92369446264860) (lf 882806689014251576) (lf 2617319431)) (node (lf 131403384938639) (lf 1135024765116842070) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777879) (lf 97862910869554) (lf 1777879) (lf 1777879)) (node (lf 1056863) (lf 97866467393584) (lf 1056863) (lf 1056863))) (node (node (lf 13892706443) (lf 927843788759089210) (lf 1062968266563846232) (lf 13892706443)) (node (lf 105565532897448) (lf 860280996443275272) (lf 105565532897448) (lf 105565532897448)) (node (lf 876647) (lf 111057050402890) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 118757188763736) (lf 3391773) (lf 3391773))) (node (node (lf 14698127515) (lf 1134999474738790416) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 12819005488) (lf 680003) (lf 680003)) (node (lf 16980484331) (lf 7231754255613330292744) (lf 16980484331) (lf 16980484331)) (node (lf 3359055) (lf 1098993765584617508) (lf 3359055) (lf 3359055))) (node (node (lf 12953329821) (lf 1008919572671741976) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465358) (lf 12818645028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 1098959682335047692) (lf 16577650871) (lf 16577650871)) (node (lf 3408255) (lf 103361072824368) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1188959098322862084) (lf 1134996726765027356) (lf 891816085681651772) (lf 1188959098322862084)) (node (lf 102816619585683) (lf 7896071250339426730030) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 882810542942093372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 891810592686915634) (lf 2023647) (lf 2023647))) (node (node (lf 87970662170764) (lf 1135012670153392192) (lf 87970662170764) (lf 87970662170764)) (node (lf 9224227823600260169882) (lf 990866691188293640) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 118760074313808) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 101158828245028) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 8043645186436697161744) (lf 103914386186389) (lf 103914386186389)) (node (lf 13893165191) (lf 9932890192) (lf 13893165191) (lf 13893165191)) (node (lf 16040714415) (lf 882780298319003656) (lf 16040714415) (lf 16040714415)) (node (lf 3440987) (lf 828753596270444582) (lf 3440987) (lf 3440987))) (node (node (lf 56628003266567) (lf 6862972507520915324956) (lf 56628003266567) (lf 56628003266567)) (node (lf 1728595) (lf 1004421475300212774) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 747674509326467084) (lf 8389615707) (lf 8389615707)) (node (lf 107213659176976) (lf 1062960569982206000) (lf 107213659176976) (lf 107213659176976))))) (node (node (node (node (lf 1138821) (lf 89620666875928) (lf 9002839868166017318962) (lf 1138821)) (node (lf 58827831894059) (lf 9298140883638609985564) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852499033) (lf 107758515421232) (lf 7852499033) (lf 7852499033)) (node (lf 68726792364093) (lf 972854491232206860) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7453250302387237781643) (lf 819750800632234030) (lf 8117540277710028996676) (lf 7453250302387237781643)) (node (lf 1387172460931514418) (lf 8265006138411358617658) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 16980386013) (lf 990899676537126980) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 972880883537870908) (lf 3195139) (lf 3195139))) (node (node (lf 1677910035) (lf 92368640606224) (lf 1677910035) (lf 1677910035)) (node (lf 139101174472861) (lf 860288693293219852) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798631) (lf 1062972121699680338) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 945857082320945188) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614215221262) (lf 981870486713761816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 122606955348004) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 801715505831755784) (lf 16846332147) (lf 16846332147)) (node (lf 3211625) (lf 972870983906623530) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630585349) (lf 113254932701208) (lf 1098976173398556722) (lf 4630585349)) (node (lf 15839084684) (lf 1008908582387449914) (lf 15839084684) (lf 15839084684)) (node (lf 9076798002144061571270) (lf 129755190755376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653501) (lf 129752305074212) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1187981) (lf 864791194952532022) (lf 118754235842640) (lf 1187981)) (node (lf 9076653869361651925142) (lf 8265123242996786741326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095537232) (lf 1004421477447696454) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326221) (lf 945866982354993226) (lf 3326221) (lf 3326221))) (node (node (lf 10330573028832560988168) (lf 7895909104260166680592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 96718788228421268019740704) (lf 1004421473555382284) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726091) (lf 1099000919389798492) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 1098986069003108388) (lf 3342661) (lf 3342661))) (node (node (lf 1318945) (lf 1135002771930857496) (lf 1318945) (lf 1318945)) (node (lf 15906611397) (lf 12818448420) (lf 15906611397) (lf 15906611397)) (node (lf 2023543) (lf 1098953083654373384) (lf 2023543) (lf 2023543)) (node (lf 3449251) (lf 101160438923312) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 878301993364799516) (lf 945857082321141816) (lf 10134560903)) (node (lf 1071961176664227982) (lf 6863008546213539004462) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978123) (lf 105015306682418) (lf 67626206978123) (lf 67626206978123)) (node (lf 974959) (lf 108861583835184) (lf 974959) (lf 974959))) (node (node (lf 7600842263877932630150) (lf 981891933633462330) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 1004403881100640264) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 1004421477716131914) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1062970468271489116) (lf 3522845) (lf 3522845))) (node (node (lf 14698111115) (lf 7895990169053459496976) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 105015709696056) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 7969624018563054534664) (lf 16980484325) (lf 16980484325)) (node (lf 3539279) (lf 1098997064119549988) (lf 3539279) (lf 3539279))) (node (node (lf 15101075617) (lf 1135026961187029016) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717199) (lf 134153237332004) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248985305) (lf 828739301008506892) (lf 17248985305) (lf 17248985305)) (node (lf 11275624515) (lf 107757508788272) (lf 11275624515) (lf 11275624515)))) (node (node (node (lf 9731907717) (lf 100066833752118) (lf 990895278289190972) (lf 9731907717)) (node (lf 837769598262853778) (lf 8265069182209072152622) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321755) (lf 945860937725395004) (lf 6510321755) (lf 6510321755)) (node (lf 9445859000902036996286) (lf 990889784489246770) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10134659219) (lf 981897979403911246) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 122604674154504) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 120952655151184) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 111055640854564) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682645) (lf 8043708236831480463376) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564253893) (lf 118760074805336) (lf 14564253893) (lf 14564253893)) (node (lf 7315726385) (lf 945830694041714696) (lf 7315726385) (lf 7315726385)) (node (lf 3277149) (lf 945847186716491814) (lf 3277149) (lf 3277149))) (node (node (lf 96218610196615) (lf 9297942725255005323292) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605361377491) (lf 1062972118746890278) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 76971183046668) (lf 16980599027) (lf 16980599027)) (node (lf 878301992559493136) (lf 120952453726256) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1138823) (lf 11275624472) (lf 8117414167024857743410) (lf 1138823)) (node (lf 11745452171) (lf 864786797241565230) (lf 11745452171) (lf 11745452171)) (node (lf 1531287651155116100) (lf 111063492804656) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 114852675792889672121417788) (lf 1062926485121990668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9887580933094851559428) (lf 878307492130979886) (lf 1098986069003403332) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 8265105217603160948794) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 122608700686404) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 1098981673104474172) (lf 3318163) (lf 3318163))) (node (node (lf 3691175955) (lf 864770297587499024) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 882782499154460684) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 1004423677678944344) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 1098979471933243428) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 102265856147480) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 105015306240036) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243)) (node (lf 3195245) (lf 882803388063301680) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9463472261) (lf 119857706909720) (lf 1098976173398753330) (lf 9463472261)) (node (lf 26941189349415) (lf 981890283158061120) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 134148203995184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 882796796362391590) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3154255887) (lf 963870386754863158) (lf 1062970465587003472) (lf 3154255887)) (node (lf 4362543159) (lf 9298140915524447191126) (lf 4362543159) (lf 4362543159)) (node (lf 106390194929471083827036192) (lf 108858631249990) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3457297) (lf 9932963920) (lf 3457297) (lf 3457297))) (node (node (lf 1946378259) (lf 783718703803252752) (lf 1946378259) (lf 1946378259)) (node (lf 1153027620231151800) (lf 76972794044428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846250187) (lf 134153237332072) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 115454224498724) (lf 3260743) (lf 3260743))) (node (node (lf 6509830173) (lf 927843783054671896) (lf 6509830173) (lf 6509830173)) (node (lf 129757137682628) (lf 115455096930340) (lf 129757137682628) (lf 129757137682628)) (node (lf 2023667) (lf 1062924286098735112) (lf 2023667) (lf 2023667)) (node (lf 3391869) (lf 101162049536048) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355835527) (lf 878307490923020316) (lf 1062950674377605176) (lf 13355835527)) (node (lf 3288719377) (lf 8264961095818015064110) (lf 3288719377) (lf 3288719377)) (node (lf 104576584825608357357961242) (lf 882810542673657912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 118757188632624) (lf 2105583) (lf 2105583))) (node (node (lf 26939175837705) (lf 1135014320964337722) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916399648939) (lf 1004413776705437704) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 111057654505546) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 1099008061383540844) (lf 3473695) (lf 3473695))) (node (node (lf 33537051025421) (lf 7084369458605781860368) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613957) (lf 107764958527556) (lf 1613957) (lf 1613957)) (node (lf 909415) (lf 9002641686692668473352) (lf 909415) (lf 909415)) (node (lf 3277139) (lf 828753594659766310) (lf 3277139) (lf 3277139))) (node (node (lf 319523) (lf 837761900137103388) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 1004403883113906214) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753999134936) (lf 909804095509135372) (lf 140753999134936) (lf 140753999134936)) (node (lf 119857706909763) (lf 107759119401008) (lf 119857706909763) (lf 119857706909763)))) (node (node (node (lf 1138699) (lf 105564391891008) (lf 972880880585080892) (lf 1138699)) (node (lf 8929061901273685835922) (lf 9298122879135705120814) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869853) (lf 1004423675799896124) (lf 6241869853) (lf 6241869853)) (node (lf 8658067521) (lf 846777894948012088) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013723795) (lf 1135020366734786638) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 1099000913752653832) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 14966128720) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 6979715108) (lf 3309867) (lf 3309867))) (node (node (lf 121508719730837) (lf 8265105194513416765456) (lf 121508719730837) (lf 121508719730837)) (node (lf 14497136836) (lf 120956211945564) (lf 14497136836) (lf 14497136836)) (node (lf 8657903697) (lf 1062924286098178056) (lf 8657903697) (lf 8657903697)) (node (lf 3408225) (lf 8117540261217354580006) (lf 3408225) (lf 3408225))) (node (node (lf 100617059360903) (lf 7896044218846057807900) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970954113218) (lf 860288695306485802) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315739) (lf 1062926485121531916) (lf 16846315739) (lf 16846315739)) (node (lf 878307490117713936) (lf 1062964968028782640) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1204363) (lf 107214061027352) (lf 8707746006181656166450) (lf 1204363)) (node (lf 102816082649227) (lf 1008901985317683246) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106488855) (lf 6375997488) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067245789) (lf 103364025614372) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1206980094170578948) (lf 1008901984982138926) (lf 972886377069412422) (lf 1206980094170578948)) (node (lf 65424633159703) (lf 8043708263219759530048) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 1098986074036666436) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 990899680093896772) (lf 3211529) (lf 3211529))) (node (node (lf 12282159239) (lf 1008885487810838544) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 1004413776973873164) (lf 1564859) (lf 1564859)) (node (lf 197919140266084) (lf 1062968266563772504) (lf 197919140266084) (lf 197919140266084)) (node (lf 3473729) (lf 990895278289027108) (lf 3473729) (lf 3473729))) (node (node (lf 1564827) (lf 119858042454040) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 105015977410596) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224480056519836713138) (lf 7748515291257270468616) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3285391) (lf 972875381952888880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 138549404860440) (lf 846777891995222072) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 1008919577503727694) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332287348761) (lf 1004410480989077554) (lf 53332287348761) (lf 53332287348761)) (node (lf 9335178535360133824700) (lf 93468420866090) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9731956871) (lf 1135007172595253302) (lf 8117540285406610391122) (lf 9731956871)) (node (lf 106115288719529) (lf 630578720997998600) (lf 106115288719529) (lf 106115288719529)) (node (lf 1153045214564941984) (lf 1062972120894373958) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424537) (lf 990907376675291218) (lf 3424537) (lf 3424537))) (node (node (lf 6107389979) (lf 927833891879370768) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 12819005476) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 630578717038575624) (lf 1941613) (lf 1941613)) (node (lf 3195211) (lf 129749620490276) (lf 3195211) (lf 3195211))) (node (node (lf 4362346513) (lf 1008911876090232856) (lf 4362346513) (lf 4362346513)) (node (lf 1062970471896088716) (lf 122610042732580) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880279) (lf 81373256351756) (lf 16577880279) (lf 16577880279)) (node (lf 3506557) (lf 103359462211632) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7305658333200028598407) (lf 981874339434151964) (lf 1062950674377801784) (lf 7305658333200028598407)) (node (lf 3959873587) (lf 8043618181331607306286) (lf 3959873587) (lf 3959873587)) (node (lf 138003542139083) (lf 1004418177973239864) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 134150351650864) (lf 2056431) (lf 2056431))) (node (node (lf 82209907429036952849072140) (lf 981890282822516800) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010609527555859234970) (lf 1004418174752014344) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 1099000918181838922) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 91266444738596) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020239958042) (lf 8264979093723850162192) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12027736546106338197510) (lf 122608835264582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 81372988112904) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 1062940778772693030) (lf 3408215) (lf 3408215))) (node (node (lf 1400995) (lf 981877088213221404) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 1004411579695415334) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753998905528) (lf 990868890009763852) (lf 140753998905528) (lf 140753998905528)) (node (lf 107212047581200) (lf 972886377069330480) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 5033517067) (lf 123156577386531) (lf 1062952873401057340) (lf 5033517067)) (node (lf 4094058533) (lf 8264979114614571089974) (lf 4094058533) (lf 4094058533)) (node (lf 68725987057693) (lf 1004411581708681284) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105597) (lf 101165002719288) (lf 2105597) (lf 2105597))) (node (node (lf 7748434236364146507923) (lf 1008923977362178134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559227) (lf 76972189581324) (lf 12953559227) (lf 12953559227)) (node (lf 15906676933) (lf 134148203995216) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 846774590507466788) (lf 3457327) (lf 3457327))) (node (node (lf 8117414157133615939724) (lf 9298167898639304491024) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14497136776) (lf 129755191083116) (lf 14497136776) (lf 14497136776)) (node (lf 13577380159482921353264) (lf 846751500763267080) (lf 13577380159482921353264) (lf 13577380159482921353264)) (node (lf 3514795) (lf 882798990016774186) (lf 3514795) (lf 3514795))) (node (node (lf 8486322021408760414342) (lf 7896071240443822080028) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206034056095482002) (lf 105014769614890) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 7231925394598193938444) (lf 16846119099) (lf 16846119099)) (node (lf 963877532305375248) (lf 120953259130928) (lf 963877532305375248) (lf 963877532305375248)))))))
set_option maxRecDepth 524288 in
private def p29864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9de0f0827684e30784138427583c209d2110c1df04410db61a5836c87fb0d3c1fe442f894e10ba218c4a708610cde18e8336866b0c7419a44bd894612f2235c4a508d5119e252846688cb12942324469894a11a225dc4a3097512e625184b8897f128c25f51bb869646ea8c8c34f23210c3e0e3830ea23f129c88f513b83c244ea892c3212249470e09691c18ef21afe3d786be849b07ec0ff851504991b4e369818e9c7b0104080470d8f5e1c3271bce371c7946fe0e3833a8a3314642ec45e180a217828dec66f048e06b28ddc05d0a360db28dcc0c9018a009a8dbc49b0cfa12ca71dce3b080a104474d4e3b9d7a102c74e43fb869e0fea71bce3b081638da8dac47d233946ce0da82ed236304e40af51af836e46b63c0815f0d9f1c94367519d838646728d5c13f0bda0fa422b51a98bea0b828d3ce2b1c4112de24d84b6a34b126c0db847d0965468e028803900e9468632a865d0c710fee2ce83fa814b050c052817aa33f129c2e1836908690fee07e83faa33b126c33e84b322860cb28cdc34d0a761392171c31f05c51be638b86f8a33303d41fe5197802a007403a5195803201d27a1cf43080e10047944f439e861034793519380a207fa8c8c4a5094e0fda8c7c5190a2a19ba8c6c21505c1462e1a780f507f546262fa82e29c57389c2038e2a86731a0c19c5187869e0fea3c8c5090092147c03487910d471dcc351510f8b021bee88786fa8d3702dc11f45878a1e161c14d84c903d61a6c3c542e5863e0b928c2c31f0bea0b928c1c14502fd46060e280ab01cd093e191824ea2ff0c740e383349afb35f48bb517d89da147a8bdc24b22f315942b084e4a2ef076403c8212867b1a2419e4d7da20e1a9a6a1cd431afa03646f54d4381b603746a151758cba194c2ef51738ce618528b8c31f0b1e164c17350fd868a14a487e90e583b201fc109472d8ee61cb23c3c4d509ae180237ac51b21c91bae34484be8d6f1a0c31e411787c6070433c849b0ab60c6c05b82c90eea1dec3e287a70da21bec3e186b70f4a45b411f80df01c215fc2c0820d0a16011c03c802b0a4a13a410986f70dea1dcc3d686950f0e1bac00584c903d6045c2d9818f0ca204d42f182e4a2df1a240e7833aa2db156c18d8257016e08f28b5c0c101cd0c3e18791698d060cea8b3c6770655459624d867907c612d28b1c1cb067545862f8867f0cdd3cb61a584a9094e0db2260c68909811c1e03f821081d31ec438340e581d2065407244c18946073c26044f189e213e427a909889e33cb42788f2e87ff03f41ff42a186320a828a0c3152281457e0178352a2bb0d2c02b80cd06d9456e15290e4a2b3009c875826b055d455e38c91558f8a1bea8a9c1970352038a8a8c49b096a05748a7c777229b1ee436345f18be217bc27241fd83ba07f2872c1dd21c9452e18e868705820cf28a4c31d0679451e09d845887af12a406683d6a28b126c0e19141096a450e390877d8efe1df28a0c1c3065d44fe2f6813f05a544f6252831f0bfe19ba89dc59d01fa09ca0c1c58d0b7213920c0c1810322060a893c4c9224e151289cc51100960d8289bc1e300ce1b7c34fc7b30d3d44d60799133807a44c60b981008bc301741be45dd8bc219542ee512f8f321b82896c12d22571d743e286bca25300ac06c809aa24f1e543d887828f331eb43cc51258b8e048c157473d8e7a1ec4393512382ea040a890c59b0bfe09d288fc5c7024610ca88ec09f22371cf43d886a6a23306540c9824f0cca0ac2085c5f308cd041608580110209445e25184c0a22b440408051138a461512884c4e50ad2163c337510181e203bc0d646e78a3e442437346978a121a5c88243d78ace0f5a320c323049918fe31f86530c8140260f09008a1f3001c00191008ddf12a41eb469b8d361bba39cc7730e711bc687c86f0a22319442c087c3221f1f143d047318f621cf2346c68d0e61443600280010a1607a2885c73122131ec43c651078f621bc234bc7390a3e1a5c3c850ff8e661cfa3abc52521fd1a4e3498756a20b001c00091038a120d7a3c7c51f0d231a443c747338d221cca880c523071943fe3ca8544a1fb0e343a186f6a1f7151439e90f98f621e5287bc6730b011ba63d986e884930c8c12447438d2e1d0a379c6e90f661bca87ac7b10dcd43ce285851ea1e303d408450ef8ef643b63d386b6824304740908026a1d7047c08d802686770c7419d50e98be6051c23350e7816e094c07050e580ba07fa871c4a507260f5a870c301038e0cea86fc70f0f8a1ed2196c3150659436632d8657042e093282ec5790aea417a804c0f30b2609ca789c193033605fa784c1dd003a13641004eff832a06740bf4efda0ba0a2c78941e383aa078a704cefd1dfe40226fed0d91bfa09e41428f009bfb404c13d8f1a9ba337f46e882831c113bfe77f8f2304f6406277ecefd050e09e41428f08a083410414382851df53bfe13e82891dfd43763f587f704ae225a807cee905063e52804d0091dfb403c140828b1df9403e78b827f201d436e12a825912954106773828b1f7540267859009050641027e4cfc90aea15b47e34fc99f9215e483f50d9a0163c3413f903a8fd7095412c87eaa1af015402c81aca1ab00f408450d38806103475f4db9a1a600ac0168db8a1a735640188d3ca1a3138c270806d00e2009a867c1c30655) (ReplayFast.packedGroup 6 0x1abc397529d8e5e0d4a94dc213008e1a5437b52998a3e4a5e3488728a52b0d8c1ec45fd8bfa08741725269863e49a28c6c039231a009a949c039231a01d2948d1c709654a3e35f871d065d4a361b383d4a4e706dc2209273234947960e191e4a51704541f48424a4a3086c92852898ec21de2943c7650eed4a161f48452a5070cb40b092818d9a1c8293fc0b901bd457e2ac80b922bd49f6030837aa4a7495410a833b03220654929527b83ee49461338026828704e492841418282050c013525185ea49428b4c1cb22d149e622b84050c211b5e87686d68e931d943a452778f4215fa93ac4b724e7470409952718caa197431e526f8a8a1e76357879ca4db16fc337526b8aba0f1a934c5f905c6165e2cb866ea4cf157411e52658a3e498e34886dea4c31c843be84b68db31d0c36c525f8066027a92ec0b70ab6457a92dc2fb0cee0cb292cc47f24af19d425a5255842a194c32b82e5033a48a208bc257022d494e914865f05c949462f482d4a49f0cb430b924d8f3e1c6a249c6810925492e04f851f0d221aa2903c147240d476e8ed857ea49312dc8e08130a39319e48e49140a48f0e0c1e352458d02123c8ee5243a2aa1ac2920c32b0d8604c291fd0eb056148f605d83c8a47717fc2355239826e057a91bc5b5246b0464214523387c609648f251e18ab24782918c383077948be19691ed01bd48b62fc814904da0b9a913c55b04aa489a915c0c1245308543205227a3e61eac2bf52258d921afc09652238ec61b12910d14d0da5487e1d083baa43b185c90dc6cf0f81486603980e4a42f03048c0521580a207f2909c0e7075a1bba908d1c90969124e0e48493097d483e24784bea41b051c234520b8ab20f1a904c13b08f2179c22c5207872611a2897d12f0a89479e0db91e6a40b02b40e291eea4070e5c047520187260f5a37cc1c90df147fe3d48580a3fb05442ff8468a3f70d8c1ea51f986c60f643328434a3ef02bc07351f5836e12d28f9c1b523e319ec19651ef8186039a8f6c6b90e4147ae0608640a3d319f419651e7a282453c0b051e58cfa0cb48f1d1430969478605c83c6a3bf1e942c047ab8e461eaa8eec1cd097d476e8e984b68d871b0c39051d98276179c8ebc3e908ad475625a91d38efa1ea28e8c5670c81473e2ae823ea39b179c22b51cb8966472630b91c78f3e1dda8e2d141237b43bc070433d863a0cf28dbc0ad02f91be624884be8db71be436d51ab822a04b28c6c04d009e06b28bdc6950db1459e0c78788a2bf037c2bf86bb0f55456600b8074a2a30d8c21a5147817203828a2ceeb09ee3bea88cc40b1c99440e07e859d04e943f600680190211045e18f8116a1cf0c8c8de50cf86424562126c1dd0499161e0eb85868f970c8c8bd47c9836e45423e3c02d226d1f1671d8ea48f870c548a247b9893a46aa3dbc07f21f91a6e18d869a8f670c8c8c646eb89461baa3d8c31522cd1ebe1a0915e8e0f14a438347ad893a451a3d3c19722311dfe1a191028ee713bc0f1432f862a0cba11ec31b0479084e0ec8212842307641084391868a0e423b5c1bf21cd12d624d84b486b70d0c1ad436186860d82151c319054507ae0eb81ea83d3075c0f4423f863608fa1c6c345071909960ed82648e4b0c54867432b862a0caa194c31506510c9e18a832686a70d041a9435d86860d721afc34306bd0fb61a383ec88ab127422a4459893a11621e3c4a1078d114e24e84528dab1c9436a47238e4a1c8a381c7250e051aee39286ba831f1dfc0c746cd8efe1b323a6c77f0e991c5e3bf876a8d731dfc35c46c38efe1b0a005c71700151b9638b86e48d5f1c5c35746a58e2e1a9234ac7730d291ab63b986ac8f4b1e9c3d2474b8f4e1d2a37fc7a70dfd1d6e3d7875a8e131ebc38447618f5e1d823cfc7b90f6d1d963dc87648eb31ee43ac47118f721c423c2c7c50f091a663e286988ec71f143b1475d8f8a1d723a3c7c50e8d1c3e3e2870e8e171f14385476f8f3e1dba3aac7ad0ea91d063d687408e0b1eb438246ab8f5a1aaa3a9c7b30ea51e0e3d887828d171ec434546518f9219423c5c7c70ca11e263e586508f0b1f0c32844c98f0a13223c1c78309911b6e3c584c88db31e24264418f8db2063a36bc6d7031d1b5636d818e8da31b540c746998da2063a005c69900151a5634a800a8d1f1a3c005468b8d16002a363c1b7093612d43bb87b90d8e46c2168c31705a10b4e18b82d285ab0c5c16a4457893a115a213c49f084d109624f84248853127c21443c989420f221c5c34507150e3e1a2838e87130d141c444b3893612ca257c49b095d12c624d84b0a353070c8db519b863e46a2085c4a502150ce618e8338867b073c19e519383ba464a8ccc1df2335462618f9188a2cb0d3c8cc515b8a36456a8a0c1c122c944fe33e9140a1cb14a48725139839645aa1ffc59d07fd44860f09120a1d30c5c89f50d9868644e2246c48d21d1092e191824a84a30c8c12843db89520f6a231c4a508c50e861a683a087ab12a41ea43d389520f4a1ecc4a907b10ab619082ac85630c8415842b386420aca1fbc34f07ed0b9e18f82e685c30c7c17042df863e0b7a0ffc1dd03fd08060ee820084df0784137427383c209ca1fcc34f07f107ee0ee81fa886f129c21b4435894e10d2219c4a708650aae19082aa855f0c8415740c5818a4362870c31f21c1)) (q (ReplayFast.packedGroup 6 0x25c27793528d5314a41e2838c8a432d14016803516064d5c13d82830a422b3457a85d306fd1486581865b0cd234dc9a18c56812f2c0c04b8d3718c62d1413d8bae812f2c0c9ab80970d5234c41d9837a812f2bac59a910f1a62025c2628b8c812f2cd48878d3115d62c0c9ba85211712300c2948cd5074a025a5c4cb45005a0c7c191822100ee30ac06b8b8903c52e365819357196a01242618b8d074a33cc66a83c500f64da41af5375a21e34c459a8b4515d600b40f18b0326ae32d436e86e30e621cb49ba8c93074a33cc66a83c500f60e329bacb45005a0d4a887cb3515d6443c66a807b26ea1b8c356912919e54dd65a284f5005a078a887d375168a2cd427a8aeb005a4d9460181e300f21b7437186e1220e1ab43cc8211013644a42a2855b01ae19cc887869aa6eb14942918c0326ca3352354c6a918554dbe60683b3185d1aa62ba8cf28d3f1aa434f806695b3027c3ce911295932b242bc8ad8a6d343fc1c6529f8dee1ab45a04b45968a2f1a660c25704b2269a64fc31f064631d2640c59109c92fee03c807b17f64d946404c75846608ac629c5310441313e9a981e2988314a436d90e4975f4db46274b8d971a13bc2768ba2971b324c27d8bc68df7095c97186fb0d352d165c88579175d1b7e0248068812f4db404b8ba3187a4dbc13f8c9f18ce2d5c27e863326e9025e9b68097172e1b7c5e78281167e2e7c5c6863716892e3618f831d062605dc5a2c41317811b7e04b936d172e1b7c5cd8b3f09fa174c5dd93750c6210345e04ac38b22462a36fc31f063a09f413c8bcf167e2e7c319831302aa05cc1128afd171a00cc1a9929f1681025e9ab803518824da413f827b198213f463a8c53044a08a40f186e30dbe1ab43488097158634dc631934b18b12b0e9ba8ac2812f0c7c18e831302aa4dd457c8b45168e035c03c8096a6eb0c8419185ad09ae0804637c00d0032041a629cc530ba631cc20185ad0b2231ba63ac6330c62314c63a85d3081a31ca69bc2032675330601a9357198234dc9b9c50925314dc631985aca6d34db49ab9369189e00d49b84c41806a4db49ab82831882313c9b8c1e30dbe1a449a5536f97460a0c61e536d863e0c84191936b84e209bc26b801904014da618f832118822f44660536780f2026a9b2c31f06464d8e29d808d04411326264851ea6c30f14676844d19c14d7e06b80d918394d7625080bb031d4d6e399868e8eff1a343bf5359966a15e4584535786420c8c9a0c51b00ba08025ecc07b17b10d6e284835a97d701fc294838e97b31b8c356809e97a70c7c19080fd0b3a09da5c4cbe101352c0e5818b8897a3164c1384b4180f2027a581d34117a609fc5a08bd917d613bc0828173160600c40f18bd117c31aac3704bd1863e0c8c0aa81731606027c03b807900f62f445f0853b04414d56377836ca6a71b8c3968352a6a305d486a534f8b2218c42d6534d8a1201241b0534b8a1245f29a4c42b23154d1e01c934581ea041a9a1c3750bbd4d0618f832125a62d0299fc59122c94cf632d83210cd20c7416385d8a6770c8419181fb80a207ea971c55b25c54ce617c87b0a66f0c5c2f48784a5af06540ce92d6a45f19ec0df8259245d4cd60ef81dd04954cce0e181c112c5165e2cd8596a66317a430b52b1804e46e4958532f83660582996c641049e08640f884e4a4d702ec93552db838202e496d84b6a65702b40e2817ea65305442ff84668bb71a142ed40bf817a02fc01353278d0a4c6a907c681241d47b68f6832ea64b04e4991c5e905a54c8618391848dd7073c375531f8b8a0aca98ec67508e212d298dc1c909794c660e69116a62f0c2c19d527f83820f7c93f5311858a4c4298ac47f02c14c4e3868712a6231a1c8a4521d85ea4872987c5590afd2a4e2f485e715254c360918436a49306f4924530b8bce4842984c1bd02614c1e2f3847522e54c160dd82f90cee4c0e15e832aa603051c1cc8468a5ff11ec220919ca5fb159c06683d8a407031c90152fb86e2081a963c119258d4be61b8820aa5ef05b488052f5a5a6382294cd29906a547a60e191e8a5e70c442a980b304654bc60a29188a5df06fc8b6867b22aa1c641975277827611dc0af515f8f0a49da36bd0ef01bd1b4633c81c122bd035636b80de81a704e418b81b301aa056c06980d70da21b2635f812881ab1b2436286bf0d32035409452dda5ba052c13752ed808e07aa964c56725914bae12481a305654b7689d92dd04e14ba62f491c8a5cf06c40af52e58bce185a971c2570afd48969128164a5c30a0c6c552df8cae12fa96ec59b08cd4b6e1e392d98e961dea8c1c0b3060a460a96bc0b302f543a612f90e8a5ab097c16952cf88f606f496752d381e609ba968c12308694b3e22084b3238f471c30a52118cea4842966d1b9049d4b2e1a7834d08c94b26066824ea58f16d415052c58736053c23452c187264b02961c5a71da14b063298657257f11a40ce86eea57b169c75d52a5857e452432a865725494aee17f916ea573486c0b0521d827217a490e8160a56f1afc36852b589da0d4a959c15f24361852363c47f0d8d4ac610b8640a55f1c54366815ea55b04ec22b52ab833a11a2264c69109914aa6220812ca54f024411746d987920f1c28486d9071d4a960f6824f03460ac2929c2ff24a54a8e10a91d1819a4742950c09b253f) (ReplayFast.packedGroup 6 0x2acc319817e95af128c25284a9089a10046758ad701b22b941b88caf078a0f8c5574ad799d601ec04881ab0946066425284a9159e038c1b88caf177e0f140188aaf071611f43a286af01312b3e25184a515de11f44bd4a859996333c2008cd2938b02441de8c3d035606641ba80e3150a332c6698cc915ae271406c84a3094e0fa42378976950b02440d5819906ea038c1b78c3d150a341c6788a8795d21a746594a85812206ac0cc837501c60dbc61e84a3095227142268ce515be32a406c83c508de25c24e2c091035606641ba80e303422a1c5778a8502fe2712543c4a3094a11f4240855315752a161ba8501034e128c33384a50c6616b42e98593055e2a1c4e68a850572317406c8ace950f1294254847b1562273c54383df05723172577c4a303320684252893112f605fc23d863312f9271625184a5141a11ec2a98a0e8d3f03cc13a465999ee196468d8cf3187a342c34f84011a511a7e4e286591a3633cc5e58c97187a342c25384a907622ce41d18cd916fa04140aa892f197246ec1b88bed15de011c01580d90d3e2eba497c41b078a128c25384a908822ab232cccf31796325c61e8d0b035606641ba836f15de33dc65c86591a520ec41d18b3901c6336434ec0d9078a493a32ccbcb192e33cc1b78cb919ee1a7463c8c3d1a16198432c846d125e0ecc1d38d350c7a336430783c51a7524be2368bcb192e33dc679837515de1a7463c8c3d1a1606ac25381990342129459c817f01c603640ac892f07d224c234eccf31796325c61e8d0b068e30246948b7d0082041c08280eb01e605cc6288b3903b63194577802b24ce346c1b78cf71972036402480670d3a1a2c03d80791809499e6048d2919e630f42008d0a98cb2f2c64b8cf3187a342c1ba84011a35302667984a3094a18d424b817716f92f2e6798c3d1a16128c252840716fa34a45e58c790c6a30225e5cbcb19e630f468584031a36174c1428c64980b301466c435f809614441af4d3b894a12a4558844d074e3362679ccf3192e2df469d81ab033231146858409080a34a468d83b106de0dd459c8cf701c632e457780d9249e0f141d18cd8a49f129c25284a912da0fa44b74cf399e634ea602d0fb1809477e0bb8104a3bb05540825137822a06f421f86752247470c259511da23a0e3a679c40b19e62df2887c0d9078a25ba87dc4a509523c26046853b074134de0798d318b2609d267cc635092d32d63018496938b32d467c8d0b138a128c2528cf707d20f744e649c5894a12a41f489c499f331145be4cf3988a342a676c5530c713386020810699ab03cc0834cc58b2616b265dc0bb24cd32d667b8ca38946129c25489c307ba272a642c67907c64504636d1d30b010ca633d832898c7477c38f4c57a49a185258ecb1d1671311625384a5185d30f62c89190985f03d41fc4c29869e0ffa604c177092d2c7661484ed06a61ca43488c08960b2c748dd8b04985300d45804c0989da129c254934b163a46ec8798b04980f19d430d4c038bfe05441724bff8cee179c9274bfd83ba08125e9c68523b92f3e06d809a978317cc2314bb589ae07fa5d7c0d901412e7e03d809a971b01ec5c64b978a1201241af4b8d8a460e325c4c52522ed2e1628592ec96eb142428f46e98dd21a3a5b5c2a504e52d5e2e3930c96a70db40298380969f01ec29190fb07192d2e018802d1a8d2bf610d814d05bd2be627d803503c5148618f831d02ee2d4a0bccb5715fa2b342908af916962d3c5ba828302f22e125a7c413081a2e145b785d304f62d3a5b2c1b5250505e618f831d02f22d4e31a831295fb2bf45a94b458c622cfe27e85ac95fb2b342908afc966b148413f8c3c964313ec01a835295fb09fc5a54af58a4a1512575c4fd269d2b3659f852117462bf45758af5173e2e6c5cb8281179e174c5dd803d080610345664af58a422e8c5758b9b15ea2bf2581c17302092bd65818af4960f03d486a4b038806102c5dd85d3179d2bae57e831f063a2bac5818b3f02e60c4a581cb03172d2bae5cb8aeb160709e45cf4aeb95d62bd65da8b3f159300f45644aeb8816101c5e7863517812b365da8bc101ea448a564c17321e12b1e87a81e88d53007c1374521863e0c84969852117a60c7c1908b6b08162f445c24521863e0c849698b56812f148458186a90a42025c5638579180d2b1e9b68b028d534db46224521968a025c27781d516064d5c0d28663033e19a42908acd0d520e9c1d88469158e0d0c28481e30dba2b242b68cc50a461e0c2c1858b19c20fdc22384349593025c56686a907660d4467c857926dd2b1e56686a90766025c5819357197615bc60946a9812e1aa42b6856f18391aa63548097185e15e467c46a98d524d6459046a983522b341d283af0a422d1404b84ef16064d5c19083231e1207740cf8ac700a200ec10081e309aa1b7437187310d5a2b24047802715d601e49b386a9194633145b2852901ea0e3c9b0838c8d5301e4581935701b6304c3548c1695d7025c5f9857917fd2b2656683af0a420c7c1918225044201dc04d809f15d6036c614815918112b1e2908b45012e13bc18f832315924d7c0f186e30d5a4d9c04d8ac700ee314a575cced02b231b2563c521168a025c2778b0326ae2c1c5fe8ac717fe012406c9136959b025c5668c0d0af23212566c521168a025c27781e3168a))) (q (q (ReplayFast.packedGroup 6 0x1a844b78049187a128c25284a903b6136c57b8bcd19fa2cf401683b1074e34b466e83ff078a2e5c557873b07c61a94033496f86ea076c56083b3150e2bca282c96f160a14140ed8b01050a2c4a4b7c50506a21a3c26d896f07812c460078074960b14142e981db16212ba661e8acf83b62ca2282cacf0d1e31142828bb8959f174c203868f007a2ba45828c6104f60a146268acf18ed2c1601e896f02ea2d7c5d44ae9807a2e745e2896f02ea2e84084827901e62e62572c17502092b5e3c986e50ee52b3e0b98b5e8d43076c582868f094e12a46228bad0d4246ec56784db197e15b46534acf95ae10242058cb3076231fa350c68f188a2eb45ef8acf15ae101420586a115c92b3e26d8bef0ada2f8a350c36f17b9069e56781a68ccf03cc58c41a78a12142c0d38ad703b61a3c58286a1007a0a0c145866701e604040b98ba518d5199e25384a9175d069e284850b15ca174c284850b034e129c33384a916fa2ba456b868f0d4209ec5d991bb056240245ea4bb38a12142c0ed868f160a1a8413d8285188644d46354ae985121a82567c5090a162ecc56b8c3d159e2eb42018ae897671424285840517662eb2567c5090a1630f45d6840103b62b3c1d88b04976731143474baf988646ec5ea4bad894e12a45f291bb19512e9625384a9237644cc5ed4b7d894e12a462d91bb17ad2c1625384a916092c760598100963300f408346a1894e12a435044db8d1e076c62284db17722c041d983b5174a101c5e2466189fa4dc226dc68f09b619841da8b1918c209ec1428c4d226a31da58cc3b3076a32446228d070ba6100c68b466183b62df45994505988a174c62f827b050a312489a8c7089b7076c58e8b190d1e2eb432c84ef094e12a41bb838106962d4c02984db0a0a19841148baf006a4a625d7cc6904fe30fa330c03d0cc206840798d37004e021489882e4975b2c7434781db163200f42e98105020e05cc0798ba9975209ec1428c3a9753315413f8c38963b1a3c62281db00820ecc5948b1d0ba62c44083827b01e62c325cac47b15612c762008b2e96332c7458c4b8f854a09c25c5c4ef170f00d46274b8396a60dda5becb1d075e2c625bcc0b302092dce15e8b6d825a1e66361832a87ff33742268d0e83b7076c87d879907fe0e945b98b6d171d2dce0198ba496db2ecc1d28659174a4ad439786af26ce036c5ca4b63a52e45f23c8c02b0f212d6e00f81089693007c00781068f33076c87d92a70062196427787990e5e0d4c5ad4799894a076c254852f0742007c03b800f0f3200c4357809f02aa04045a44b5b83b60e9460887998062196427781db094a12a44b886e30d5a1cb41ff852f074a0e841a98077179e32221ffc1db21f64a9a0edc65903b60ffc0188b5b0f3225c437186ad16c6337403d809b01b633f25b4c155013d2d8e2b786588f33076c1ff8b5b006219642778c1b186625c4291807b0f312d6e1d780310cb213bc4b886e30e5a0d4c5ad4b5f81e604024b8c0310ee51aae93281e287ff076c1ff86ab006625c41d7865916b730442bc8c8892e31964015803315ee25c25a6c56f18212bde2b6856f184125c666e8c9d15e625c467e46ab95ee1aac5e64b4386ea0eea355c1db07fe0ebc3558ba5188a102c5dc4b39878a0d7a355cb9503b62bdc5e6865916862ce43558cde96732ce45a1c3af17492ce603d865909da1aac680835301b64a82355c4ed150a1aaa57bc6590ada2eca3ccc4a3094a1b8c37086ad0f32027c2a2815519692b7e01c9195020d2b76285804703d12a1e2b68adc92e3311468784a709520dc41ba8cbf1a4224bc1e2841b138525be0bb84a3094a33e2355c4a3094a18c424b8155013e01ec5d646a18a1614245c591bb17511a760e1867d065e450c8d4468f96d219642bc8b4887ff076c3478b5b0cb200cc27683ff25311a3e32c83af16d215b45c141db8d421a745bc8b63170e076c2098b5a87ff129c254850b0a122d0c8dd8b5e83b72e1c32c81db081e2dca0edc1db16da11345b480910356066425284a906de0dd45af8ac501c6443a0edc34900f60d1425384a507fe2d348c883f903b6135c075801906ea3cb45628b5f16d200ac1e280490d1e1ccc5cb469d8d4202440d584a3033212942548a870d56311459c8b7d06de0dd4071869d19ca32a456f83c501b225c4237896e8d3b1a8454386ab16722df42048d01012206ac0cc836f06ea330c071869d15ed2df66228b7d0802103c6884b7d9a4a10246824b39988a332c2048cde95df1af43ae842895d3129c254850b0a122f748dd8c7e95cb129c2548be7237632ba56bc4a709522fc48dd8cc2950f1a846978c451a0e334c04881ab03322b5c6488cf1080a345c1ba836f01c62a1a56bc09106a20ee2567c4a70952142c2848be9237632ca350c6a10d552a16357929c938b474c2bf46ab81220ee2350cc3d0122128c25384a9077a271454286a11a2e341c67886ab159e0dc4659841b078a2ab2567ccf1012206ac25184a7033212940718ae901b225ec1f489768d5733c468b80910356129c0cc844108761aac659837101c62ba406c891a8d57129c25483c513851a8661e8ad71a0a33942568ce500f602440d584a7033212a457283c5195246ec1b88be501c62b7c023802b01b2019c56786a108ee1aac04c4ae5894606640d084a509522abc23b8475140e) (ReplayFast.packedGroup 6 0x8029bfc123254a0aca9bec1df03c2237c67e88c2a5a3120433a844125a14cb60c9932ca1bf437c998537b8eee062c8a6815ca6f306c409653778cae1be2975c1df03ba0784975537585ee49da9b7c1b505ee0caa9b6c1c107be12da930c47b24c14d8626b84dd0ad1349617b81b11a4a0caa9afc1bb05f612043d88d258e3a1c8435f86cd1a493b2633e82bd1d914d760c98432a6b304e434c411f855e0ab408f81fca6a719d4977534f8cea11fc968532d8346039a764c2f71d914c9617880d2a62f064419d52b389024aca98ac20104114c362228be4a61704e4178815ea603112498c52ef837a110423d9122a5db470425952db83ba078415652d1836212cc3bc87770d7e4534692cd2502594b3e24f8c3d0bce1d943c552c3890246b661d82f502724aba764c1bd238611f48d2818b2359157e2b1855e96db0af45b64ec79d9215bc76352b7839e4c425b6c1bb16d932d608981bd057232d25b6c2f716d94ad61a7834b085d4ac60f682c304094a960f0834f0b3a13923d3c2bf254a07b43d352a7837a32d28e1c441037a470c8d2529d83be07746515299824210d294bc44909814a4606781aca1f710d487d842ea50706f40899240a4f7179c09d92b2a437486c0af5275a5224cc2933c70d0541498617c8caea4bb0454095525b828e122c23452598ef2493e3ad8414a483470c258523382460aca350c2fd184211fc3bc87770d7e4534095818b0d41348617e8d20980f4a4460352278232109a887c6570cca443a8d7d1af096948960898a27822a289a903c1ed040947de16085d8a3c706f40dc8944a3b32eb48e9c57917492eb65d68e24a3931e7c60351a980a60f528c8c6570cca0b142ec514f8cea11ec259513f890a12e2899c3e9084d44c68958130a25b11fc17d8cae9e9b06f47a6510f8892175a87dc11d07f9433e0899248a10f066c15947258cfa478c3924f6d8cf212da711c679095d2e965d28e2c97532ea47114f53888e46ea7a6c6790afa12da7a5c3630ad13ae695b812c8f3306ec17b8799025d181630287849d5705440a483fc9ccf11142ef4ac7958e1b726d3c02d006235526c1c193086933ce07d8cf29a7706d469ac2fb0f6134be3b2871a9a5b00c40b293669a5307140734187806202740b2cbe103c5058e09d92b925c904ce0b1818502c904be0998187025d34960c5815e9a4311fc610914f02c91b1e33a86c69a3746ec8ae82489a2f11ac24b4a238572288a688c93f1a1f0f744a24d0ba0ba415c2b790549a0f06ec9204d05a2060aca680c4890c7133f60a882e699f301740fe4cc380b2330a67bcf4b0ade3d32679c2d904e933c685d856f217933ae2b7908699cb041466cccdd19b1337e857856f21612ebe7508baf1da933762bc85751da5336675c856f1d6d334e2e98502999f014402782b299970d542814cc99e8209f478046f38de607a239cc6ed0e724362661c2a703fd32a60e18ca8993b32742ba8cc2993b32747a94cc38ade3cf265fc5e917c532e63468360996b470c25b4cb3860609d2214d12d085132be8d491430e4932a633e92610e49329e0e591489913142c64440a18362489204ec0a100060272651c0c1049115f63bd87a50af932762bc8f3e992f090c2b44c8989da4a62620c345188131fe99a92b098f345e49964c77837a49d2638c1e124f531ae12b925c98d313848674be98b7e2fa2497c46f125d3196019835298c311c49854c5f87be4b6a37dc55b0df51b461f086d098bb06dc98a4c5b8cea4b3a62ac67b244d314624092c28d8f0bcc36346d783821b5a574c47315d1313e01881e2989b13cc8894c4986364d72621c25925dd30fe0e09232987b11dc8ec41f3823e07ca3b9c02d0ee52d2e01a8b4a98770bd49924c3989164c02619c1b524b530860db92589837122c903470783b21c1a392c67d0e491236252848c982306440ce80e6981314242858f6c980b301460488d505da219a604c2ef05f62142602c8c311ce0bd442a4bf189da1eba5f7c0790a4a08425f6c17702112fa627184e10242009c1b5843497cf0e5c06383d497cb171c9684be388fe47225efc1c7262d2f7610a8c02810b0214040864097b712d496c83c897af0ecc0724bd5828e119a5e7c19b032605f25e6c53307412f2e02b81ac83e707cc1584bbf977e2f2c06c80dd1be12f2e6a780db1b052efe7f68da701ae383a5dcce6d04fe38a25d9c10702f92ebe2098ecc975b3aec1418e689753399c1418eaa974b39c41418ed49743165c13a4b9d8952030c0d64b99837604b241ac1dd0696146c2f84833906620d42724b7d836a06fc0dd890c969b110423e8ec4967b097c1474b2f861a45a22afc55f09c92ca62428393258212fc0c8819508d2197c37746d784ae02dc1f186d722811f0e33e87c2964b02e41f0855907912c7e32b865f0c712c6633f85d6960b07340734af78186072c8fb4af38ab23212574c13b0a0925be1ee896c925f10ec3dc928709611a860db815e8a0b06dc0b043ff8f021c8c89f406780ce14141ff81db165d0ffe2828c3d159e25bc350850507fe106c0ed8b3307462c7c592892f194525be2008ae90a0b0ffc61e83b10a0a0ecc4b78a8799e215b4696496f8802343c2b68ce48a0b0ffc03383b31a4215b467544db8072041a1ffc0670d420d641bb40678a0a019c1ff84db19390ffe2828b4d00cf)) (q (ReplayFast.packedGroup 6 0x2bb4a3e84e7081634242678cb722ca2dea65bc4a1093a116c66b87af0e4e1cc41c4838b1a6601ec1da8b36979330dc5e48b210e4e1a34250849f16f651ec022805306ba32daa3dc40b1a122c84393873128f651f62098d26a8f7134c26884cf0942127401c80f522ca009c22d80770716335aa3ccd2b16760eac66d547781b6303a1c4c4a1093a148c1c4435b8942127c1ad4d3980f60e2a61bcd390af230da8cfc0f5004d1cae1a48355233d0fb634286f88427128424d8b210e560f9209ec58b07d901f6883807d042604f4345542f892a50baa3ac683066d51ce291838ea8e313ec0f1546f88fe0bec61f46db83b21b6a392c1c30e4951b62d485ab0abd51ae19085bd0cdd435e86b8200a8d338841418e64a8cf170c21a54658b2e09c2957c139255e050aa31c5990b2a19baa30c4091e4d3d162058f448e571d54395545f8b1e1634337545d8bce11d430851c78cea11ec2d385e9238e12baa2dc67f0bbd473e05d91ce8a9f16e42db84e48a9315242a754598ab20f842bf51ed837e47b2a2bc36322a2068c1ec511b973e446c5c651eda3da0382a2ac259065d329e3438ca68d871b0c19745ef8be617bc32e8447163216ac87d83690be1514633c9450a8a70d8c97e545183820f8c25b544f8b522c62a26c5bb0869512e1fa846a8f330af43cc54498d0a112425c5447886a4a640538f12a88b14bc1d054438a2e19baa20d44104b2095449b5441942e095c49e543fa66a009c8dc8051049d09460ee8250a87b06fca02543b869a0d241df5439837e0cb25f0cbe1168150de8f680dea86b16441fb543389224c9aa0bd4171cad5036a068e58a8630f84917542f8622154c31f4d058616458a62bc2f90cee315c982412382462f9488f8cf91a0950b60598180a857024411854299f923efa033c0670cb1509e34291169253509c33d8259128e24ec4949330a84f28eca108a2d0ce64cc2a12c9d304aa2762a11d42105de275a0acc1591c9550661a59418a843276451d82f51459507e121940ea83b2924526847913c1500623e9400a7a713cc6324c978a6a325a583c175160d48f60dc93d28abb157491e541b89ea313a980c685260133e628d8cf8987317ec61c52f186124bc2a0cc51309c9505e72684111cbd50561d88232a6ff4dfc88f47c58f8a38ec2018ec2a82704c4a08c6c3064d503e02893faa6b7012c9ad516ba2d64fea713ce310816389a72ace551cbd503672f84131c99502e23e84771491271633c89c51c451c1e089811515051b6e29486db0e0d475633c91d50afd21e643c8a38a813266412a89928f571eac1975407887a29122bec6790afa12d264bc515192d50168f887ab8f564462a01c40f080a3afaa00c46f13bd45ee025917aa7ff13dc7aa4e799cf23a0c2058e7ca7fb13bc27a84fb21294fee28a81fca28b451427c84fb1fb510b6216846a9abb356c6ae840b1ac14fe62b68d88a7ef1cf41c653c587d23ac243cc255143d21b6436825510f136ce20184111b6549be2ce93c4a3e7149403c926f0135318e33d8c6323e54fd60e181bb10754fce75f840b1d3d34b66f88ff91de63e142778d2c865f19ec19753f19fa64efc77951198cf615fa72ad1191ca9476e33c91daa7df070c33e84b7228647a29f6c39307a94fae3d591f0a7d302bc1dd53e7842a051418282e4a7cb17a409c8616a7c70244115521b84e2382230bd21b0c2d2c160578b04a7c303d42cf4f4b8a263d2a9c0c7091679380e6cc80d71c0519ae9e0938105fa4f0a044c66d0cd614d41108089010e06b216bc22f05ae08ca9e0c25927814f7e21b88dca7bb380406b8d92a7b7077c11553d985fa25aa0f5c04b03d54dee188865f0cae12549bd53bd8902057a494c92912560bd44ae52c38362097c96150dfa1be050a8cfd19f09c94ec69de93b094070bc41798a0294df02e405b8a6ea7af17a44af492985de0bec49453d58af215d486653d3837606c449553d194da0bcc52d53cf838612da9d7d3af12d51ade18686b68a9f153c27253cd841608140288082a7971e7c30853bd84b24ef29e4c2e926f7154c31e46b78aa61ada920c1bd09624dec92053c784aa24929e2c0fd07f94f0e12b89e89b07360c88b53c184ae29b29dfc4fb170d4ec69d88956a77b095c52853bb8cea2f6a9dcc30d0d6d4ede17c82f712694ed60c884bea76709543fa53b184aa25229d7c25512a94eb60e49116929f4ec49d7894ea7534eb49d453b184ae4ec29d6c25927594ec612c8a66a75f09544b24cc19982245c12a8910a75b095c53553ab8a46449a9d4c95304aa25a202fc36700bd4e9e8a48193056146b612f91aca74b01cc9c552eda5da04ba93ac47f24e94e8e10d808ea3df07348f753a18cf60caa9cac2af04060aca044c089272943262ba90c8a73f40bc13f8f40a73b3c6c809828320e94e6e08280fe9b6f144c1b64dada0e615bc8384dab9b5615e42b78dac9b5736ac2ba8db6a733030c1ea5397850639ca863c2e32729337e66f85790aea431a9cac53504414e4e00f8274a713132c9c441f383e631a294cd2b5253127ee17582f705f227ea9c8c1b123594e3e1178233060a08829c6c1df045d4e2e05780e4a71313342b45387836a0bdc9b7928102b54e0612a82f705f227ba041c66d0cbe19ac32b93808103020c04081aca70b03ec16c826ea707097c9635381a31e) (ReplayFast.packedGroup 6 0x34342038d2a950715d42b68c2c8b1b127c24d858d154a0c740aa85a10c9a06340c48647020a23f42818ab891fb127c24d88fd11fe127455a84990be651b4a35866f1506172c15c8b508b1b055424f849b11fa23fc24e8ab50c9a12640c681890c8e163455c85f328da041415e8abd16a2172c33749758426127424f844909722ca44ba848f156d16362d0850385fa4aca218c2fb2565084e10981a307cb16ec22391508427111c02b8213252a0f942c8842d86c610c21f2c66506c643ea1bcc34d09fa2fe2109c21321c50daea2f85910b1a069421942138cbe084c0cd8393085a0f52109c66522a103e632b865528ad015e02b868507ca015c89f80f880af0f9402b8c3706f22b4c10980f906d6140c02b8b7b07260d2424f849b008203d45718ad106c60d9c47e80270ea24b12571c0f50082122c0844ad3986e015c57183e500ae3462281c36b01f20d942b1839307a50dae250805707ca140c569836b186e34645768cd7081e349c1d883af166e34cc06c802b22352b8e2028d08873f052c013436b95a6140c250849b11ea23cc24f8aad01f20f9402b8213186e34641bf840506d60da468483f107de116c272839f004e01045b88b7695a70f942818380941316ec2194503986e015c1f280f90a060de61bc8d188a0700ec68c840f080a349c5bd8d09091643c207cc3e50942127424f849b01f2140c55a8aaf178610c6218842f034619941ec450387ca127424f850315a6282455b4ad381f20f94551d4270b764d72281c3e50e7903e61f2849d093e03e42818aa30e7a2ada551c3e501f2140c504c68512eb130424f849d15464c649d6897514120bec569914d0e362b5612c8c3295a706340c493bc8a070f9407c8c3709421274281836315a6169c5584ad387ca03e439ec681091e12e2281d427032651321bcc411192903e61f28213093612742508aaf1786127c55a8903069e2f9c28180f902420ff41ab837921a22922281d46722a219942df83d3072a13921f2c49d093e126c22483e5088e2ad21f2c50300ae30dc39e8ad307ca0f4c1ea865f033a11aa569c5030e7a2b54568848915a52b5602b8c3706de0dcc64a8aed09ee104c65b8d2695a7112461b849f0936111c2d38ab895a30f4c1ea865f25552afe05683b892db054491d4755893e126c250844715591d4e24484628ea317dc2fd84e48a07140c1c9873d888e127c24d84a108922ab2394c0c307b1140e223849d0936127c2248ab487cb0dbc64a840b1a110e4600980230205038e0078b5a80af15b461b84eb0eaa015c64d84111a3e104c2058d2b170234341c8842b197a0d6c34680e30e4e336c1a9803317250e4607a83f908b62c1c1dd40578eaa015c28183ad0721038e250849d1a71015e39e875500ae038c1c8cc3707222bfa071cb1719062f2439f87330ea62bc4568837315f5015e39e8755186e0ea43948c8f0812322c5ac80f5162e128424f849b28ee0f943a8868d06b631f4215934907f2135c1c9837312da2ab40e680e300ae0db2394c4eb08262cc401983530e4e1ca4346875306b62b9c1b98cb08e7b1d5461b8abf0e7a0ea45698c8d0826345239ec4eb07721cf42088b1719062f2439f87330ea60d6c578840518fa2b445ac8c8b007243c4245849117852afe1da83ad157e2b4e208840f191d2afe646839119991cf66468b2d0e7a33323aacb3b0eaa0ecc1d28abf165a33345e4873f0e661d4c5788ae306e22eaa55fcad30ea21a343988ad517922afa56ac375093e2fd456a4ad386ea2c2c39f8733157e2bc41b7835b15a52afe1ba849f157e4d341b78b1a96170dd45854ae796622bc45734b0b96162bc45e48ad49617128424d8abf07ca03745854bf5a69a0dbc6504af18942126c5fa47559676347c250849b06ea2bc41b78cbd06b61cd43aa947b07c92cee61b84a1093630642078d2b07620e8c59d8cdb17921cfc399875306b60f9465e80d906e22bc260cc3b3075e0e9461b84a10936103c5988cd117921cfc399875306b60f9465880d906e22b9a60ac19b0865303e34284b896e3103c5b84bf98a5e13925fac0d907c92e4e1c19478872313ac5fc822717260d4c3938731072215e45fa4b93806a2e4a5fcc4eb0e7a15e4585473d80662f2439e83528723128424e807f0a520e425e1c4a1093a127c24d8ab506c62aba5dec0a31a512ede2dd85d697570d6c6564b278af230c2109c35504262c9c64a4ba78a4a44ba593c2130a052bee1ad8c7c8a0715e46074213986e2c9c1098503082615b46954503899e128424e8411174e1c9c346873106b6140c5e4838b00fe102c5c98afb051608a41138bf8972715e45c94ba79642104c5e145038a0615e460a450388222bfc5d38503081615e46114ba78af2309a57fc5791831140e21584cf09960fdc8c3801907260db2109cb27186e133c27382130a0600cc208840b06a61c9c346873106b62f245db8ba717562ef422d842b07ed140e61b840b04262bfc1da85029a731cd434687410e4e0e2c00183528a0730dc593846d1a720d6c20885029a73139c250849d0e6a1a343a0872706a615b4001838b28f1140e267856d1a1a2e0468f93491979084e5938503042615e41da8b0a8427139c01a835304261c9c06d873117920ea460c4bc98942127469c4b27986e2f248b24afb964e2bec58d9349165951ee06e8c30a2cb)))) (q (q (q (ReplayFast.packedGroup 6 0x266261cc11d141130de2ef867f0b590ff62c883fc9863199432b85de985b16a42d584e4984f0c2c8bf4c25993a2e1e9fe8b871847308c2bc8cea984742142ba909498330f8c3634c0d8d0e2c5a603c9c105e626d2600c6f5049d10967478e8508223a5a098c115087e04c4895842495230bf45484b1b9636198c17d942097f73f246d64aef822606f421f85b515de04c250dca1b04ae25025fcc5170b760db25fac78d0f2643d4372910d03c5282e5058cc097e30db426a83a097df16f41594bc592da125a595c4dd16550fce1a58369023a10cc1f984e4978716441bc4bbb806601e404d86a70d5e441c3978211098a0d4a5d5d10322492e9e7fa8fed08223f3a5d1c0c1049d2e4e2f58498970306dc23984b496f7171c9194b6396c62fc25b7d29f17112cae10c87ca8d170bcc12f90e926264b1a1f5c049068e1a3434583eb26992ab655691ba92e349944b84ae18a0216b24fac59108b60ff23c1c2830516398a395ce9704fe39d2378c5450de243920b0c13905ea05820b1c47902c5098626684dd0b59079e4a38259147505e60bc8d1d19ce15d46124179977605e454a826118e6025c1148b2b0062079c025804719560dc4570466393f6280c4fa426196de09845dd4521816605fa130c31f06424b4c13f8c4a83cf025c1128c010e5630920bcc1791a3a079c1308229165509860bc8d1d03ce089460082610c662eec01a831f063a0c4c0aa8be128e1079e5dd81e7189609fc63943418b2216b2130cb7b1a45079e18f832125a62dba0bcc31f06422dec691817917a2312a0bcc1791775067e22d933e82f3079c048835102f2067c600803509e60c7c18e827f18e605cc1898603174e078a0f3c19f180214942798341012e2cac019807904c205545a081e70d4d09860cf8c0116562eec13f8c7300f200cc29284f30682025c29081e7a20e2e245f781d704c609843c181e70d15148618f831d0f2a2bd43018312833f067c639827f1775067e191831f26c62dbc5bd8d230cc6067c29084691a264cfc2038d0296f72eec18f832105062dbc9698c4a96ef1c843a683e10ab202e492380b907c21c8438f86b90f4a037ca2c80910a7e0ef2033c06728bd2dc6253926c96d30bd48d84b6584b20f84a024b0581822c125b0d101020d2d7601c919e96b70c6408986d4925324a43e08723274228ec49e8a2d25d228e25acc40f1cbd1d6625984170eb21dda5a8c677027611e45b24b3b817250c259bc4b5250e116259ac64905a52cce224911696630c34a3a4b2d8d0e2f7a593c4cb09ae16b258dca3b13c609541768a21042a28c258bc2c1162b16f42ef4b0b84ae156c33c945107c631b257fc45d07ed2bee09781bb251d2bc6332940f05612b1e1dc944507812af6a348ea489ef13cc27684f721992ac627693fe8de70f14379425183be0942556d11f0de92a7e2de82ae8dd305040bd41e98dd207a254acc0d152a32642b78c92952b2a5459a8ba2952b319c6498229162a2e8c01889710dc61ab42a98b1517f60c7c18e8b6906252a1e88084da950706ec0df891e82b305646dd4a0b85724ec2502c1d722f51d7e5e286590ebe4efc64883b3150d1d7e0ed8b328e5708dc26146f3a7ee2c8236ec675180d130e03c84c2898f052c07f44c3898e131426186f30421131e0f1872b0dba131c88382108eab13bc3b9926316e91cae56381e28c9b097c61d8647a7021c4a314d45122865152281c4750f71126623b92ac886311dc93b92230f710c0e1819188884f064c8a4439f8b7610ba109c6450c860fa42138457031b1d943af41898646159433740579a82355c1418d3e807f015c224803e80af00fc260821300ae168432684a1093a06340c48647073e2a7c24c8503156212442188a048a07123c01f4499981e00fa1cfc03f014f1a1489f403f893e126c2508213155a111c2dd803f140e015c2d0864d031a062432380a7289e140c55940a78942126c109849f155a16ec0538369007e281c31488f511e6127455780570b42193424c818d0312191c2728105157a2dec1cf8ab322c214ac2b68b80873f4acc17482f5152a0874601438b829e0e7a053c213007e029c3aa849b0942127c55688f3093a2abc2dd944d023a38f45ae837f16f600ec1ad92990e6a01dc1cd874107162d82053c49b0426128424f8aad088e0dda01fc2130942127424d8aaf0916015c10984a1093a126c557849f155a18a454188f311ea00fc5698c3909ca170c1ab8369088e4a64a23839b14160ef201fcc3915a600fc0538121088e1caa541c0b300ae084c250849d09362abc31483c115a6154c2d64a0b95a64dc2314c05709fa2a0c5938d328b1b4ae430a421395f6163407c8af10426163432980570b4219340c681890c8e127c24d92c1183618a45058ab90d0e10c45524afb8b1a173c02b4af19652084a19ac1cb0669084e2c68213093a127c24d8685156912ee0e684ba95db1c8c9824ae7a49a0cb2571c39306c62b42569c58f0b222f5247ec15112da0fec47e497582a223f62ff82e28b1b25d4109849f0936272c1098975093a126c24f8ab500ae16345058ad3157212345618abd11f92b4e24f89750936084c02b858d1416127455a8ad305e62a5c2ff8c1a95a7180c24f89750936084c02b858d1416127455a8ad30b5a163c60d4ad380ae140427e8a8319362e0463d8ac302ee) (ReplayFast.packedGroup 6 0x236c1f08349069a1f241db83bb091e340a0a1c70f0e8e1e142d1814324162c9428686da9a0723a4270802509a24d442d692bc8f93340c29f855311d219cc30b8091076a02cc113822910ae19040ce8195259612fc470925508f2487446246178aa623a4339853f1a060d241a683b908da121424888e110ae04ec2f382fd0c2d15f63fb83db11b60f8447281c10afa215c3e488e918421ddc8a68d1d0a7e0bf468c8c6111c1347623f8349069a0d3c68e83ba8f9319e41ed88db07c20d241a68553076e0eec23684890122238409d87c89a3f04349ef4d1d81220584462896d11c20bf45744d19869a0d3c4b688c502724ef22bec3db0afa236a68ac231042a23122bec0b30cf207042ac83e101721f4419f8349069a0eec1dc853f0aa611b424588e9096a2f6c2be88e10eea1ddc28485e70e8e1e7c308920b0b4613ac1c284c89a27112439e4d0d8b76111495a4d0985ea4cc2681c1b910551d4e1a6834f0be61d4a1edc56707b533ae46285e712da23821edc34b069a03341ed4ce7a17e423c20590c499b7051c9654cd784b24462668d27f248632ea666c349069a0ee2661c28b1e0532fe0128015020e0602226ce891d2211347464cbd9a62440c07d810a996f0b0419b4cb1858216f41578193229532b62cc83f699571bd49644c8da0b23d0414290749903096451c4b87970e0a2c3954b879c620a0470d462da8025072311c62d0c4619ba58dc3a90ddd2c5e0e5914a943705ec0a28c74942f05349d14929836e0cc623991ae839b0734a1342a990d6095443b4103970e154c08183310552285c0f3810306620aa450b8c4b00a6040c15492c917f20cc450b8b8706e20dcc03a8011006e00e450d824b049e08940ce819502f648f40ca942703460854112853f162e2c6c2ee82b51252109417d9422925328e44ec942108fe24a258dc1a3042a08942e882b1163639dc63ec2bd14452c5e2eb85df058e34c41594a1b8cca195c2958c311b6e175c27e86dd058d285e5c383730182320c1278c8d0cca195c27e85d685530cc450d9441260221e4a0481bd170e14fc58b92052302285c0de82f90551285e05a8359142e28cc2ad83dd08f64eea58bc331143650945c39441260221e4a0481bd0a7e0bf41544af788fe34d417d91c90e35286e510825514750cc6081837300a61a1c58b8af700ea003c008803706620cec0c881951436197433285b7049e09cc639c2e318e9286e5c3837302060c743438af718fa014c03a8037066208ac298833b032a064c0c881af066e0ad4009800f162e130403083590bae13f428b8c810a260d941278c91143604546498679087e31cc924893907c22892649c94504ae287a640c34b09ca0db42c9945f0b1e4b24863451786960da46408a08866331f40298af700ea004c3438373063a040c5c3834b05fe145c19881952292324c65685d69927068c1a585cb19560f445888a091b6d0cc617f822505d21a1c18e824919260cc42ee85df1862517c2dd837926a9324e3438bdf098214fc8a482b51922324c4a3894525a2248a656c5b7191532ae2eb8c9b0cde13f4a2f87510c01145e34384cb09ae145c2d685d698fb014c57b807500721a3a57bc687170e072c19d8af7035608a40734af780a62e1c0e58c7d15ee199428b836d0186484a57bcc7d170e0c741b9868700a6175c27e8af71b6e517c2d64c7d970e040c18e837309821a1c0e5833b05d214fc1b8834b094e0da41b185bb0bae13f464d8d0505fe3234884888110d622244228c7d10e532860de82a8993714ac296866e993344b4491425390ee1f94129886a810302049484c95815e01d263ec5e908fe06dc63e9211046e15e47b593bf1dbd324e12b8a21143e285465f89d29923264c12b890e991f411c9df8f14991b4b241b98053069601bc94e8ca30182085c12780270cca0fcc6db46dd86d2171c9bf4103970e0dcc1a581dd0a361bd408185490b82513a154c5a708821b72081c2a90206468c5c38373155a2c4428d81dd069647642ce8c8a962313f41a049319d9638a41418e6c85532e1c67c91d1044a03342b3922907ae014c0818075006e00448d1851b26ae07940ee834b24020ea46458181055234c403394490d0e17440f38dfd0af23b34a0e847108fe0f8c49842a980a6040c03a801119f2480458891a3006e2e1c1eb83a90302054c1b980cd0dea0aa42ee82c128920742154c0530a363cb437a9357035a330c1548e08991715442a584e4978732bc4a24b1180a6040c5884bbb862608aa36ec47b0db9040e02981dd06e20d2c068806f00e633e406080af1786009c10b810319f208d46458dbf1d322eec7214c8b8af2370c7228bbb1d412f0e0398cf9015e4cb402981dd26ae146c79686f5170e0dcc6468bc3155a0f5c64583790b82164ca2f85d1055d322e039837317861bd467c806f018202bc9968c110696014c0ee93570a363cb405185dd22b64e6a5e1cb8700e633e400f834b00a6077428d8b5d01fa322c1eb8bc323b1322e0ee8b8700e633e437a8c8306e646ec2e38c8a991b01cc67c81dd170e320c1b986650ace46ec645c55107e5028e0a081c5035a039c05190ea990714ac29891ea98fb19d423f90de977b0f5c5564103804e2ef40814b87993a0dc45c34c7b8bea4ee2639c5b5022a44c491a4c6d96f603f488f4c6784c20e82625c90f04b2)) (q (ReplayFast.packedGroup 6 0x1edc472833110ae336c47084710fc60cc442b8349069a2afa210c34b069a0f7421047e382c2225c2ad87f721ba07041f191d48f6f0cc442b8349069a12443d3c0b307711da608a882a8ecb0d2c1a78b571162044c415474b869a0d3c2f48cea88434e6446d4331866223940db8675069a0d3c210896d118a1b4e09c82f50bd21632210c33111ca238421087c911b9108623f81b70cea10ec61e928709650cc668688dd0842238419893010fed10863428485276a4b2a198c13b093a06cc0b08897016e156c339831b06960d341a78c3d07d24b3c3b487651a461b4c37f874b05ea108c8b68b250f6e426a13bc0af045505860b0827708420cc442b834f069a1e9c4b688e1027623a42f387e311ca19d417e81b70b191e9e3d387e3960a05823d3c16104ee108419888c511d2215c1ed88db11ca0f74363433183960cc40e5801d09b24c448a581ff1946088c89c457d8afa21d443444218aa6108230bc07306f510860b08349069a4fa213bd21702c310840b08277165a185a344c7830e55185e42482c5067a219433c8617166221a230bc33d10ca204c08982b925dd09de0b0827708410cc6343833a852b071c988427789c20094929827519622cb4427416188420584198846d07b60d2c1a781b30c2e494c3f18277052a1f9c45a88ad094202e417983170272057c3628699021a045434488b8852b23043d3888c84ef1f8c929833107b60094270829504ee055440588f910c2235a405c1b308da202c46484a101720bf415c88210276233c24292d111a52086089831924424b9a405c1b308da46b23f1c33107b61f8c05c88308fc7494c19887e310421f9e270802504ea32c23f1c3db0fce494c3f1813910451f9e25088308fc7494c18c81b31082208c3f1818f0e2a34aa3f1c4e109a2137c26c834b069e043408c88330d1316ec21b468386920d341dd461788421a0c186833b03262cc415a925302c2123c19881b308da0f6c27084d109be13641a5834f0fce024424487e309360f8c30b880b1072208c49785ed0cf215648a083170d11202e22092408fc706cc47a88d3107a128405c831702721f8c3f9d22102b91f9e210830d0aa608ca3f1c34b069e044c08a88bd16ae23fa344c8330eea10dc2d787848c2f0d2c1a788c911ea23c4418892f088223b49418b5711690cc630b880722de0ba43448bdf24a60c343f187f3101604e419886730b1a06c43ef4617965a1f8c0db83db0ff611b42ac867907ba12d43bb877d229a1a1c1ed87fb09420d2c1a792530fe61f7c18b813906621e242d78617196e0cec3f781930b6a10dc3ff461785d24b9a198c34d069e178c2f485ed1016200c341830d262e11aa0b0c42102c21f9c34383db0ff64c4416292b7035e06440e38337100e4b2c3f182e90cf20f74401813b0661113623e846f0fc6336c401416188420584059830b197d058621083db199a02449298853089a1bac694861702c22214446490989c213442d64885803a136434186b716620c3419d865f032a093c16081fe90eb242448541618afa058230bcd1d0446349a0b0c1b30c2e058443a4617a29a1ddc6108884889b4adc3d381b324a602441ed8d29089a185c46488ad01722ba428288d695d3126c61087770f02453457482e91a3a208c467813b16b52ba662e8ae91a29185e1ed8d2924a6009427087a704ee1b1c24d85050c2e2302282c2c5166111363d381b324a6024446988bd089a242c28281610d8a1c3c695c25f18751136012834d069e2f0418690d5120a0bc42264d2987c60f8447a485390924adc929802509c21e9c13b884f10a60b14598881310d20ae412f85052019349e1a6834f2596118c0ce8d1f8cbe190268ec34d069e4b2c23181910ca60cea484c473121134666fc8de90506372a5e0c34d069e2f0268ac8cf026a4b2a681c55923b52186250861784be21a401280151082040408982b9264a391a2bec57d08f211fc482457d90ca11c443045058afa2194238850510c115f623c847f120a14169658191262110861a4834d0c2e0ee43fb857d0cae197c30b842110ae141447281b3069e0d3423188e10122340c474867308f2345429f92df0452089c90e819105ca231268ac34d0c2e0d241db4d0386920d3436ac553076d14161a7834d08c6238409d81b307b6236c1f0867908e612d43bb914d199a024436a8505279223a236ac67908e606cc1ed88db07c204ec25a8777229a0bf462e4421869e0d342be865f0c2e118c47087f707b6236c1f085550cca02e41a480b327ce4dec1df88c511d214fc18b85ed027e19cc36a88e50382108236ad3770af91086250834b069e4c7423893bb18c21dd417487630f0a3c4c22b842127bd185e2be87f70cbe19941ed88db017212841a5834f08da185c47281c122821dd43c087631a06215c24593e711c2231418b813f0f72347c36a4d038fee11b430b88e522821ddc8a681c11a0623a4244855311c204ec68a809102b9345693b930b05d23452681c7f708da185c47291410eee1e7c8a6867903820d241a68d0305fa346447092e50a7e0eea681c3b51a39185e1ed88db07c2123c6818349069a185c1dd4d238eda1b3c9de4749a4161d243d647c9888e16ec95a457d8fee1f242be458d8b4e4aca0a1c2f5027217a418b86730ab20f8405c84a10902058490e858d0d8a150c0a147c987b6) (ReplayFast.packedGroup 6 0x74341867b0c2d134600e84e109a2174c2d686311cfe15b4740457d803a0d241a78eb11cf6174c43044df8aee1a0c3e483db08da113426f91c11c4515de00a8683013e1f241ed84d9004a041c22484e1069e0d344b6827508da134441e844d0ea616b45d644df8d0600741a4834b24fa4c2226cc683013e11243e48683013e00740128349002a0d2c1a6834f09b223fc4828107107a0fa442b8e7d1d6223d42e986d507a60dec7609197232201842bc857715f6008226cc3db08da1f24270802509a2137c1a484d9002a0d2c083844d06f6018440d87a7106620e43db8852889b0f741f18853089a23b436a87fe889b19e400e8683037a045489143db8f920f6c1a7834d08c6194c9658191097e2f0466d834b15a225b4270802509a2005408485ad089a15f41ee885b18a223e22bec4e109a216b400a80250212242c6288864889b138426885ad002a0094084827517590f6e3a58683013e11242be87fb07b6113440388a304ae1fba226c34d06920edc29f83b901221a0c04f84490afa1fec1ed87df06960f4c2aa8015004a041c1a7844d234d1f7e33c87df103e0704401c3e318d511361a7882b07c61ffc401844d07d23afa415c6830696206c7a687551d4d1fee00e8683106223d43fd882b1a5219e4953457d802a0094341809f020e11242be88ff0f6e24122bec015004a1a0c04f810708920d341a483b9076e0f742a980b30afa3ad240dc679003a1a0c63b47ef802a0094083801d06920d3c72a85d31c911fae16282048fcf19f495347b787d2215a30bc2eb1a0d0ffe33e83fe82c316d4436401d803a185c0b0401d86920d2c1bd801d0fce20f4030801d0fbe1e9e0e0868306960d3433c94510f6e0f8c3bd88b521da20c43d380e08fcf0d241a5844906ed058640d801d803a0ad465387ee803b0ad400e84d90fd61f9c15e81610402082443847e7910a1f9c3f7c2bd00411fae44282b5232e23043f785bd11621fac0108687166224242ec47ef8d06027c0308449088e0ae445c88bd0fde127c08a81bd110a22b418b82b50d060af40b080210256224461386bd016e4d6442748c1856a00941a48015069e0af40108b31020e242472a48b581720f7c8de936c9163138401281ed04ea1da2442c2bd1109225e34284490bbd176e22485da911b16f415844b38cea12ca442c2b500421a1c17f833690e30ae4438450390da0634281487582264de2436c3e9244d185e1a4834b0c2d21a68858b7490c33aec2058e9890af0d2c1a6834f1d5e3ac41e28ea887ff0ffc9e748538fbe1b54418430186021d92424c115173121060e091bc905720c408a88ec8e970d241a6874a90474f2c3bb481399660ce2389d2670e25202e2ac8b648fef434c74f87f388023a6a3f1cee7277e3ea23e8c233045e0bfc11047c58cf609542c047b784b2095c0b0881e8d0710e434147ad85f64b9c94093048f4f02d41ea415f836a04ec0af47a38bce19dc30a47698b7a0ab23b2c14505bd1d0e343916284270644235409f813e1d0c18884e109a216b40128015020e084a3a1c4e1004a134400a81090e8616b410947438692027c1a687430c6618d41db4743802a009408482128d070d241a58376813f027c0128015020e3a3a04fc683013e09fc9df87428e9702bc1dc47438692005480d8b5f1d391a0e04f86830516138401284d1002a12542d681071d951a0e1a4834d0f4d027e3a5834b1e660d3479a83491e52009400a87431bba01ec04f86a70d5e1cc43978353098a01ec341409f813e38a40aa81008e871d0c772822719ee3bca3a5c3491e52009400a80331bba2c747144743869e0d3479a834909c200943a186f721ca0b2413a8f0305963c747a18f491c52009400a8bec8e870d3479a852900fe0d2c79987430d070e341e28f38898700c4261433f89e62a12198c687066d0c261418ffc83d714440f5421386920d3c71d8eca815b176432e863a80431a0c472849b067e0cc44748161112e0c6c1a4834d0daa236c05d83090e96008442b81b70aa6084c1dd88dd01221d943f940218ea600841a48495015a2b1a109c74b0ed21dd4109474b866223a4010833f0daa1d4c470868311ca0d2423684730e962b1a109c68311ca20ac21f811506120cc4474875311c2084c2594769867e1b541848161112e236c05d868311ca126c18d87690d310c2619888e90ea6238419f8135027604fc42b88c5092a0c2499546d586960d349cc4683867e0cc492288e8867f0cc44748349069a1b5419f80910fee058444b846d0d061b5c472433f866223a419f88e5091e3332341c331091e23a219fc7f702c2225c3d1846d0dae0cc4474833f0912238219fc7f702c243741f181c1112e156c23691d50d0645041988c8509d22d3c3ba91550d36142c8b685250ec623a43e8833f092a449c42b85eb0f591e8e19888e9178250ec470853f08de1f8a341c7f707c6070433c8161112e156c86e80b7066223a43e8833f08da47548a08c8517b61dd43bd84e90a1245543a3876321da45b490580e100f214a401591270a8a1254244879510ae23841f58b92884310e43e243318662215c05984210a7e1a0a3a5c0ad10ad10863db88e5101611b43f1842102c2225c2ad86750662215c3a5848b11c2204c2bf91d5138a1ea43d181850e2e1e7c93c48138f6e2394405846d0fc605849d2886c9017))) (q (q (ReplayFast.packedGroup 6 0x45c6108844841f083c2c3425181220b420a8c2490287195c0ca9148823302cc9c640b582a202d494e8618816b04640a8814303c207740ef929d266a09243f286650aaa197c05a819d032a4bac17393110cf21fd40e187f10fda126c12882990596202415b82cf88f61c92165c3110fc20adc23e872485330c640f081dd03be404c7c682991ed10946174875305d9050e0a1811902a207840ee81df266a092432b865f033a0654173825110e621dc19d8bdf061a2114363888884a305440a193350cca4bac0ef81dd049206541289311115d0a6e08a92a684a305440a181e1266a197c0ef81dd0492067417382511186097c7b18f01205613bc2858bf50a3d09460ef81dd04920654988414382320704068849b02a2050c0ee81df0cfa094412c82cb0b6a47a41679335049219942aa80b525d60a6c45942cb84a209640f081df1f360b2c7c0425182a2046433e81c10286078412c825123ca47a416788c7013e23bc239847110b24bc447b42cf88da09645bb42518286077c1748251118e4f6c11680910a7e1b4208cc11902a2050c47988810ab212840f081dd03be4a7499a8249100a1864332865f016a06740ca92eb05ce22ec468829b2622238a14dc31903c207740ef82590cf606fc7cd8f811eb60a6616682cf05320a6c8b34619823205440a186190ae715cc4024619823205440a185ed87c60f8447942ed8fea1fc417687e08b6b30fc8f2857387ba1fe2293c47f23c9140e281890308ee218a281c47d08de217a128c1e103be0b7c170819d0cbe094225ec449264d108e0df880a831b0bbca1c4143819a159c128411982a24cd432b86f902a24cd40ee81df0492065432b8119097d04fe0c687b88233054494e933503ba4b240ef8249016a065433292eb03c2067432f82e70cae155423691170872483c24284430a4e192c25e8091076a08b417481191202232c3ea814310b904660a8933503ba077c124866525d607840ce865f05ce155408c88cd0c32214208cc4a102a24cd40ee81df049202d433292eb0aaa0c5c09f8867117e241c0d9813907c2108c2da81190bda03542b99166827f054499a866525d604fc3eb885f028706cc0a1413f8f72140c09f876d109a1b3c997464b90121fb43f888010a061ff2293c8f7116623ac463850311dd12f625e8527109a214442f850310cd149e29388cd0c3322ac46a83190b6a19cc967452783be4e3429f822b05d2108e0d984230862241a211c139062e06cc25085e90ce634243df87b50e9a063c3c284231649140e2da8502897b2404465885d11f6179c17a8673027206cc2c6416383be08b4115853f0122058a168c53f27190a368a6871b064d054630c870b02a250bc4254211a0fa3c7c141901682a3054444a82f7036a19ec3c1832b0e3e1e9438c870f0e3a1c243858511112604e430184bd270e0b4c146828f05a2178c325852709f200c403c87650422227c37b91070d5a1e549b38af507c6335a288c1e103be0c1c8cd44bd82a2225417b81b50cf61e0c19587210d9a1c2c0f081dd2366097c236888f0a22227c34087650cba0acc0868193097a207421c8b6c8a2307840ee8b7b1132054444a82f7036a19ec3c1832b0e3a1afc288881c8ecb054444a82f7036a19ec3c1832b0e421b348d9846d0e1618643408cec8e170544453876510961c2c39086cd0f5a226c04f889306261e9a3d6c151112a04ec23c87ad10391e9e0a8889505f606d409c815b01224f6a3c1c151112a0af440e476581661d9438d879f114e054444a86c311260bbc3c187e90f4e227c23d8c3e8f4f17a40a8889505de008c00981c90b4e4c1c8b9889b08da051c5d94783a74a21aa3b2c70b114d1d4e05993da8c3318643a5c4e309a616b2395c4790f451c2e0a88895260a2072361c1e103be0c143b246198d06212c18783070c66224c09c8151112a186433d881d0d861b56048938c8d87054444a81b502b6453438d93028d070c44187461982a222540f081df05d2466c175889282a305444538617861a0c3e0ef85530459054630c888f061e185c0a8889309c6078426986030d06212c185825f0b5a4062341c6830c32223c15c881c8d071864447830f0c2e054432688928c33186415f886a8c3307840ee8427855a0aac32a8426861f054444982f105e60c3c453427783be09da30bc6190c2e212c2d081e106163822187c30f1095186e59a82a08c2f05540118013103a04040a888930c2e1866162886a8c2f07840ee8769111e0ae412f8e6082a307840ef83011096138c26982ff23360b7c4538191033a068417e81510c2e16b40f0872b1e45185e18e80132229054642582fd03c2008c00981010f06387a04fc151013d12de0de8441096d15f630d86430c3115de13382e68a2310fc42444e18b92173c33744df8a1613bc28f44d989f613b477b44d19cae2d6472c444d8cca195c2eb44218b7214721edce3b08423b2a1a7c51114090d36208840521150d2e207840d080242321a4c477090211f455d415982b2396204fc1e103be17fc1734025836a06cc3fa402196fa0c9a00ec1bb0d862e6200ac683013e009400a87c907b611b42248107003a23fc226857c803b15dc00a8683013e0f6c26c8025020e11241a7834d12da00741a4834b022a137c469857d09a239e41bd806109c204bc01086bd05821c2c9c188bc89c3) (ReplayFast.packedGroup 6 0x216208cc0ab0622218a04fc0b5013e02dc12b80250ab602ac174849310aa19eca1e922f287214fc04887210e9a47841c1848f0779027e01280ab0fc2027c1888808813f22c414c87f5016a156c04f871f0f4a446429f8118813f4c143ed4025816a156c04f85850ff220143f8815b101219cc0e782990049073e0e793110fc9009609c80b50176128405582e903c2077401287f5065a1c8438c8c4922aa4cdc086823f0b5e0a7c15987ec82b704e43e68155016a156c05582e903c2074c301830d053200943fa839118c619ec62a832d09d21c8438c86cd0e9a45540ad926b0aba32ec294850923e6449c01882631c35161605a825702aa0e44729418d816a02dc12b855b01560ba40c6451183c20c0672f8e47050638620c6d43d04a248ba04fc0ab05d202d404f818d04ae0bfc288873311ce19eca1c87210d9a0b420c6c0ab060e202204fc673013e0b2405a855b01560ba418d82ff053200940c687f910021fd425080bb0276179c23c8bff065a1d242a187210e321c5c3a691550f0a47342ae8cbb0a1a0c020c6c673013e02ac174818d08da11e446f88ef16ee50e20c6c673013e0b2405582e90dee237c0c6813b0b190c062c283008def02d405b86730ab602ac17481d3287a48bca1c85410126025439087190d9a1ae43a6915524721dac8b6823f008e45dc37b869506862c943e947eb83ba1faa399c09f0a22241a36fc09f100204ec05582e905fe1fd433e89288d4b49ac2ae8cbb239e2fac3a2873f0d4a1ccc36f843f21b122c618580aa915b11ec8f248ab822a044c0f545ed8e9607840118013020e2eb22b9c5ed0ae5229e2fb83f517a9226e24581471135016e02d8bca914719e48fa484b909605f244fc14102f9226e0e291b68c8f191c87448998196009a44ac441057a32ba449c6350b223aac8c44891827606dc59b488f87c607048e2488587c2343a43dc6650cae176239cc041268907ae39c81ea82c3144ca21413f827e0582051c59301fd005600a80a290e30054616486d802a322a2a4c0150a9121ae00a92cc90cf00545954865802a2d723a8c0150ea10e2e00a838a8dd30054374485f802a50fa0a0c015028117be00a85ee8a9f00542a7485d802a48fa42dc01528d9215e00a92508abf00542af4853802a31fa05fc015017d214600a8c78909f00548bc484d802a31c2425c01523191f2e00a87ca909300548b04183802a060a2f8c0150be120f600a9108907300548754121802a0482013c015004d139600a84e48c371c7438c870d0e1e186a419cc11011d20c60838e1890573e8414190048c2b169c23d8614904306eca09429d853a0eea40fc467158d20760f081dd17dd1b0e0db86c28e570bec395434d881e0d323e2c55b0f89206e0618b1a90170ba45c3480785f62d42033c09700cd0dae253836a8c53070c31441f389c607ca176c4e305d915de0a485768fff1a1c65b47fd8b322bfa27dc4fb15611fee0e18a828fdf06fca2a47e9888a2a8a0a5c14b289516de2db944e807f00fc5b347df807e307a3ebc03f190d1f5601f8ada8f9300fc67a47b9807e33ba3dbc03f188d1ed601f8bb08f6300fc59147ad807e33ea3d3c03f198d1e0e01f8ce28edb00fc67f4765807e32923a9c03f19d11c2e00a8235016a46e2368c2f527c91b3e0db91ae8d8719d493a46a188f249ea340c1b70d41192e0d893bc83e717040f94619857a349225fc2fd269d0c3e0d88d208603076462042ed8b8231a216ac2eb1405017e065805e85a306d49ba42cda3a2346a14ec3c109160e8214cc0b504ae4ecc05a425398224caa11dc0c30ddd08e68f49157047d02ae18780aa841f11e4973418d8bc6179c2f4937c82c719dca1c8c330fc10516169820f05a902ae0c6814517fa008c00980ab0ea6219c17b810104a502ae9ed80b3056a0be405581b50cee058c11d81df045a4f6c05a81e103ba08e480782831dc608dc76d42399a761c6c3cf81b50cee14fc57b82390c25094e05a81dd03be392c72082371c6902ae17c823b0cee0ad40ef822d0a7e4f6c161884d0156097c3d888510e36027c3cf885f25ca11b423881e103be0b8416f86c30ca6064425f8862815706fc0dd87db0156203a11cc09103c2077c2f185e905c2234446680af16521fc459d88c6831b051414c81e103be239c9ed818d04a6230c04f82df05a21b0c46f8135115e127414e829910aa02d401181dd0026209c08081b11042392c11c8e34853b11e4059885484ef07840ee827684a70a640f081dd04a622bc13bc2c30ed1094e12f823b816a07840ee81df1f163e5411b8f60831b0a64176829911ce1b0c17e8854828b051414c8876828b051414c80b5063608d40f081dd03be222443983010cee09dc12987e51eb2302c7be8f95016e06fc0c6823b059a1c8438c818f266e043414e85af056621ba2c3d3f511c606f4413430191120bbc43942ed8ea630120a2c88903c2077c16f814505320bb418082f910a90c0617e82ed853207840ef82df028a027c43b887b108a19dc0da8162853309dc14c42d183c207740ef82e105be1974843429985320b2e1628330853345bc44080b503be1f9444482570382156c1f1829910e60b4442281c705da1b5c16591d485db11b4238887b028e1482168c5e903be0bd423f813917c6479c165c53f28550a661f187cf016a07840e981df0602)) (q (ReplayFast.packedGroup 6 0xa64567427783560c9c174846d094606640d084a501660c2c188817d154e12942518abb0cee311413b8401159d09de25284a3094e2ad44e6809f8376027a0d5c327094a11ec237827703560c441858aa884ef129c2528311156d06ae1938311087611bc23d832705d212940d58ca9057a273a0d5c1ab230209da193c46d0332068429042998946129c2528ab907d22aea13bc46f094a12a412883df1729094623d897c84734e5c717420f87ba10e421d8a091385003e007915883a733e45f241cf90d24d320c6c5f31a0103863538b4081ab49943b9409f822a2dca034c13b041d006e00d80d503c207743ed80690ed21fb415c818d039d01a600d87e5056a0b1400d829901560ba43fa83290e3a1afc3ed81bb04ee1fb408981dd040e018409440259f363fd41418ef08037074c14c80b5016e035400d81dd0026027c0308075040a0ad40128069104e19ec8f64069804a077400d801301aa074c14c809f00ea081415a827700c202d405b80ab05d206e407086b521da1afc38f8327047222ba012c1d30532035405583e3004a238ca2491df0a2100961f1802503a60a64009801b01aa027c03481b903ba01d410282b504ee018405582e90cf650e438e86bf04a20fb411c88ba84a3008c00981010a2108e6089812880d3209c1f181bf10761a1437c8d131652203c41f8069106d027e0ee809f0472081c40b42398156078401181df002620c411c81071cbd08e6032828309f23de4723810102e605546f48be103c5027e0f0809e83a702ac18687eb01aa02d444482570046004c08385a71cbd073e0f08fbb1dce0a0c7c940d5816a035412b818d85321fac3f240d581aa073c0e987e5031a21da0e9c6170e95073e27184d30b5a1a0c0558635004a008c0ee80130212512472c82070a06073c1c9837115a1073e05586330c6a00941c983b682c73b148698e9e82b7070406f41458cf2160206ac0d509c6134c68985ac82331a1437781951665035606a80ab05d207745fe8207056a018413b82c50b0e04641f1883b1176238c089867b28721b2438e411981560ba440287db0fda1fd40898441104103563f283e31101027e6b192e11af501a623c80ab05d2201c1288bfe804b00942b98069013e344c404409f81560ba494b82990fea1a14224943309721f840b1846d090a1c8440086cd02bd01a605a825707c2344c47b867300d24a5c46c406981560ba4a1c87210d9a02ac174868508921be425c885908da12140af88ee804b02ac17480b50ab6009404f815b04ae02dc03480d5287a47a411c87190e3e45543d2916d0f8a1494274850b09421512034c1c1016e095c33c849b0ab61d3c3a387030d761e848b6823f01c2037c9718581008e00ac29284e90a8a1e543cd910721ea1a8c3568b89170a01a45a0813916b5035604f815b072200940e080b504ae19e424d855b23c22c9408c80d523aa476c2278451083d035605a8493070a0e1c1a280b704ae074c06a9141111e1b5c57987750056012427485090ec6151489387950bd601f41f5845681ab02d424981c104ae11cc2278451028a49fc06a90ed0ef63db20a2c345038202d405b82570cf2126c2ad80ab05d20c6c0e78b0b1eda22d42748775005601248aa870f0f0a2dbc0a2823e839f0d6433c849b016a156c18d81e103ba10e4287858122221ea43d085af083a31248aa810d039e08fa287c4e90a12444c250c78f0f2d124e1c381c1016e095c33c855b22da334438091550efa1ae43d08b8101c24b8c2c0802b09d22b6220fc43906b202d412b855b063607840ee86fb0afe457c3d485af083a312408681cf853e0acc21a88b681ab070405a80b704ae19e424d855b063649fc06a86b1083e45543c2823f053e07aa08cc15b013e0e448f08025016a095c33c855b039e1c043d4916d25c61604274811887230e4405541cf816a02ac0e7839191ee0c3446c41cf838202dc12b86b901be038433c877d28a24784592807b087602dc12b855b039e1e848aa916d047e2fac87f90d8839f095c2ad92e30b0251cc87f934c82b7027c055880902b60c343fa415b813e20243fc8025016a156c05582e904aa16d48f481c3280a1c8438c871f0e9a45543d2926b19761f1427486830fc211cc08ccbeb0e621d5a04fc025016a02ac174809f0232095423d85b482331fd445887e10dbe1b1c3f8409f804a027c0e08679016a056c40180b704ae156c2bf87a90d72038401587a122aa1d348ea847f01560ba463091db0d4a04620adc15b0a7e02d423f86d50dad056e05a82570ab602dc33c811902b647fc05a8257016e156c0e0815b0e0208fc8b685410a8619e424d81dd07221d3c35d80e101be018402381cf040e1f3a1c8c0b504ae02dc2ad815b0e0208fc8b685410a8619e424d831b03a64784592834500fe012c1c881cf24fe1b5c35884710c0e1e1436c85b30b6207aa1c8c0b50e0245b48f08257016e156c11f850b0a86223c2388beb0f1e1cfa0e7c71501560ba405a831b03a600ac5b78b410bd21a9c3c4807d0289056e2a081c10efa1ae43a6931d01c2037c01591e100f6447208cc0ab10b20c2c46c409f816a095c2ad8025016e19e424d80ab05d20c6ca37943d245e16d48f482390a86181c39087190e3e1e1435c91550f4a143c3b5916d0f8a00ac03c924a804b17b4055830d004a02ac08c809f0622) (q (ReplayFast.packedGroup 6 0x6a28bc07100da01cc00d8026894b079425241e98a2e51320ebc1d703d12a1e0d892b28b1b0bf42c6407d83b201f236ec259287904c60de81308db71b745f24345868a1b6a218c2f10861171e17991c68247171c09142f585ea4aba42bc1e110ad2a161eb8cf8950743845e24a0f87521d7c40f4a059f22428c7bb90ad069e42a2501cfdf1f0a3fb47f2834f1eb927e613b80f109a51bce7738deb1f523eac7d78f7b1f5a01e437949cf85163a0a067c0cf035909b60138149829209b24e1ceed1dde3b64778834f1dc11a8e26e86a2937b230c73d490782724b9a482c90505f2241a4cec28b05023c124bbca39125f0af44d048bf855e4b6c41c42ab917e07741554929a0ee41b42bc8fc29067009c05f8832921708bc16b82209213414482d85791f65241e17e8a00920b284417b8aaa9207278452689a1272228ba42ed2db10b924069b18bba85330a6415e82b7136509b6055826d05c921de79c827b204d21be43782b710ed23fe081837691ef234447b48fb91f60bdc1788a8e91f7280417589f891f30b1418948f7949a268451c935f13c123d65dc8e8e91e7293417e89e084db087413682e285ab0b5454848ef91de36721f9c02307e520060d48c11100123c64fd942091df41ec78f875520d123b633a8823096923ae2dd945a91d341149df8f108b87170c22846c385ea1b0a473d26315f118762a788bb0c3a1142472c2db04e1238e32f863c91c3164c1594429822a06f48e186450851237e99483fb1171129604b84a483a7074c5bd46138cee184c926930487df0dcc28d91bb155a13941f7849691bb0e2c23248db8336023c41c48d98b7a2cfc2ec48d785ca052438182e0914f0ea4453944491ab044c9a948d38cea472a468c9a114720aec51448cf88fa11ec4f1426581da0992466ceeb1fb60a0c7cb48cb80b620f2464c46f141d231e045838b07410d3e294807f078a4da459c434386860d3a462ca4d27de28ea379c5290de5230e71282891d7523060dc8932917f17141574889832a227a400c50f10012206242921e90e71214784484590e6222444086c3108922f609d8a8c8bf317e4173453d8cba14f245dc54f0bad14f629e85c4917317fc67e48b78d0e066245ac9390572243a459c5a7128d22c6162820a915f2eac88f4869858a1f92303c6870c0d218e9a0837a90b307140be48558cba0b6c159484b894a1482424c3230496190402a81fe907b20f41bd483f858e30c241ec381088e36da41dc67f0a2120de12082b283ff12940ff4831888220c214cc299137d14b629685f909c9170e5b885c309c920c621e8976889f113c220843d1549209e23a8aa6904311bc23d8aa884a311bc1284817837a245a407c87110f5202691682e70bfe0fda402c45b1e11200e6de8dc708163702400c55d01fd17162e285c109c911a61c584688ff314dc22847f58b961744228405781b6037402b462f81fe1c2a092c50302da059c09246258c4a18bc22847f18b9a175422847ed810e033a3f5d0d31d1d1f962a785d88fc3381406d80d71b351f6e22382cc8fa719fc31d47cf83fe050441c81ac8f9b197432985d8824b04940d6426d84da13923d4c54f09451e862a284e48f37072c073479781e6009a3cac04d23510d0628083408f1f1e3c6f184e91bc11e3e27784f51c2d1e266be93668ed742dc2b78fee8c7319fc2f886388ebf1d4437d475789ba09c23a7c121086d1d2e1c584668353065c0d480e68e931d44231460d8c1e183485e416581b600c40b2873380622e7a1c6c38d098a078a392c39d004d1c0e28782728df714dc1d046f18a4a1bc21ccc3990a791be63a884688def440c8fe8c288dbf0a2c72f46d59cf609ec73446c9850a09ec7ca414d829a1aee0a480268d6b046c07f46a7864a27ec1898fa6829f007c0a7912108d51a263448e1e8d4b110476446a3a33214c41dd468f80b201540d6468387ba247a337c0fd0b3a2daa32cc4eb21e5189e2238ac2823b10cc08e81068c47188c3138ec308263a6a313c40708123a92311d3f31da1185e67c934105864492303c5bd23ed17b60da82bd0251124e0d68141092506662dd84470bbd016e0cc805a82c306640b045eb8332212a270c19909c116d60cc94648103066404045978332326a2cac1990c4500560cc80148b0f06645b04189833206222c2c199150d15ce0cc8ba08abb0664a3145458332517a290c19921ad14460cc946a8a1f06642cb450383324bda269c199252512a60cc9268894f066487344a58332463a251c199109112860cc883c8927066488a445783324402228c1990cdd06b60cc81ac851b06d417b828d05a1113e4df843b1379107e20f8441280d107e4ce843b134110760cc81dd0c3a189c2a3918f09c90fae3428445176d0e1e26b859505664e5490a438585f61c920edc3e3147d069e09d892883330e140cc875f034e1a3c0ed84db01e604140ba8b0c834f0e140cc875f034e2b2c56280f326a2076c56041a7870e19640d384ef01a90f7e3728772872303cc6704385870a09fc1c3c1990ebe1a3c0ed8ae516010e161c2868f0332477c3af438596aa06643af81db15ca2c4a194c913056e245a193c0f309b50a6615c8a8084ef00e408041ab883643620d0cad709bd06660cc81050d1d06660d5846d03320684059817c83570c9c1888c45064e05cc13b84750356) (ReplayFast.packedGroup 6 0x20fc051837327321124223823b056a4cb47298e5507f62a7c5b8423b907e034411d88090146174c8a280d109b6041407981550772477c26a89f915820d4c39786af013a1ccc6e54809907e01bc051844700d606a4068823b0baa174c99682c7103a1734608940d1caa1ff41fd87f1056645ac5b981c5045620cc4048312907f154c41f485f8c620ee241fc0a315be112441f82b510be2cfc2c988d10daa3bc2468c2b501460dcc0ed83d507a64bf40d18af111a20f8c45a485f814611241b98adf107e0ad443d8b551ca520fe56f8e4901462b7c1b98449088e17342e982c71ca6076c1ea83d325fa068ca0782b307f63952400c0d101350c267ab91a31c9108ee7d48ee71bd63eb4560807b162507361fc8e548147217c0e680a30612217c996823b07df0dc4a26812f883e337a051c85f04760dc401d812f165e1a1c0e5833b05d214fc996944d05fe0c2c2a581050146107c42240a38d0e13fc9968c11160a22ec1a080a3167d04be2a9885f04760dc418484ff05524cb4608812f0d6a21e41f783af26565094a04810516990fbe99684ff05521ad443c9399044a0fbc40083af140a11ec1ee8a4090033dc479c8e0f213e3e3c025823709851ad60608c8317462b142a7883e825f217c11d837106124cb4a268c1100c20ebc20f88010d6a21e490a84d7167e2c342ee82b5054a04bc99582e315b504be33c82e9281204bc0de86bf0e3a1de4195914f14751ad611d8371007613fc42f880106124cb4a26841f0552485c08285770456507c35a4801a3260b1c26b8b3f0bb91ad602888530456085c9968ab1100209ac17685d1126115de0608051044a0c4c3208ab51066197c2bb430984760dc442f8309227230340fd86b486130c2456b867f04662ce41de86350bba11345b04b7380a2507c57b4b398c422c3257bc51103fd2b5e42f932d04760dc4a2684df06120ef442f823b045e08cc56c932d06e251340fd921506aa135c8ef85ad0bba0a9456b4ad9a42e238610a83128613217c996823b06e251341849139181a07ec26fc41f09bd0c262a9823b10be0dc418486b587de137e7f68fe51eba3fe47798fdf1672442c26f43098d6a08ec42f932d06e2513490a81fb09ae2cfc2ee82a5083e3bcc1848f9e8d6b08ec27f885f265a2a340608c830a9e1ad45d18ac5107f1134470883e8d6b08ec27f885f190606a45468ad9075e030407381c500763044028810515ee507c226883f109e20cc1a085930d692bde08291eb245608940ac86631c952b662db884f0c3908ee47f823a9037085c013814b092d0fbe996944d083d08ee1f7823b1fa637c47ae8ff90066322211dc37707760ee442f8c110476206c902865f089a18c45758d168477217c02983ef00de08ec56c8af716a52dc64cd83dd11a1215e1128857272631d256cc3b9265a282457585dd089a175c5d18687058e2074636812315b220ca11dc66504762fe2589d2a116411cce3998df90516374226aceef1f320a0c7f443ef86ee217c0ee81a900a201bc37a8cf90182005499683d70a362e0c2de843307760ee426a8aeb163215441f74aa98b56128a542d3bf2105217e0088a8516e200ec58984c115ca2aa45b2883f16a2217a589cb71007601d43ca8a850206006c56f8b1303b63aca5b8c8ff15092db61eb81da84272f7c8a48213092d1a0e341891896d7494c9b04ad7883e24c2044c3d507a64bf40ca81a30111202e34385bd10152a1600d8a85007601d456b84c1284e1a140cb8b650a021cf413085ad0a9e164c2a28ccf107d2aa63428aa895af2a1401d80750f2a0dc400d8ad716272c4c20f4b67883e2b5a107c441041d2a1654283ba8a7314e429a87f496a30b5c6984af9956233e2542c37716a2130402980750072505ca138685032612e457586310fd22be42e582c7167e135c2c98b53150a0aca5b2d10f0d0a17745868b618a220b1a5a8cb5106ed2d7620f8e5696b3393c7288b391c652d561e981da96a32cdc0ed8b4f86c62d0620f93f096770c842de8596966f3f3c59ad3bf1de12cce4fe926b13d1135626a8c83242915262db8548965732ac97e4ab184322ac2591c1ad04822232560c03515811a8e26a84cd0d451c9615586b50e492c6e7dc8faf0ada3eda589c5bb289a4a64996800e961b197432985d690bf217ca204b05817e1e6a580cffb1ff215b47f64aff8cca197c2cf855e900b0eec40283c090bf0044007807510be19946674a25880e43024cdc99b144a0aec519418789de061a154ca8d05512be634280531862177c25c8bf90752046257bc369083d2bd6a20884f15c92ba6a018e9695cb003c008885f28812b6e43c8679284a23c423e9273195e2662513d249219e289a30ec67f0c392b6610d802695af076c7f64acf97e6304c1a78c169597107c696488584ae284a0edcd11110a076a562c84f049d2b060198dca88bb118422e83b8957f06c424086d0956f1e1c2524ab5a67601440fd80c104992ac60fc84e495530ebc25c401180224652551ccf90a360b32548ce9304fe39c24fcceeb1f7a09fc7cb48e593f2059c269480b85824e9a344c80b0d1110762a6841c853710fc14d489188e6224230ac6750c291ba60de92a88b3b02ac37443878b3a0e1a435d33510d5219e266886690a32a3442847cb951a1f2a2cdc59b11c917de1f091e0829717dc0a54a8da53a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276451b8431146908ee65789a113c215ec30c41618752188a0a7c2c706421354223837508724c04037806b020601841d08027029e0414432848b053a123412992170a7e0ba443c9409194219e451d809f148d053e2e985d508720b1c15a889b08ba0a941358267029e063418988f117f5053e2a9886d15b61594210412397ca0ddc1d2812e81fb040c007944125fa14da05fc2c70b7a028c271932d00d601bc40e80bf240a0e5c01381230ba60dd41b9872925fa0414a0782b301fa3952091c4e3265a02fc1f280a32602165431840bf89c60b1c05180bf0ba60dd42238123003e0e6c26d81cc82470dd42e985d5265a2074037806b01a2009c297812309a60412091c45f281902fe2719301058e4cb406880a3017e1744091801f07360234696841f07fa2822091d32d103a4c04037806b0146009c2978123029e0ddc1d2841f1ff215b47fd414fa65a2074037806b004e028c297812318220c841b891bb16a6050c98f83c101e6053a091c3f1141102fe16384e3265a2074980806f00d6034419080a3089a18dc01380bf011a00548f58277159602341ce8077103a0344a268a0906d2048c0e98371070e4a94164823b09ce21b40b04637858e138c9969301014618dc318837123762d4c98f80fd01e60f6a31bd44d14120dc407a941689c70b1c051800f002214dc1c984e30ba60dd42238adf0399138e16380a3001e14dc1c98395002216f41908637284e2d9434284b90e7a064c0ca83a907460ddc1e587f50a8a138a31bc0a3058e003c29b859517ca18c61bb83a5083e2c022cac371169d14de0ed84490d0a12e4242852e88bb17542de82b301fe116c22e83f507821294436452f8df62f3428844e38c022d44159922919f1135629985370fe1134e0aa80f3228a346404e86af0e5e3194466445f88b6395211dce4d006636ea0b0c16106a637b47ec8f7f0a4a1e220b0c72f0d5e026c6fa856d1bed053e40e85bd064214bc1d484fd03d221640a782b30d6a164c1bc941902c2187442b890110aa08aa0a7c51b23760de41e5854482870ddc5f88b8308be0582051c14f0286329c051844909a6053c0a180a306ea01841dd83b9047614fc21c874305fe0c2c26a89a11302265c36189a289ab11b415a843905fe0c2c2e991df175a097458b8447120619e451344d3829e050c26982b5194d134e05184d506ea134c2bc8c8e89a7028c22480a3029e13540a1806f06ea10e41dd83b9165e14fc3438b170e86341424b82e923be0bfc4228b050af2052c13885d3174908ee31b91688287028c1ba81430476053c15a833d07760ee456f88c30c622bac59f86870b1e084a11dc14301460dd42ca80a30892050c00880a306ea053c1dd83b915be1a1c2e982c10aa608ec5d64143829e1354081814301461124051814f09aa0044081831d03b60f541e9819d032a195c269833b05fe174c160826f23a51356051837509c6053c26a82b5194e1cca3fece190512397a399c14f09aa0ad405183730287050c19e81da82870f540a183d289ab028c1ba84d509c73fc46f78fcf1fc613b4019835300f61cbc357880115be394a26ac0a306ea0eec271814f039644e4051837306ea1a1c58b833b03f6089426a91df077113564e18e4d09aa2c82271c0a306e60dd42718fb71dce37ac7d68fab1f5213bc63283c506131c9c346835f0611138e051844909c515de4e1854da77e3932271c0a306ea0dcc0ed879507a64bf403a940f15be00a42e991451c9a0d4c26ac7270d1a2d6211dd13b150609ba0a7c0a306ea0eec26a80a3088e112415a823b055210e4030814f09c60ee423685510aa6153443c9409037a12c415e8779146a1afc92e44e395be3a649df8e24829f14fc26a80a3088e112415a823b0552040c271932d273201ac03783b908da2dc44468a9f0aa60fec0a7801f04ce09ac43681f910f2502463a82e9112a151e6508a3a89ab135405183750a8e15dc2cad04320aa2e2c78645778a8e08ec15480a30872018422484e3077211b42a985510b2a1536037806b089203042a692170492206c562454d80de01ac9968c110892030407381c5092e15dc2a69193156a135c10a8b45243515362248447153e0fec0a7846b0296194c46c454784760aa4051843900c20b1c22483210a8e00e456f810500d6005406088790cf20ee4236854c8de70a041458f008a9b1534a0445478146111c2e985470c4b2eb443083fb1d61151e05185d5058e2cec22484470b9a08ec154810308720184271932d00d601bc1dc846d0a8e0acc1fd85530aa2053c13584e5084215942cac879281219e42a6c1bd25d9053e1908027017e053c00a84968a8f028c11d84e30ba60ee42ea82c716760c841528547157a1ff49df8e268a8f040c9cc85d505521fc45b984a50ad208ac90b85530aed138e5b69440847708ec26acb43014508ee0518375047619fc26a82b510be21ec3e6883b0a8e153443787e489ab08ec41f84d501460dcc99681a900d6136c082801f01e6071497880e70182138c62986f289c707142e682c7056645ac2ca862504a5135672480a3088e08ec2e9940d1caa18dc1fd8688847720fc99680a304760ad426a83732732112426d80f3153e0ee48ef8b711bf9135641f8c110352028c224837327320ee426a85cf0b9213f45888261167e135c271858f094211ac90b849689ab) (ReplayFast.packedGroup 6 0x130405f8ac517d204ba00ac06b15be0d5405183a306ea0044007801b024600ec00a8ae515ea195c5f484b9083e3aca091c06b002a37bc07e8ff31de20dc47f884ef1fba1424932941a81fb01ac1d280a281a32a1479c406b80d6005406840e78cfe1762068c10301a23c9479e8dd91e6213b4019937281a34efc84290811c1613bc284897080ef0a0c815406f888e2b7c312406b966e00560358015014601dc03780e7002a01ac03781a926024cb41b880fd01a101be0358371002a028c007806f067a076c1d292fd017d030620f890880ef01dc035801501460e9482e407780d60dc400a80772602030407ec7290cca195c9a140c1818201dc99681a900d6005405180d101cf44e419a823b04d5034622e805106ea0d5461885dd22ea2bdc33f85ad09ae164c54f9192818301ac00a80a3074a2c6a03bc06b00760dc400a80a300ea0dd402683a5163601bc19e81db18620f62037c06b002a0dc401d807500a201340278375186222341ec899b07c222d2035c06b00de0054653406f80de01dc035800f0036040c00a833d0146076c97e8395017e154434387e506d2202c0a1406f80d601bc07e8011002a01dc61382771c3a4efc2bc904680ef0054035806f00ee03f41b980c125fa003c05180bf0022003c00d83a901a21a1c19b87fd1c32198413d85931c8d034618e8277038e048c8bf40c181fa0f0c184406f802a01ac653814e80d701dc21c80150146018419f81a918224cb4068810300d647bc5ce92fd0e52071443c942515e25024060867900de1e6451184be8183154c1178233060e4d8a037c6790f3228ea035c0d1067e01dc035806f0782039c66c406fa65a005405183a917a6117405183a9265a06a400a844700de041426d80f304a6140c54f80c103f501be05183a917a601bc02882a9265a30440d480150af209345d7406b81a20aa419f932d18220054051806b00de0a741e0822f046614ec0468f09100a477c0138489098e2b64485429d87520de40b0c5791cfd039e8ef823281a30cfc0738077002a03440d4932d18222e740e291ef01460dcc22392fd0e520414299856310f62bc44378393286a026c1ce40e780ee0cfc0688353265a0054224845d0782039c26d810523be007c07984951c12098414e40e783ba1124037932d0352005405187fd0b9e172420e81610182039c5b881c503f20abc438809b0736386442682850626392a1a9d32d182206a400a80a30892111c1d4845d06a60de626d8105003e03d44538253103e19843e6435383ba0ea4037806b281a093627e8369049a007c5b881f905da0de2126ca8d0182009c1cd808d07f247ac651884f049a164c39240d1867e034400a80a31f52136456083530e5e1abc1fe8b1b011a077c7d48e4907523ed40358865080e3ec21fec3fd1bd50cfe008833f017a136c1c3441da42a132c26b84a50c3e16b21cece4d277e38aa1b4d33b242a135c20e8b3e86133ea46f58fb71f5600cc276830906a50cfe03b844903b5050e45a83e3192502768cc822e80ef23fc03b84c1002a0274343914903260f945a0409d80ee00546538142813721c424b407791fe0e7403b932d23de030c8fc8b4080ef23fc1ce932d1822034400a80a300d601bc980836900ee0f041bb85dd17f2516c04d8aad08b9026e4fa845b003e319a03bcfa91f7201dc560833e80ef3ea46f580331f66027404d936702aa01dc7bd81df1e1220141e08027091230e4227810501fe0b5c3534369873a4c04035932d002a028c1b483770bba2fe4a2d8431237611764468b7088632c4450443699f660da47d443fda6ce3dea1b4c3a906d10e760a180bd15be0e1e2a68e1886d310347da4143801e028c1bb8053020601d401c814303b60f0439e888104c2505a0e5c7fd1c91050e1d48c0f03b502fe117853b0fa102f608192fd2881026611885ac802b005418e80a30d0e0b0405f80990286174c22384d50f3602f418e932d1822072c5ce83a122720cec11d830b020a08bc1d488df25ba474a0a1c0a3002a1a1c05f81cb0132040c89c833b047609ac1bb4099817e00543cd80bd063a4cb460881cb173a028c343913905820cec11d814309aa0e8422383750ba6034411791450752237c96e830109b6041407a81551a3223340198c650e5e1abc04c80791f063e1c2048f88828702f403580a3028609ae1d2822e84770bfc9b14143a65a30445ce837717f2175c0b083a1046219841e0814308b62822118d3610a89058629987f8817f0054160831d0146003c00880bf0ba60dd422384d515be08c4595839307f205843e841cd863a1c0c1378b6b04e502fe00a9297017e040c00782c1014608c459583950fa20e941bb40bf8022005405181db0476174c1ba8373088e02fc1c981cc8477005416081db1656003c051826b06e208ea135c1db0b2a0dda11dc03b00ea01341ec8533074a1f42118c015029f028c0ed86eb10e60ea4117412382ce17aa07ec0c30f3502fe008831d007209dc03a81c7009a23941ec8657237d005616385bd0642028c05f8103055203f4996806b00de4c040a780c30e524bf400a940f02460acc1c985d306ea49bc5af816119b9053e980806f00d64cb460882a902060b1c19082b50146048c21c85d306ea111c0a7801f017a0e6c04684db07f2039c00a81af02c20f04118846d092e0ba4990823b145a)) (q (ReplayFast.packedGroup 6 0x59c0b68573040e079404b868f07721dfc29080cf10c5148610381e5012e0dec1b285208eff15440f28097003647440f8886d141e175441e855c8ae708ac1c08105060a2d240bb933d0baa226c88180f30ae61cbc3bf837a91370e04082822b02ee00941dc889b0726076a44dc447185e0d349df88cc91330dec2238898854f3bec9df8fda819f1a3c15380ce91332a8c3e584d70599166616a85990c4522461638aa30565117e7e78ff11b02117c7ad48819f8e35fc7de845f1eb121e69e0896a83fb080416181fc8c5f09240ce81a30c5d21ce0ce819502f517862f082008a43081c161852090e34fc442b840d08023f42437c95912be25fc4bd85a70c8d108e4e489210846270242fc85f060121860f881ef10da48b4429485f99824ea422089308ff3092c3e582490cca197c38580f327c11b761a483fd0ff21b7449948598e16190242bcef5277e3f5242acb49020e20e407982b28cc7301c17582f913750b5633189fb05a921361ee83e312c521168388d9b1e361d54833480588fe11e44028aa6907f0f8455048338d060f844e34823818e226202ac05507b11f46129869f07350fbe3e893bf1045058e0b183ee904f0f7449644fb9e863d221cdc6f3273904860b781690359035671b87031aba0e6c28584fb01a9023e047812090473c64808828320c920762f98cac90371ff43fc44fb89f613e427790968f372adc0fe434d90361e6c40e434b86960d3240ed4611e5d206e7a88f451e551cbe8908bd486970d2c40d84130e5d206e1a58a252121202e41082eb15350eae1d582f905d62a722e1c6550b851666601926f0b310d36673834d2126100c861459985c20b7c2cc8eaa901328a44d08a39022600723fec4750ffa20164bd8423155d20060a384648ffb0bbc23a8a988ff3209c55547f3942211d450647eb8bea16d22e1c65d0cca170a3f0c1050c451dfe1dc83cb158d08463bf82108fa309fc14593bf20411e6e20984071e8d1e669378bdd22051e263c487959c3e4efc742478984fe4efc73246f38de64e7a3bfc99d1ea209fc81947438e861dfc1408cc28eff40c413f8f4e8e8741e480a82831e391cf649983e1140d1cce32e86650cd2170a397c40921111ca64d989cb13a226e434589cc8e4b0f8c21d8441123509de1bb85970bae13f40f48277164e2e0a381ced51d82102c750446b8ea211aa37dc48113c11bde06b8dae8d871f8435dc0db01ba3512263c3c1098e0eea2b9c0f30ae51ad62dd8e668d5f11241c046ab94520ae44d046a78c42138233ad0391eca364481f8f0b0a161dcc931917c8cb728e417c8a4c8c6f4a248a746318cea208c2594625928e24f4177893a8c3b251c4a284bf124518666dd80d91ca517ae4a28923128e1b0c49d45d9927a32a44a245b7927a251464c89468b2b2f0c49e457ba76e4f6449545498346236a29ec65d0a3914ee51682f3147514de0d9891e8a6707040db890c89c712c4877815b24fe02dc50c44df8ed206a2269c0b10085131e1c9849688bb1174805445588fa30fa21bd041086e11547e544c19a864f747d744bb8b8a0ac219cc19306710aa6154837e892709ec08380f3204d1236145903a88bf142c5b141a998fa06a222ed05905063c3222dc55b23b511561448ee8886f41047d3443384e644ec61c4431a65244ec4ba441d8abe0f4a10fc2e105c6087c35d43fd869211ec4644163a1a61fcc0b143f99d3a3af42038ec487df1fac83143ab951e0bcc55541eb883607aa1cdce271c410de61bc897f07c22aca1bcc3dd07c625ca1b4cdff050638321a9d0990506407a19fca17004d0cd61ee8d028613390471a8e87069e3a2216ec5e7112109de2a485130c3909ae208840520c107ee5488f20839b159c6db4171827611520b5c3d71705054e0b8816b035904be0fd8fb6817b0e2c235404587c61a0a00ac015015e0112027c5dd0b760e7ca2d8340809b15b480040458612005401b801100ea0114029804d025e0dd42248447009e1a1c5ef8277017a1a1c0a98337045233620a9c6871016174c0a98bad039a0f541d68cd882a7054c0e683fb07aa0eac3114153957a2e945d4934b03b61e341e1877e817b1a1c5ef801104ee0e1a037c56d1cb9013e00a803700222c74097806f0612005401b8075009e223405e8375070d02f61358c7d189501be097844708920dd41848015006e01d42e6804f058e0acc1fd85d31caa02f40ed806e825f005401b807502a61304029804f289a0b741d383b30f2a04bc5b341538612005401b8075009e054c6188053289a2b9416e83b1074e303c26f42dd802a00dc03a805306ed054e1638015006e01d40298377009e51340268011001e0c2419085bd056602cc1d383b307621bdc60781d1035a0cd411682dd1a62054c5868462866b0b6467985b706250c2600a803700a23252154cbbd19f10a76332853c84d7005401b807500a20134a208249044e342a129cebb1d160a2c712424da206395211dc12108660dcc21b41fb8ada3ee20fcc1dd054e124a0e3c6851629050e0a189a08353265415b8998829f19a432d85d8828726044cb86c71345048e33182fd03cd03f60fc8420817f13bc35540a3845e2384119406ba47a1a8200ac06b06ea01ac0918015265a028c1d184bb01fa0fba00ac12301fa01ac01d80a30036003c008807506ea01440268355002a) (ReplayFast.packedGroup 6 0x1d7c3f84121815e01cc00d8053069a0054101842110da0b0c2e985d508920504038806d0aa2154c15a83a9076a0dac24b8121044a065e12580f50aed0486090859d01ea065c2ae8e5486d7174c00d82b50ea2052c3f8885301ea1962140c19d07b2231a0bace550af21c0a0a0c0af002a0b14057834d002a01c403682030aa201cc00d80530aa60ad422485d30586041466a9345169202cc0a0828106d64bf407a8174850301cc1d491df07a60e6c1f783790502169c2bc82a686d70ee440f853d141d0d36029837684ef00e426d934501e6167a0e6c5c510a905d61a693bf08c10486125824f044e21ca029c0af06e6014a07ad3a919821a2c46a93b080a702bc03980f50a5619940578015040615440298f4b07e609aa029c01b01ea144c4368551015e0054038852b00a60d640e68db707960f4413b859106d6006c4368591015e0054295866d058a048405983b5020a0fe44384121815e005416182c50aa6018415a83b902420e1ca198174870f0ee400d886d0b22164c04d94270322064c07f85172406285c11282d50f12387a1b5c38b08d5048608284db01de048213bc44d01e909ae0388517042e1c2a07ac0af00e603d2098c1db166d03d600d80f50ba2172c0989427181e064c0ca819707521bbc13b41318262154c07a826b015e00542e882c3058a0d6403082b5167e0dac0bac175070d04c60989433020904c60578015058603d4804855304d6172c2e88071058a04c20baccc127624ea4577894e82632c44057801b00a60d6403082b5167e04145a4811d0b1e15140a08175152a05e44388403026109ae05780150a96172c27e807104062c9c2c240f5815e005416182c50406006c2a985510a96143c07a826b07b644ec42f426b8496093c10a822525ae109207ac01b161a02bc00a8071058a080c029855301ea04149a28b4909b605041a580f302e903d62a8801b0a96143c2a792c9049621ac10a8585044a03cc07a8c3909ae1d0c3e883ef089e09ac1bc82f91e4505d68ef817518e519ae794901b04fe418a2c2c86b07e619aa136cfd7277e3bda098ccc1275204c44a740ab8ace02ac136417b8b0a05ea1fcccc1129e10f41fc426d8cbe158c115826d07aa02240a488228d5f065488b4659812e2a546158b91186a239c32c407380e6005234eca2104ae251a345d3c1275d191e3e5922d0e15109616a84248c6f246c4908913122a1a2c48e441181ba036c69f93bf1a8d09ae1358411080a0a2c793461da6c602222b4c84d12d10f2e1e5856884db02ac9b1808d04d916666da840b1b6102be35780ae88533a949df8e30815f4e2c0578429061a0c2c17f82b50c6e16641c08439058218743f083e31452293451792c31341166631b80af08520c2c1868229056a0b041c084390ba6041430e8e53175a44ec2cc4637858a02ba311ca89153a191c55d4429a71610a405983b5015e0e043ff85d3020a1a2489d86228853154c05782b50f0e1f6c1bd838106b210e43ff8687058a174c2238bdf067606bc21483e30fc218dc383812d0d7a1d7434e82fd0d76392a34eca89246e2ae231bc63713a110a6214893312fe18de2d38802885320f431b84bf085225e231bc9210c6e1a7241ec927126a2354486480385fa3a5a3edc7870fb51f864ea89e3130223544f0461d8c3a243a3edc3810ba6094a385c70b04911ea6121885289db3adc74c8e431c72394c756850b09da08dc1a24787815e1dfe59681048df325fc23a897a85033c1c79082811ea91b6e7f78e1101ae36a234ec913246e246a335d15d049d16666ae80d7100512460e48491230515ce335857a8a5b0414344450f8d0a22ea057c381089202ba230cfd11fb610247ea445f805e3562057d38b015d0b7e0ef81f104861ea2057c0af0a62089c11282b50aa6118416f838108720dec28980d50ad2510467c83cb0772117c440846d0cb61a741f1893c85bf1184057822503be090c2b3820703b60e0441e85d3001a0b7c129446186f60e0405781df08c2143c9b293630aa217542e687f1227a14b41b28f088a1f11841bd8381015e089c11281df0baa0354a208cf908be076c1b286ef10da067404384a918e9035606a820688c30e041bd80af044e089419185990aa20ea428785d30fe215cc964824f1e123bfc23087e08ae70b1c2ea85d303be456c57c855d0ae5143e1918381040e07c48cc85d50aba143c2e985728b3302bc2a98599044e0ee41eb821506460e0421c837b044a0ad436d824f03b6111c3f8845f22ba1e1c24588f10d8616da36dc37b1ea60e022ccc3d706f60e047a982068ae70fbc1a640cf858e1b6c20f40af819e02cc05742df858e173442a40c9854a4daa057c0cf0452154c1da80af0ae60e0406482d505be174c2cc40c9840e0e042e98881020a03222b9c3810ae60dec06a8cf885bf00f486a8b5f01e20b7a290c2eb13ad033e07280cf0ba60e02215c3d507a6032c9fd40cf8702033c29080c9040e0dec3bf80d585864d02064d44123a20dec2b980d50492092c21580c91b6d15ce1bd851b0d1d1486067822b05d20e0421c853f056a04140b3816d06221be4103877f275233042b9852119420de23bfc1f10d1d1be6a20889909961a3e3ed837a8ae74ea46608ca9194221e21fdd18b185e135c37c40cf8702033c180837b1caa10ac1fd40cf84560e0408281771692))) (q (q (ReplayFast.packedGroup 6 0x23e0cd81a3011d0f6e39e83e3104e1cf21e5c4c10af639da1d6c0dd01b635421c3c37304150d3e2a482ae84e706f429940fb84e609c407d9184867f135c2e0811e85b7095c4ae42d99e2e4efc82542499e3e0a2483e40a5814a286a07ac24901ea387c1438e30849339dc4e78e1c848f1954399416582ca323414382891e350596646848d1e19050677e903c823b0dd410540f5850a0a2474b40c984e60524138408386ca158c1e9405f8282014c2a983a501ea089411480830a7e0ebc1ab8165023a091c12483050192076c00d828109a22f3c1ba836f00be22241ea40c9854e0c040648e511c66393c1a78e3e854f0dc406a4249848e047404180f50aa6014c1d283af06260c7c8fe830105b60b64124862d1cb109260e884d105860dd42ea884b040d091e08e853f010603d4112855300a60e941d7816504524744123830503b64744180910302aa0b0c9c2817d032a092410182a6848f020c07a811d044a154c02983a5075e0c041ab84ff06260cfc32382c700360744123411d8a7e020c07a82250aa6014c1d283af02ca0d5c1c38305023a440c8e9411d8aa6014c1ab853f010603d411283a505d20ebc0b2838702fe474427f801b0a96153c1148801075a076c174817f23a20de4161938502fa06541248203023a094406e80db1a7904762d3811c875b08948e8801b03b6089431781f1048e21b40ca8d1f0b3d0e1e07a82250a7e0ba40bf91d100a60ebc1d28083003613fc18981db03a2091c32341659ca60ba40bf8eb502ca0c145d69103069b3aec2048eb082cb0ba418991fd23a23ad41fe86dd0692156450340f581ea05061d6944881eb020c1d6942d0aa603d47298e4b0af60f8c48240f580a60ecc1158083075a50b42a983a5015e03d41ba836f108a0e1c8fe8e970112050207ac55300a60ecc1158083075a50b4057854b003613fc0b280f511750596a20834d0f321a2207ac55300a60ecc1158083075a50b405783a50a7e0ad416180f524aa0f5c129868906f2059496e880504a20f8c39e43ad875e014a1cdc25927850d365748e8e867f0a9413487ca848f154c112822903e207bc436889f062621849168247067d0a061eb8cf90855059678f8e0720fa41ac27c8164842338940188dbe82eb361406c8df2823b15e4865405784220e6c02b8250811b2efc2db408381060054029804109fe152c2a983a507660ebc00d82b5020a153c1f6808d05d2059c18282c70e72041c232885500320aa421c836f0baa1e6c1eb828103b60d3408e85d8811b014c27f83af01060ecc1d28553020a0fb400a801b011a0dbc2238175185e051c1fd41759dfe0f5440081750503076c1404175845651041c3821503b60d34312811d8db6102437b8e14811b014c27f8083074a152c020801b0a9e0054163873905522152041c05300823354029873902ea0ba42a983b3074a01041d7853f020a041c0aa830510020064046837506de081c224811d05860a9c97e808307a5047621c82b502fe0b0c22383d7023a015c1bc825110de1a0c89b896e823b0d3408e838b9e8242846d78755217504762d384090db604721a6cda51e6e42743aa90aa823b09444b0897912b604fc4be408d80a60104083801902ea13fc39c82250a960e9400d811d069a080c1b8844d161a153c210808c869b03541bf411d87ae1fe410181f106fe139408e836c82ff1a2c6608ca1275105d602980410e7233541a6854b0aa6014c1d983a5075e13fc020801b020a041c0aa8eff01e205fc0e4817506ea0dbc1ea82a785020de42d382a682eb0414020810701e23bfc5a4838b040e05d463a8b0d05c50e2e101837f0a36139408e91bb07ae1bbc63a865f02910d362a5855300a60ecc1d283af09fe1ce41a6436b83de1ea21a6c34d040e010400d82b5020a0dd477f943302ea073407a417590a205d4127434d83ca025c101822b0082006c1a882b5020a041c4008eff08ae06bc0e4834d08720dbc1ea82c301ea08541c383ab0cf20dac3ac847b08de202a1c3c6c311de094612886f886d70504379434d84060dfc28d84e5023a46ec1eb80d4823b16fc08e430990a60802153cd8b200a37e477d80d9030d0a067fa8fef08123faa13bc44d084104863e58249033a17e2057c2d5042a15ca046c27710d9014e0578015058a014c2e9834c80a702bc00a8053015e0234090855100e6154c15a910f058603d4a068b7900da197c039801b1692145c432817501e2157c40f40ab8406503a029c1210aa20234057807300a6154c15a83a9076a0054101806d00e2443c16180f5054e2cdc14080ab02810a0611291df0aed048602981210ba60dda0cbc44f0ff61eac12c88310c6d048609080af002a080c135801f00e201b42a8808d00e6006c42785670aca14ac32f866500a6154c13b8197075a231c5e683f5141d065e1dc8227045202cc91682d506123a2a0bac65f0cca09da090c05306ee112402983770ba602bc00a82030aa20234039801b109e0ea42c185670aca14ac32f86650aa60b0c13b81211ca60a9c0a0c5a706f10486090822509da05d495291d28243094c344913b02e902360578015058a0504057834d002a01c403682030a961544039801b00a6154c15a84490ba60b0c210886d0242065c0468225049603d4a064197844e0eb40cb408d87720a042ea84a904564d8c04693652592) (ReplayFast.packedGroup 6 0xc4c2a585510a9e225c02185dd07020d041d79329020a033a021c089003615442a5854f112e052402b8229044a111c0828159098206a44bb88cf01ea0ea41d7837b00862a8c29941599246243c49e86a5128905260448057045214fc00d82ff067a1a1c8a481990322152c2a887e5164e2c4420f8b3f091a17ac2c984c101ea32c446786aa814b17a4215408980a6015c04483a5002a08a4112801b014a0c2c02f82c70ba6172c1a0911f06ae0dfc33085490b262242052c05300ae02241d284ff002a08a400d83af020a02941a085d1164e174c3a484b9019f0fe431680f4814b015c0298089020a0ebc2a584ff002a08a429f801b00be0bfc19986eb058222ec21c85eb01ea029496e862c814b47641804089861a18cc02f40578aa6015a02dc4a50401015e02d808900ae13f42d0853f003602941919207066205641a883a506820474057820b040a45d461883d700da01c405e8309075e05246078b3f0766164c115824102d6115c0d780cf050e09446fe856306f1033e1d580cf04a20f8c6fe40cf87561574067416b83020b540b58e8a82b3016c044833100360294191805709fa02bc105820500da01c42a5886d0a9e16442c78593112e087c0c1822b042e090c11d84e102b21d2c0c9853d089e0a1c128825910e1064e2ae84fa830702cc08282d51c963a2c2bc81fa82df0f7414c40a5814a016c04480570036082c102807102de07d44368b4903e505be105806d040a2c9c10041699f6a3ecc2568fae814b016c044805709fa14fc00d80a5074a0d041308b3f164e060c1d983af285a0cc42c785930e92225c115820b02de145c57e82d502fe05a2052c05b0112015c27e853f0036098459f8b2703060cc42c98897039a082c10280710bc20aac0f9819301522bf405282d502fe392a0e6c05b00ae098400d84fd03062c9c59f80890b9e082c102838700da01c40f28201012e07cc5f384a082f716f41a7416b850e0d241ed4159875205aa02dc1590112015c27e801b002a09845888b3f164e060c198859300b60e941d783b306ae1d241eb822b042e22fc0d484c102f604141f6825103b6414a0bdd42d0795016e02b8b3f0b1e05642c987b3002a022402d8105016608ac1c0810507da2cfc2c9858f06620054191853f0872111c27085550ace090c3b4824903b606a41428675189614ec32d92250fcd016e02d8175802a0e0202dc01500ae134c593815900b6089c347405b8112015c0ac8323167e163c2708567089210e42c987b30662098400d84fd030614fc1158217048622fc124942d00b505be00f8149044105660448057167e0cc42c9833f288206a47d38ee704fe3e4a057c1f10409016e00a857300b50236102851b06ed022602b84fd0b4214fc00d82b500a60d441d283410766098459f8b2703060ebc1ab85d30b1e164c3a48c0f011a0b14161822b02de4bec103842f00c202bc0838b49020a03bc0a48c9f07de02243fa81af0aaa0564227817502f6094420082591f8105ee7e2906f0af241ea0bac3ab041e065a0acc929075619e406782510cc60f8c63b40cf8cf21d62057c22b285a23d40578e8b03f615e40ac80ce815f113c057890507fa1c943e1416f8ba2174c0f2820300ce0dfc12180d482d350b40ac82d5019f0fec7e2408d80a6015c00d83af0ba60e9427e8b2706821d2459f85d106ae09841d9822b02d205bc04681cd058d023602b84fd0036014c1d983af0ba6174459f83a5164e0d043a4822b02d205bc6078261285a005415a80cf011905be607826100362cb419d8105032607a4316859c82d307941408c9700cd053e48f896918ae25fa0a0ca97087a26e202dc5eb11e2016c7e2413181ae36fa07ac6db075a05d202dcd9d01ae381a02bc55300ae014c02f84ff07660e94596916f0d0e04141d7833b04560654298801b11760dbc1ea842504a5015e2a980f50bba041409880150892016c00d83310f9a152c2a880b30fca05041d28ce1241a03cc02b8436828310dca208e0902ca050492a910301e61cbc20882508263177408e85dd1692041443d87cd00b6006c05983b91dfe082c1c3822b00da01c443283d90e963c2202dc0f5020a17740bd801502d2053c1d7837b02de016c223848b185e0ea41da8331169204c40d484c111660b62098c22b0bba00541bd8447003615442a587e50f9a153c2ed83310b3e04c426b826906da0f5c63a4131803621b434f808324aa04c22cfc59f15f21da20bdc5dd10f6053c08283a9076a05bc0b4820b040a0e1c115806d07a605ec12087ec8b3b107c7624585a05241bc13f8f3a8af719e414d457793c211044c04573919e23da246c3a908d6125a143cf1f202e09ec81e4285835210e40828ad31012076c1ff88211389092659f85930ed206a41d782490f123872124c10515be05bc0b4848d06f505060a08249050e0a147a8456593fe0bc4545456388ea0f8c3fe8aa68abb0eac22086628a7b23a480a827b1e3913ee27d93bf0cd514ce2a4888c8a5711ec40d43dd87ba2a4c99986308a274bd407a43fd89560ff207ec56501f9032e065928c8a1f1a1435a44ed951a219a25dc073271512a60f08796891b19b4465446583ba1f3a230c68710d107a622381e888570be4309442587b631441bc43fb87fa1fca1fcc923128a2d3448743ef9dfe161c0c0419b8a9212ea098d4410261)) (q (ReplayFast.packedGroup 6 0x4efc5e343a9888e0dfa1cfc3cf07790e1e41183d48017024c031800a80eb01cc03a437b826a46121bccfa7086e3ba43648d371c9508fe2ad823e869f14245ba80bf0f1a000465c434da3422c62190c4e50be2165c31e41ed88ee07b20dec47b0379026e161801480bf026c255805e815f06dc05741f9864207e2035c2fd00d50b7e19182de8697004c42a40d581aa082a1a4c31f11ad0d0e1918b22867f36cc2cc422b8bce11c422940e584660394115433b8d02035c18741bd837a11042594333812248c2184c04121e1089e0d881b3036a245a072c07301c9087e10f8a3b05ee278a072c22701c9038e07184a885db06ec17b94110bd908c621482311ac201cc02182ed1dad0b6603980428463397c76a82311b8e0ecc16c8ed684633b54048856f1dae018411842ed9daa0b662b68eba859b09ec11042ad89e61bc2155c88512710aa61cd892a854f2a7c50542878cba19942704285a77e2a52140ca9501224efc566426b8dce2e12134c4bb0085095672b840d1cb103c6593851880af03c402b42539b320a0c6c6425180620682124c5c3085d08ee06e87c684433e94110903681cf16f407342398d5a44a2118c0e5008508a600487c6844315e4817421f85fa0be44ec42139c961b7c70c420f80f631343ce925e83f7037c0ad809a83eb010c11941f3840a00520e5c03117b2313a07cc1cb01f107b609d91d683d3079404b81dd1551073608982b90dd103e6221836301f21abc1ec41cb86c6195c33284431b05008e90c801501c9004e0098023020d06be96d82ad0b2613920cdc25527d61f120ccc5bb0e9d065e32b88e28327080c00a4187890e4c6a02ad34100aa08020bdc67f02f61fac3e9418387660ec431f404d8af201320c0c34d1d6905fe2bc90c882f7195c32f863a82df2feca14416b986e17720b4c5010ba214e43d04161880a367a0acc5f50fa5052e03d9472829308e476b414188fa1b3a090c4f709e104065488e2c81eb014c11740dba19a0a0c81a40c585ae1d5c48540bd8ad6181202fc7fb00bd026e3fd809b037225a2057c1b10a6d029650a82571275026e3fd805f137d023e0e084e2811b4d141a5408b89b23bac2778fd680e309fc723406d83da4b22033c56907c620fa02fc1c1102d015e0b381008087154c021805704520894174853f0036022c1a8805f0416081408e92f900da01c40f285dd22ea30c41d785a1181e0e9423483d3011a02bc9038641032a068c988944d10c221b4189859300ce0554338808f06f214ac2be87bb0f821d6c3918417089e1c943fd82990655023e047844f0ff6026c14c82b7057a108c63089b081373c347008faf20aa09640c3408f90ee2422046c0570086022c02f811d074a006c2ee820b00e201b41028229044a05a202fc08b09fe010c02b8229044a0ba429f801b056a0b1416183a500be16842e883410ba6152c3308b270b06163c2c9808d075e0d5c231832323a212e42a28555011e0b341bf8203024209ac075809b06f214ac502857d089e1f043fd87232671026e0cb90af1c1e3e3c79c909f214e3dc4277803100f614a41a1408f811e07a2046c043058a006c02b808b00be19842e983410ba216841d282c3056a0894174853f054e0e7c1bf806d00e2080c1d784b911ba05fc501844f0ff619ec8f8871f0f4a0234118854507aa208c2aa922d0afe1c940a08729014a188a046c097159e3072045c04300ae08a411282e90036152c2a880530a9e082c44b806d00e2022c8e880af09ca026c04683a9118e02f42d08b110b1e164c8b8874b141e2d24062830b0292469c9df8e4d1b7a036c2b4868304a2225407a40c580a605241ed91a706924efc74f40bda3a21f943e6887b018a207c42c83f50741026e8e88c3106ee2e0c1f98858811b015c11483b908da152c2a8801b00a6010c04580af09ca481c11291d1041601c4036854f112e14fc21c808d0b42477c2e78aeb0b1e164c05e821301360c140a4837902de0584724408d84520ee4236822523a2014c10285510a9614fc00d846110f6218442c814b092e05dc4de83790b4e05bc16c408b8086015c029820b00e201b41028229044a006c0ac816b011a17741bb84d70b224d0488f82ed16a6022c901416b8aa205641d4804300ae014c10281e5012e082c038806d0036152c2a7889705d214fc0b585cf0cc22c9c1188201072e0bb20b5c01b0a9e11843e6817f03961f8c42b8b37020a2d2466a934517aa22fc12883e30531056602b82290772010c029820b00e201b400d85510a96153c44b8205044a0ba429f91df02b205a63308b270b2605ec1004159803611840bf81ca829f2df44c441498daa389207ac14f27ae25fa046c08d10d9033e8598f3905124142021c0150085022646786fb1499010e04480570452089400d804306160c442a5855107da0524067838118620d041d283af06ae0aa4125819b288206a40b484c11289033e0a4801b0aa2152c2a7804307da015c188830b011208a411282e90a7e10e4593866101ea164c0d48977153e047c067811b23a21a3c0ed8ce11ca5052600d85510a96153c02183ed00ae0c44185808904520894174853f0bba10e407a81a912ee033c0a481cb02b20e941ab8cd5069d05661f18b368293251c650890e81eb13044a3894508f61652067cc4b057a151a021c5530112015c114801b0292) (ReplayFast.packedGroup 6 0x35420fac02d06de354c6a484ef0d2d07ce0f9802d0056379402a802f042207d46f183af074a377c16c84091bb507d60f9802d005637842b68dd883e7015401781f303ea00c46a883af1b4e00c46a5856d1aa507d60f98055005e35cc6b683af1aee15b46ba41f380aa00bc0f9803103ea35e216cc2d906de0d8c2268b0d257e30ba16cc3a915a230ba0fac3c3081e35c41b78d751ad213ac34b41f380aa00bc1e18d3f1aae13e42078d4f06de354c34b8d48805f00bc5a58d670056374a02ac211005201cc00d81f506ea0dcc97e8055268a174c08280431692334c1c383d9271d0156039804300aa08440fa810506ea00a408380f3078205dc7044055842207d4082837300e600a4083801105b203bc0798a9f25fa4bcc593805503e50b661088029020e03bc0798a9f25fa4f320fac07304220b642ee8193020a2d24964804303ea08bc9c7830508a60dc435142d9842200a4083810516920b640398043271e07d4066831c85b30844130c10525e609820e2c4cb09ae16e40b5417f820a07141f7404d82fe0132108c2d90422104c0188dc30ada3712209ce2d0ada38ba16cc2d91b7110360df825907a5102e223836c803b045400e417b82f614b21e9c67715ce1e8a169c5e904be0bcc169438f82724b521c3c3d3070e03cc57f430985b205ba0e5c593010216b2012c0251ca5067e9798104804b3bc40128fed03963f3c5d3840d08063fbc7f5819f004a072c5d38fed1f9e100c7f5840d15d63fba0e5c0251fda0e3c7fa840f080a3fbc7f583a31fc63bc47f884ef160e0c246f7815503950e3e2058feb071e0d02205c0251fe23bc42778fed08023fbc1d883a31bde3f8c8ee81ca871f4bcc184419f833e3f8c7f98523267e112c59087270e620e3c03d8b071bdd009672980251de2102c2328fae88173bc42e98ff5081601047e784131fde477c1458fbe88cb0a243138ff488174d14012ce5308ca3fd47f5840b08ca0e44012440b88163f3a232c5d31ca63bc47d78b351f9e010413d8cd51f35118e082823888c33be41418fa284a7045ca284045808a20ca0d6c1ad1c06035c6fd82831b9d06b61298d6482cf059c0b681ac88bf00d422f404d809a3ffa22bc28b04610b3614482cc88a74bf430e44518c1241ba21bc0b3045d10d617d8526885f4da45cb42399c9239fc2bc8e7a827b169c11840bd8b9604f42d485ab109d00ce05e8212805f00cc01780351a7d002606c84f5189e1f1c3718009047110ae85b860b217110a608a9132884b276c49189e103820cd2211c1c103662642100c4d70b1e129c100410b88ce042c5938750883b01042c98b5f092a2b8212ac2551c9904c60168d5a81bb186406e8130871b1cec39a86e50e820e321dbc5ab0b52213c41d439ba4de224a1cac39b278d089e1748275044e510213ac27513b20bc4516427585ee14820f0c5bd058605aa040c4bb0c66020431a859303c20c1c13a8271197a007c21183bc853b0e5420e4081860e4bcc2c98275061a088c138811b003233cc0f083b70a020e9c689829d027a157c05a81d101010ede2c98275003e18d465e827103c20edc211c62b0c42144442d852e87bf43bca2840b5846a02d4427405b840a082c028805a817b2f44038403f807e02f21dac03f1d710e2601f8b5a81a700fc069418f807e063a1adc03f0d3108ee01f865082fb00fc3c54147807e1e1209ec62b0c4209aa038ce4b00e23862075c4a9117d00fe01f8b7901d64efc3da4109890e051c0e4817c81d700fc3d880eb0fae0dc41b787d50f921d4c08487b90f6a04140aa823b07be1dc2084c3af07461eb43d383890e8a1b943b987b481d71d9424f87d70f920d6c39b87350d261dbc3a083b517921eb43d384e907461ee4075815504761d4c1ba81cf0fa903ae020849d093e0c245af81090f061edc075813c847708ec24e849b0906100430183410f0508ee11d87ad0f9215bc3ef43b5874a2f243d3423b80461db41da83b30fae104c3dc4049809208ea208c1bf286d0eb61d6892a87fb141c15143fb85e2241a025d2710a3a012a1fac3f5280608c21fcce1d04620a0c73043f59d8a08c42048ebc87e70a942cd4321820a0682025c04b06410a1e025828687df012c2c34249809609220bdc04b02f505a6025816887bb012c35341538096054a1ecc04b09a90f2e0258af6824b012c09243bf80961fc20ffc04b03fd0ee602587f48757012c232438580961382191c04b0b6902060258080863f012c2a2431d8096140a142c04b09450a06025845684d7012c22841ad809606b211bc25907c64fba114c36f076d03ee07d919a844f0854116420988fe0e1204cc04b013106860d08e92834b0364114912883433a2c0d0856d1d29008e011804283431e54021807317ad05e67178e190ade38b20a7c50b04d5040e27a84ef2005039601681a0812f089c91e814e80970394025809703ca06943348323063a040c10392fb00e60dd421a8cc102f210f44a7410381ca0c8c18e80f589765102072cb471722025c6158b7904a22c22029c0e503e9012e142828107720eac2b7805306460c7c025936304660efc8ef8b7e8097012c15a83b88097012c07a8bf68097025c0f2823701ea08141048b0f1736040c261804b18b10ee604b81e503e6082604b81e506460c74104915328810eb6178895c850b0a145c843ab952a)))) (q (q (q (ReplayFast.packedGroup 6 0x774134907e83bb14fc0b741cb84d20f020c7c501039501ce030808b004a01cc1bb80670872011415e8fb90ae22bea088cfe106be3d7a045c26901164efc64e408b889a3f5c0458fcd0a12147c3c986e51c9a3bac5bc8c4f1bd90316062822f04361aa2087c10f02221a52069c11301a505ce09c818e81a70bc40694159888210a20a7c31305aa068208fc1a90cca047c28a81de82170c1c0ac40cf9d8e395a03bc45b066a2992009c5590ab629c2003c01308ba00141348077019e183c00385010c0616b42c98584819f09a403b848720e1001e003845120e901de8398f3f000e140430185ad0b2609fc816401388ba001420340078c1a10aa002c45d002600140038269091a174c1b7839103260e2c13480771e7a121c79f4077850640ac243902c800f117400980770722001c020850103960a1c2e7810519c2015c5a48c6f02da4bcc07788bf040216b203bc45d0026001403b85010396409c002890904f63ce203bc45d0026033c002c04100ee001439c8439020a31bc083831d0216146c61c915d03f9042e21c837e800b09a403b843903ba042c1bf91750e72010408291df04c233840028b4902e60ef418e83cd0741042e21c85dc817f1a1420f407784d21ce40c9843903ba01048ba8105020e477c0028173063a0ef4241822e80271174204807700263dd439c84051edd01de39c80bf00ee101479b407780ee02fc13480250ade11dc89a82511c2502fe134801305e901de00990bb1e7a046403b40138082335439c80bf00263cf476e8f011e6e0a5c0f58f3106e235b4134814f09d23cfa05fc7390082335405f801302160dc424d84ef21e61e3413d868d204a06ac811410b8936039424a40138e721404020843900ae04148ef8ce100262d240b9810b063a4bcc2d6858f08ca09a41dc83bd079e2f3205fc7390a0201047b9826900ae477c082826119c2004c5a4810b01660c746f383bd00620e8405f83cd1811102622e8041081211a42498f671dba335413d8f628927124c79e80250ade09a479f449388d20104249905519aa126e13d902a8927124c1ba8469008233540728d93092b09ec6c7449388d2010448484931e7111a61348469091b42bc85884878ade0092234c2690ba60bd2204c45d0e720e448ef84691e6e102479d44839e120f34182845288ef0a0c81644698e7211a4141902488d31024141902888cb2424827840120a51176012844d84d2308a217c5f725b24502209c2f913450a9e05b8257111d06660148105020e335497980ef0d1606644a78115054e4d4c1f693a883330414979868b0052041c07784131692335400d8a090332111430b93a916f64ec450588d482c3058434592f3055210bc23e9449275110be0b0868b0aa63b3c2b78ecc82c351242d393a900be1104214867908f61d641f3835102c209a42b78ece854f0ad4153442988f6169c92c81bc882700a49a242dba1b60b6c52d440784d250521fccb7900a505460a8824a87b30f644c482b713090f6615e82b913e50f46a20802487870f8c01243af820a0e3a1d4c2c522fd0cae16288b6842304e415e81b505ee044c12f861b0656190c322871304210e96491894508fe251a1cac47b11a50e3e17e81a0870f02bc13988c0815b19fc056436787c2451a008c68700210d7608983b485e7169c2f482f318b50cfe3bb879f0c290a1609d80c283ef0a146194017a7f2361a006c00d002e07dc42e42a9872a0aa218fc5590cf2317a17accf100490bb617c92fe82ff111c88f40d79abe035c6e1400788ba001c664405187f208c4144817e8023153c2ef400f8022003c01d8051004d0b6656a82859a5e482213ec69b253608f20f6c1ed0c9204c202ec33f00b9075e0eb82a2845b08b40b9822e83df009c0f7886a84230bc41c7406985fa01a20fac2c301cd04c621e8428806b00d4098406b82aa01aa0f9c2bd05d9077e15a84de82d3077c0b4417f84fa386a0b0cecd1d42101c760411980523352071d0fd0052038a063c30b0285030e61982fb2502192a01fc5a10ce600fc2d785d680eb00ec03a405d9b4205846d14055822e4502021c48105e900f649d8259145900be0d18836805309a401e80410466477c1e0402386aa0dda003c2cd08b900165ea90fd0e95000e02e840a8003084402a802f03e6000c01580311ada00146b8800106c635d45618d6f006200ac2b68d77075e001a000c003006200ac02a821103e600bc0028d71078600046b482d91ade106c1ae87350e82001c1d783a31aee43e46b54007880235ca002c031005635b401783c306de35d46b491050e6a1d0400283a50ada35da002c3c31ad62e340118d76800707cc1088055005e0f0c00181f51a7e00141b78de11baa2e5c346878d16ea13143c7842f074a375a002c055005e08440f981f51bba0e1c1b18ac31bb600141d184011bbd00161088055005e07cc0fa838706c62b0c6ed8de106ce0d940148501000e00141eb8dd7018e17442e581fd19aa37246e6850b0b16030c0bf80430f1e378c29184c88187030c1e8801b063e0a142d640c780aa00bc10881f300520f5c0fa838706ce0d8c1b28ddd1862046437781a3018e12a420f8a9f26290e1e02a837e85b32b0c1c3933e83eb0f0c01681f505b23534561933f06c60e1ea2681a327d90b660168d53005a0f0c0fa8d4f1a9615b46aa83af0802) (ReplayFast.packedGroup 6 0xc5988337067a138c17f84e10ce6029423f86d10aea1b1a001c00101ea003415a82c10556000c2d0801105d20c3417f84e30c9a0292008c00101ea139416082ab02260ad4006916f09c219e48e14003800203d4596810504d2000c000800d071e068427182f102160292006c00101ea2cb44e982570929000e00080f5061a04f427140018002000c0ba4001801a2cb400085cd0ba60b1c97981e704d204f40148119016608b4083802f063a08ca006c001001a494c0018015020a00d42e98607064a09a409082b5046a08c40bc85a703c6115c37081a10e0a0c3412d89a3145628c406989e2801b041426a826919ba000415a8449088e11142bd800c800700440008003058216f4134803d03ce013c0e494330ba604f4014839104a231bc116802f03f1013e01e80110002000c16084d5009e10e421e800d223e0d041f5404f8002000c16084d501d600f413480a30122089c0f38011056a013c986800d022a1204050404f86de09a408280ce807b344c008c26900224bcc6724011802210e400080030582111426a8269056a079c25f80eb086e000400182c1088a13540f3821505e600f2008c011013e000400182c1088a19e426a82b517ca0a6c00640118002000c160844504d20dbc008804f25e602f4113821a809f13541a0804f223e10fc00640118002000c16084d50b7a0ad41b78b19161a00440f3404f84d2337a008c44124c2004200fc5a703cd003651a82590939000e0018269165a3392001c2c7000300340288001047200a49a28cd5020a31bc08392f301de2c9c54f86f52592102c504836c8003000c26a800100a206a415e83b703ce004451c8449038d004624982f308820f8c19d803d27ce2762001c00d000201446138b310d0e45240828b27032a000c6188c0d1801000e3438337070a159c00180cd02a10036045800100a200342e78011003e07fc637826919b1007e0008051001a17242e78189070a158426b8501198a2a7c08d826919c23362006c001002a0144618837d0a0209a402780bf018216f4006801f083e3b1a060c501017e016434381a90181016661880590bbd02fe6188685038e225c02cc84904321312008c01500a213b402c8c310496093c0ce819503460d0ca2680110a020df2008c011098a06a42ef80bf12110166028800109da17242e78189011614040d78059184e0cdc0a88105019b089466c40018002197c127819d032a194c8a4824b03460d0c02cc2690352342a000c00101ce01442c791750ca603c42d680030a02022a000d1d104320854028858f01ce180410b80cd00022cb40f384d50ca6178c2d080f100b2086c17c853a80b30ba41118c5b00b208e408489768003474402880e70ca608d40798337020a08941118001064a163c00a85ad02f2139c28081e30dc61b84396870504b6035c2b78b211d4503ce8e8821501ce048c189821a81cf197c32e805125e62cc40f485ab106a041426a80fd18fa08e204fd2fd03b50146028887b01ce092c1278215034622340d4887b0a26088c04f92d3064604f433f81e681cf014407980e703ce21ec2de800d003e04f2079c05102ce05340d487cd10f600a407980190166027e00a85dd035a027c249414d820a059a079d3e7042a43f442c814d01e60b9a0b3c051035208e200cc26f04e200645da405190f61f3461392530d0e181c8a48323032a093c1e590fd00a10166014816702da01641d5444599020f3a075c49504b2276204fc43909aa096423192f303ce0be404f9261079d027e33d82590872111404f849c803f00a4429801f01d501be037802487a30904428404b832e012a01ac45f006a3882194c4bb07a10b6e25d8328833312ec0cc416189760b6a00dc4bb02c1004600d8010870f12ec1c343a589760e920f7c01b03dd003e25d801b001d00f625d803c853b006c14e40bd803602f2113c4bb044d0ede00d83b6884b12ec21243ad89760eb2025c01b0095025e25d8096829b006c0a642ab89760aaa154c4bb0551079e25d81e683f712ec0fd424980360922275c01b0c71017e25d805e815f12ec05740a589760292033c4bb00cd139625d8c9089c712ec34e44e18976324a022c4bb0089137e25d8724848f006c12341238976048a139c4bb04e5136625d85d888d7006c235406b897601aa1edc4bb07b5135e00d880e83b712ec0ed40218976008226ac4bb1895134e00d87508997006c2f744c58036153a261c01b2831130625d8cc0897312ec9d444b380364a62256c01b0abd12a625d91e2894f006c2f844a5803620e20e8c4bb03a1128e25d894a894312ec3ee449f89761f62013c01b004d127625d8940893712ec49b44958976248a249c4bb1279123625d893a890f12ec48a447780361392234c4bb12a1119625d892488a312ec4a4444d89762552215c4bb129910a625d8952881312ec49f440789762462202c4bb12c50fe625d8920879f12ec4a243cd897624421e0c4bb123d0e8625d891a871712ec489435f8976251a1aec4bb12ad0d2e25d892a866b12ec48643198976249a17ac4bb12650b5625d8916854312ec4b24297897625a2143c4bb12850a0e25d891c84c312ec4b3401b8976006a128c5bd069508ae1c1822a82e70c5c0b9421b87f20682100c43d235505c61f3817083fb120409941eb86320d720efc1130b66051c2c482a083bb)) (q (ReplayFast.packedGroup 6 0x3c103883506fd00560078015003603541bf401b802a0144134867f0c7a0204689819f0002006c16381d316b9006e134819f11d6107c067401580a2003c134867f0c7a16ac1db80bd04160162007c00f002a0e141ba805125e6132c1b9881d020a022c1ce401580a216ac2d484ad04d2003c1ba85d30b92225c1b9807304d20c340cb400f801e30c4028800f0b5216ac05a92f3020a005401a801b04a900d62d485ab016a02ac9798105095a018402883711a26006c012804507b6019c7198e4f115607ca00dc01b098100561628014801f09a402885a90b5619fc01a83b90c4200dc1b8804b0406003a01bc67f006a026c1dc85f506464bcc082862100a2132c40e81630fee2ee201ac01500a209a42d485ab02d649c42de88eb22ea4bcc33f808f006e016c102808503de04141838034811f01442d485ab038a09a404e83bc80ef0004012405180a218d4979832080a3123c06480bf0182014403b80d30b5216ac25692f307b6035c1c380b508da1684301850513c2276c0478425063e19e4107875881a701dc2d485ab018212b4069850503b5034e060807701ae014406492f3070e02fc2aa863508da03ac07380d281af141400040d380a2030405f80c900ee0bc407585a90b5612b431a825701be03bc07880d7192e034c2828a2e81e3141451440ef857221d206fc0b706364bcc1c380c10aaa18d435e86c122aa43b411e869b01be08340f2815701a6035c1ad811314fd03ae97983870b5216ac05a80eb0a0a287a075c5a90b5602d431a846d09621de435f81cd0ffe141450940d785820ce4446407780a203249798387017e16a42d580c1016a12b42aa863508da1684301807705ee0bc403380d709621de43ba86bf0ec21d6c3a38763039a10541f380eb14b62944532842f164a0e0c1ac896d16ae29a40f68a6681d7095c073c0b709621dec876877522aa08f40ad820d27c5035e2d585a9018212b430185a125e611b42aa80b5017e0324028807705ee019c1c3863514de12e447d8a6b01ae07ec35886b322aa453411e815d041a0dea06bc6030b424bcc23680c10aaa16ac2d484ad016a02fc064805100ee0bdc47d8067020a055c244839b01ae0a64073817f1549039e24493c5154d035e05a8a6b063612b4537838708c607ac1da85d3150204540f0911f146901de1c383db055201dc50089ed14de0bac15e867b15f6310c3d5841100ca2dba03bc2a909621de43ba877b0eb61d1c876841701ce27f403b8b33041e49fa028c0c9017e16a42d580c1016a12b42aa846d25e6168406b805106960f6c17a82a901cf0af43e14051870e0bdc14b8067075a10ac2028679096232d405d87790eea0d745ed875b0e8e0d6420a83c707ce0e0c4b68b5700a2098206bc5a90b56030425680d70a0a102206bc0c925e602fc2d485ab018212b431a846d01ae03ac17880e681d7141424640d7817e16a42d580c1016a12b423680d701a5039e1c383db05ea12c43bc86bf039a1ffc18c40d78a0a076c000820d01ae32ec24d40d78e021df471183ce81a7187c31a85a901f60b848c282670582064440940c9817e16a42d580c1016a12b42aa846d25e6168430180c9066a0f3420382f705e202ec16a85050002123c02283c1015e12c433c91db0eea1d648aa874719760ab41e340c9891e02fc2d485ab018202d4256855508da4bcc02280d31322260c4c581c10cf20a9c36b8b0b016e095c06440d3817e16a42d580c1016a12b431a82f101a6271c416882f1352094c4db40d383660bc417b85a90b5603042568045016a18d423680d301ae14144c940d788da18d42d485ab018202d417b81b3095a011417880d3017e155406b85051341035e12b80b9036619e464282a70dae03268ed8bdb09d21e4205fc48f017e0bc417b92f30192025c2d485ab018202d4256863508da019c06980bf05ee0324227843925e616a42d580c10c6a110447d8a3903c203ec21985351126130c12440d3937e0b544d38825105226d433c80cc817f032497985a90b56030405a84ad0c3e18d423682a901a6123c1ed80d71312203440883351322260c02a80be81af10e42208a0111f60bd44f682bd03c2310c10680fa81a7123c2bb40c9887216a42d580c10cca4bcc0b582c5019215dc31a916e819318d48b782f1018210e460685a90b5619940b582c5019210cc0698893182a0c0a069c997088228ba064c0c1087216a42d5866502d60b1420f40c18c6a187c1dc94750b56187c33f826b0b760e141dc85110c6a4bcc06482eb05ee03044fb89f1056e035a064c61f07720e14979867f0a2216ac31a80c104d616e42d480c90b76034c2b240d7921210ec24788fa81a70414231827907b239b4178843d1369033608b84b4818314441358349043a131205fd2f30cfa070c33f80bf08761104060832d23ca1c8438f846d08fa11bc35c874d0f4a0cd44c6898f0b762b8c135898b0aaa0514a029147164a13a40e740c185d60bdc4c340bfa5e64fbc1ff82eb05ee0af44c340a58586071a04fc4cd013d023e000808e814309a4263400b80ca002a04fc4dd053901be1f183df02b501461f482a0809f0f8c4209450807b0b6c15e82b906b900d60f8827108ee21441e8819d034603fc1fb85fb073100be9df8ea0802333640378e5a801b1dac85a400385e627b2000c00101ea1a1c272800d0362) (ReplayFast.packedGroup 6 0xcd409d867b0b190116045807f007a0a0c1e0804b09821354057804500da4a8ca29838b090e0e8426f813e815f022c1e082d50cf6017c01e8283066a2e043bb914d05a1012e1e0808b05aa01fc02f8335009610d48f2809b07f1012e1e0808b05aa01fc01e828300be0cd402280af07f2005417491e9233a1c8421c84df0e2e023c025842c815f09a430181f7100e125c199408b81164a5c1e0408b807a0a0c03383f90bce19cc02f8335027609cc2c6407f807a0a0c02f833508e611e41e08d1307f100f602f8335007a00cc1fc867300fe0bf403783c1015e01141c983210da6121c04782ff09be0b5426091b480ff022c1e0929700be0cd401983f905fa022c1e0803d079a156c225849f09420b5404b84c1186631540cd87210e32150c2a0874d22aa1c3c2428b29080e02ec65d926b070601fc8fe86d9090e098c61d408b80660fe401e808b00be0cd416a84c10869022e01983f900be0cd408282fd0d8e068417f8486807b00f41fc80338be609a4019403d807a01bc1e0403d895600f49008044807b017c19a803d086a022c16a403d811600f416a408b80be0cd492986c7090d00f602f8335064a082426a92b10079017e1f683c100be4bcc1fc8b2d05aa0be40459201008a02d426a92b1007a0b3a05ac08b07da2cb497983f905aa0be405e408ba5e60fe459683ed0169017e05f8283011603042f383ed07822cb402f80b9067e4c72060c575165a169c1f683c108e20b5402f80b907a5022e14180c107da01141e084710bce19e42d3945d0f7e1c5c04583a109be0fa431881852399030614185a707da0f0423885e70cf2184447687bf0f7a061402f877d0e2e1e9425791cd08720f9c06083a1065610b4000930f080d03061f6843b078102fe97983f8817b0f0423d91e5233a0114a2984de816b130405c82d5078211ec8f291e9233a011439084df016a1c5c045828281730be416a40b589162b8a03cc0b90ab219ec12c81bf062a1c8438c871f0d721d343d283670792516403185090a861504264851f0bca1e340a3868d0b620d82028c5570689012e1c18170808f003c0c6402b8d36011c03c802b00950136026805081370ba400a408f87ca068c8fd408b888e0f94216836303460f9c11583d480df1214a244067861a0052010c0d9024e04cc9408020809b018400c823900b2242420193471e1e01849df80588093011415e8066803f15e4047401984d20dd400c8c25004900661ba8373011609a4018856d04d900360248025009a01241d883b300de0034059809b19e2007c00c8182803f0224375801e8137174c026406f809a174c1ba8207009a01241d880b3020a2eb43378180809b0474000404986ea013404d83b327aa32742bc85751b5613e4024404d88920dbc1ba80b3074e0ec41d985d3023a01bc054804d15a2502a024c04906de429200ec2bd087a0072056c22d0482081a055c673065248041eb8a3707060b72054c9e107c6125204ec10504d202cc119816d016609a41178269013a05dc119409da5e62c9c13481cb0a0201040b485ad07de0e7c12293608137026c03dc0651dee01ec72d409b87622de4268408f8ada00c2032c26900ca00c200cc00f003209a4665401986220414183808f00320004180408f84d20c44058809b061a00040548307020a023a04dc3b1074e2c7c01b84eb04521082047c2c70b7a129412682b280330a9400c407b80f60dd41348031277e01947eb407b84d200265bc8008802f09fc110400980f600c40128009002d01ee0188df500cb15b4012403180623be472e809b1b1200e403290070ba63ee413d8cd51f45019604d8d891cba00e40474031813636247fd809d1fb200c41b88fe08063026c6c48ffb013a3f641ac8065200e3be405583a3076200947f38df7078a00c403d82891f72064c1c6811081573fec0329007081e4002032cffb01563fdc0328401200101960558ff70136362404e8fd91cba0dc47f08ef903aa0e8c1d8841d1fce37dc7d1803100f603b40328f5f032609ec7dc40ab813a3f6439c8e5c813b026c6c48e5d268e100c7fb409b813637dc77c810320061dcc37186ad034a009204dcb791cb9023e66a8460810b12741f18a448103134c23383a308d501f6007834c80e704e445e4037801e00da037c20b03b501961a3935b0355016602c904704d241242b6845c80b7091c259405980a2016402d805904d215d4097405b86ea242482a8f0d09d208e40028371209a0d3c20c841b02ca2b0c827405984d2417c82b85791f7101466c982691b2e15b46ca404f8ab602dc18d81c11eda013c22d8b0b00de1dd43c0806300ca45548b6869b0a4a01e4028804b80fa012c070405187120d6c5c2810f0dd9012e05b8139026e09f201bc269069900d618289748067003c33f8d0080370fa49118498802b4bcc007801b04d20054161817a8037003c13480ac802b4bcc000800f020a084a007c051001e005400d800f00a200541348c7b181a067c162800100660c34007401ba2ea1ada00ac00f002a0f742e98330802b003c0288269032e067c2e980d7010208e470c827b1c8d003e134800f002a174c105819f00a216a42d5867f003618f41c28081016a047c11c401b801e00542e9820b00024bcc31085f504ea0de200ac00f0b56344c00a84a7003600041bf836503b6009200dc5ab002a))) (q (q (ReplayFast.packedGroup 6 0xc3c23f82c90882169c0ac8ca1039a185420b85e50069012e00e800b002610ac1f1867904d24bcc03989e88027004c0104035a7a64efc393829101d20992010c09b0596007401080530016269c005842b07c6024418780768043002c010801514d9007600e800b14d60086165809a803b002c535801385fe000a005c0210026002c23d82f9187d002e0058015002600844d784410095004e00989ad0d0a002c00a89af00be008412c9433227e260c03289aa8027017c01082590016005404d82bd003a1fbc38e871b0e121e7c0098a7d14ea0be42d381a1051e4c1c082825d14f200d4047809f04be295a009c021057a1fbc38e870d0e121afc12c801d00be06fc0058015013602940098a7714a60be42d3806302260774149864902520394151401380be026c052868500420af43f7871f0f4a1c843a6871d0e1a1c6412c800b002a19ec18a850f01f20fac04c85a109ce4e241dc85e300c622a44528a5914e2004ca2c8b250bee077c0a3850d2755018e17c8c57034211b4993810480bf008412c800b002a10e42248447009626b400e8a74809708dc31482f9057a26ba010c00b002a0084214844d015600f2010c00b002a11342d384490136029422882b70d0a002c00a844d00420fb423240218cf64dbc38d879f0e56012a005c00b00fa10a422480af089a169c34282e90cf600841828465036a1a84025d13f08d10086005807d015e113421484490b4e0c9404783130bd24c9c01e846d18ad002e03e80af05d219ec12c94390e361e7c056800b060a023c2f485a722e611b425e807d015e02b400585a7060a023c04d867b05d20964a1c871d0e121afc0df89ad057a080459e8a7514ae111c04f400b80fa02bc05682e90cf60964a1c871b0f3e026c00584490b4e4c1c34280a5004244fc4f58685089244fc03e80af015a19ec174825928721c7435f81bf00ca26ac15d8113025208040308a7307020fac1a087e88043279489f806514a9002e03e809b0016295c16189ad057a118a005c07d015e02b417489ed09022274450867b04b250e438f87a50e421b3438e870d0d7e06fc4d681fd01860aec089935f0252024c04a81370042018c005804b0d2a1e4c63186ed00bd02be134809b1a26003c0fa92f30216295c4d689ed0422023a056c67b05d20964a1c87190e1e1c84366807d013629f43428449014a296405689ef289244fc236815f14f502b61748305030e023c8748a7a80fb0ba413480ad187e08dc236847b0872110403e89ae815b02bc22692f3015902be301805b060a02b623286a5007901e603c8096815706f4576878080b7000c047805b14da0bac02d800314da113411b8441135d016e04785e9000602ac21582ef007a016c05692ff088215d41ca40ad88f60cfc92b40ab811e11ec05582ef187d02ae23d91410eee1e7c04785e900064f4430a409f858622ba001c08f0006019c4d7803d252e2cb44d68c191305000e001809f01364a5c2828a7c813f019c04d832b0006023c04f8777229a026c1628c2713de11f41fd409f889a29dc21f94508007026c14a808f252e0e1c001808f0ce61b4a047c0ab013e023c531409f813e4bcc4f3409f8136141404f40ab9a264a5c53180ab07da279a055ca5b0d0a0584224913f00ca297a04fca5b0946344c0558a60811f128c53083e3011e296c0b082f91159023e04d82c5011e309c4f3408f94c2023c25183e3038219cc0aa847f11461de43bb86bf229a2694973830f0316027c04882b9149e32c407180ad14ba10fc06e812a815b0cac04d409f89460f8c04d829b06562972047c09b05d20bf41d489e680b706dc0e18465165a10aa011c447011e0e5c1b18377013e008c1ab805a8157005417484548137026c50f80ab1325026e056801b0136274c4c9800125e60bb4510409b89360f8c000843508fa288404d91e4815b1a1c0338bdf1442000424d83e313a610d400d86c7142a0bfc1d740ab8002344c94b86850892288400d83ed227e274c1428a1c812f156487b406598661c8436682fb0902057a004c77f0012019400c820a80130194161801904d200242238c6f020a022c05980ad024a08ca032c0010011012661380488013019400c826900123bda045c199098101ce00a82e9001e19fc0c6830700e6050203fc3d7065101de05989e880a30d8c0364033822a10f4095401b80360fb451c8999006628b400d844100ee28ec2e3849307c60fb451c401b806628b403b8a3b0bd2266424989d911e204e460c8a3900a20f8451980f91652192c51a801b146d01462498999006628b403b8a3b13b223c460c8a390d0a04e42f48673062e06e400084810c962a1c2d185a500862afc36286cb0ec61e94224913f007e0ca451b8581046a014422c40778926344c00a867f04d228e417492f30cf20f8c4ec8047034e28da019c07700fe00cc51d407f80ee01fc0458a390bfe26642498c1b24b628cc1c18441063d022e249807f14720f8c3398077089600044ec8c2108fe1dd43bd874721da1e940558a33085e51645798b2524fe052c2a1873f0d222dd203fc06f00ef124c03f8a3907c601da03fc07f0922276203fca371a2628ec2f38673092626640dc813b0b1901b697e832880bf012c2bf84e915ba0ff428f404b8c9e155c0eb404588ae068201ec0451a260fe404582d500be025c01e82830bce) (ReplayFast.packedGroup 6 0x2e000800d00160054333800f008900561348233001b002c001820b040e19bc00c818f002a00341d883f480330e440054015802a000c10582070cde0a9413480c5045e0b5c10c8241171e09bc26780f705be23e40a983f4802b000c1058207054a0fcc13480c5045e090c1df400f8a020054662400b8232002a001c00316f20072001c01d0042000c00d801911ea008c184800f076209fc73784011cd5008e001878900430c9c003401d84d2000c119401b8006115c184400380c2000c1a88269000e00241b880050036027402c91df020a0c14116932708a6012200dc0071606000c01d800700c2006c166804d00ae477c0c983710e720024134822f06aa0ef408284db063a120c13b8080803700ec66a400f801e0d02009ced30aea3ada008c3010ade0522003c2690021000e00c800b0072000c04e91df0119000e9df8019000e0184026827b00164d1c00982690005004e7cb8f9f08063e72005c2690a9a4efc0054007864e4efc003826900173a8c2b78ea0800f0c9c2a6400380c2016413d901f0ade4072000c02b000e002c00d8013004e00840008687058216f461385df08720074001925300450086010802b004e004c0058007165a008e17989d68043002c929800305fe00ac01386730026001c00d84a90042008c24a8843108e02a4066846d086218b2015c0130036002c59689e0804f008400989e300472cb400540138042008c0098a3105e200840118013146204e400d835f149a0f8c33c815501121b3a009c0210046006c1af8a4d07c619e4443888b02aa001c254800b24a60bfc009800280470bf4003801b0046002c0108155074a12a41e784410ce646943bb914d16d2123417f832080470004003801b0952002c010802503b60f8c0158003004e02dc011402782aa04d409d8139149228bc1c985ff05fe0b8c2fe808311fa25b48fd80cb05ca0fc49528087004e0d5405880a08057494c8e88a2f041a010a011c021003600941f181db000e12a418d80230c961b141ad810d022a0f94042402382aa23ca00dd2970017008c010821f005600d400580070036008401b8033037600048f8871f0f4a1c8438b871d0ec21c64342867b062a1124a24913f08da277c2f3840d17fe00fc01e83e113b60f5c07c8383250a277201ec0970b02276c32780f902622772019c0070042006c0058035006e000401586850892512489f846d004a06ec8f887210d9a1c7435f83e100660a1451e403383760f5c07c838305b2290c09980d9006500de4f181bb000247c439086cd0d0a00f2015c021043e00d400586850002001c00d81bb004247c439086cd006e00ac01ec449289244fc236815f149500ae01b8003003606ec00091f10e3245548b681d90e421b3438e86bf0ab61a141348449227e00c4194852507c200f443e8a3d018607f407c802b0066290a01ec7210d9a01a201bc6850036278c2249449227e11b44ef85a7081900d60058685000200842248023092a0d7c00d913f00ca0a1a011c3ed0017000401080070046002c526801b13c230cc39086cd05f624bc0348a49006a04140a740358e32455438e8709079e00d445c825d0b4e0a3a005c01b057a006c0dd832f0e421df400581bd06bd008e00080210046196c0128023003600841f182f906bd008e00d8021000e00dc01183e325fe0d7a011c03703b600f4011841e807b00dc05981db12ee0f3c0108a4d0036001c0dd91f10e421c5c38e86bf04d200f406583bb00ea01ec5df403d87060e4c52485e708ea11640c5812c806f006c00381bb23e21c743b08021006e00f49f788c5008e01fc028806d072629141ac928b1491011e26c801b27de21fc44181bb23e21c7c3d28046807b0084003841f003606ec8f8871f0f4a014401e8a4d079e220c43f804780f228fa01ec1bb23e21c843be867b096d00de00382bd003500d6106821522da000a010c00700ce4bcc00d82bd0cf6344c254800100420cbc390877d0d4a02a425b40218cfe344c1348047003627841468a48803b125442388430152013a003c021165a0084003803d003a26841f1925300ce050a010c01b00420ba400a84128043135400d803d003a26841f193ef23ca10e42368037003a268426a803d07c6006c8f2847b1345007668989a300024a5c342801b07da11244c0913f00ca267a009c0890199002e0449140800f019c003803d252e26841f1800b05fe031a005c007252e000c01e89a107c6206440a8b2d119e01540a14007a52e000c033800700a6000c94b8067007a095c17482ff06160f0c005803d04ae156c05b831b13a226444dc86730bd204e4009823f03ca007438a871102e605f408685af053e26cc15f82b0803b0b4c99189b304ba0afc2134013827217a438086fd0dfe05cc388823b021a0b4c99185af1366097415f82ae8017108c01e4007807a02cc16582ff084600f412b802504d200c401e83e30ae227444c886d31371000e00980072576000a003c00b0026001c21c943313d2344c5368673134e029c53485a700d5001e009800b1a2629b4215801d01f2110c53283e11d66001c1a880d0803b002c009801d07da27a200ec00b002600740378a68803b002c0098d1314da12045338c3d07d21d9c2d3924e8027002c009804b14da007421583e30042016c18289e918421ddc3cf87790eb61c2435f82e9134e)) (q (ReplayFast.packedGroup 3 0x274007800b002a2332009d3bf00160d4a002c011001e002404e8029000600149a2805c800b09a40078011013a04849df80031696078c37186ad00260694002401380160da2008c00f000e00ba007c00704d20d44007809d0022004c00ac5750009004e00580da8023002c415400f800e09a40098e5a800f001c00188b0800f001c134800f013a00340b7400f800e09a400a800f0021005613f81a08023002c739400f801615bc03840078006003c1c0800716f2001c0208003040e0044134822f04820dac18e82810146344c0e8401184d2001c0458351006215b4002400f801209a42e9800b00210036005828b002d) (q (ReplayFast.packedGroup 1 0x14005810103ba0274006400584d2003c0088009013a001400b80150025005e0018ac900b90056134800f00220274090802d03c61b8c39687af0022) (ReplayFast.packedGroup 0 0x9a40008269004a007c001400180023272001cef700030004001820b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29864 : (runProg 6 (evenMask 217) (s29864,get4 s29864 0) p29864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h42 h56 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R Z7562 u88 88),(R u1 Z3 1)⟩,⟨Z969,Z5144,Z969,Z969⟩,⟨(R u42 Z2137 42),Z6330,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3175,(R Z6975 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z221 65),(R Z4238 u20 20),(R Z7734 u104 104),(R u65 Z221 65)⟩,⟨(R u26 Z1295 26),Z5604,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u42 Z2367 42),Z6538,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3293 127),(R Z7116 u10 10),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4690,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1529,(R Z6036 u82 82),Z1529,Z1529⟩,⟨(R u113 Z2575 113),(R Z6652 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,(R (R Z7220 u82 82) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z722,(R (R Z4904 u20 20) u76 76),Z722,Z722⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6163 u10 10),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u56 Z2884 56),(R (R Z6799 u88 88) u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3764,(R (R Z7404 u88 88) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4072 u76 76),Z7596,(R u65 Z30 65)⟩,⟨Z1075,(R Z5221 u20 20),Z1075,Z1075⟩,⟨Z2203,(R (R Z6376 u88 88) u104 104),Z2203,Z2203⟩,⟨Z3210,(R (R Z7043 u10 10) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4355,(R Z7781 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1364,Z5728,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6571,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3353,(R (R Z7134 u10 10) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z556 79),(R Z4750 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6074 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6684,Z2700,Z2700⟩,⟨Z3618,(R (R Z7245 u82 82) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4933 u20 20) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R Z6192 u82 82),Z1923,Z1923⟩,⟨Z2965,Z6843,Z2965,Z2965⟩,⟨Z3826,(R (R Z7498 u88 88) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4120 u76 76),Z7642,(R u65 Z70 65)⟩,⟨Z1167,(R Z5291 u20 20),Z1167,Z1167⟩,⟨(R u42 Z2255 42),Z6414,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3229,(R Z7071 u10 10),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z334 79),Z4468,Z7836,(R u79 Z334 79)⟩,⟨(R u124 Z1427 124),Z5956,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2505 u104 104),Z6598,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3436,(R (R Z7160 u10 10) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z645 79),(R Z4778 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6106 u10 10),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u56 Z2755 56),Z6718,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3665,(R (R Z7277 u82 82) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z767 15),(R Z5011 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6218 u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z3057 127),(R Z6895 u10 10),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3879,(R Z7516 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z141,Z4172,Z7691,Z141⟩,⟨(R u26 Z1241 26),Z5450,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2338,Z6480,Z2338,Z2338⟩,⟨(R u127 Z3255 127),(R Z7095 u10 10),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z378,Z4536,Z378,Z378⟩,⟨Z1495,Z6010,Z1495,Z1495⟩,⟨(R u113 Z2537 113),(R Z6630 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R (R Z7188 u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z695,Z4848,Z695,Z695⟩,⟨(R Z1789 u36 36),(R Z6139 u10 10),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6747 u10 10),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,Z7321,Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5069 u20 20),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u56 Z2040 56),Z6262,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u124 (R Z3123 u116 116) 124),(R (R Z6914 u82 82) u116 116),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩,⟨Z3978,(R Z7537 u88 88),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4046,Z7567,(R u1 Z8 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5178,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u42 Z2142 42),(R Z6358 u88 88),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3194,Z6991,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z237 65),(R Z4250 u20 20),Z7754,(R u65 Z237 65)⟩,⟨(R u26 Z1303 26),Z5649,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u102 Z2382 102),(R Z6544 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3300 127),(R Z7120 u10 10),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4708,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1536,(R Z6046 u88 88),Z1536,Z1536⟩,⟨(R u49 Z2597 49),(R Z6663 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3566,(R Z7226 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z730 15),(R Z4910 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),(R Z6170 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6804 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3773,(R Z7410 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z35,(R Z4079 u76 76),(R Z7614 u104 104),Z35⟩,⟨(R u86 Z1122 86),(R Z5243 u20 20),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2214,(R Z6386 u88 88),Z2214,Z2214⟩,⟨Z3215,(R (R Z7048 u10 10) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4367,Z7808,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1381,Z5746,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6580,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3373,(R Z7139 u10 10),Z3373,Z3373⟩⟩,⟨⟨(R Z586 u10 10),Z4756,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1628,Z6080,Z1628,Z1628⟩,⟨(R u49 Z2719 49),(R Z6692 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R Z7252 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z754 79),(R Z4958 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1958 102),(R Z6200 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u124 Z2992 124),(R Z6865 u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨Z3831,(R Z7502 u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4124 u20 20),Z7650,(R u1 Z92 1)⟩,⟨(R Z1176 u88 88),(R Z5303 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6428,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u63 Z3237 63),(R (R Z7083 u10 10) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4484,(R Z7849 u116 116),(R u79 Z343 79)⟩,⟨Z1447,(R Z5974 u88 88),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z6604 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7165 u10 10),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z656 79),Z4800,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6116 u10 10) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u86 Z2788 86),Z6722,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3682,(R Z7283 u82 82),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z788 79),(R Z5035 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2002,(R (R Z6223 u82 82) u116 116),Z2002,Z2002⟩,⟨(R u124 Z3100 124),(R Z6901 u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩,⟨Z3884,(R Z7520 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4188,Z7701,(R (R Z165 u20 20) u36 36)⟩,⟨Z1274,Z5459,Z1274,Z1274⟩,⟨Z2345,Z6496,Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R (R Z7100 u10 10) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4552,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1500,Z6016,Z1500,Z1500⟩,⟨(R u49 Z2542 49),(R Z6635 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,(R (R Z7204 u82 82) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z704,Z4855,Z704,Z704⟩,⟨(R u100 Z1799 100),(R (R Z6144 u10 10) u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2855 u120 120),(R Z6755 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3738,(R Z7346 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R Z940 u20 20),Z5091,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2084 42),Z6280,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3128 63),(R Z6946 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z3990,(R Z7545 u88 88),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4051 u76 76),Z7578,(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),Z5189,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2150 42),(R Z6364 u88 88),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3198,(R Z7018 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z247,Z4320,Z7762,Z247⟩,⟨(R u26 (R Z1313 u10 10) 26),Z5662,(R u26 (R Z1313 u10 10) 26),(R u26 (R Z1313 u10 10) 26)⟩,⟨(R u102 Z2389 102),Z6556,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3320,(R Z7124 u10 10),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z517 15),(R Z4736 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u86 Z1546 86),Z6056,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R Z7233 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z742 79),(R Z4917 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R (R Z6178 u82 82) u88 88),Z1897,Z1897⟩,⟨(R u113 Z2946 113),Z6818,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3799,Z7479,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u76 76),Z7626,(R u1 Z41 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5257 u20 20),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2237,(R Z6395 u88 88),Z2237,Z2237⟩,⟨Z3220,(R (R Z7052 u10 10) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4428,(R Z7825 u104 104),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1392,Z5831,Z1392,Z1392⟩,⟨Z2476,Z6587,Z2476,Z2476⟩,⟨Z3392,(R (R Z7152 u10 10) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z590,Z4763,Z590,Z590⟩,⟨Z1644,Z6087,Z1644,Z1644⟩,⟨(R u113 Z2733 113),(R Z6702 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3642,(R (R Z7258 u82 82) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z759 15),(R Z4986 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1968 102),(R (R Z6207 u82 82) u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3030 63),Z6869,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3866,(R Z7506 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R Z7668 u104 104),(R u65 Z117 65)⟩,⟨Z1181,Z5432,Z1181,Z1181⟩,⟨Z2304,(R Z6440 u116 116),Z2304,Z2304⟩,⟨(R u63 Z3247 63),(R (R Z7087 u10 10) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z353,Z4498,Z353,Z353⟩,⟨Z1468,Z5991,Z1468,Z1468⟩,⟨(R u113 Z2528 113),Z6615,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R Z7169 u10 10),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),Z4808,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z6123 u10 10),Z1712,Z1712⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6727,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3689,(R Z7289 u82 82),Z3689,Z3689⟩⟩,⟨⟨(R Z810 u76 76),(R Z5053 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2022,Z6234,Z2022,Z2022⟩,⟨(R u124 Z3110 124),(R Z6906 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩,⟨Z3930,(R Z7525 u88 88),Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4204 u20 20),(R (R Z7715 u104 104) u116 116),(R u100 Z183 100)⟩,⟨(R Z1283 u90 90),Z5487,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,Z6512,Z2351,Z2351⟩,⟨Z3264,(R (R Z7104 u10 10) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z437 65),Z4632,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1506 26),Z6023,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2546 49),(R Z6640 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z713,Z4879,Z713,Z713⟩,⟨(R u100 Z1848 100),(R Z6151 u10 10),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u56 Z2873 56),(R Z6759 u82 82),(R u56 Z2873 56),(R u56 Z2873 56)⟩,⟨Z3749,(R Z7378 u104 104),Z3749,Z3749⟩⟩,⟨⟨Z950,Z5115,Z950,Z950⟩,⟨Z2122,Z6292,Z2122,Z2122⟩,⟨(R u127 Z3152 127),(R Z6954 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4002,(R (R (R Z7549 u88 88) u104 104) u116 116),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4055 u20 20) u76 76),Z7587,(R u65 Z25 65)⟩,⟨(R u86 Z1053 86),(R Z5214 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2189,(R Z6371 u88 88),Z2189,Z2189⟩,⟨Z3202,(R (R (R Z7039 u10 10) u82 82) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R Z269 u38 38),Z4346,Z7768,(R Z269 u38 38)⟩,⟨Z1355,Z5698,Z1355,Z1355⟩,⟨Z2401,Z6562,Z2401,Z2401⟩,⟨Z3327,(R (R Z7130 u10 10) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z531 15),(R Z4743 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6064,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6679 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,(R Z7238 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4926 u20 20) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1905 102),(R Z6184 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),Z6828,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3813,(R Z7493 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4104 u76 76),Z7633,(R u65 Z63 65)⟩,⟨Z1135,(R Z5264 u20 20),Z1135,Z1135⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3224,(R (R Z7061 u10 10) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z309 15),Z4448,(R Z7829 u104 104),(R u15 Z309 15)⟩,⟨(R u26 Z1397 26),Z5859,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2501 u104 104),(R Z6592 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3397,(R (R Z7156 u10 10) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z621 15),(R Z4771 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1655,(R Z6092 u116 116),Z1655,Z1655⟩,⟨(R u113 Z2744 113),(R Z6707 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R (R Z7273 u82 82) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z763 15),(R Z4998 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6212 u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6884 u10 10) u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,⟨Z3875,(R Z7510 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R Z7672 u104 104),(R u65 Z128 65)⟩,⟨(R u56 Z1202 56),Z5442,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2319,Z6458,Z2319,Z2319⟩,⟨(R u127 Z3251 127),(R (R Z7091 u10 10) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z366,Z4522,Z366,Z366⟩,⟨Z1479,(R Z6002 u104 104),Z1479,Z1479⟩,⟨(R u113 Z2532 113),(R Z6620 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R (R Z7174 u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z691,Z4834,Z691,Z691⟩,⟨Z1765,(R Z6131 u10 10),Z1765,Z1765⟩,⟨(R u63 (R u56 Z2814 56) 63),(R (R Z6731 u10 10) u82 82),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3708,(R Z7309 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5062 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),Z6250,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 (R Z3119 u116 116) 124),(R (R Z6910 u82 82) u104 104),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩,⟨(R Z3973 u76 76),(R Z7529 u88 88),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4212 u20 20),Z7726,(R u1 Z200 1)⟩,⟨(R u26 Z1289 26),Z5499,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2358,(R Z6524 u116 116),Z2358,Z2358⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7108 u10 10),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4648,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1513 26),(R Z6030 u10 10),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2550 49),(R Z6646 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3525,(R (R Z7213 u82 82) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z717,Z4893,Z717,Z717⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6156 u10 10),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u56 Z2878 56),(R Z6763 u82 82),(R u56 Z2878 56),(R u56 Z2878 56)⟩,⟨Z3760,(R Z7398 u88 88),Z3760,Z3760⟩⟩,⟨⟨Z961,Z5134,Z961,Z961⟩,⟨(R Z2131 u106 106),Z6307,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3163 127),(R Z6958 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4018,(R (R Z7558 u88 88) u116 116),Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4032,(R (R Z7564 u88 88) u116 116),(R u1 Z4 1)⟩,⟨Z1004,Z5147,Z1004,Z1004⟩,⟨(R u42 Z2138 42),(R Z6338 u116 116),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3177,Z6981,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z225 65),(R Z4239 u20 20),(R Z7749 u104 104),(R u65 Z225 65)⟩,⟨(R u26 Z1297 26),Z5639,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2372 u38 38),Z6539,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3294 127),(R Z7117 u10 10),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4694,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1530,Z6038,Z1530,Z1530⟩,⟨(R (R Z2593 u82 82) u116 116),Z6654,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3543,(R Z7222 u82 82),Z3543,Z3543⟩⟩,⟨⟨Z723,(R Z4906 u76 76),Z723,Z723⟩,⟨Z1871,(R Z6164 u10 10),Z1871,Z1871⟩,⟨Z2912,(R Z6801 u88 88),Z2912,Z2912⟩,⟨Z3765,(R Z7405 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4076 u76 76),(R Z7598 u104 104),(R u65 Z31 65)⟩,⟨(R u86 Z1110 86),(R Z5236 u20 20),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2209,(R Z6379 u88 88),Z2209,Z2209⟩,⟨Z3211,(R (R Z7044 u10 10) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z275,Z4356,Z7787,Z275⟩,⟨Z1366,Z5738,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6574 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,(R Z7135 u10 10),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z557 79),(R Z4751 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6075 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),Z6686,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,(R Z7247 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4936 u20 20) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1955 102),(R Z6194 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u42 Z2971 42),Z6847,(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3827,(R Z7499 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4121 u20 20),(R Z7645 u104 104),(R Z87 u82 82)⟩,⟨Z1168,(R Z5298 u20 20),Z1168,Z1168⟩,⟨(R u100 Z2273 100),Z6416,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3232 63),(R (R Z7075 u10 10) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4470,Z7839,(R u79 Z335 79)⟩,⟨(R u124 Z1429 124),(R Z5958 u10 10),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u49 Z2509 49),Z6600,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R Z7162 u10 10),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z646 79),(R Z4779 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6108 u10 10),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2764 56),Z6719,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3668,(R Z7278 u82 82),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z768 15),(R Z5030 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R Z6219 u82 82),Z1977,Z1977⟩,⟨(R u127 Z3061 127),(R (R Z6898 u10 10) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3880,(R Z7517 u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z146,Z4174,Z7692,Z146⟩,⟨(R u26 Z1242 26),Z5453,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2342,(R Z6482 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R Z7096 u10 10),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4538,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1496,Z6011,Z1496,Z1496⟩,⟨(R u113 Z2538 113),(R Z6631 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R Z7191 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R Z696 u10 10),Z4851,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u100 Z1796 100),(R Z6140 u10 10),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2849 127),(R (R Z6750 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,(R Z7325 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5072 u20 20),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u56 Z2050 56),(R Z6268 u104 104),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3124,(R Z6915 u82 82),Z3124,Z3124⟩,⟨Z3980,(R (R Z7539 u88 88) u104 104),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4048,(R Z7571 u104 104),(R u1 Z18 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5179,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u42 Z2144 42),(R Z6359 u88 88),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3195,(R Z6994 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z238 65),(R Z4251 u20 20),Z7755,(R u65 Z238 65)⟩,⟨(R u26 Z1306 26),Z5657,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u102 Z2383 102),Z6547,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3317,(R (R Z7121 u10 10) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4720,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u86 Z1540 86),(R Z6047 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2598 49),(R Z6664 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,(R Z7227 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z731 15),(R Z4913 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R Z6172 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6805 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3774,Z7412,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4080 u76 76),(R (R Z7615 u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5246 u20 20),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2217,(R (R Z6390 u88 88) u116 116),Z2217,Z2217⟩,⟨Z3216,(R (R Z7049 u10 10) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u86 Z287 86),Z4422,(R (R Z7820 u104 104) u116 116),(R u86 Z287 86)⟩,⟨Z1388,Z5749,Z1388,Z1388⟩,⟨Z2454,Z6582,Z2454,Z2454⟩,⟨Z3375,(R Z7144 u10 10),Z3375,Z3375⟩⟩,⟨⟨(R Z587 u10 10),Z4757,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1629,Z6082,Z1629,Z1629⟩,⟨(R u113 Z2727 113),Z6695,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R Z7253 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z755 79),(R Z4961 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1959 102),(R Z6203 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u124 Z3002 124),(R (R Z6866 u104 104) u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩,⟨Z3832,(R Z7503 u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,Z7651,(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),(R Z5306 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R (R Z7084 u10 10) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4490,(R Z7850 u116 116),(R u79 Z344 79)⟩,⟨Z1452,Z5980,Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6608,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,(R Z7166 u10 10),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z657 79),Z4801,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6118 u10 10),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6724 u104 104),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3684,(R (R Z7284 u82 82) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z792 79),(R Z5043 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,(R (R Z6224 u82 82) u116 116),Z2015,Z2015⟩,⟨(R u124 Z3101 124),(R (R Z6903 u82 82) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩,⟨Z3885,(R Z7521 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4194 u20 20),Z7708,(R u100 Z174 100)⟩,⟨Z1277,Z5460,Z1277,Z1277⟩,⟨Z2347,Z6500,Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R Z7101 u10 10),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z406,Z4626,Z406,Z406⟩,⟨(R u26 Z1501 26),(R Z6018 u116 116),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2543 49),(R Z6636 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3501,(R (R Z7205 u82 82) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z707,Z4858,Z707,Z707⟩,⟨(R u100 Z1800 100),(R Z6146 u10 10),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u56 Z2860 56),(R Z6756 u82 82),(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3739,(R Z7359 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z941 u20 20),Z5097,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2099,(R Z6282 u116 116),Z2099,Z2099⟩,⟨(R u63 Z3136 63),(R Z6947 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z3992,(R (R Z7546 u88 88) u104 104),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u76 76),(R Z7581 u104 104),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),(R Z5209 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2153 42),(R Z6366 u88 88),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3199,(R Z7020 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z249,Z4322,Z7765,Z249⟩,⟨(R u26 (R Z1314 u10 10) 26),Z5682,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨Z2390,(R Z6558 u116 116),Z2390,Z2390⟩,⟨Z3324,(R (R Z7125 u10 10) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z518 15),(R Z4738 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1549 u90 90),Z6060,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2632 113),Z6674,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3593,(R Z7234 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4922 u20 20) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R (R Z6179 u82 82) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2947 113),(R Z6822 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3800,(R Z7489 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4098 u76 76),Z7629,(R u1 Z42 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5260 u20 20),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2238,(R Z6396 u88 88),Z2238,Z2238⟩,⟨Z3221,(R (R Z7054 u10 10) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4438,(R Z7826 u104 104),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1393,Z5834,Z1393,Z1393⟩,⟨Z2477,Z6588,Z2477,Z2477⟩,⟨Z3393,(R (R Z7153 u10 10) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R Z591 u10 10),Z4764,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1645,Z6088,Z1645,Z1645⟩,⟨(R u113 Z2738 113),(R Z6703 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R Z7260 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z760 15),(R Z4987 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1969 102),(R (R Z6208 u82 82) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3031 63),Z6873,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3868,(R Z7507 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R Z7669 u104 104),(R u65 Z118 65)⟩,⟨Z1190,Z5437,Z1190,Z1190⟩,⟨Z2316,Z6450,Z2316,Z2316⟩,⟨(R u127 Z3248 127),(R (R (R Z7088 u10 10) u88 88) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z356,Z4500,Z356,Z356⟩,⟨Z1470,Z5995,Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6616,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,(R (R Z7170 u10 10) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z669,Z4809,Z669,Z669⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6126 u10 10),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6728 u116 116),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3690,(R (R Z7290 u82 82) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z811,(R Z5058 u20 20),Z811,Z811⟩,⟨(R Z2024 u104 104),Z6242,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z3113 124),(R Z6907 u82 82),(R u124 Z3113 124),(R u124 Z3113 124)⟩,⟨Z3943,(R Z7526 u88 88),Z3943,Z3943⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4206 u20 20),(R Z7716 u104 104),(R u100 Z186 100)⟩,⟨(R Z1285 u90 90),Z5494,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,Z6514,Z2352,Z2352⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7105 u10 10),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4634,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1507 26),Z6024,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2547 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,(R (R Z7210 u82 82) u88 88),Z3519,Z3519⟩⟩,⟨⟨Z714,Z4882,Z714,Z714⟩,⟨(R u100 Z1853 100),(R Z6152 u10 10),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2874 56),(R Z6760 u82 82),(R u56 Z2874 56),(R u56 Z2874 56)⟩,⟨Z3756,(R (R Z7380 u104 104) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z951,Z5116,Z951,Z951⟩,⟨Z2125,(R Z6294 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3153 127),(R Z6955 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4004,(R (R Z7550 u88 88) u104 104),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4056 u20 20) u76 76),Z7592,(R u65 Z26 65)⟩,⟨(R u86 Z1057 86),(R Z5216 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2191,(R Z6372 u88 88),Z2191,Z2191⟩,⟨Z3203,(R (R Z7040 u10 10) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4350,Z7770,(R (R Z270 u22 22) u38 38)⟩,⟨Z1356,Z5701,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6563,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3328,(R Z7131 u10 10),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z550 79),(R Z4745 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6067,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6680 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,(R (R Z7241 u82 82) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4929 u20 20) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),(R Z6186 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),(R Z6832 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3816,(R (R Z7494 u88 88) u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4106 u76 76),(R Z7636 u104 104),(R u65 Z65 65)⟩,⟨Z1142,(R Z5267 u20 20),Z1142,Z1142⟩,⟨(R u42 Z2243 42),Z6408,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3225,(R Z7062 u10 10),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z320 15),Z4454,(R (R Z7831 u104 104) u116 116),(R u15 Z320 15)⟩,⟨Z1400,Z5865,Z1400,Z1400⟩,⟨(R Z2502 u104 104),Z6594,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3399,(R (R Z7157 u10 10) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z622 15),(R Z4772 u20 20),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1656 u88 88),Z6095,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6708 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R (R Z7274 u82 82) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z764 15),(R Z5001 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6214 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6887 u10 10) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,⟨Z3876,(R Z7511 u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R Z7679 u116 116),(R u65 Z129 65)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5443,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2326,Z6460,Z2326,Z2326⟩,⟨(R u127 Z3252 127),(R (R (R Z7092 u10 10) u88 88) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z369,Z4524,Z369,Z369⟩,⟨Z1480,(R Z6003 u104 104),Z1480,Z1480⟩,⟨(R u113 Z2533 113),Z6623,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R Z7177 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z692 u10 10),Z4837,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1786 u36 36),(R Z6132 u10 10),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6738 u10 10),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3710,(R (R Z7313 u88 88) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5065 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6252,Z2029,Z2029⟩,⟨(R u124 Z3120 124),(R Z6911 u82 82),(R u124 Z3120 124),(R u124 Z3120 124)⟩,⟨(R Z3974 u76 76),(R Z7530 u88 88),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4234 u20 20),(R Z7727 u116 116),(R u1 Z201 1)⟩,⟨(R u26 Z1290 26),Z5502,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u42 Z2360 42),Z6527,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (R Z7111 u10 10) u104 104),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4674,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,(R Z6031 u10 10),Z1516,Z1516⟩,⟨(R u49 Z2551 49),(R Z6647 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,(R (R Z7214 u82 82) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z718,Z4894,Z718,Z718⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z6159 u10 10) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u56 Z2879 56),(R Z6793 u88 88),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3761,(R Z7399 u88 88),Z3761,Z3761⟩⟩,⟨⟨Z964,Z5137,Z964,Z964⟩,⟨(R Z2133 u106 106),Z6310,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3164 127),Z6959,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4020,(R Z7559 u88 88),Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4034,(R (R Z7565 u88 88) u116 116),(R u1 Z6 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5167,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u42 Z2139 42),(R Z6340 u116 116),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3182,(R Z6985 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z226 65),(R Z4240 u20 20),(R (R Z7751 u104 104) u116 116),(R u65 Z226 65)⟩,⟨(R u26 Z1299 26),Z5643,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u102 Z2376 102),(R Z6542 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7118 u10 10),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4696,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u86 Z1534 86),Z6040,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2594,Z6656,Z2594,Z2594⟩,⟨Z3547,(R Z7223 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z726 15),(R Z4908 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,(R Z6166 u10 10),Z1885,Z1885⟩,⟨(R u49 Z2926 49),(R Z6802 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3767,(R Z7406 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4077 u76 76),(R Z7612 u104 104),(R u65 Z32 65)⟩,⟨(R u86 Z1111 86),(R Z5239 u20 20),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2211,(R Z6382 u88 88),Z2211,Z2211⟩,⟨Z3212,(R (R (R Z7046 u10 10) u82 82) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u86 Z281 86),Z4365,(R Z7794 u116 116),(R u86 Z281 86)⟩,⟨Z1369,Z5739,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6575 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,(R Z7136 u10 10),Z3359,Z3359⟩⟩,⟨⟨(R Z562 u76 76),Z4753,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1606,(R Z6076 u104 104),Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6688,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R (R Z7250 u82 82) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z752 79),(R Z4954 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1956 102),(R Z6196 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u42 Z2982 42),(R Z6863 u104 104),(R u42 Z2982 42),(R u42 Z2982 42)⟩,⟨Z3829,(R Z7500 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z88,(R Z4122 u20 20),Z7647,Z88⟩,⟨Z1171,(R Z5299 u20 20),Z1171,Z1171⟩,⟨(R u124 Z2274 124),(R Z6422 u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3233 63),(R (R Z7079 u10 10) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4472,Z7845,(R u79 Z340 79)⟩,⟨(R u124 Z1438 124),(R Z5960 u10 10),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u49 Z2510 49),(R Z6602 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z7163 u10 10),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z647 79),(R Z4780 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6110 u10 10),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6720,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3670,(R Z7279 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z786 79),(R Z5031 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,(R Z6220 u82 82),Z1978,Z1978⟩,⟨(R u127 Z3062 127),(R Z6899 u10 10),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3881,(R Z7518 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z152,Z4176,Z7696,Z152⟩,⟨Z1261,Z5456,Z1261,Z1261⟩,⟨Z2343,(R Z6484 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R Z7097 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4540,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1497,Z6012,Z1497,Z1497⟩,⟨(R u113 Z2540 113),(R Z6632 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R Z7197 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R Z697 u10 10),Z4853,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1797 100),(R (R Z6142 u10 10) u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2850 127),(R Z6752 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,Z7332,Z3735,Z3735⟩⟩,⟨⟨Z917,Z5089,Z917,Z917⟩,⟨(R (R Z2052 u36 36) u38 38),Z6272,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3125 63),(R Z6916 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R Z3982 u20 20),(R Z7541 u88 88),(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4049 u76 76),Z7574,(R u65 Z19 65)⟩,⟨Z1023,Z5183,Z1023,Z1023⟩,⟨(R u42 Z2147 42),(R Z6362 u88 88),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3196,Z7000,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z239 65),(R Z4252 u20 20),Z7758,(R u65 Z239 65)⟩,⟨(R u26 (R Z1309 u10 10) 26),Z5658,(R u26 (R Z1309 u10 10) 26),(R u26 (R Z1309 u10 10) 26)⟩,⟨Z2384,Z6551,Z2384,Z2384⟩,⟨Z3318,(R Z7122 u10 10),Z3318,Z3318⟩⟩,⟨⟨Z512,(R Z4733 u76 76),Z512,Z512⟩,⟨(R u86 Z1541 86),Z6052,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2608 49),Z6667,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3575,(R (R Z7231 u82 82) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z734 15),(R Z4915 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),(R Z6174 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),Z6806,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3793,(R Z7437 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4089 u76 76),(R Z7616 u104 104),(R u1 Z38 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5247 u20 20),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2230,(R (R Z6391 u88 88) u116 116),Z2230,Z2230⟩,⟨Z3217,(R (R (R Z7050 u10 10) u82 82) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u102 Z288 102),Z4424,(R Z7823 u104 104),(R u102 Z288 102)⟩,⟨Z1389,Z5824,Z1389,Z1389⟩,⟨Z2465,Z6583,Z2465,Z2465⟩,⟨Z3378,(R (R Z7145 u10 10) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z588 u10 10),Z4760,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1630,Z6083,Z1630,Z1630⟩,⟨(R u113 Z2731 113),Z6696,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3639,(R Z7255 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z757 79),(R Z4962 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1960 102),(R Z6204 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6867 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3854,(R Z7504 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4138,(R Z7653 u104 104),(R u65 Z115 65)⟩,⟨(R Z1179 u88 88),(R Z5309 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,Z6436,Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R (R Z7085 u10 10) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4494,(R Z7852 u116 116),(R u79 Z346 79)⟩,⟨Z1464,Z5982,Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z6611,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R (R Z7167 u10 10) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z658 79),Z4802,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6120 u10 10),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2796 102),Z6725,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3686,(R Z7285 u82 82),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z793 79),(R Z5047 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,(R Z6228 u82 82),Z2016,Z2016⟩,⟨(R u124 Z3107 124),(R Z6904 u82 82),(R u124 Z3107 124),(R u124 Z3107 124)⟩,⟨Z3895,(R Z7522 u88 88),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4196 u20 20),(R Z7713 u104 104),(R u100 Z177 100)⟩,⟨Z1280,Z5463,Z1280,Z1280⟩,⟨Z2348,(R Z6506 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R Z7102 u10 10),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4628,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,(R Z6019 u116 116),Z1503,Z1503⟩,⟨(R u49 Z2544 49),(R Z6638 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R (R Z7206 u82 82) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z709,Z4877,Z709,Z709⟩,⟨Z1817,(R Z6148 u10 10),Z1817,Z1817⟩,⟨(R u56 Z2871 56),(R (R Z6757 u82 82) u104 104),(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3741,(R Z7363 u104 104),Z3741,Z3741⟩⟩,⟨⟨Z948,Z5098,Z948,Z948⟩,⟨Z2109,(R Z6284 u116 116),Z2109,Z2109⟩,⟨(R u63 Z3140 63),(R Z6949 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z3998,(R (R Z7547 u88 88) u104 104),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4053 u20 20) u76 76),Z7583,(R u65 Z23 65)⟩,⟨(R u86 Z1051 86),(R Z5210 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u42 (R Z2159 u10 10) 42),(R Z6367 u88 88),(R u42 (R Z2159 u10 10) 42),(R u42 (R Z2159 u10 10) 42)⟩,⟨Z3200,(R Z7021 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z258,Z4326,(R Z7766 u116 116),Z258⟩,⟨Z1341,Z5683,Z1341,Z1341⟩,⟨(R u102 Z2394 102),(R Z6559 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3325,(R Z7126 u10 10),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z519 15),(R Z4739 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6062,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6675,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R (R Z7235 u82 82) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4924 u20 20) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R (R Z6180 u82 82) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2952 113),(R Z6826 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3810,(R Z7490 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4100 u76 76),(R Z7630 u116 116),(R u1 Z45 1)⟩,⟨Z1129,(R Z5262 u20 20),Z1129,Z1129⟩,⟨Z2240,(R Z6398 u88 88),Z2240,Z2240⟩,⟨Z3222,(R Z7057 u10 10),Z3222,Z3222⟩⟩,⟨⟨Z300,Z4440,(R (R Z7827 u104 104) u116 116),Z300⟩,⟨Z1394,Z5853,Z1394,Z1394⟩,⟨Z2478,(R Z6590 u116 116),Z2478,Z2478⟩,⟨Z3394,(R (R Z7154 u10 10) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z618,Z4767,Z618,Z618⟩,⟨(R Z1653 u88 88),(R Z6090 u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2739 113),(R Z6704 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,(R Z7267 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z761 15),(R Z4991 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1970 102),(R Z6210 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3037 63),Z6877,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3873,(R Z7508 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R (R Z7670 u104 104) u116 116),(R u65 Z126 65)⟩,⟨(R u56 Z1191 56),Z5438,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2317,Z6452,Z2317,Z2317⟩,⟨(R u127 Z3249 127),(R (R Z7089 u10 10) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z359,Z4510,Z359,Z359⟩,⟨Z1471,Z5999,Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z6618 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R (R Z7171 u10 10) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z671,Z4812,Z671,Z671⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6128 u10 10),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2806,Z6729,Z2806,Z2806⟩,⟨Z3691,(R (R Z7291 u82 82) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5060 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),Z6244,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3116 124),(R Z6908 u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩,⟨Z3951,(R Z7527 u88 88),Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4208 u20 20),(R Z7717 u104 104),(R Z188 u76 76)⟩,⟨(R Z1286 u90 90),Z5495,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2354 42),Z6518,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3267 63),(R Z7106 u10 10),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4636,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z6026,Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R (R Z6643 u104 104) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,(R (R Z7211 u82 82) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z715,Z4889,Z715,Z715⟩,⟨(R u100 Z1859 100),(R Z6154 u10 10),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u56 Z2875 56),(R (R Z6761 u82 82) u116 116),(R u56 Z2875 56),(R u56 Z2875 56)⟩,⟨Z3758,(R Z7382 u104 104),Z3758,Z3758⟩⟩,⟨⟨Z952,Z5127,Z952,Z952⟩,⟨Z2128,(R Z6295 u88 88),Z2128,Z2128⟩,⟨(R u127 Z3154 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4006,(R (R Z7551 u88 88) u104 104),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4062 u76 76),(R Z7594 u116 116),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),(R Z5217 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2197,(R (R Z6374 u88 88) u104 104),Z2197,Z2197⟩,⟨Z3208,(R (R Z7041 u10 10) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4353,(R Z7776 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1357,Z5704,Z1357,Z1357⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6564,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,(R Z7132 u10 10),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z551 79),(R Z4746 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6068,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2645 u116 116),Z6682,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3616,(R Z7243 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4931 u20 20) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1907 102),(R Z6188 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2958 113),Z6835,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3817,(R Z7495 u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4108 u76 76),Z7639,(R u65 Z66 65)⟩,⟨Z1153,(R Z5287 u20 20),Z1153,Z1153⟩,⟨(R u42 Z2246 42),Z6410,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3227,(R Z7067 u10 10),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z328 79),Z4456,(R Z7832 u104 104),(R u79 Z328 79)⟩,⟨(R u26 Z1406 26),(R Z5883 u10 10),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2503,Z6595,Z2503,Z2503⟩,⟨Z3432,(R Z7158 u10 10),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z630 15),(R Z4773 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1657 u88 88),Z6096,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2750,(R Z6713 u10 10),Z2750,Z2750⟩,⟨Z3661,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z765 15),(R Z5006 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6215 u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6891 u10 10),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,⟨Z3877,(R Z7512 u88 88),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,Z7684,(R u65 Z130 65)⟩,⟨Z1235,Z5448,Z1235,Z1235⟩,⟨Z2327,(R Z6468 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3253 127),(R (R Z7093 u10 10) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z372,Z4532,Z372,Z372⟩,⟨Z1490,(R Z6004 u104 104),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6624,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R (R Z7181 u82 82) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z693 u10 10),Z4838,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1787 u36 36),(R Z6135 u10 10),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2826 63),(R Z6742 u10 10),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3716,(R Z7315 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5067 u20 20),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u56 Z2038 56),Z6256,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z6912 u82 82),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩,⟨(R Z3975 u76 76),(R (R Z7532 u88 88) u104 104),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4235 u20 20),Z7729,(R u1 Z211 1)⟩,⟨(R u26 Z1292 26),Z5505,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u42 Z2361 42),Z6535,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3274 63),(R Z7112 u10 10),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4678,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1519 26),(R Z6034 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2572 113),(R Z6648 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3538,(R Z7215 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z719,Z4897,Z719,Z719⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z6160 u10 10) u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u56 Z2880 56),(R Z6794 u88 88),(R u56 Z2880 56),(R u56 Z2880 56)⟩,⟨Z3762,(R Z7400 u88 88),Z3762,Z3762⟩⟩,⟨⟨Z966,Z5140,Z966,Z966⟩,⟨(R Z2134 u106 106),Z6314,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3165 127),Z6960,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4026,(R Z7560 u88 88),Z4026,Z4026⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4036,(R Z7566 u88 88),(R u1 Z7 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5168,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u42 Z2141 42),(R Z6350 u88 88),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3185,Z6988,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z232 65),(R Z4249 u20 20),(R Z7752 u104 104),(R u65 Z232 65)⟩,⟨(R u26 Z1301 26),Z5646,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2378,(R Z6543 u104 104),Z2378,Z2378⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7119 u10 10),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4706,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u86 Z1535 86),Z6042,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2596 49),Z6660,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3553,(R (R Z7224 u82 82) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z727 15),(R Z4909 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R Z6168 u10 10),Z1886,Z1886⟩,⟨(R u49 Z2927 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3769,(R Z7407 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4078 u76 76),(R Z7613 u104 104),(R u65 Z34 65)⟩,⟨(R u86 Z1112 86),(R Z5241 u20 20),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2212,(R Z6383 u88 88),Z2212,Z2212⟩,⟨Z3214,(R (R Z7047 u10 10) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u102 Z282 102),Z4366,(R Z7798 u104 104),(R u102 Z282 102)⟩,⟨Z1375,Z5743,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6576 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3372,(R (R Z7138 u10 10) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z585,Z4755,Z585,Z585⟩,⟨Z1627,Z6079,Z1627,Z1627⟩,⟨(R u49 Z2718 49),(R Z6691 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3632,(R Z7251 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z753 79),(R Z4955 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1957 102),(R Z6199 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R Z6864 u104 104),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,⟨Z3830,(R Z7501 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4123 u20 20),(R Z7649 u116 116),(R u1 Z91 1)⟩,⟨Z1174,(R Z5302 u20 20),Z1174,Z1174⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z6423 u104 104),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u63 Z3235 63),(R (R Z7082 u10 10) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4482,(R Z7846 u116 116),(R u79 Z341 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5970,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6603 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R (R Z7164 u10 10) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z648 79),(R Z4783 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6114 u10 10) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2787 102),Z6721,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3680,(R Z7282 u82 82),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z787 79),(R Z5032 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2001,(R (R Z6222 u82 82) u116 116),Z2001,Z2001⟩,⟨(R u127 Z3063 127),(R Z6900 u10 10),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3882,(R (R Z7519 u88 88) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4186,(R Z7698 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨Z1273,Z5458,Z1273,Z1273⟩,⟨Z2344,Z6494,Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R Z7098 u10 10),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4550,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1499,Z6015,Z1499,Z1499⟩,⟨Z2541,(R Z6634 u104 104),Z2541,Z2541⟩,⟨Z3498,(R (R Z7203 u82 82) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z703,Z4854,Z703,Z703⟩,⟨(R u100 Z1798 100),(R (R Z6143 u10 10) u104 104),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2852 127),(R Z6754 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3737,(R Z7336 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z936,Z5090,Z936,Z936⟩,⟨Z2083,Z6276,Z2083,Z2083⟩,⟨(R u63 Z3127 63),(R Z6925 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z3984 u20 20),(R Z7544 u88 88),(R Z3984 u20 20),(R Z3984 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4050 u76 76),Z7577,(R u65 Z20 65)⟩,⟨Z1038,Z5186,Z1038,Z1038⟩,⟨(R u42 Z2148 42),(R Z6363 u88 88),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3197,(R Z7017 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z244,Z4318,Z7759,Z244⟩,⟨(R u26 (R Z1311 u10 10) 26),Z5659,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u102 Z2388 102),Z6555,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3319,(R Z7123 u10 10),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4734 u20 20) u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1542,Z6054,Z1542,Z1542⟩,⟨(R u49 Z2609 49),Z6668,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3589,(R Z7232 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z741 15),(R Z4916 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R Z6176 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),(R Z6811 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3794,(R Z7469 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4091 u76 76),(R Z7617 u104 104),(R u1 Z39 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5254 u20 20),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2236,(R Z6394 u88 88),Z2236,Z2236⟩,⟨Z3218,(R (R Z7051 u10 10) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4426,(R (R Z7824 u104 104) u116 116),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1390,Z5828,Z1390,Z1390⟩,⟨Z2475,Z6584,Z2475,Z2475⟩,⟨Z3380,(R Z7146 u10 10),Z3380,Z3380⟩⟩,⟨⟨(R Z589 u10 10),Z4762,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1631,Z6084,Z1631,Z1631⟩,⟨(R u113 Z2732 113),Z6700,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3641,(R Z7256 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z758,(R Z4965 u76 76),Z758,Z758⟩,⟨(R u102 Z1967 102),(R (R Z6206 u82 82) u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3018,(R Z6868 u104 104),Z3018,Z3018⟩,⟨Z3861,(R (R Z7505 u88 88) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R Z7667 u104 104),(R u65 Z116 65)⟩,⟨(R Z1180 u88 88),Z5431,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2303,(R Z6438 u116 116),Z2303,Z2303⟩,⟨(R u63 Z3241 63),(R (R Z7086 u10 10) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z349,Z4496,Z349,Z349⟩,⟨Z1465,Z5984,Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z6612,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R Z7168 u10 10),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z659 79),Z4807,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6122 u10 10),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2797 86),Z6726,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3688,(R Z7286 u82 82),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z794 79),(R Z5050 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2019,(R Z6230 u82 82),Z2019,Z2019⟩,⟨(R u124 Z3109 124),(R Z6905 u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩,⟨(R Z3907 u20 20),(R (R Z7524 u88 88) u104 104),(R Z3907 u20 20),(R Z3907 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4202 u20 20),(R Z7714 u104 104),(R u100 Z180 100)⟩,⟨(R Z1282 u90 90),Z5484,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2349 42),Z6510,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3263 127),(R Z7103 u10 10),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4630,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,(R Z6020 u116 116),Z1504,Z1504⟩,⟨(R u49 Z2545 49),(R Z6639 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R (R Z7207 u82 82) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z710,Z4878,Z710,Z710⟩,⟨(R u100 Z1846 100),(R Z6150 u10 10),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u56 Z2872 56),(R Z6758 u82 82),(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3746,(R Z7377 u104 104),Z3746,Z3746⟩⟩,⟨⟨Z949,Z5101,Z949,Z949⟩,⟨Z2121,Z6288,Z2121,Z2121⟩,⟨(R u127 Z3151 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4000,(R (R Z7548 u88 88) u104 104),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4054 u20 20) u76 76),Z7584,(R u65 Z24 65)⟩,⟨(R u86 Z1052 86),(R Z5211 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u42 (R Z2162 u10 10) 42),(R Z6370 u88 88),(R u42 (R Z2162 u10 10) 42),(R u42 (R Z2162 u10 10) 42)⟩,⟨Z3201,(R Z7034 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z268 u22 22),Z4328,(R Z7767 u116 116),(R Z268 u22 22)⟩,⟨Z1343,Z5694,Z1343,Z1343⟩,⟨(R Z2397 u106 106),(R Z6560 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3326,(R Z7127 u10 10),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z524 15),(R Z4740 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6063,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6676,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,(R Z7237 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4925 u20 20) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),(R Z6182 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2953 113),Z6827,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3811,(R Z7491 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4102 u76 76),(R Z7631 u116 116),(R u65 Z62 65)⟩,⟨Z1130,(R Z5263 u20 20),Z1130,Z1130⟩,⟨Z2241,(R Z6399 u88 88),Z2241,Z2241⟩,⟨Z3223,(R Z7058 u10 10),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z308 15),Z4446,(R Z7828 u104 104),(R u15 Z308 15)⟩,⟨(R u26 Z1395 26),Z5856,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2479,(R Z6591 u116 116),Z2479,Z2479⟩,⟨Z3395,(R (R (R Z7155 u10 10) u104 104) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z619 15),(R Z4769 u20 20),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1654 u88 88),(R Z6091 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2743 113),(R Z6706 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R (R Z7272 u82 82) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z762 15),(R Z4994 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6211 u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6881 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨Z3874,(R (R Z7509 u88 88) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R Z7671 u104 104),(R u65 Z127 65)⟩,⟨(R u56 Z1192 56),Z5439,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2318,Z6454,Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R (R Z7090 u10 10) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z365,Z4512,Z365,Z365⟩,⟨Z1478,Z6000,Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z6619 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,(R Z7172 u10 10),Z3464,Z3464⟩⟩,⟨⟨Z679,Z4827,Z679,Z679⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6130 u10 10),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6730,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3703,(R Z7308 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5061 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z6248,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z6909 u82 82),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩,⟨Z3955,(R (R Z7528 u88 88) u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z194,(R Z4210 u20 20),(R Z7724 u116 116),Z194⟩,⟨Z1287,Z5498,Z1287,Z1287⟩,⟨(R u42 Z2355 42),Z6520,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3268 63),(R Z7107 u10 10),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4646,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1512 26),Z6028,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2549 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z716,Z4890,Z716,Z716⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6155 u10 10),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u56 Z2876 56),(R Z6762 u82 82),(R u56 Z2876 56),(R u56 Z2876 56)⟩,⟨Z3759,Z7388,Z3759,Z3759⟩⟩,⟨⟨Z960,Z5132,Z960,Z960⟩,⟨(R Z2130 u106 106),Z6302,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3162 127),(R Z6957 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4008,(R Z7555 u88 88),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4064 u76 76),Z7595,(R u65 Z28 65)⟩,⟨Z1063,(R Z5218 u20 20),Z1063,Z1063⟩,⟨Z2198,(R (R Z6375 u88 88) u104 104),Z2198,Z2198⟩,⟨Z3209,(R (R Z7042 u10 10) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4354,(R Z7777 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1361,Z5727,Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6566,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,(R Z7133 u10 10),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z555 79),(R Z4747 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6072,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),Z6683,(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3617,(R Z7244 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4932 u20 20) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,(R Z6190 u82 82),Z1917,Z1917⟩,⟨Z2961,Z6842,Z2961,Z2961⟩,⟨Z3823,(R Z7496 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4118 u76 76),(R Z7640 u116 116),(R u65 Z68 65)⟩,⟨Z1154,(R Z5288 u20 20),Z1154,Z1154⟩,⟨Z2249,Z6412,Z2249,Z2249⟩,⟨Z3228,(R (R Z7068 u10 10) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z331 79),Z4466,Z7833,(R u79 Z331 79)⟩,⟨Z1425,Z5955,Z1425,Z1425⟩,⟨(R Z2504 u104 104),Z6596,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3434,(R Z7159 u10 10),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z634 15),(R Z4776 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1659,(R (R Z6102 u10 10) u82 82),Z1659,Z1659⟩,⟨Z2753,(R Z6714 u82 82),Z2753,Z2753⟩,⟨Z3663,(R (R Z7276 u82 82) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z766 15),(R Z5008 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1975 102),(R Z6216 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3056 127),(R (R Z6894 u10 10) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3878,(R (R Z7515 u88 88) u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z139,Z4170,(R Z7685 u116 116),Z139⟩,⟨(R u26 Z1236 26),Z5449,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨(R u127 Z3254 127),(R (R Z7094 u10 10) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z377,Z4534,Z377,Z377⟩,⟨Z1494,Z6008,Z1494,Z1494⟩,⟨(R u113 Z2535 113),Z6628,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3489,(R (R Z7185 u82 82) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z694 u10 10),Z4845,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1788 u36 36),(R Z6136 u10 10),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2846 127),(R (R Z6745 u10 10) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,(R Z7318 u88 88),Z3718,Z3718⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5068 u20 20),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,Z6260,Z2039,Z2039⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z6913 u82 82),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩,⟨(R Z3976 u76 76),(R Z7534 u88 88),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4237 u20 20),(R Z7730 u116 116),(R u1 Z213 1)⟩,⟨(R u26 Z1293 26),Z5594,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2364,Z6536,Z2364,Z2364⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7115 u10 10) u116 116),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z455,Z4680,Z455,Z455⟩,⟨(R u86 Z1528 86),(R Z6035 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2573 113),(R Z6651 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3540,(R Z7216 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z721,Z4900,Z721,Z721⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6162 u10 10),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u56 Z2883 56),(R Z6795 u88 88),(R u56 Z2883 56),(R u56 Z2883 56)⟩,⟨Z3763,(R Z7401 u88 88),Z3763,Z3763⟩⟩,⟨⟨Z967,Z5142,Z967,Z967⟩,⟨Z2135,(R Z6322 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3166 127),Z6961,(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4028,(R (R Z7561 u88 88) u116 116),Z4028,Z4028⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29864 ok29864)
