import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32065 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 120952453791804) (lf 57349)) (node (lf 15906218155) (lf 138548935098396) (lf 15906218155) (lf 15906218155)) (node (lf 133605092909203) (lf 74773166751752) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 882780298319200264) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 810737553593761820) (lf 11476787339) (lf 11476787339)) (node (lf 134152768102578) (lf 7600869301964008489006) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003407855819) (lf 1004413778718703654) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 1062950674377408524) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147990677) (lf 1080969474624847936) (lf 12147990677) (lf 12147990677)) (node (lf 11806492703664705601592) (lf 12482936890) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 129757338239036) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 891794095985967124) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 109960827043856) (lf 4362346525) (lf 4362346525)) (node (lf 110514274869385) (lf 1135017065582624840) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1062970465587028060) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 828760191998033970) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3408241) (lf 945863679793578052) (lf 1335435)) (node (lf 131403384938639) (lf 810742496564248620) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076869) (lf 122607894986764) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 7748524298456525225992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239495) (lf 864785697394393132) (lf 3154239495) (lf 3154239495)) (node (lf 8120639541) (lf 837768492375031860) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 990885382885965866) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 115454627168268) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 14631067738) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 900825484228100160) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1062972120760156228) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 8560054953404329705510) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 7084324429206577840156) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 138552827412566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 74772696367112) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260741) (lf 1098976173398622258) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 1062958370959065158) (lf 10000343173)) (node (lf 131954281644176) (lf 8265006130714777223212) (lf 131954281644176) (lf 131954281644176)) (node (lf 103367511432038939215151126) (lf 129749620613132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 8707854069482969071624) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224988445433233416) (lf 1135001675037114412) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 137451504287914) (lf 113261777895476) (lf 137451504287914) (lf 137451504287914)) (node (lf 138553297944732) (lf 1044957721042681906) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056891) (lf 8560036929110215540756) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 1008926176385433690) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834057990151) (lf 105561170018368) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 1098969576328626214) (lf 3293461) (lf 3293461))) (node (node (lf 860217) (lf 8855247889082935050268) (lf 860217) (lf 860217)) (node (lf 16040714439) (lf 981902372551442516) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 6789149491433807593480) (lf 16175194343) (lf 16175194343)) (node (lf 3359055) (lf 8117450199120411656248) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 878287698908119056) (lf 1099005860212703320) (lf 13356032135)) (node (lf 7852171315) (lf 11543707692) (lf 7852171315) (lf 7852171315)) (node (lf 66526963769417) (lf 1004418175557320724) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 828755793682972684) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013756563) (lf 900827140340645946) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 8855446060660679245876) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101304993) (lf 1062972119954849848) (lf 15101304993) (lf 15101304993)) (node (lf 2056439) (lf 9002839851673342902292) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 94567664025616) (lf 270359) (lf 270359)) (node (lf 8486466154191170060422) (lf 7896134315027861192776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1044957723190165586) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424553) (lf 8560118005998136262698) (lf 3424553) (lf 3424553))) (node (node (lf 8633913991695816810658) (lf 8855301932278463594524) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131955221397648) (lf 122604673400840) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657395039200723048) (lf 8707628889501600137224) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3277145) (lf 891820483057057852) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155655) (lf 3260771) (lf 1044956066809086012) (lf 155655)) (node (lf 11142112669538808283150) (lf 1008892084881096732) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 1044909887320743944) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896947) (lf 74772696760328) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 10940022812) (lf 13624500363) (lf 13624500363)) (node (lf 12416606375) (lf 105564793733166) (lf 12416606375) (lf 12416606375)) (node (lf 8191345281055680184474) (lf 1004423674323501094) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 127550328635404) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659603) (lf 13423370312) (lf 5838659603) (lf 5838659603)) (node (lf 12953526433) (lf 131953878499386) (lf 12953526433) (lf 12953526433)) (node (lf 1925283) (lf 1004411581708681284) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 9002920916466635718676) (lf 17248952545) (lf 17248952545))) (node (node (lf 6510092321) (lf 9664364560) (lf 6510092321) (lf 6510092321)) (node (lf 15638012101) (lf 13825409102) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 1062977070374420584) (lf 15772246187) (lf 15772246187)) (node (lf 3277117) (lf 9002839868166017318962) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 990899676335767620) (lf 7158066364012550996100)) (node (lf 16174669997) (lf 7084387488397454164012) (lf 16174669997) (lf 16174669997)) (node (lf 48933972254741) (lf 122608700391436) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306159669) (lf 8707754990291166740488) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745239183) (lf 11544059948) (lf 11745239183) (lf 11745239183)) (node (lf 1581241) (lf 7379562419573154644020) (lf 1581241) (lf 1581241)) (node (lf 12839366271999406669852) (lf 1062972119015325738) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245789) (lf 127550328864780) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 15033983072) (lf 6107389979) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 9298059838636526469184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443580645) (lf 1004413780866187334) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 9002812839971183280166) (lf 3244301) (lf 3244301))) (node (node (lf 1315106070263595012) (lf 8043555121041219354652) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 981897982089117834) (lf 131956428636256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9298240007368016167084) (lf 1098953083653816328) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211591) (lf 882806686598266936) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3375485) (lf 9003056051943247773766) (lf 1105927)) (node (lf 1378164161628233746) (lf 900814489111822380) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 122060220809414) (lf 765693306889125908) (lf 122060220809414) (lf 122060220809414)) (node (lf 138554908754100) (lf 765693303332175884) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1187983) (lf 864790095440904244) (lf 1187983) (lf 1187983)) (node (lf 35738222026805) (lf 131953475846196) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 122607895019576) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 9002776801278559600660) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 1135030264486920288) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 9298167925027583557696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 122609103208522) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 945847187119161382) (lf 3391773) (lf 3391773))) (node (node (lf 32438747504683) (lf 102265050841116) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190345) (lf 1008926169741606996) (lf 15101190345) (lf 15101190345)) (node (lf 16040943791) (lf 747672310840082440) (lf 16040943791) (lf 16040943791)) (node (lf 3195219) (lf 891813887195267128) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4899086345) (lf 864780748316999696) (lf 4899086345) (lf 4899086345)) (node (lf 3825639445) (lf 1008900880974118956) (lf 3825639445) (lf 3825639445)) (node (lf 12691900403601495457864) (lf 1004423673115541524) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66527500640313) (lf 93464394285068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 29139004465171) (lf 981886984287633466) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538661785629) (lf 105565599039546) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 122608700391484) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 945837291111677972) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 7084360451406527102992) (lf 778267) (lf 778267)) (node (lf 57729259987013) (lf 1008916274136907848) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 1099000918718709842) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162411) (lf 990885382684377130) (lf 3162411) (lf 3162411))) (node (node (lf 1417261) (lf 900805693018800156) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1004403881100640264) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 8560090965708674318344) (lf 16175194349) (lf 16175194349)) (node (lf 3440987) (lf 1044942872669356092) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1099005860212703292) (lf 1204357)) (node (lf 11745452175) (lf 9298167905236374257692) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610195) (lf 1098953083654496264) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 1098953083654209544) (lf 16846332147) (lf 16846332147))) (node (node (lf 80999653353768227677749252) (lf 107212853379100) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12349489318) (lf 11677630510) (lf 12349489318) (lf 12349489318)) (node (lf 1810525) (lf 1004400584847409194) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 945863679390810124) (lf 2072701) (lf 2072701))) (node (node (lf 12416458901) (lf 981894683016511560) (lf 12416458901) (lf 12416458901)) (node (lf 565315) (lf 7896134307331279798330) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1004418178778546244) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 990873288056700948) (lf 3162371) (lf 3162371))) (node (node (lf 15100813469) (lf 138548129792016) (lf 15100813469) (lf 15100813469)) (node (lf 1044945627757707400) (lf 15033172052) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930661) (lf 666607512983797768) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 1044932977064640562) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73733) (lf 3277173) (lf 8560280149878373056580) (lf 73733)) (node (lf 12953428113) (lf 8043618180232095678508) (lf 12953428113) (lf 12953428113)) (node (lf 64327672045589) (lf 115455096930316) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306045013) (lf 8707773004689676255240) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222791) (lf 94568939421740) (lf 11745222791) (lf 11745222791)) (node (lf 67624059232299) (lf 8855301945472603127860) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218715) (lf 882803389875388466) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 1098999263142838284) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 1597560) (lf 14698127515) (lf 14698127515)) (node (lf 125357748953282) (lf 119859653066816) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443547845) (lf 122608834773062) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 8560118003799113007142) (lf 3375377) (lf 3375377))) (node (node (lf 15503581351) (lf 6641611578635998052380) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 138554572243056) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366828) (lf 666607515668217864) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3424585) (lf 990893079265771576) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764852231) (lf 3539325) (lf 1044950569250914386) (lf 4764852231)) (node (lf 16308936883) (lf 900814491527741484) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603593) (lf 122605479100436) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 81369766199308) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (node (lf 33539064504365) (lf 927840487338524724) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 909828286174543928) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 8560090972305744085012) (lf 974943) (lf 974943))) (node (node (lf 121506840682645) (lf 6641530507245635469328) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 13422461000) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 1044957722653294666) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 1098969576328855590) (lf 3359007) (lf 3359007))) (node (node (lf 102816082665643) (lf 837755300651417628) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101190289) (lf 123153356161108) (lf 15101190289) (lf 15101190289)) (node (lf 8855513644349823500462) (lf 9002758780282980319240) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342675) (lf 9002956965054864048184) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9731907717) (lf 107212048072720) (lf 9731907717) (lf 9731907717)) (node (lf 64325524299797) (lf 963864886311043116) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 1062972117538930708) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643491687329514818043960) (lf 97860561813516) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182981059645553156114) (lf 1135009371618508858) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 95509714830349899919687724) (lf 8265006138411358617658) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13060808272824844976194) (lf 122609640030268) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067569) (lf 1062930883168141332) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 9297969740255699828752) (lf 1319067) (lf 1319067)) (node (lf 57729259986953) (lf 8043744296414825070664) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 127558314950744) (lf 1925227) (lf 1925227)) (node (lf 3375405) (lf 882798991359115306) (lf 3375405) (lf 3375405))) (node (node (lf 33538124898317) (lf 9298059818845317169180) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026216531) (lf 882780300131205128) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175177961) (lf 7305739390291907379208) (lf 16175177961) (lf 16175177961)) (node (lf 3244381) (lf 1044943972181000252) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 8707755023276515573828) (lf 1204359)) (node (lf 16040452239) (lf 6862999537914772619308) (lf 16040452239) (lf 16040452239)) (node (lf 51132995624981) (lf 122606686879756) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997286160605188) (lf 1134996726765027356) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16510238886) (lf 8265069182209072152622) (lf 16510238886) (lf 16510238886)) (node (lf 68725718605909) (lf 1004410480452206634) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 1098986069003108364) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10738630792) (lf 1335380) (lf 10738630792) (lf 10738630792)) (node (lf 1614019) (lf 9298167921729048674362) (lf 1614019) (lf 1614019)) (node (lf 860261) (lf 1004423676336767044) (lf 860261) (lf 860261)) (node (lf 3252619) (lf 9003001981259928535060) (lf 3252619) (lf 3252619))) (node (node (lf 12953329809) (lf 79172890951696) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 119861129461846) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788191944845590572) (lf 74770817318920) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3547567) (lf 9002893911361545863218) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 9003074065242245660740) (lf 4630618117)) (node (lf 105564794618000) (lf 7379562415175108132908) (lf 105564794618000) (lf 105564794618000)) (node (lf 1761367) (lf 120952655151116) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582258228) (lf 1044909887320686600) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1187857) (lf 981891932693938220) (lf 1187857) (lf 1187857)) (node (lf 138001260109995) (lf 7896107282434980642868) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553499295962) (lf 1004418177570586674) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153060609606975708) (lf 6789149498030877360148) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1044957722384859206) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 91265371176998) (lf 3490065) (lf 3490065))) (node (node (lf 860199) (lf 7379508363183486566428) (lf 860199) (lf 860199)) (node (lf 12322920488879339913230) (lf 113257751412814) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 8559955857719852957704) (lf 7584211023) (lf 7584211023)) (node (lf 3244363) (lf 7305793459875714990136) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 9003074072938827055186) (lf 11208302727)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 1004411578487455764) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023667) (lf 91263491948556) (lf 2023667) (lf 2023667))) (node (node (lf 5570453523) (lf 1080962877555081268) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860077) (lf 1008905279020630068) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095537184) (lf 122607895248952) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105595) (lf 828743701202665492) (lf 2105595) (lf 2105595))) (node (node (lf 120957017759898) (lf 8264843985735028801552) (lf 120957017759898) (lf 120957017759898)) (node (lf 118211393151111) (lf 131954818023496) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121098345) (lf 115455096979538) (lf 8121098345) (lf 8121098345)) (node (lf 3227941) (lf 9002812842170206535722) (lf 3227941) (lf 3227941))) (node (node (lf 129205167038635) (lf 7600923335263932383260) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174882961) (lf 8265123247394833252438) (lf 16174882961) (lf 16174882961)) (node (lf 13577380161132323242088) (lf 7305676339897124077576) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424599) (lf 1098979471933505592) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 107212048367632) (lf 1138699) (lf 1138699)) (node (lf 134702591025331) (lf 1080958476622889004) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439131) (lf 122606687060006) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615723) (lf 945857082320945164) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312403) (lf 13087801408) (lf 10537312403) (lf 10537312403)) (node (lf 516143) (lf 109963645616186) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 122610311200828) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 882786896731209748) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826971) (lf 105562780467216) (lf 1826971) (lf 1826971)) (node (lf 57730333745161) (lf 8265123239698251857992) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 134148203995224) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 8707755008982864412714) (lf 3522863) (lf 3522863))) (node (node (lf 7315365933) (lf 119857237147676) (lf 7315365933) (lf 7315365933)) (node (lf 102157552558725185994768402) (lf 909801897895477256) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952553) (lf 8117396129536604045320) (lf 17248952553) (lf 17248952553)) (node (lf 3375457) (lf 990907372917112892) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 127550328864828) (lf 90117)) (node (lf 15839109290) (lf 7896134290838605381660) (lf 15839109290) (lf 15839109290)) (node (lf 1089990970954113218) (lf 122604674023432) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255348851) (lf 891787497708158984) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624270987) (lf 878300893853155356) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296319124) (lf 8264952088618760306734) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 120410684874907) (lf 1004418176765280294) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 1098979471933243404) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147925125) (lf 105564055994432) (lf 12147925125) (lf 12147925125)) (node (lf 96718788228421268288241696) (lf 117660227125306) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 134148203995196) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 8560181044298291658772) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 7896107262643771342864) (lf 6509830173) (lf 6509830173)) (node (lf 15638012103) (lf 13825114190) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 1098999263142862940) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 7748461271151486107698) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3441009) (lf 8117513256112264724548) (lf 1597579)) (node (lf 1071952929991475342) (lf 8043591158634331406380) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672078421) (lf 6375833612) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 891787498916200456) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 900814494413422636) (lf 5301985295) (lf 5301985295)) (node (lf 8120705081) (lf 8264979113515059462196) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 1004423674591936554) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852565098911132447113276) (lf 990907372917112844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946378259) (lf 14631329882) (lf 1946378259) (lf 1946378259)) (node (lf 55531042054213) (lf 7896107289032050409536) (lf 55531042054213) (lf 55531042054213)) (node (lf 958565) (lf 1098986069003329604) (lf 958565) (lf 958565)) (node (lf 3408135) (lf 801731997163995174) (lf 3408135) (lf 3408135))) (node (node (lf 1466531) (lf 7379472334386467536924) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 123159932829786) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091565) (lf 990866690986311688) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293509) (lf 9003001997752602951730) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 1098987168514900038) (lf 13221568645)) (node (lf 1466419) (lf 864785694508711980) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 134148203995148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 8707908112678497615880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224996691971784716) (lf 11678277678) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 137451504287898) (lf 12080283700) (lf 137451504287898) (lf 137451504287898)) (node (lf 138553499295900) (lf 1062947375842844722) (lf 138553499295900) (lf 138553499295900)) (node (lf 1056887) (lf 9002758786880050085908) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 1080983770423492698) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687883271) (lf 1135012667535818816) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257831) (lf 945866978798223434) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 882796792335859750) (lf 3326229) (lf 3326229))) (node (node (lf 860169) (lf 9297969746852769595420) (lf 860169) (lf 860169)) (node (lf 13893165199) (lf 1008923970718318676) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 747672308961034248) (lf 16175194319) (lf 16175194319)) (node (lf 3440975) (lf 8560172056890246201400) (lf 3440975) (lf 3440975)))) (node (node (node (lf 891803995215036551) (lf 774708755769425936) (lf 1099008059235991640) (lf 891803995215036551)) (node (lf 64324987412501) (lf 138550008840236) (lf 64324987412501) (lf 64324987412501)) (node (lf 103972048137830297584173128) (lf 81370236518420) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528306077753) (lf 93462515236876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 12483584058) (lf 14161240211) (lf 14161240211)) (node (lf 35738221912093) (lf 9298167918430513791028) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 1098979471933562936) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 882786895388966932) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 8264916043329066860560) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 8265069196502723313736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 1062964968028889170) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457321) (lf 8707691958588081111082) (lf 3457321) (lf 3457321))) (node (node (lf 8633859947400709554314) (lf 864776898415689756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131956429406352) (lf 666607518017028104) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200706664) (lf 6789203534629336137736) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293529) (lf 945863679390810172) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309923) (lf 1062970465587003452) (lf 9518817189505810874372)) (node (lf 11142328850567594852366) (lf 85769960718364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 1044957718224109576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 990866690986704904) (lf 8255332403) (lf 8255332403))) (node (node (lf 909820593553129611) (lf 13087506460) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16577405107) (lf 109962840309806) (lf 16577405107) (lf 16577405107)) (node (lf 9224371956933029675162) (lf 1044957720237375526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 129749620326412) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659591) (lf 109962102210632) (lf 5838659591) (lf 5838659591)) (node (lf 17248559289) (lf 12483231802) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 909834883244310596) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 945837291514511380) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319069) (lf 123154966773776) (lf 1319069) (lf 1319069)) (node (lf 13490495625) (lf 138552290541646) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 1099005860212703327) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 882803388063383602) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3539313) (lf 1044942872669519940) (lf 1089541)) (node (lf 12953444497) (lf 7379535393577343860780) (lf 12953444497) (lf 12953444497)) (node (lf 64327403610133) (lf 108858027065356) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415221) (lf 9002902895471056437256) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892722831) (lf 13087637548) (lf 13892722831) (lf 13892722831)) (node (lf 12953526453) (lf 105565196386356) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983196) (lf 1099000916034355242) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067180253) (lf 129749620555788) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 16107462768) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115941660810297348) (lf 113262583201856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 945864779774967878) (lf 15638241477) (lf 15638241477)) (node (lf 3260685) (lf 828753594928267302) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 8264916049926136627228) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 15033368672) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080994218402152620) (lf 6124985639985762959368) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3227975) (lf 891813885987225656) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 990902974870650954) (lf 1543577607)) (node (lf 11289920815357093109778) (lf 7896107278036934131756) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 135254830145746) (lf 1004396185324437524) (lf 135254830145746) (lf 135254830145746)) (node (lf 134706416615604) (lf 828743699054886924) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1187977) (lf 900827139937992756) (lf 1187977) (lf 1187977)) (node (lf 35738222026797) (lf 12080578612) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 882806688410271800) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 801722101559345172) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 131954482544752) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 9298239982621621616704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 990902975072010314) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 990883183661350950) (lf 3473693) (lf 3473693))) (node (node (lf 10994736881380318609451) (lf 837755298235498524) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 16174932169) (lf 119854821228628) (lf 16174932169) (lf 16174932169)) (node (lf 16040911055) (lf 8117315064743311228936) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 8560181064089500958776) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740205138888510980100) (lf 10939924496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7852204085) (lf 94566053740588) (lf 7852204085) (lf 7852204085)) (node (lf 12691900407449987498056) (lf 1044916484390510612) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643749955258445950943320) (lf 990885382684229644) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46732801187861) (lf 1008908582051905594) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570810925) (lf 7600923351756606799930) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 122608834625596) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 81369766526996) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 98965710602256) (lf 188431) (lf 188431)) (node (lf 40136939708425) (lf 1080973869248577608) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 120952655151192) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244331) (lf 1044928579018129450) (lf 3244331) (lf 3244331))) (node (node (lf 4094009387) (lf 7896107269240841109532) (lf 4094009387) (lf 4094009387)) (node (lf 50033618231379) (lf 74771019038728) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 9002812823478508863496) (lf 16175194345) (lf 16175194345)) (node (lf 3473755) (lf 1062957271447273532) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1099008059235991612) (lf 1335429)) (node (lf 16040452267) (lf 9298239962830412316700) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 1099000913752653832) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 7305793433487435923464) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652990688889487364) (lf 1008895937198424092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135252279705766) (lf 123156980039726) (lf 135252279705766) (lf 135252279705766)) (node (lf 53332555817045) (lf 93464864194602) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 107758045659148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416360585) (lf 1008916274136809539) (lf 12416360585) (lf 12416360585)) (node (lf 581699) (lf 1008908577555513402) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 107758515585092) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1044916484390453268) (lf 3187075) (lf 3187075))) (node (node (lf 1319057) (lf 9298086833846011674640) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 16107044948) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 747672307484426248) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 1062947375842558002) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 9003002007648207601732) (lf 4630585349)) (node (lf 16174817453) (lf 8264979109117012951084) (lf 16174817453) (lf 16174817453)) (node (lf 64327135043605) (lf 122609640030220) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 945830694444744712) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706439) (lf 107213927120940) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 9298023803242437673012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1004410480989077554) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 1062977062656868364) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 16912769148) (lf 12550627475) (lf 12550627475)) (node (lf 109964384813188) (lf 123158187999296) (lf 109964384813188) (lf 109964384813188)) (node (lf 1099008067021611204) (lf 990900776048754758) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408145) (lf 9002839861568947552294) (lf 3408145) (lf 3408145))) (node (node (lf 1035923583015338118) (lf 95667980976156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 16912449656) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999)) (node (lf 3490121) (lf 1044936275599523896) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 1062964968028831826) (lf 4765048839)) (node (lf 12550824083) (lf 9298059827641410191404) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 882786897200971796) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147507) (lf 1062930883167813644) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422724115) (lf 927848737702264884) (lf 3422724115) (lf 3422724115)) (node (lf 33539064504349) (lf 9298086853637220974644) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1004413779926663224) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 9002812830075578630164) (lf 909407) (lf 909407))) (node (node (lf 87971467575444) (lf 6862891436130552741904) (lf 87971467575444) (lf 87971467575444)) (node (lf 127008023060679) (lf 117661166649416) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161895) (lf 1062960569982378058) (lf 7584161895) (lf 7584161895)) (node (lf 3490079) (lf 8560280133385698639910) (lf 3490079) (lf 3490079))) (node (node (lf 96218878664843) (lf 9297996768450533867548) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174932113) (lf 1135030259721961556) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 6789167505832317108232) (lf 1974385) (lf 1974385)) (node (lf 3424597) (lf 990893079266000952) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13490004101) (lf 981891930814890000) (lf 13490004101) (lf 13490004101)) (node (lf 7852171285) (lf 9298140892434703007788) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608357357961242) (lf 1099000914557960212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445145505848) (lf 1098976173398310924) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981059645083369476) (lf 1135014320964337722) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 95509714816837451367415836) (lf 8855301948771138011194) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892581) (lf 6376063036) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 1098959680723976212) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 7084387473004291375120) (lf 1319055) (lf 1319055)) (node (lf 57730333745221) (lf 8265105225299742343240) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 129749620613208) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 8560172049193664806954) (lf 3457325) (lf 3457325))) (node (node (lf 59927477723179) (lf 113260167282716) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618214931) (lf 1004410478170505224) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952557) (lf 7453313342881852227592) (lf 17248952557) (lf 17248952557)) (node (lf 3277149) (lf 111056580591676) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 9002902928456405270596) (lf 1335431)) (node (lf 96218744414351) (lf 7084360466799689891884) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 93464864047116) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 8707745983091911983112) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 7084387492795500675124) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 891806191083634730) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 108857557303308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12349341844) (lf 1597524) (lf 12349341844) (lf 12349341844)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1044942872669577284) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 9003056024455457079316) (lf 3260675) (lf 3260675))) (node (node (lf 15100813457) (lf 9298239956233342550032) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 123159664394326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314358828) (lf 882780298318807048) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178821) (lf 9002902918560800620594) (lf 3178821) (lf 3178821)))) (node (node (node (lf 172037) (lf 3424633) (lf 945864779305205830) (lf 172037)) (node (lf 131954281660588) (lf 105564659515436) (lf 131954281660588) (lf 131954281660588)) (node (lf 48934106587207) (lf 122610311200780) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434528969722038816768052) (lf 1062924286098604040) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9346855575561) (lf 1008900885470511148) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001260109979) (lf 8265042163909842763828) (lf 138001260109979) (lf 138001260109979)) (node (lf 123160135155868) (lf 97862910935090) (lf 123160135155868) (lf 123160135155868)) (node (lf 1153060609606910172) (lf 747678906030800916) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698373275) (lf 1135020368882270286) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 9298086860234290741312) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 1062958370959122502) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 990883183661121574) (lf 3522833) (lf 3522833))) (node (node (lf 7046897703) (lf 98966515908636) (lf 7046897703) (lf 7046897703)) (node (lf 13893198023) (lf 8043744299713359953998) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 8707529810309797806088) (lf 7584210991) (lf 7584210991)) (node (lf 3260747) (lf 7453367412465659838520) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 1044956066809086040) (lf 13355786375)) (node (lf 3825639475) (lf 119858310889516) (lf 3825639475) (lf 3825639475)) (node (lf 53332287332425) (lf 909808494965243924) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781975) (lf 91265370996748) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1080971125033140276) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 1080962874132299828) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 1004423675531460664) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 8117396136133673811988) (lf 2105591) (lf 2105591))) (node (node (lf 120956816408724) (lf 8855139796094808195088) (lf 120956816408724) (lf 120956816408724)) (node (lf 8486466157489772093634) (lf 13422755912) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584161865) (lf 122609640079442) (lf 7584161865) (lf 7584161865)) (node (lf 3260709) (lf 828755793951522858) (lf 3260709) (lf 3260709))) (node (node (lf 129204227498123) (lf 864776895999770652) (lf 129204227498123) (lf 129204227498123)) (node (lf 16175079569) (lf 1008923972329013334) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323242088) (lf 7453250292487068925960) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178841) (lf 8560280143281303289912) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2885787659) (lf 774708756574732316) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573461) (lf 1135001672419835948) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139083) (lf 882796792805621798) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 101160975794188) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147925139) (lf 927847087293972544) (lf 12147925139) (lf 12147925139)) (node (lf 1581121) (lf 900822185693216826) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 127550328660028) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 8117450179329202356244) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 7896071233846752313360) (lf 1826959) (lf 1826959)) (node (lf 12101532526851584983048) (lf 981894677983346760) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16846266603) (lf 134155384815704) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 990885382684606506) (lf 3162419) (lf 3162419))) (node (node (lf 7315234829) (lf 123155772080156) (lf 7315234829) (lf 7315234829)) (node (lf 102158438002440724053245970) (lf 1004413776705437704) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952553) (lf 8560117987306438590472) (lf 17248952553) (lf 17248952553)) (node (lf 3408225) (lf 1044950569250865212) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 129749620555836) (lf 155653)) (node (lf 1433647) (lf 963856087936303132) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 990866691188293640) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679251) (lf 909801896486076424) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 837759151358033948) (lf 11476885643) (lf 11476885643)) (node (lf 134152566751380) (lf 9297969756748374245422) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003407855771) (lf 91265841168422) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 5906071564) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626117) (lf 1135012670153392192) (lf 99516339626117) (lf 99516339626117)) (node (lf 11806492703664705601568) (lf 119859250413626) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 134155384815676) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 9002902902068126203924) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346513) (lf 8265042144118633463824) (lf 4362346513) (lf 4362346513)) (node (lf 13490512009) (lf 119860592590926) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 1099000919389798492) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 828760193877082162) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3457393) (lf 8707809066472044118084) (lf 1335443)) (node (lf 12953444525) (lf 8264952087519248678956) (lf 12953444525) (lf 12953444525)) (node (lf 51133264076821) (lf 14965768204) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867123) (lf 8117459179931387346952) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 900814488306475052) (lf 9731956875) (lf 9731956875)) (node (lf 12953526453) (lf 8855274923874838855732) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 1044928579018416170) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 1098993765584617484) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 15033720928) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910847266882) (lf 8265042170506912530496) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 827461) (lf 1099000917779185732) (lf 827461) (lf 827461)) (node (lf 3211529) (lf 801731999043043366) (lf 3211529) (lf 3211529))) (node (node (lf 434221) (lf 94568469331996) (lf 434221) (lf 434221)) (node (lf 129206509461643) (lf 14630715482) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104127590573) (lf 1044909887320064008) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342661) (lf 9003056040948131495986) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 8560280150977884684358) (lf 13221666949)) (node (lf 32439150206995) (lf 9298023798844391161900) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116164807) (lf 134155384815628) (lf 135804116164807) (lf 135804116164807)) (node (lf 138554908754148) (lf 9003056017858387312648) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1224996691971784712) (lf 13087653934) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 137451504222362) (lf 119858847760436) (lf 137451504222362) (lf 137451504222362)) (node (lf 794719) (lf 1099000916571226162) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 6789167512429386874900) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 1080987066810892384) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 8265105220901695832128) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 1004418179181199434) (lf 16040911047) (lf 16040911047)) (node (lf 3277079) (lf 8560172046994641551398) (lf 3277079) (lf 3277079))) (node (node (lf 1333122668064718856) (lf 7084387479601361141788) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16040714383) (lf 117655797940308) (lf 16040714383) (lf 16040714383)) (node (lf 16175194287) (lf 7231871349203642138632) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 8707746009480191049784) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 810737552788455440) (lf 9003056064037875679324) (lf 1122313)) (node (lf 4094107701) (lf 8043708252224643252268) (lf 4094107701) (lf 4094107701)) (node (lf 12691792317210438565960) (lf 122605479329812) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528305946681) (lf 882798990016725004) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161436819) (lf 13087752250) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311917) (lf 9298239976024551850036) (lf 68723839311917) (lf 68723839311917)) (node (lf 843877) (lf 1099000916973879352) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 891794094777925652) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 6641611572038928285712) (lf 778273) (lf 778273)) (node (lf 1646665) (lf 963880277192114248) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 1062972121699680338) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506473) (lf 909820588183748650) (lf 3506473) (lf 3506473))) (node (node (lf 8633913990596238000266) (lf 9298023790048298139676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069697294480) (lf 1004393985495842824) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 132507192107241) (lf 801715504489578504) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359067) (lf 107758045659196) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1098999263142838332) (lf 1106053)) (node (lf 11142328850567594819598) (lf 1134992876326518812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 1062924286098661384) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 1044909887320457224) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 927831143905607708) (lf 15944059559947) (lf 15944059559947)) (node (lf 16577405095) (lf 7600959373956556062766) (lf 16577405095) (lf 16577405095)) (node (lf 9224371956933029609626) (lf 1098969576328912934) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 134148203708428) (lf 16846250171) (lf 16846250171))) (node (node (lf 1252047976952643590) (lf 109964249694280) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 140750441873568) (lf 138550948364346) (lf 140750441873568) (lf 140750441873568)) (node (lf 1990819) (lf 1004413780731969604) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 8117513229723985657876) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805813393) (lf 131951059927056) (lf 10805813393) (lf 10805813393)) (node (lf 128106595131529) (lf 14362001492) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1099005867393450088) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 97862440943666) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3178869) (lf 1062957271447437380) (lf 872488965)) (node (lf 16174817455) (lf 102266124582956) (lf 16174817455) (lf 16174817455)) (node (lf 64327672045637) (lf 122608834625548) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 909801897425715208) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 927836092177694764) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 864790090139303988) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 1004403883919212594) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 134148203937804) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 16107724912) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565910645915652) (lf 12885590080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 1004418178912763974) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 7231952430489609371686) (lf 3293453) (lf 3293453))) (node (node (lf 56628003266567) (lf 774704905868115996) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053962173196812426) (lf 138553498501216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399415980) (lf 6567707497755597504520) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260743) (lf 945857082320977976) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1098989367538155594) (lf 2617319431)) (node (lf 12550840499) (lf 8265042159511796252716) (lf 12550840499) (lf 12550840499)) (node (lf 135254830145734) (lf 1004400583371014164) (lf 135254830145734) (lf 135254830145734)) (node (lf 1135041812513980596) (lf 81367887151116) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1319057) (lf 12080930868) (lf 1319057) (lf 1319057)) (node (lf 35738222026781) (lf 138550545711156) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 1004410481391730744) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 7231925398996240449556) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280076) (lf 1135039060579942512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 1135012667536113728) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1004423676739420234) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 1044926379995103270) (lf 3490077) (lf 3490077))) (node (node (lf 10994736874783114616842) (lf 8264979100320919928860) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13893181585) (lf 1135026961187029076) (lf 13893181585) (lf 13893181585)) (node (lf 16040911023) (lf 8560036922513145774088) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 909828285704781880) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9731907719) (lf 13087408144) (lf 9731907719) (lf 9731907719)) (node (lf 4094074901) (lf 1135001672419541036) (lf 4094074901) (lf 4094074901)) (node (lf 12691900407449987481672) (lf 1044957719029415956) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 113643749955258445950943288) (lf 1044928579017981964) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931262867980292) (lf 1080966176089964602) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570810909) (lf 864793388674187322) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 111057050353724) (lf 942183) (lf 942183)) (node (lf 1153058960071049438) (lf 990873288056471572) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 778255) (lf 810727103401459728) (lf 778255) (lf 778255)) (node (lf 57730333745223) (lf 109959216529480) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582792) (lf 122610311200856) (lf 131957033582792) (lf 131957033582792)) (node (lf 3309867) (lf 1062942977796046890) (lf 3309867) (lf 3309867))) (node (node (lf 3020251149) (lf 8265042150715703230492) (lf 3020251149) (lf 3020251149)) (node (lf 63227757764691) (lf 74773166522376) (lf 63227757764691) (lf 63227757764691)) (node (lf 1974511) (lf 828737102253850632) (lf 1974511) (lf 1974511)) (node (lf 3490139) (lf 1098986069003108412) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 891820484265033796) (lf 1597573)) (node (lf 11745419407) (lf 1134992876326813724) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 81370235961356) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 7453367386077380771848) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652997286160605194) (lf 1008913529384468508) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16510288050) (lf 131953073193006) (lf 16510288050) (lf 16510288050)) (node (lf 68725987057755) (lf 122606955495466) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 1044942872669356044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416458889) (lf 13825761358) (lf 12416458889) (lf 12416458889)) (node (lf 614467) (lf 1080966172667183162) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 122608700555332) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 1098959680724205588) (lf 3219847) (lf 3219847))) (node (node (lf 1581217) (lf 963849490866536464) (lf 1581217) (lf 1581217)) (node (lf 58829979639883) (lf 983124) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144620) (lf 765686706262343688) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506497) (lf 1098976173398392882) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 8707908145663846449220) (lf 1409392645)) (node (lf 16174653585) (lf 837764096744439852) (lf 16174653585) (lf 16174653585)) (node (lf 102762974726248130400632900) (lf 6376062988) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 8560235080896750436360) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892968591) (lf 963877534184423468) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 109963242962996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 1004411580500721714) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 1099005860212703244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 131954281152576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1004423676470984774) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 882796790993616934) (lf 3440913) (lf 3440913))) (node (node (lf 466983) (lf 6862999529118679597084) (lf 466983) (lf 466983)) (node (lf 12322848423038629232654) (lf 963883575726997582) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7584211051) (lf 666607517547266056) (lf 7584211051) (lf 7584211051)) (node (lf 3162443) (lf 1062950674377441336) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79187223900077411688054791) (lf 3383707) (lf 1098993765584666706) (lf 79187223900077411688054791)) (node (lf 16308986035) (lf 113261241024556) (lf 16308986035) (lf 16308986035)) (node (lf 53332287348809) (lf 1004410478975811604) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 1098959680723648524) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 981891933230809140) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860085) (lf 963869282075836468) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1004418177973239864) (lf 1843297) (lf 1843297)) (node (lf 909375) (lf 828743699323617300) (lf 909375) (lf 909375))) (node (node (lf 990879889489084564) (lf 7084252365015470014480) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118210990497927) (lf 119860189937736) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121032807) (lf 1098989367538212938) (lf 8121032807) (lf 8121032807)) (node (lf 3178789) (lf 8707908129171172032550) (lf 3178789) (lf 3178789))) (node (node (lf 129204361732267) (lf 7379562406379015110684) (lf 129204361732267) (lf 129204361732267)) (node (lf 16175079625) (lf 131949449314388) (lf 16175079625) (lf 16175079625)) (node (lf 62129856946281) (lf 765686707470549000) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473749) (lf 1044936275599753272) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13490069641) (lf 1008913528579162128) (lf 13490069641) (lf 13490069641)) (node (lf 93091568025198314593337364) (lf 1008900882584829996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439179) (lf 1004400584578973734) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955257345633878072) (lf 101159096745996) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 83418980840616371454885892) (lf 12886237248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 532543) (lf 864793391090106426) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 14965997628) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 7305793440084505690132) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 102264245534736) (lf 1826977) (lf 1826977)) (node (lf 48933166948361) (lf 963880279473832008) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 129757338239064) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 8707746001783609655338) (lf 3359023) (lf 3359023))) (node (node (lf 59926403964941) (lf 10469670940) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026183699) (lf 891787499385962504) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952557) (lf 7748461248061741924360) (lf 17248952557) (lf 17248952557)) (node (lf 3342685) (lf 1044946171204288572) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 909834882774548548) (lf 1597575)) (node (lf 131403384971431) (lf 7379508371979579588652) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 122607492284428) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 9002893888271801679880) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 810742501865848876) (lf 3154255887) (lf 3154255887)) (node (lf 4362543157) (lf 7379535397975390371892) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 1004411579963850794) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 1044943972181000204) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12349243528) (lf 14362632278) (lf 12349243528) (lf 12349243528)) (node (lf 1663171) (lf 1135009369001230394) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1044957722250641476) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 9003074038853966594068) (lf 3285391) (lf 3285391))) (node (node (lf 15101075617) (lf 6641602571436743295004) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 131955757547606) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 891787497707765768) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195205) (lf 990889780731117618) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 8560235114981610897478) (lf 4630683653)) (node (lf 131953073684624) (lf 864785692092792876) (lf 131953073684624) (lf 131953073684624)) (node (lf 48934106587159) (lf 127550328922124) (lf 48934106587159) (lf 48934106587159)) (node (lf 112434676543674628493180980) (lf 1098953083654438920) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143082815497) (lf 1008913530458210348) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001260044443) (lf 8855337974269622157364) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520860) (lf 122607492595762) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1139548161054703836) (lf 7231871355800711905300) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8043618171440365453450) (lf 123158389325908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630151028807) (lf 963875879145603136) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040927463) (lf 1062972120894373958) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 1044926379994873894) (lf 3178773) (lf 3178773))) (node (node (lf 7046750217) (lf 810733700471226396) (lf 7046750217) (lf 7046750217)) (node (lf 16040714443) (lf 9298122896727891165262) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 9002677715489687502856) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 7748515317645549535288) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 1098999263142838360) (lf 11208351879)) (node (lf 4094074931) (lf 123156845821996) (lf 4094074931) (lf 4094074931)) (node (lf 66526963769429) (lf 1004413777510744084) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023655) (lf 1044926379994693644) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 1135014320561684532) (lf 12013707411) (lf 12013707411)) (node (lf 35738221977645) (lf 1135006070466052148) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976450662432) (lf 1044936275599810616) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 8560117993903508357140) (lf 2105583) (lf 2105583))) (node (node (lf 120957017759892) (lf 9297861653864642740240) (lf 120957017759892) (lf 120957017759892)) (node (lf 7896134315035445444742) (lf 138551887888456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032777) (lf 1004423677276291154) (lf 8121032777) (lf 8121032777)) (node (lf 3309861) (lf 7231952432688632627242) (lf 3309861) (lf 3309861))) (node (node (lf 102816082649227) (lf 8043645193033766928412) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429406408) (lf 1135030259722158176) (lf 131956429406408) (lf 131956429406408)) (node (lf 1657386792662171752) (lf 8117333079141820743688) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3211609) (lf 9003002001051137835064) (lf 3211609) (lf 3211609)))) (node (node (node (lf 5033271307) (lf 878296495806578716) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025301) (lf 7084360467899201519662) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733373595) (lf 1004410480183771174) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 990893079265738764) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626131) (lf 963875884313002048) (lf 99516339626131) (lf 99516339626131)) (node (lf 70922862567457) (lf 8265042167208377647162) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925351) (lf 127558314950716) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 8560172037099036901396) (lf 8657969249) (lf 8657969249))) (node (node (lf 122056529363086) (lf 8265006115321614434320) (lf 122056529363086) (lf 122056529363086)) (node (lf 12101532535098123534344) (lf 1008916275747618888) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726091) (lf 1044956066809110620) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 1062942977796276266) (lf 3277107) (lf 3277107))) (node (node (lf 59927477723149) (lf 131951865233436) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 945830694914506760) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974505) (lf 8707691939896383438856) (lf 1974505) (lf 1974505)) (node (lf 3440993) (lf 1062964968028782652) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 134148203937852) (lf 90119)) (node (lf 61026049810471) (lf 981870486714220572) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 1004423672310235144) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679219) (lf 945830694041911304) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 864780749122306076) (lf 13624369291) (lf 13624369291)) (node (lf 134152768102548) (lf 102266258800686) (lf 134152768102548) (lf 134152768102548)) (node (lf 9224371956933029675210) (lf 122606687289382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 120952453562380) (lf 16980598971) (lf 16980598971))) (node (node (lf 810733704834072708) (lf 13423108168) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11806492703664705568800) (lf 123157785346106) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 891820484734795844) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 909808494495481876) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830161) (lf 900799098364952592) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147913) (lf 123159127523406) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 1062977062656868447) (lf 16846250155) (lf 16846250155)) (node (lf 3244349) (lf 8560118010396182773810) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1597587) (lf 3482023) (lf 9002956971651933814852) (lf 1597587)) (node (lf 11745468561) (lf 9297969755648862617644) (lf 11745468561) (lf 11745468561)) (node (lf 64327403610181) (lf 107758515421196) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306159701) (lf 8560181037701221892104) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956871) (lf 900827139401121836) (lf 9731956871) (lf 9731956871)) (node (lf 1515701) (lf 9297996781644673400884) (lf 1515701) (lf 1515701)) (node (lf 12839492374438441861204) (lf 1044957720505810986) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245805) (lf 120952453791756) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 15033172035) (lf 6107144219) (lf 6107144219)) (node (lf 11953868501719538221060) (lf 900825486644019264) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906709733) (lf 909835982755938374) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 8560090982201348735014) (lf 3178765) (lf 3178765))) (node (node (lf 827445) (lf 774704903452196892) (lf 827445) (lf 827445)) (node (lf 1053962173398212802) (lf 138553095848026) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 1062924286097981448) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162439) (lf 9003074055346641010738) (lf 3162439) (lf 3162439)))) (node (node (node (lf 107762072748165) (lf 3219847) (lf 8707908146763358076998) (lf 107762072748165)) (node (lf 63225878454323) (lf 109962706092076) (lf 63225878454323) (lf 63225878454323)) (node (lf 1108007568553951430) (lf 1004393986301149204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135041812513980596) (lf 9003074032256896827400) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224996691971768328) (lf 837768497676632116) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1126002723126591642) (lf 123157382692916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778331) (lf 101161445589048) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 765693304540315668) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 1080987068958376032) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 963875881427320896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 111057050468426) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 9002893904764476096550) (lf 3375389) (lf 3375389))) (node (node (lf 1400875) (lf 7379535384781250838556) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 1135024762163740756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 7453232278088559411208) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 9002893914660080746552) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1140924423) (lf 837759150552727568) (lf 9003074085033454960744) (lf 1140924423)) (node (lf 33538930286613) (lf 963864884029325356) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900407449987498068) (lf 990873288258060308) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 70926621024345) (lf 891806189405683724) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1220629) (lf 927848738104918074) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 7379562422871689527354) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 107758515421244) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 909808493555843092) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 6862999522521609830416) (lf 221199) (lf 221199)) (node (lf 48933166964805) (lf 981894675970031688) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033582820) (lf 1098993765584724050) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522857) (lf 93464394432554) (lf 3522857) (lf 3522857))) (node (node (lf 8633913991695749628042) (lf 109961632350236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429357200) (lf 1004400582565707784) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194349) (lf 801715506368626696) (lf 16175194349) (lf 16175194349)) (node (lf 3391835) (lf 990899676335603772) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1062977062656868412) (lf 1138821)) (node (lf 11745452199) (lf 1008892086491807772) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 1062972116733624328) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 1062924286098374664) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740957921293) (lf 927848736091652124) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577355943) (lf 8265042160611307880494) (lf 16577355943) (lf 16577355943)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 891820483057057804) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805747849) (lf 963880284506996808) (lf 10805747849) (lf 10805747849)) (node (lf 1597507) (lf 927843783457488954) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 945863680263340100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563658807279808) (lf 9002956945263654748180) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12953329821) (lf 9664659472) (lf 12953329821) (lf 12953329821)) (node (lf 15638012041) (lf 14630469716) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478765) (lf 1099008059235991647) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408193) (lf 990889780730888242) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3195253) (lf 1098986069003272260) (lf 1409359877)) (node (lf 16174669969) (lf 837764094328520748) (lf 16174669969) (lf 16174669969)) (node (lf 51132995510293) (lf 111057050353676) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 8560199052099731406856) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 927848737165393964) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 8265006135112823734324) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441811996) (lf 122607492366386) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719069) (lf 1044956066809085964) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 1335416) (lf 12550643867) (lf 12550643867)) (node (lf 125907571875973) (lf 117660629778496) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 108858027212870) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 828753596807315494) (lf 3326221) (lf 3326221))) (node (node (lf 11745419399) (lf 9297933718055750565916) (lf 11745419399) (lf 11745419399)) (node (lf 8634058124478159274122) (lf 16107110512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135037413930598572) (lf 6789068426640514777096) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342663) (lf 101160975827000) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 990907372917162066) (lf 4764803079)) (node (lf 12148170899) (lf 8855337969871575646252) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1004403881905946644) (lf 53332287348821) (lf 53332287348821)) (node (lf 138554908639412) (lf 882786895388639244) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 927840484922605620) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 1004411580903374904) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 801722103438393364) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 138551552344184) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 113263120072776) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 1044946171204460618) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 1062940778773020710) (lf 3522845) (lf 3522845))) (node (node (lf 10994736881380184383498) (lf 8855274910680699322396) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16175079631) (lf 1080987063388209236) (lf 16175079631) (lf 16175079631)) (node (lf 16040714415) (lf 8707610875103090622472) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 945857082723811384) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13490004103) (lf 927848735286345744) (lf 13490004103) (lf 13490004103)) (node (lf 7852236853) (lf 8265105209906579554348) (lf 7852236853) (lf 7852236853)) (node (lf 1794139) (lf 1062930883168428052) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 1062942977795899404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981046450943836164) (lf 1080971125435793466) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570745373) (lf 8043645209526441345082) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 122609103093820) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 1044916484390223892) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 8264952072126085890064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933166964745) (lf 1135017065582329928) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033566408) (lf 127550328922200) (lf 131957033566408) (lf 131957033566408)) (node (lf 3326251) (lf 7305793452179133595690) (lf 3326251) (lf 3326251))) (node (node (lf 7315234859) (lf 900805695434719260) (lf 7315234859) (lf 7315234859)) (node (lf 47834460741651) (lf 122604673794056) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175177961) (lf 7231952413996934955016) (lf 16175177961) (lf 16175177961)) (node (lf 3178845) (lf 108857557303356) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 8560181070686570725444) (lf 1138823)) (node (lf 16040452263) (lf 95669054717996) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 122605478772748) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 882780299661443080) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652997285959254020) (lf 1080971123422527516) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16510288038) (lf 11677925422) (lf 16510288038) (lf 16510288038)) (node (lf 53332555816989) (lf 882798991828877354) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 1062957271447273484) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101165808386184) (lf 13826023502) (lf 101165808386184) (lf 101165808386184)) (node (lf 680003) (lf 1135009369000935482) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 990899676537126980) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 8560280123490093989908) (lf 3227907) (lf 3227907))) (node (node (lf 1843361) (lf 1008885487811330064) (lf 1843361) (lf 1843361)) (node (lf 50033081278475) (lf 16912449620) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314407980) (lf 828737101985054728) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522881) (lf 882803389405626418) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106501) (lf 3375481) (lf 9003056050843736145988) (lf 106501)) (node (lf 16174817425) (lf 9297996777246626889772) (lf 16174817425) (lf 16174817425)) (node (lf 102762974726248130400632852) (lf 14965997580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389332) (lf 990866690986934280) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7600842263877932630150) (lf 981879287706239020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816351084699) (lf 900818887158333492) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 1004413779524010034) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975724) (lf 6567788569145960087572) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 125357547602052) (lf 12885884992) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 1044943972181205062) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 909818389160493094) (lf 3457297) (lf 3457297))) (node (node (lf 319497) (lf 7084360458003596869660) (lf 319497) (lf 319497)) (node (lf 12322920488879339945998) (lf 1008919572671791182) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211047) (lf 8117233999950018412552) (lf 7584211047) (lf 7584211047)) (node (lf 3195211) (lf 1098979471933276216) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9003002015344788996178) (lf 9597689991)) (node (lf 8929061900174174208146) (lf 11543412780) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769431) (lf 891794096455729172) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 765703198936973324) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422740499) (lf 1008913530995081268) (lf 3422740499) (lf 3422740499)) (node (lf 33539064438813) (lf 981883680853753908) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695256) (lf 101160975851576) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 115457138689183988937637950) (lf 7231952420594004721684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489084564) (lf 85771570872336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023109831) (lf 123158724870216) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 1099000918181838922) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 9003056034351061729318) (lf 3195173) (lf 3195173))) (node (node (lf 102815948431499) (lf 105563585773596) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101141137) (lf 138546787582036) (lf 15101141137) (lf 15101141137)) (node (lf 70926084186217) (lf 7231889363602151653384) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408215) (lf 1062950674377670712) (lf 3408215) (lf 3408215)))) (node (node (node (lf 900799099506311300) (lf 1080971122617221136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716973740181) (lf 9298167914032467279916) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139091) (lf 1004403883113906214) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 882806686598234124) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182981059645553156100) (lf 12885450816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516155) (lf 9298023806540972556346) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 120952655151164) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 7748515297854340235284) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 9297996761853464100880) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 9298122893429356281928) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 134148203937855) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 8560181056392919564330) (lf 3506479) (lf 3506479))) (node (node (lf 4094009357) (lf 117658213859356) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020456222141603906) (lf 1004411577682149384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974509) (lf 828737104132898824) (lf 1974509) (lf 1974509)) (node (lf 3318163) (lf 115454627168316) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 8560199085085080240196) (lf 1204363)) (node (lf 131403384971407) (lf 98967589650476) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 101161445556236) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 7453376393276635529224) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 837764099630121004) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023605) (lf 102266661453876) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057749) (lf 93464864423978) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 1062958370958917644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12349341832) (lf 14362894422) (lf 12349341832) (lf 12349341832)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 893029) (lf 1062957271447494724) (lf 893029) (lf 893029)) (node (lf 3293443) (lf 765703200144965670) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 6862963500321660567580) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 14362280022) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104127639725) (lf 909801896485683208) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227973) (lf 1044932977064869938) (lf 3227973) (lf 3227973)))) (node (node (node (lf 565253) (lf 3473785) (lf 1044943972181147718) (lf 565253)) (node (lf 131954281660560) (lf 8043645201829859950636) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151174) (lf 127558314950668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 112434676557187076642734132) (lf 8560280116893024223240) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10035172900632860393480) (lf 107213927415852) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816283967642) (lf 9298059832039456702516) (lf 102816283967642) (lf 102816283967642)) (node (lf 1135030266232520860) (lf 1004423675128807474) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609204256988) (lf 747678907909849108) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1286173) (lf 1080981571400237142) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 1008911876090396736) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 1098987168514957382) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 1062940778772791334) (lf 3277077) (lf 3277077))) (node (node (lf 466953) (lf 8264952078723155656732) (lf 466953) (lf 466953)) (node (lf 13893197967) (lf 9298239990318203011150) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 6272640657369000624136) (lf 16175194347) (lf 16175194347)) (node (lf 3342667) (lf 882806687940509752) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 1062977062656868440) (lf 13355835527)) (node (lf 3557187605) (lf 131952938975276) (lf 3557187605) (lf 3557187605)) (node (lf 66526426865737) (lf 945837291984273428) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023639) (lf 1062940778772611084) (lf 2023639) (lf 2023639))) (node (node (lf 14161191059) (lf 864793393975787578) (lf 14161191059) (lf 14161191059)) (node (lf 35738221977629) (lf 8265105214304626065460) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 1044957721445335096) (lf 17248821469) (lf 17248821469)) (node (lf 2105567) (lf 8707691946493453205524) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 6641602564839673528336) (lf 270363) (lf 270363)) (node (lf 8486430125394151096454) (lf 927851480038883400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 1044950569250971730) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326245) (lf 828755795830571050) (lf 3326245) (lf 3326245))) (node (node (lf 6862972516324592599178) (lf 8265006121918684200988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159128375440) (lf 74773166129160) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657395039200723052) (lf 8560054936911655288840) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3227993) (lf 8707908139066776682552) (lf 3227993) (lf 3227993)))) (node (node (node (lf 5033517067) (lf 878297595318222876) (lf 5033517067) (lf 5033517067)) (node (lf 101167217918100) (lf 7379508373079091216430) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139035) (lf 1004411579695415334) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 1044936275599491084) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312389) (lf 1008911880586788928) (lf 10537312389) (lf 10537312389)) (node (lf 11806208975238779568160) (lf 113262180548666) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 129749620613180) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 9002893894868871446548) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 9298023783451228373008) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 9298167929425630068808) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 1044957723861254236) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 8707908131370195288106) (lf 3309875) (lf 3309875))) (node (node (lf 11068532865973856059404) (lf 10469965852) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222074355730) (lf 1004418174752014344) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2105585) (lf 9002839845076273135624) (lf 2105585) (lf 2105585)) (node (lf 3473761) (lf 1098993765584617532) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p32065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ca883c58507560e9c01086890a1d44162948566a207059c06151018b76178287fc4b50d7943f6293857d0b5543ce262818921c6136c875c7951003200c40050e383120c1a86bc1950552047a869c67f02520aca866c5bf0dd9432e267868f0dd90576307864a82b7056c0b8815c9f0b13c47c28598902b14ec029834a8e4b064c08f4721810a140c28084fd03ce04cc014433d908e1c92199c51106663f542938fd70a523f642958fbf007e0cf47d7871984de07e40d4433d9f5e1d7439087a30eb21c6440a83331faa14ac7df8311007e14a47ec85271fae144434a81f9065a166419e85731f990cce19990bf838637da85ac13f08de3f4e34884c08f9b1a1c3764769a1ca1d6219ec433085a106c76c8fd31f9e037c19e471d8d261662389c7a70f350cf627c84f70836434a199c3331fae39ec28890cb1fb21c742978fbf067a42d43d187210eba43ac00b90bf1f9a435c3cd87130ed201e400b84fb09e607b42bb81b9039a1f3479750bf99b2022404380831ebe07b485c90c11db142d618890d906510cce2c6871d21961544299838b06653e164098845100d1f3610281b28e3b43848658fd921c613ec27c90f3217e3efc02180291f0a42d476c803b0a5e3f5c28884f509e643340d98f5f040a15d40f781a90eaa1d6c389871d0ed2073403f87cd1f993e1630286071f9e03947c250fb8d2610c431e47cd8f9a0eb285ad0e309f613cc66c81b91e5e06cc10a90b4a1f300dc0fd81a8a1ef15cc2ca50f389f613e413982611db23e1402080dd005142fe01f831121c6432c7ec90f3008239ec76c90bf0f461c843ae90b903da435a879c03f21c6432c7ec851109f613e401490f30f461c843ae90d7007e3ebc87ac26f03d606a2879c311217e0cb476c841b01be3f3a878c57503ea1652877c69509cd43b60c5811aa1d714bc01f8fbea1d30ca42cc90e78f3e439641a8814a1c70164870c1b91e5d437e13790dd8d2a18f286ac0cb07c1432e28885311f7e0c4401f90d521961d7439087a30651432e86585311f7e00fc28884fb09e6336486e81a90372070c7978df700b206cc10a90b51db209b47d750cfa19e1da285ac4fb09f2010485a50dd8a5a431e8638fd6a1ab14c47df83110a5a3f5c28884f909e60d941b483771f9237dc02d835f07620eec7e690d521af3d7c866c4fb09e606e486650d58ae601fc0f790d6a19714c47df803f062214448658329067b0d9419e50cb8a5a3f5c8638079002e13ec279879b0e261da40dc8f2f0366083c10290971ebd42d6014810f21491f363e68431083e3f4c23a8fce8f9b1f3441890b50c7a1a4c7e950c98e3a20c431e47b58cbe0a5219ec33d1f9a02247af8e7b03da0cf47e690cb0f3e1c643948e7b21b201e48648092867b4364188851109e601e4011801721aa1e6c3cf87a30e261c6439087b5100e20543ae90dd1faa149c2948fd71fb2431c2b9859903520e7431583b109e20d7c19e8fc8a1bb005c00783771bee436e0658076a1b300e473d50d58622144427980790046005c86a8fd90a5a14a47eb8fd50ae60da48638fc906be0ec486bc39d0f6a1c4c409855b0b2943561888511065a13dc011801f217e10b420d8ed91fa63f3c20490d71f92435473d50d7804613dc00f8409027211bc188851109e601e400b800f19b20d7c1d880af02fa0e6c0a887b5020e1c4c08782590eaa37dc1bb8fd50a4e3f5c86381a8a1ab11bc188807906d20dac7ea8df7218a149c05c8fd7218e15cc04990ab073d432e188851109ee008c00f8e7b00720cb48658fc906d23f542948fd9085a106c7e990d39f9e11d420450cb89e6008c00b90caa1a31ed4867c8450f354336797820f0365432e1dd835ea19302e400b800f00d201dc6fb50c783f639ea199c023001e0cca862c017001e01da861c7b5108a1d52860c10f02f942fe290803d08660cb285ec61d0d1e095a85dc41f01aa03d285cc52304e606a285bc65f089542d623784751f9e0c5c30280d507f942ce07a90b18eb61cfe40e873ea1571ed442287268b371a142454597863a42aa273c59b09ce165a857c11102f942b62b98598a157162404483aaa1531a3416050a78a1e174430886eca14b036c0be50a389a6173c1e346bf86320cca35ec6bd0db21afa850c6d70bc2214c84fc855103d427642287b48f4f1c4c3d3509b908a1da219bc52f066d42663d487b6a12f15d40e650958e3a1f32408c53706911c5638a88108efb1c743be47a98e2a1ea2849c3190669424618c8336a11f0e74846c7bd0ed9422e2cc90898f6a211440950878de21782842c5fd0ad9420e18c8531066d42062fe8568a0ff037408347bd8e421ef23b5c8350ed541f606f81068e6f1ffc2d8c8270e6d16b62d884f50b592bbe3428131091528fe04e80c494631e0c42a8848860b0bd4182464f810208440f346498c9e13dc324499993320b741648a311466124c517499993322bbc1688a3f09262902577caf109262bba4ccca3d132f0b4457649959332265c22b8994a0f7062c08f5079825a04c41d6507182e605dc0ac4fdd84de3f72837c36906ee0dcc7114e8da0e241e48374e719ce20984746507984d6096c7ca50778db2075c162507184ca41c283ac3eb123d41ce2388922a0df41bc838c26f04ba3e22837cf8104c23eda836c40f08423c32835c31108520c9a834c1890605) (ReplayFast.packedGroup 6 0xbd418042ff85ea0bfa194c31106511e6601e906a864b0c44192432d86220cb21fdc31707f50d1e189834686930c4c1a4434d86260d321fbc31707ed0ffe18b83fe87f30c5c1fc43b789960eda3cbc7990f2d1de63cc87788ecf1e643b3473b8f321cea0b7c80302dd1d36401874c8f8b200c3e247b390061fb239cc8030e711e2e40187b28ebf1e2c3af472f8f161cba005c7f700151f8e3fb87e28e5b1fdc39647cf8fee1f3a412c82710491dce41387728ec7209c3b147d3907a1f4a3c0c83d0f011f6641e87d88f6320f43d8481d909a212a3f3c84d0fcd1e1642687848ea721543a9471f90aa1c7a3f2c8550fc91f0642a87c08f0721543c1410d903a0432406c81d10611fce40e87f28fc320743f04789903a1e223f8c8350fe11ee641a87b88f0f20d43c34729906a1ca23eec8470fb91d4642287508e23211438847c7908a1f1a36bc8590dad202e42e86d69013215c36b480790b61b5a3a9c8530dad13c640484f08ea3201c2784745901a13c2391c80b09e105be3a9816e8e3f1d440b7410d8e8a043202ac72300a9002e38f800a8e371c6c00547178e2e002a388c71100151d260c184c509b61fec4268749024a052c425867d0d3e1fe442a878304c60aca38cc51b0e31472e022909085670bdc15942b585ee0ad2239c4c708e510fe264843e8883132422044438992110a1dac4cb07690ee626583b887370c541cd439f862a0e7a1ccc31507310ff618b83fc89b3131426c44d7898a135a836c42920d946ce0d091b2866f0c6419b51ad899e46b28d2c18923490cd618c83348b37133c2cd5177899a45da8b4c1a122d145c618f9170a3930aac84f51c7830e44aa871c70121c5445e18e9116a23b187c88e50f98a3e43e285ec1a32179434e17b90d2902b0c4c40a4aef896a2bba1e3c4d3078d077e0d081de83c706840f141e183420782243c4cf090d0cc618c8330875f0c741d743a9863a0ea21d3c31d074d100e18f840283cb06840f2464f8342193a205c31f0815101618f840486c30c6c1b0444d89a21132225c4d10895095e0d1825683cf06840f3436386360d8a1afc31b06bd0d6e18d835a86bb0c6c1ae43ab863a0eaa1d6c31d0759102618f8408888f1344223444989a21122271c4cd09c5123e267848e8917133c2454489899e1222246c4cf091941e618e9078a3530c6c8d4516f863e45ba8acc1a122b142de26890b6a38b011484151c380ba44220d9c54d03653af675e8ec31ea210a47a351c1807a0caa89dd13b065546fe27f86468ec320f43b051bd83a20afa8ddc12f02a546e631d91b786561e8c41951b581a6462a8d9c2110102078a8d8c05d016244228d7c197023d46b609c859aa3570164030839084431bb4110817ca35301842a68362816302c4056802886570c4419551a78a02007488451a5898a1c0426c5077826e41da8d1d1a3082210ac2138ef6a2f70b348bd51a3a346107c20d8ef8a3473c2c2199020880f0c7c2034ebd9d7a3d0c2198ebe9d7b10ac2138ebca2f712848bd51a183020b34092814a8faf107c81141618df2132409483eb0fca1f9c42a884d0ff21f5c89a81610881467e293856a8e9f1e643a7517b831245ea094c1290cfe0fac239519d8d0e0b0226ec4c509b90cd60218334a33717042df850ea3331ff441dc83d1075465e2628183094213628c9ce0d1b4a050c6dc4db7a32636dc0a381491b2136de6db81431b4546562a18566a32736c46cc81451c15464610781e0a31f3bfc8178413204d463678c9033083a415a8c5c311007a03cc89d832a880f187c2034a35946a278c4e882cb135946260968152a30f1c0c2d186b6a30b134432d83530899460e6398d69083a34928c0cef31ffe10747f6517f832e046a203c0e5080d45f62508baaa2f7131438084d921d60c128b4c31d0b12143a51ad16914860b3451a5179899a065c38284e2a2ef065c27151758aea01ec27881cd101a1dbe3c5876ea2e7370c6d581431b2545c606f8408a2df133c2688402a2db152c2a386eca2d7074416041178316045a8b4c2d705c62bd28b3c31f01be101a8b2c68705852c2e59b89ff059a2c2a866c7032199458e383830ca2c30c7c203509f832a0c323bad09f0ee9457e04e820ca2bb1a1c162515b825e05628acc589011207928abc6ef0c5e1a7a8aac5cd0b92143a8a9c43b08d10c9e1888326a2a301ec0e7514f9302279c0478a46a07f40fc8158371202945160fa9144a07f0ddc1b5903e8e4f426c39351498de21a7a847c3150aee423c8a4514d8072451a8a5c1710231452603f81cea28f147419651458a3a15d4188807b0072073c867832c8f471fdc3d1514382e2047a8a0c0d5007609cc20f90b9227f42c407947418fee1d0289ec5fb0bd61bb289dc7a50e871e2c3a1513981d6052a89bc5270a86442a89ac45d09b144ce386819d061944c638386baa25f16ec17c809d04152086425884d104144b637a8302a257131437e84daa253146c34a8598a24f147c2ba807b21f2073484d8754a24b0c6c26984d106c5448e1118083016a0eaa890c07f03991dee422877aa23f29742c98baca23b0394205433d867a1e72871c2f521c5446e0198328a2330c6c02f80b506c506ce0cf8061042e06ca88bc131025a0ea288ac78d222721543ba51118ff6443e4268748a21b427c3e0510b8d061a042875109833e)) (q (ReplayFast.packedGroup 6 0x4c5e2fb823aa62b13f42d3531386ee20f2988c52d0c8a14142d3530fa55e1dd4429530d8a5a1acc322530b827e130a8dac43323694c262828646a60f1e8c194530580f6024a981c5890112079a980c5750ea14bfe2bb839ca5fb004484852fb89fa0eaa97cc47113f14b7628a826325b94bde1d880b90ba60f8296ec60725b94bd621d83448f9f1f3c3ae52f3a4ba052a978c03f0a4a06a43ae87a306594bbe2fe83dca5db01f43ae872d012d4bae08084baa5d310ec5e252e78a6e0d12972c37306514b8e02d8360a5c301f404b52df859a0b9c58b52dd8cc210ac31d52db87120cc296cc03b01e54b5e2958330a5ab15f42d352d3a592024a968c2cd154d4b3e91f8096a59b01ec04b52cb855e15d48a852c98e521d62963c9b7136a0b3c4e152c58cc22b2a961c3710a6e013c1a552c18a620cd295fc60d01b20fea95ac1a90c7620343ad438d871a4ad295ec5312577010c84852b98c0e18ea95bc52b23954ad62958334a56717f411f52b18c2645c2957c5bb0bbd212e170884aa55b0bdc33e8752a4170614905461d8802111a30cc61d0c311a8633e86a0a557065c27186db08994aa632a84590cd54a9e2bf85a6a46f028c91b433d867a0c9a952c13b0d1e122a8afc6f322bd01c605280a7005101b6096812b00e201b401452a3a3c60c1a950c65d05314a7e0c884e2a53b1c0494c529b830e496a94cc18709b9487e17781c9243d479e16d91e6a23f1ff43ff883b104a19cc36785d8849f00a4127829494e7447c5d449a9935229cc24b89ae9353125425189a8a3a715648e952978caa19ba94ac12b02a54a4e071817ca5230e2c935528f871e15b28a4c67b09324522946c12f02f9478609782c48ee715fc0f14771831247820ffc1c9059607fc3b8877322261e4c10586c506094a2e0979164a51318543255287896e06448ad524b824e126c89c456f8ea6492a2b6c56d09e615ba942c6f1030e127c91d510382fe1ce43a69102a447488c39b80c2a50714b432352818306488a93fc67b0d4142f612b90bd0c3e122a93ec6e1217a0a528afc4d922be1a7a8c7c6f3231d49ee18f831d091149e6378817f0b2644860479120a4ef04d40be52078e9e05328f3c1250cfa481c0a647bd8b26479a3a4c4a30e910ede1dc83b70a6e1ef41cf52758126444639787a481d303a4888468d8d1a07641625273808244b40145271a00e3bac2198fe4a4df457c26c526d9c1606dc79d526b80861afa934c13109660562933c4f50a0a192a92bc1d724ad4996294864aa4c7062c0ac5261a3c6438a92fc2a9226549763a68794a4b7027c0615259a42a0caa92bc253005149560e8915ca4a71dd42ef5251825604b4014524f82620562926c61322cd492e40f85dea493156c034873aa48f04bc8ae52458a62192a921c6db0dc21aea920c0970b3248fe397881aa47b079c101523ba442471a91cc6570dd948de2de83b68c33186437652358b7a082a919d079078d48c63ca880109b91ef63de8722a45f00e404b522d8d1a0b12915c68509621aea914c0e7023547de17391f686fb1ec41be42b385b60aca913c09d018548963738222a447128c37984daa4431ffc41285b10ff2444c04e85bb2202214c0de80c4a43f049433e82b4a43b14c4849521b89a205f290cc81d0f1d485e07f80f9005144de0c49136a42b1d7c3d252138e6e1372908d1130e61483e05183b8a41b1a3c24751118246052a86fc183011e471c88887ff02ce16c406142b38cfa049425186f303061fe43fd8783221e207415a82b302961a8434f90df0aea181c069859510261dec124520b860a478c06152099056177a903c6a10e9f1d3c42852059cd207ec7be51b1829a46c4061520382e60462900c54323ff0164884518fa31e136a8fec543221147ee2978330a3f3478c18251f78dea0c128fac131091947ce03480c4a3e315341b051ef8a3e07ec87c87690b3144460c19110a3cf1bc48f391c6a3db444c10545e382761a3c24645dd8bc61b142ee51eb830247a28f3c7fb0ffe207441291e6a3d31bfc18251e78d421b2c2ef51e58d960ad28f1c7390f2947863808304a223471c888814ca26f1c0489b51df8a5215aa8eec8250bc1476e342848c90571e5c41551d986760df28ebd12d00ed4756093867b07d611ca8e9c5b90bc1474626d91cf900220a28e6c7c10e6146e62de820c8ecf1d9c415473b818a1cec2f051b18b621d2a8c8d0950f41463e350915f903a1fea8a3d1c70e6e031289bc3050f2a200426d51358f461c8a3a2c76f0e8944b602b817c8017002c39151278a82448e2938566a207440c0a651218186177c39dc73b1055446e29091b8a20f149c8ca50fb869e113287ac09f018943ce072861f04ad43a60068019020d437e34f851b0d41433618890e882c319540b050b9863a448a847c19f236141ae8d1918ea0d31be489a4a3f8a3643ea42ec52321bd1c7628d871c90b70bd48794129898e04a242cc6832199215e03f908e90ab067c8c8485385f2457a426c19f226d212e17a912c908f0c448a3484583f6449a41ec311223520d62bb912090230c4c4084831807642e2413c52321e9200e18e9106860f0bd4183420b85f2082a1d0c31507411fde0c28a3e89b7131426d434586260d121a5c3130695083617c820c84130be4104439d862a0e723f6c2f520d10c0e17a83028603) (ReplayFast.packedGroup 6 0x337c1ca866504d62b429c9c4cd02ea05e4267935a8e5736346538d5100fa4e5c9b5939518da051404b872b0e7e4e4a9cbc03518da4e566538d8d26c2358420b8d510dca1cf29c9c035028a10c407b827119f94c7e0fa931ea723134426784d307520e9c00f85050815329e6538c3ea71f0aa41864ca7a71a329c03d931d1b1215d426684cf0a3e07ec01b8203271e4e4425d92418d22362409f9240a72336240fd9387271f33f46c486e50dbe05d40bc8d7f0d76056434c8149135d4e3626784d3011216241d7538b8c2a095a9c4c4cd099e12ea9c3c4cd099e12e29c2c37f21254e0e26884cf264d48d60519234a70311949bfc7dd0f394df626684d1173613445c68d7109a211745cf537b82ea04629bcd35f1ac14dde37f85b9030a4dd68ee8306a6e71bf48e39371a39e17829b7c1fd19f94db637f8300a6d707dc67e51dda3ba1e4a425c1890e0219ec24a82e110964da690c869ea6cf0ddc1b88d151a620d741ad800d09e6424a9b2c40f26c730cc9b0c4d1099e4d529afc61322dd4d6e0a984baa6ab037c2025327863e4472616cc2d2352306298ec4cf09a647c62be83a6a327016c1ae517394c6297424a8a5aa1a71c1425b929ea17701d412050b58d1e04ec16250b389ca0caa833c51d264d3906164826321a51f3603091f08f0b131424f862d20d20fee8cc866e86871c0c3e641ad80fa4c72050c1fb1061015603d909b22a2073418b87c70e220ff41fd810b014206b41a190d30f0a01526f0c1ed1bc137762a0835e88df07dc72040f380860114079846f1b7936ee004834a88df11bc02180451b7511be30280ed08de0cc239ec3e909221cf2237c043008a11bc6d84ddb84de07dc0d4446f80860114291802b04de07dc0d4875b101a0e2431d8db90cc236d2079c0f308de419a419c685090d1cf62438471171d11be20f860501aa03b4021802b04e6148c23790b321761cf439f87410f8e1d6c41983fd106218f40f481ed0d2216bc2bf857d1bba11c46ed50b388de010c0228db688df148c139841f01aa03b402180450056003c859883103d207dc0f690b508de42ec8c98dd50be245062bf85aa88df181407683310e7a1d043e3883307fa18f423786910b5a0f5425c50b5a16620c40f681f703d209cc291841f0c0a0c5c0dc90b521761cf43a088330c7a18ec34885550b5e15c43a850b583d245cc6ea8773841e1dca859c52304e6107c30280d52169419e0219067082638f2833c04301da0cc41bf8e2b1c7a10ec1f4844917193f4e2fb85aa9c8309b40a190b3035103d62be83aa81e703b41988389008600ac007800d01ea03ca51fc66117291f3e330855e81eb107c30280d504e6148c07a8e4321f21d543ae875b0f8e1d0440683fd217628fc31e846f027e3f4c71f40f58a4609cc20f860501aa03d43e78e4120ce42d63aa875d0eb61f1c3a0880d07fa42ec85a863ca0cf20c40f481ed037237846e7820f1c8f078c27e91088f9f09cc20f860501aa051485d873d0e7e1f1c3ad83fd106211bc23881ed1c623784197c589075903d6139841f01aa411a079c0431c8e010c06a802b1c7a104c3e780f481db010c02285310a5e0cbc29580f32282104c20f80ed1c793ad6107910881db450420f81c301d914462b9935d0a224bda076d0671d6a4d6c07652f780fa024a076d0f90eba1d0406a802b2022050c0765141a2824d547895141838636f46ddc4111b6936a625c81310985368e25c84c310bb04c4247458f8316054a288d2f70b2903ce0798511038636ec6de8d910c0a163c87c875b101a21746d8458f84de36c2288c4f50a2213cc015800f001a36a40e1860501aa0c5c13991411b4e163c1fd83fd087211bc1b083ad1b3a367c29b857308e213c46d1880d0e7e18f485d8691027e13022c7c2730fa242543e3875f105a20c431e863b0aaa163c278514184e618148a087c7105a18ec2ae8b50a283450430280d507f610e41b08e29087638ea9aec07d0ae60e7286ec27121ba050c419874121754d662ba81f522a14d5e34386b69b534d5c0e18da8a6af4d5c0e18e46a6af00ac0e187cf01aa03d687c875d0e8203d40a18e108f9f09b470840f389e600349ab87cf01e6419c75a935926b709b4808535981aa00ac87c875d0e8203d40a1901081e70354288802b0c0a417c75481fb04e603cc41883fd0eba1d6c2378741101a42ec31e8a3f027e1a44260905aa6af36e49ab843906c23c0c21d8f12a6af3c4c9ab836116ca0dbc781535787d242da3e7c3e90f9e44fe85b8360a08f44fc87c40f38fa21d0c13980f28f9f1f3c74e9047209245060fd91408f9f035421d935706de390c7228da50c0a07ec1fd87cf10614d5e21d83e908922d929aac41308223c6a9a9c36706514d4637086db269f190c35b534d89ea13cc1dd835f2697005c1d5508b807e06a23c3c07d0ae6422c1ce42f383520bcc3c38758a69300dc0188d9aa68f09ec94453458c264d0e23a9170a68300fc292832ca67f1c0426d533d8d664a0a99dc6910b314ce63ae874101d94cde1678a1aa66b1e5c42153338df60c1a998c2e7146d4cbe27a85050c894cb616d8aeca65715d42ca532989fe13dc2b55327865a439c2ca5325865646441fd50dd883e181486e5323846a15a2990c41b0cc618ea98fc5750e394c76238839e8ed31da42ca531ba47e42b298cc61322c1))) (q (q (ReplayFast.packedGroup 6 0x2f940898c768dcb05ec9c688b9147e312c65486e5040632549c689a52712052465146e5827e00dc9c686e502f20b1464a8ca70eba43e438c825d195632dc6484ca78e5a133c26983a900f2025a51fc1fb03da32a245cd31d02f511c60fb826f1a390fbe1969111012d092e84e935c82f711c42678a3f099a05ec1f788b9049600dc03e8573009a144c65386910b3220643968097027e12ea653d38708e132065f981131999092e01b804d11723204653824b21f1329e9b08d450eba1e8c6698ca71a19334e18b914d081e3522640c04d1aae33bc9b08d450c0a144c34a871904de1d6c406863d0822352245cc0371172303c62ec1c3009922e637488b900b2044c14b48b9809a044c670804126c235946ba8669019601dc1b2838b070a348469e851725ca103c3d087e122a51b7e13d829487df05ec0fd81f71a0105ee51f847102f600dc1f781f718ba0134605851926c21b7c68287a1101a013445c81c302262fba45cc04d0a324d8467888b9199131766058d6082f711c40bd8a3e8e5715fc0f2417ba6c21334267872b02f5092e0e081b9190105ee026817b0382422a0bdc037009a14640bd8c0b04961b7c3d2875f1a3a21561378c5c8497013428c817b18163434688924119660c5406c860d04c234743aa877b0ea2092c2b88577055a32641008855037231f20bdcc0b009a4e0c669817b0402146401b8cd50eaa1d743d186df1a1a3494688924119320c5430285770ea11b7e36f804c99ab33540e081b919ca34a61448c8e99b3032c1ef4cd59a3a07040dc826f199231e61448c7899a7185413d933c9173181413593208dbf4b9445c417b809a05ec36f81b90386044c5f24be983121c0418390eb234922e668a8d7b1ab6106c19646df809a07040dc8c7682f700dc28c80dd2706068c605817b09a205e426784d323521b7c04581c103860a246668cd519a6333c5f4831106d201f40208059065200a43cd88b9115e4d6c45a46df8dbe05d41078289061a4c5a5fdd11106510fd638883f50ea128fe9c98470940f054c25e447182ea05e4503847118d2055451f4bcb89a2134c29c8537188e46a462c4a3f98e601342668c650cc2108c69c8bd1092e282a39ec9ef092e2df2238ca07147e33645fd873d26c2133c6948d7f08e210345e54d7f9ad2108c5ca4d29899e35ec6ad84171afd1cf651f8a0719b22fec9b084cd09a2133c39e8d7b1ad210346c4473d809a1b943308d5b082e1cf25fdc04d1aae2fec3308d4897f7355c9b08d45082e01346a493611a8a4ba45b6837906da2fec5688d28a5d313441bf92e91a514d6e1f983410e214be604f81872427484c062524189a2134c29c853718fa46a46844cd9947e281c0268cd91a1a349468a8661084634e42389125a6c2344269cc4cf179533665038a3f009a449469c86630cc2336402681130386300a698c4d109a6321c8d48d30a24b01346bd8d390cd2422e67281130386304a6c4c4711792115c5e04d4189a2134c64791a91a8134e669c8d571af610849b084cf1ad235fe2388bca9a731b9436f84cd099e10b45e58bd1092a1ae45eb4cfd81ba095a62ec261195d28fe50393611aba36140268d6d082228fa503ca07238a34e462e8d190072013428b935f1aba01f418a84d1099e134c6bf8b8d171e2e0c19683f107e60e543cd87110ea201241a08cfc9aff4d7c6ae840f1ad9317669c86e51afe36248458c5c9b1b1334267849b1b19422e9af84211ab536362508ba29b13105439e4d7fa6be1b94266817502f2133c68884710e7a2e8c250815913f135860fb8ce89aa315fc2d44d4da39e177a69cd35f1a8a3534686841518bb13340ba8179099e2e3c5c8849702b227d2503d35f02ea05e42678c6918ba055463084711a72281c2068c649a7331a40a48c509a3b146401b81a899fb14d48928d34996f185406e827b04ad3206677825d1902334c1448cb6998314948454ca7899a05d40bc84cf238a4d6a1a4c0530a760d22636c7b926b930fe8cc8672979b4344423404d979a347461f8d7f18da358420a8ca71aa2013428e8573007e211c3cf90e519fa1a640fc859898db30fc6bf804d179a347426884cf063e4474660936118da00f421780d3108e1e943a180ef028e33f2645c05b224930fe61f84cf099a12ec25c804d179a347428e8ca71aa215cc2c6807d00724dbc9204bcd809a163437286df099a133c6458d39179935c637286df099a133c69cc6b709712f3669c8d6119163634026858d194e354437286df099e35fc35a841708e21a4c5e64d39a6c213440ba84cf080a45bc00884f72126337e1c5811899174de46b8853126fa05d421d8d3915a20464022938495a313442698ad0809b013461f472b8d6612e2026cd89194e3544267804d07de35fc3958d1d26be35842388415171d2b4602d838106b91cae1f7852d194e35446bf84d102ea05e42679091238a00446368155080a051497c8d6087df1acc9c3404d994e354403e8d891b1a1cac6bf939326c235841f78c0b1a3a106c56880390a420cb412c879b009a35c2568d3611ac2302c68e841b0a4600dc568832c981714bc8e54ad1806e148c3d2875f26d606a21f7d3611ac24df41f783f3099a133c5e48d7107fb115c5e5404d89a613449be843b1a7246a464587c70c0a329c6a8831507fa1c44024804d224a302c29a81130ea2) (ReplayFast.packedGroup 6 0x37760c48ddc8f871cbc97b437d86fa1f0a75ad09b10691fb68d290eb0fd9377638092310fd930fe5108a6d0c5e29aa04cc461012b30fc26e40038132000c04a4dbb870e016c6ee4d89a33213722ecc5d90ce635fe41d8822946f35fc17082c9146d35fe51482d5148935d631a863314f535c60c681529acb016c1af4837906e19ba6b0c08503c5355e01b90469a9307d48ba4d458a3a4332654c657195131c60c28c70868301ec1a04d4180724b9269ec03926a51e1637787849a73146c86e4d318b764c3a0b0c45702c11d2616a8748996b109c65a4c838a7a320a625c0e118951d0e24b874289e3145c2784d2d80720cb2686c51d215934060f992ca99e306149134cef89364752675c4c520d1333e2928cce997307d465c4ce9807e4d2230ec6570c3933860c091f699bf06449344cd5862245323f6c7010fd9334e38391c895df133c5774ccf807e0ca2666c517262532e603d9096996b14841ba832a995711d41d64ca98a1a142c01483550899329e85281069947197c2264c9d8a7a14fc3764c998c2a09e43254c958a863ad23c2c45d0f09323e0e890b4891704c42454c8b8a0213e42b24c838af2149c2874c818a8a0d7a63fc6e709a2113463ec05f02f931de136825d1d9d31c617f911510a5318621684331e2d316662c8fa504e63b4262cc26104be3c6a625c179188f186412b474188ae1d02616cde704ba382260cc2c9059a26fa2e3c5c70a1d216e380885a982f164c37885de981f027c2dc83b897ff067438684e297ef021c23e83ac97cb133c93b4ad1831e0c324bdc5b926e51dfe209842b08521dfc6924743824e060c0a647418df24a5a278c369238103be077846f8a6247140ba92bb023103be2a880ef001630dc278855101de1b949b0800b08de145c2058a3f183a30cc9b2860d01b210ec01f93248ccf10ec95f44f18aa203bc00584f10512070461040ef81de033c2378517081628fc33380d31979199e23780cf081628fc28b93831ab603548c5826d19e911a626684d319b103be278874100ca11bc067840b147e145c01e832b0f421f843d287430f361e9c07380cb01de10ec234828926be32e4069c0d304be462a234c175023503be06780e7081614e426884cf069611a4232800900a2199c33480ef030625ec24b8b9892f713440ba885b09b61ffc2d880c512f6296e154811a88df11bc3bfd35f1a2111be3bf80cf01aa146401d846f18511dfe2a886e50efe070c5f9477f82260704666446f88de33a23bec25f04da32ba300c26d04d23322278cc8702ea1544300877d18fa1dfc07384f102311df62a8877d0eff002c60c477d807e145c300840b06da1344067832b0f4220343be8c8308762d923bec4d1099e1dfa000c0010655180660c860118fa145c205855109a2133c005803525ca033c3d0880d0efa320c3bfc31f223a4d7c63a92dd191d1df621d8b8c8c0330640ba85510016039c66f44f18086033c205836d243a2db46478661190d033e568851914b6102c189853909a2133c269877f18fa3494139841f1a220c7c88e840522de32cc067801f003213fc3008505075e343488482490efa13c4107857719311dfe01d851914b6039c20584d1099e10cc1b49183063e4474202916f198a033c300825f04924c1c3bf4ad195a2296c9af8d1126be10a46ad4ad194b610742098d1494b72b4427b916f0a62296c2978d7095a34aec26884cf15a24bf42024ad183862ffc2098c0294b7296c6c2841f1ab9296e21884191ad1102e2a88c6108161d06073937a8817296c6758c0f0e8213fc2a885190016102c136803b03ee050c99c81a88817134426780cf01aa102c5fb4a5b870a296a3a0c7411896316462347418dd2090c14a8c8b18fe47fc3a0851904be081463f820f193a303c01d81ed00f606a43aa909b0ef607342778c2c8e83154464045398a6a14e429b874115a22f946458c1718ee312a60bc5350a7214dc5688be5191631646388c1698b3322c62c4c7784ba33aa568c06515a1312e26884d3189531c63a0853704ca33aa3a0c5370a721d046984c2d851232d406982488e8314dc29c87411a8230b41538c7098b30a2463f47418a6e14e43a0935f17ed1d0663b8c590e822b4629c853703862f923a0cc710a6e14e4276855115a231fc1448cb501b209243bf874125b2320608986e498ef49041b98c590a6e14e42a88c6109ca03548c54c598a6e14e462c8c771a81316629b85390aa210442158c5917ed31de29b85390aa24d7c5fb841318c131c629b8539188f15446238c618016303a62cd3610dc9312e65a91a918e9311e0ba922897ef13442698c83235234b25f2c4d109a62fdc8d48be4985b14dc29c92c51a61305e26884d3199e46a463b4c0f89a2134c6164bcb8f4e36ea52dc4d109a6464a51fc36d06d2345245cc51326011b960058c16868307c40bdc149012d002e02688b9001631c40e181c1181e044c670400b8dca05ec9c688b9147e0134625834114b6134c2688bcb18c206e462391a918b215d403d80370a32002a52dd38d04050d069c8817a80170c5c26884cf09a6296c52a8a5907e60d041f8800a98971b942ba817b271a22e451f8037009a146426684cf09a60ea41d3801709fa13d40e181c10372312c8e58c810b2a174c2ad83e3065202e4648c7a50e5e4c12625c07b1026426c0e682052212)) (q (ReplayFast.packedGroup 6 0x45327a9c2cd160d372e6e581c3036e3d4a853c6e30dba1adc32090dd044e429a2e3c6e7033e4afc2e350a78dd61b743738293052e171c2a390a70405474679c81b71c111d162bb87451069177e37e91d10bbd4fae9f593bea7e341646ca506383ee39ba7b1ce8103da3d8a7bed0631c7136560fd8d949eab3df40f68eaa9b9f373c7aa81b71c85373e0e181b91b9d4ed62a283c10ba129069da8a40a6df4df49b751e9a7d647a29f7cd9d06d23692824c37706d641225eac55d0ab62f520ccc199054e1b9c14b53ed819a04629f5c82b27794bfe03f92fea7d310ac6d949a7947a269c1668a2e9caf07dc0f58e569ecf3a140f68f66a7cf46b407a4dcb9b9606e471f4e5d836e3972799c1bf036e3cca9f2cd9303da36fa6c9cd930372369282ccf21036e070c0f68e5c8333416410b8199047549666608525007e496290ac0d5083a462a798ccc1242a333a6e6c28705120a126e0cf311b8207040da8dcc9b8337046fd4f31837e070c0db8f30a7c7146428f852520694f862a391089b8306e46e04dbf9bbe06e46df463d8c0a18f29efd3df1c1a06e46e153df836e070c79e53dd8a4e15a29edc45316e54f666fb81b71e5d4f5e1518b1ea7471b8c36e86b721ba19048cd5205804a068c8ce813ca0c706e46e45059842e08ec1529162a0a715742ad8bae9e43070c0db8f209b2b07bc6ca4f7f83da3dfa6f0cde11b4d40e60f792049eeb3dd40f58feaa04b414c816903908224092829d053081e109c82c5053a0c6106c829511b807a10cc88d4ae78c3e4e8a520ca4113bd28ae51589d514720b5c57353d58dc61b7435d53d3879a4c1a8eec6ff23ba47aa520caf105ae29029e8c497171d28ae9e882e3059a28aa9e8c9a30596271a9e7c45d13e94f360fd8e889d173a2c0f68f6ca7970b341718a2ca7930b5c57453c78dd64f169498404a787454c2ab9370a783155c2f04f0d9e1a106c77d53bf8dfe0c1a9dec6ff0bbd473e8e785dca77748c487153b986d63a7226ec1890e0213748758770a76b4ed44e682cb13554ede37f85daa76b0b8c1668a32a767195421f53b1a7620b3c17389cca7632c641668a108b9b17349d88641274d4ec637186dd0d6e43743209154963b2c7416782e713a12c7650a82cd16394e66373939887f71be41fd4d898df2115c6c4874092ff254c4bf53af8b020ef41d3538d8dd6160c0f3938d010205f28afc62d08ba127c8af497385aa2ba24b4c97f05da25a24a9c95312aa0b6c4b953ad85a60b544f251f5896647d254cc09f013a2a624a9c2cf05ce254a94bd335252d4eae2bc85a693bb12544ee53a9831213729d3c579274b169428740958df2195422b8094a747039420453a189621ad29cfc101022d4e760808286869b014c1a6539ba7360b841738950a737257416f8970a14f160c8535399878211329cbc35100c54e567e48fd506d23efa9c9c2d315cd1a8625186a0a72319041288280a71b02149b553898a0614242e853878df60c0a9c2c9df15e20b6c5a45339859e2722579c54506c5278699c8ab115e60b4c4f04e51814e018a017c02d005e39429bed37d06e60de4700537d9fd20dd4706537985da2d329b7d0031fca0ddc704536b8b06079a9b2c49709422d9a9adc54506b54d4e0cd84e2a69313cc9a44b4b9696278416d8af2968f19048c349d385920b7c17089d296472c8c5a3845908a62c829a7c52725d14d2627a85d0a67b0b7c1708a14a6734ce44e082cd15494ce616f82c9139d4c1e2809306a64b16041d55069801a003c05b44438caa0cec8348442a64302140be4c7f8dba1b9c2268c7f09c52d1e593845116812c8e5a38b2308be2cf263fc54518fd202632a8808a63b093414a4da186ee368298bc62f0c5a26f2925c495158945be16f924a98ff45bc63f5313854e4afa987c4ff0a0a174245ac31f0636112445a499f933e26741668a18933f0b7c164899e9ac30b046b082c28e9f12943a753078a0e174289cc12505a644e2149c19f03460a4a338d1990ce14c0637186dd0d6d2026956867d05b6212434f47e78fce202297ec53d0acd4ba629e8564a5cb15e42d545c78b96171a96cc2ed13414b2e18f831b088d22f645d88bd0a1d4afe12882948d871b0c53a845514e11b0e230845914dd19d633a845908a229aa33aca6708be29c2338c6750d8619c263fcd6506b60d7c08c801918fe053c083527f8262102238dc13102a90436086871aa4ef18b434f526f83062552934c49f14c5490604081e2a4532e045b78633157d2ece5d986331599489e33d81270e9f1a7c3a7814aa43b18d456546a1a4de1a82903c2e7135547de25a91f4a3ab1be426e51c9803e006405b51c1849a1ed28d2c6f3093e13623f6c4a305ce1fb22ecc6f70bb1460e77c8f0106d23c4a8bac24d22c945be006835e9073207441c51538dfa13728a6c6fd09ad41a60b583b8a07f40fc834434d8a760d3288ec13b02661022820d02d06d2410288ac45f0c5a19d275aceb50ea9444694984089c77049c903927e9c53444471d8e2906ce386a888d11120320dbc816511186d60dd482050dd8dc61b749a743e987d210da866c27308664bc23a4c6f30e9142b68798298a12f2e4c2c98b9681331be404c508b80c24422837d3350ce50fee31783fb09b941a671c906f1c2d38ae7158e4506d23872823cefd18c23c6a78bd0e7108d) (q (ReplayFast.packedGroup 6 0xb8431782749eeb49440a94e659cca3dd26c2c3bb1b7535b601a8143012d357616d8ae89a330104653814f2181312e376829705320a9c15d8c4a997f4e9435b45998aea166261dc9f5172e128c5c84c07a47e4b3209cc07b0e21033e65f8c3b006e04e460380cf071e04e42348c0699f349d441e4c898bfa0f8a09ccd5d1b0a148c61d8037197e033c0db8c890a8635b468c8139107a1e943af8cc104de33e26b6c52b071242026aecc3b006e32fc06781b7191234d62a18cdb8bfa441209cc36509a2134c1bb836b009a04e469a4cbf99f207dc61d4c698a4e17c42d440cf809a07040e181b919b6301c0778d85197e31a40678273256a19846b64c69822631a265fc6070c0a32fc9c18d5ca087410c20d903aa93b14bc96a50eba85243ac9df549b826206442598156827315041ad4135827204d2a4cc0830755525e0c58118a07340e425454958f4e0d129c3c69f24324e1aa49c52d0b4d524614d9132a91f0a94899548d899227daa45c13b0d1e0b0aa44cd63083a347aa43c54125c5521699a866ca90713ec2868644907320e433554818a620cc2a3fc5290c8951f66b7842b18d504d609a8028a8df51b4a37547ba8f6109c21184111a2e11d4687547b9a26106c2168d5908ea35aaa3cd4791add497692e8302a8f3109c68d520d82764832344c6890d16143aa2fc52128bd51de29f86570a1d51d610784eca8e710b46b55453a8a65172a38cc0108562f8aa37cc67085635aaa36c4230862318aa35c0390736434419454698bd21bb203fc4cb098e01fc2bb83a0a8cf13f42d554658f4e4b9c697546380860e04a0350ef83fa43ba1cdc4cb098e0e6aa2dc4c7098a516aa2fc41b28bd51868c8832aa8bf0cac8c8945d898e132430283f6a8b3131c264841b0c0a5164423545b8d26129aa2cd19107ed515e3d38346a8ab1324262841308ca5124a29c7c70fb551463f087ac8733132c263857307314b9e26584c925cd513e3f08464873701f41cd544d807a107419391912891512e0a284a8a893131c26480d507f1511e06f8028a88b013c1a342498c1a0922a21c4790812101432b844c954315cc1cf40a381462a82197c089065d3dbe03094429d9b09cc1308ecc9baf3dbc7b983711bad3a6e7498e9b06d23aa2a21c54d06bd510632d844ca87f13f427a856aa45348a490e8ab70c5e2db295ac52325694876316921ca87b186c30b86ec94632e5c561862f17290ad651882b4a877184430786eca52f061437d9297060d50e60bf82ef011e0532a1bc67b09321a6a890c17f224147ce0c291f2a373028c8dc53bb8e024eeaa1ac1970e0a1ed485b84e309622b9aa19d10f0f1e0bfa9ddc18927754e962cf93a4a547061495154318b263f7aa17cfcf1fb2106c7df542d854e422aa15d2f721564d72951d2a3018950a637e9298a84f0e14a0354258dee4a643fe87ff1076209433594238d9e1782a10c5bb013a4922a0fc4f309ee112c226840900320d7aa0ec6330c5a2afaa0dc5490dd9506664e8564a82f452c0aa54158a5e424a221c4590885504e07f80f9016205f40969216a823067c111540fa2b2088a912d225053150362dd9208a8170b541708aeca813061418253c18202056a3bac5bb041a1dd4904c6f727812a862de923724120832221c5b90dee155c2f0882310521f642214a3da546030a221c7c5088528be3098402932f265c51e8a21059228ba51ec2dd05962a824cbca3d132e2ab299bc5570ce547e68fc80c681ef16e407b48a39146229c0144a1994324cdc513540780b601da837d06f060d50160bf82ef011e38eaa01c0450d7d50062c283a6a7ff0aac56853c38dee4f0a9fecca3216e13b485653fb832a458a918c6fb0312438c2309230a4131f143bb40ef81de013207bc6ff24120c02078c0f7000a03c29fcc541070e15a29d8c52709fa159a59dc20122812bae6d48d71098527664ec8aeb05b62cea509c2cf14254e169d89384a7e710cc92c53db8ab61772036c193020201b40a94d7f9afe19aa6a0c5171a8134f628e8d3c9a7300d469c4161892605825a3c681168d4d3e2f2934ea41f16f49074cb5806632d2989c659262547de34291f6a117197c14b44ed8a9a422a02ac4ed00a90fd618b83f496eb4fcc9ed8b7d089e2dd2870d0e11fa932061e08c80a7ef07040da8f4ca7eb06d47a144d98df21362648cc9106513a2e9c48e8aa7b74fcc22e93daa7e72da45b6845716c939960fd81ef1cc94f4e0e287610f212c2659a8b09059a27f29c4c1f927114f2e2c083a6a74f28ec9e589a49eff3dfc759538983f607bc73153499e7e06e480745d1a6a60f7229ec53d0ba14c1e1a78ca2a5d341ac8d18429081e3c3a95fce8903da3daa8dbd00303723ce28a6c043066d43762978334a14f01649f050398fe21e7a0ccc0cb0331395e0fb81eb1cae06e47364f55a02206e47a04f359e6a06e47f44c83a06e06e47a346df8a4200f421991b70c7d06662f681988b8f40e47aa4547a7e2373a0ccc1990b8e089c1e89349261e4e2498382a70a8e0f5c9748dc08a8f151c9d390a68bb315642ec45c78dc61b742e386b71906047437386de9907171c37186dd0d6e064c13e81188dd704ec25d45c78332089c37186eb0dba15e415385c7079a4f4c2e8930f2712320c8b68dc08b8f0a9c0cc85a5044e4d3c1ee8dc1234e171a6a6c6fd1a9a) (ReplayFast.packedGroup 6 0x15de2b98577205a08047b8489b81960e5e44d84f90632140418d8397210240fa3a1c24d05210fce0e181b71e990e5e1f983970e86070471c474391361d0a1cbc397054e37da1f9c397054e226c0df84f90a02070c8408fd4872f226c18c83971c2e0c640e1874320550e5e44d83971196229c1f9825d03861d0c80148a791360e5c0e181bf036e1d0c7ea82891e991d0e27c85010ad50fce46584f90a0206940e181b7114e3e7c79285690452469a1cbc8d51bee149401f889b119630b444d831b063e1124487831d1c5a38cc711850b004e0c3c14482571b920ab4029874307e60fac195879b0f4e1c441cb834891ab0c7c719889b1196142c013831b04b6379c12b8449055a243c3a183eb1219234e2dd85b9118a548c48b48bf8ca21954965891e917b1c4c195489b86360c641c885fd2945223e78a841d20a921e637086b690eb0634946486f896254ba0a6c14d045623e23ded4d329a11cee37b85df813e16e42ac873a829b23e443785df10ee23e4152814d10de21b424895230f7a223c44d822d112e16e443a822510f921d660b88291002471c89988948f7b23e4152850b09f219149ce45df90ee0aa443684912a46142c27c85070a0208b411285a922661ef42ef8875115d1ef618d831f129a236c4a3894b030e18bc1508449126d177e28584f90c8e21e42c987bd05d6234c46b85b9030e177a43cc93b129254944a747bd8b261ef48098fb504d6235a3a5c22d07c5053647c886f10f20894455822d02991d0e18e831f11c24834488414d90da023c0bf84912a460c7418f87431272253404f80c30e66443ca1c814d024e23bc90689428e8721b4047817f0922548c3a1874b127623cc04f812505ae46c23a5c08f02fe1bc42c991e72a56239a3a1c31f063a4834436808f02fe1244a91874b0e860bbc49d809f018616c43ff91c7291e25223a1c86d2a46523c3a1474b811e05fc0d288dd11aa1bc42c982ef1c751d0e0478491117a437c4a1894d0e961d0a45ec94712922504378940490f323e443bc2a927f521d645e897b0ab222fa439c1c31cb921c60b8830c90df23e449f822d10f221dc2ac88772a4621bc4388bff10e921c643888790dee16e422e887326e2135a439c4a10926218493d8872927f23e449f925b22c6142c01384f915a21b6c36c86452a5a083c8f08295273a095aa96c6db052d458e0c79162a4b708b418594a302b6548c18c831b253e044c1c883e4927f54b447c4937928e252c6c4893e8e9705fc3a5910f0b621fec940925b126d54c639c80c4aa5f0c7418f8832aa5b548c48b888b013e08b449685b9044a22ac93c893519a606944684749a5021d24159552b813e16e493c493daa561294251893caa57224424f8894aa5303ac31a874eaa4f12cc93d53c388c24f0aa92c55912f552c6013801d00460054a5855238b9e0c6c18e80b5078d5486827902908364172a8fc31b063e1122a8ec709253d49ee098927aa4234a6c9089234a14702d4851551b83164a32968c2e7258d274e96389d325a11c6e0c5871aaa3312944fd5517859e457aa8ac46108b62d02a89c52d0b55544613794d0aa1f1bb424094e6aa1b1ac435586ecaa170f3c6b25509852e541e2a4865f25c50df61be920ea31f0aa41484ecf8552422a2bdc4a30306463a2bcc5790af61bb25a5cf1504c23b3a58dcb4b1427284c4e782e71635284e1668a1281cb039485b55058c261022a81c0810106162aa80c18b2826046aa7fc173023549c693894ff1dc6109c77954ff885210ac7f640ad815a021c0be54fd85da2bda9abc70726ad53ee7de84111f8d53e677f84231df53ab67528ea108363ab2a7bc1e303be161c16154f59dfa10ac81b54f388ea12faa78cb3308ba2cb28eacb3308ae2cba200c03d06510d4e18d835308961004287508da5fe423441a40ed8d7e03b419848218e26333a34dc18723a9176e34d88210bb544ee89d80f0a9df197c14c54ed84b243e223dc58508f60eb2a75c3bb1edd53a61619302a9cf50f4204544fa89e1eb2a72c083077e0ea2a71c4ff09ee1592a70c47b2801537e23e814f097553762fe856ca9b717f41f0534da69a0eec849800d001e4bec1af54d987760d7aa6bc61329ab11d420454d384c209bc1398ecaa9a3534412f826d1f295346779825d1da5533e8448aa0a99b128442d51f9830a0b8c04791f8a3c7478c06053378caa116499b51eb859a47aa0a6c12505b6053271dc49d1c754c2627a9308a9974df481f54c98a564b6a963d2c713a64eb44e2417b80fa05eaa63c0b9047d531629385ef0b4d530e2168d2ca9831414204523989a248e2a5fc4f70b4d511e10a91089bb7148c6ed40c78082511a060c0c102c6031aa11c6f70f221e4c41d8825284619caa02c593280946fe27991bea39f473c8e354bd8bee16b2888c0b5287a4442990c1df01024c82a5dc2a321c552e690880c4a96f16eca5ac6fd26e250a2a59c47708052ece2828257052928c6518921d176552c647c88f5005152be2ac81c48493036412454ad8afa0eb2a55c1eb1cdd52a60d082029d9b3b347cc825f1dfd4b2629285191f853a9620784271d49024601b81a925920242a53c5270b4e529627e84f50acd410e8219014a947140427c8566a943140c27d8566a93f142427d85a6a82313f427a8564a56b0684a085275994613b48454275853e))))) (q (q (q (ReplayFast.packedGroup 6 0xc7e0c1818102fe25f218ec1a104720c6e2fb82028633005405780b3023e031c08d430f861e0b8416f8a0c861f2b7417389bc856b1bfc9ba42678a420caa0b0c3711f71057e6f883691bf5042e1b583771f9504266ca8de081570ddc7bb40238e6e1fda00ec633053e4a5a00ac01d06ca0ad400a893111960c3c18c831d063e239448d8929100e483449b951f123e0ecc32a887510da061c67587fd0fb21f4c0118441111612ec084810b20463a8c01c808f011a1c5c38887290f363fe41948d6d0a4210da011c01511ca04bc0af89310caa0ad44948807126e1be448d88cb0a1613e418f87d3107645d432588d10c663ffc3378267086d007615a801506360c7418f801d11ca24a4403920d126e12ec22484b8803b00740c682b502be005449888cb0046141c4728929100e2424923812f015624dc48b81610ffa1f6419f81e903c602a490d891f076622fc19d843e867f232c19f401d9196007225cc8cb063e0ecc82742b5aa3e24c4465831f056a0ecc48b83cf079224b464589090aae414215ac2b50767246c83a8806856b057c00a82b511ca24241d9928711150ece1eb886d11960c7c19f808f1d410ad615a833b123d0ad6465831b063e40ea0afc935100e12e448d89310c5a1bbc15a84cb0a1613e432288cb06360c7c33d943702be21446bb8849076624e43a944b98972246c24c8806897312e4403867b1196142c27c8645123624c43168d7702be0ad442883b30dde132c34f88490ea6547c4988655123d2146465831906360c7c8214809893e2fa226bc5b924110ad648d8931056a18b449a42b5856a24a448d893111961be449a849f09ae05843fd881d286e201a26bc4d7100f005418e831f11ca483449144d7919624c448d849f02c21fec40e86f90cf61a7c25cc8cb03f20cfa15ac2b506ca246c28584f90c8a24c44658935122e18b41e7892d1916155c83042b5922e0f2448441618df2135a0afc8cb063a41320a6c687230d009e37086b8802b24c4428850b09f2201c32288cb06360c7c0a680152a4e246c491862d0892247c1f59054802b0534428801529620b3c4988809112218b428584f9100e19144659006802b523c428893110122244316850b09f2201c32280270632005418f810711060b548c0414d82c220244988851112a2244437814d10fe52c4316893d0dde19f443084b910fa0b648af869f02be0ad2430c8091262214444a889110de053443f94b1039221f425cc2330462225c942886082c324a425c927b12620c6c18f8161123512e618e831f100e12e442e86d91262214448d892910de52c401393ff055249f2437c67d0312545a428c8071269202640388090cfa24d2404c807101224d4252891a9013201c498831b063e24d448d86ef05b618b434f884910a21e0c3cb8ce1029a52c4462921f115608cc49688d30892201c49889351236247c377862d09922022403c807063e2bbc44588072a5e124443789311196246c49486f90306465c3fd910f22722344669889a900f2444491893b100e23523f3c6550fce04a2403c67f098e0bdc498831b063e246c24d893f07aa24b440387b30252243a49fc91b11960c6c18f89092a3e247c1f5833b2075235646a89109277248c33f84c712220bdc498831b063e245ca9183cf0792231449689090b761bdc2ab89392141201e37b831b063e234c40389398caa243a49bc49312352446498831b063e246c494816192460584487c449123d226e8bd94b090eb232c44d40ab89a602ac43a490d854648c247cc24d04fd1fb615187ec91e71c2c56848efa0da3bec209902291cf103477b48e1a9f6109c2078fd091bb062c8dd48db8ab2428246bcfff081e3fb246ad0d31115232e49888cb08a6246a465d51f123d22d67528e9108223a62459c41308523f8a457c1f724b1229e979940891470604093814a906b19ec37a869e8e8b08bc03b472382f21bb2326cead1d2514062fb824087ff04bc15f43f59fde0da480143f184ca33021cbc4c9098e0ffa19fc33f06ca0e5c065801d872e007400a807687db17dc2d34395a5a2274a19fc33f072a0c647f28ccf0f3e439418f8ff707da401c20d891a87db142c27c864d063e3fdc18e8ff306323f943488d0d200a1acc800952f20e50e5619f88d1072a09b4137833f0a1613e41f6864b1e290fb60138015020d0e561cb8319063a0fb41ca901d199e1e943af8cc104ca09b47e681131e0d0fb61cb8319063e408466787a50ebe3304132826d1f9e044c7854395867e23442858027061e0c6418d831d063e0994137826d07da3be463b8ed91e02149466782570f361e8c906844905121e9c491891f1d7e0fc429d8349072a1c8a1f6c3970a1613e418e81132a3e246c7ec891f0c9a0fac8fb8922867f0cfc12c8f30867f0fd418c8501063e0c64810831d203a0c6c80a830f106a3d0c8d3820f116a0814a918f71115e0cfc3a283ed116520d60118027003a00544518319072e06e41c7902a87eb0c6412c83f50eaa20d40d480371d2520d618c8501872e13e4280851f0a3240b481585f10aef0e3c2b443f5863214041fa851f0a32148c816902b205e17c488243f586320c7480e8577063e408418d9015061e0fd48d38f4327ea14ec7df87510c0a183481782791f2d0fd684e909b0aee081441a8f71041e3d0c74980530a7600dc03e83f5073d) (ReplayFast.packedGroup 6 0x22041038301122a026c44281ff10f622da0ffc17f004a02740d0808f271207fa442c09b034606848ce88e910f717dc3a0c7052455081e05c87410346068404d919d11be009445081c9040d217e05c887310be0b3416b8917114121ae0128863840a08fa42fc1a30342026c8ce887311be232c3a0c0b9122d0c063a083010346068404d919d10f6217c119888711be0b4c43188c890bf0c0443d87410346068404d919d10e62204435885e9103009410294c690f7068404d874103464674440887b110922060d0809b0e82068c8ce82cd05be218c463486b846223d23b8c8f5046221aa3a0c92510e6068c0cf94ef013623d43b8879110760a4414c829b0db61b8489b84910d72188c48e8741125d0c064548301004a0724446430190e623d44468301059a21ee164886311010c0618081a1033e3c7c27d8503122a2422180c87b0346068404d919d004a081445088bb047208ec465870106021e34889891e911b068c0d0809b233a238a43dc1a30342026c8ce81e910f623ac44688df119600940f4820511a122360d181a101364674012819f111a219c46193891132398c73788ed0be2395a446c1e90346068404d919d046e2394487487b90f60b5c0f48025040a2234468c23b112706840cf8f1f037223447b5488d90f60b5c4788237121d21ee47881e90346068404d919d11262234165887b19a6221a446c90f03d2068c0d0809b233a009411b888711961dc43c69113246a2232478c20711112396669887a9137068483148998b761bf4929912e840f068416b8e63011e21aa04dc2071132026a446c3d31119226644c820703d221cc0d181a105ca0bbc44d83ff110d226610388730346068448288e505960b8c44c88f091cb081c01281e90a12068449188e511e207240dc8f6b18d23a2a491c207033e068478f81ed1cb1246e3ca82fe922f068448d82029117032c9ef420790e600941028207111608fc48ac1a1063523062fe93de911708d444548ad89f6140c1eb9322840f081c4398025040a08e41ed823a840f23944398025040a245c45088c1113e22ec37a82cf0ee21e3488989150472081c8dc88ac840f444c0128207123f48d4456c3d31159081e0d1819f004a22ec2628207255a194414c491790e613ec28481a10406245c48dc025040a17dc11f4917846a169a180c1a3033e177c1804915804a081411d491180724b32487c4fb033e140c0d08f1f121306e42b38f6a91f7063c92748c58e162312472c1a3033e068416086e1053122661ff889891a317c474548c5832a4e3a461c885011e219a445c4fb0a1206842d3820290e7068c0cf918e813714240d081e91d1631a4445402581360094492409b9186026c0548227256a08ac462887311a2228446f889b05a2066446448d191a20b2c17282dd11e2066446348d1913e0b3c16488c103322272462c8c30136089c454809b118608ac47a88c3013602a495a80cb044e08bc27d88d125ca2312468c8c301361dc43c988250e0202a495a85b3045e070c2f0892a912f4fdc870474b8ab217820f8c19f034207c204dc74b013507c63a293e503e23c8243dc89710f6227c174888490f70b44169887a912f227446382d71101218e15381a3033e0a4204dc8f51186026c01288970346067c0d083e30b8a08a411188d120e2124442d85df85360a4204dc8c3112e026c43181870e9623ec47289010dfa528448380650bbe240a483c19f27bd239604d874b0342230c11488a110d317dc745474b9186225c012874a90c7230c04d8869045a239443184fb0a12068448385a91d15241e04d886911ca218c383909f0556069443248e5844a230a04dc0251186225c1f187710f2a1ce40c488c3033e06842e282290bee17f4111809b10d60314032819f0342373c9f888a891ab11748d248d3813e4a8a42fc86910ce0b3442f482ba76e20ac9b648d190e6232c450888705ae237a465c8cb10f60b3444f48cb85960b8c44248c58342042245fc09f10c122ae0c293be9137228448282d911bd22561518559056921ce0d181a1057e0b040bb86e325691d160cf850d90e6364a012c8c309f614240cf85030342009411782270b5622a41eb80cb0ad2151a012c8c3004a241c435801b0342004c2868745045222a40348d950bee3782286c89707c1009643580251136143437b892e8a1b222428689331186225c48a85b9013e068444a88a92712448244ac8c3112e24542dc817f0342089443688f511c60b348f4858d040514364618897122a16e42e9809f03421a4493c949f1155009644a84b707aa527c49584b30a1a0094204801309f6424448c89330342520c81285931157080c454489b87aa24aa44bc0b50b9e4ad244ac1a3033e0a6436d9176912316e49de488b833e222c447ce5903723a22445c19f034207b478f81b91ed5220e2d1820290ff40341308f8e90fb068c14d810104fd21d6385830c90e317f42b3486f9e8206dc708486d834606848ce45c98b92088a430c6fb2545201e02094068d4b156440346a38d4a1b0435144d98306128c26c48518dc21b6c43882c28047008c94e406d802a01b2424c5cf2649201e0c485b905691c5e107823a8cdf468c83592e9111d142e02180768a0f1bd49b4830089f31c0495144b985c2280221fc4a310b51036213841120450ece2118421081a409a19fc2db1565)) (q (ReplayFast.packedGroup 6 0x24a4690493588de34543bf935f1a2203543008d5692531acc503491f926a300c26684d3123e070c644804c923f247c60189291a2a0e2462e4929923e0f644948c03006213442698321036e321c8d483910a8644146bd8c3712721d743d18327083610cc6ad936118c924e617e8cf4923f300c26684d30386247a494cc0309a2134c1b2892926ce0132494c365125124d649a8601159624e430084cd09a224ee22e845315bd24e630084cd09a224de56c845715a924d646c80cf099a133c975937a9267083c101493189ee159a497c77f125e3494639840f26c235a2497c77f084e10448928c54925b13342688b749253133426992ee923f4bbc02642638a42098a487c6051171136627f864a85670acc26c485586ca0dcc4874601923e18043bec0ef03720132300c91f0a521804494885519321df40898c4c9253247c42a825912522fbc5f3826d0c2a2f84932800a9257002c61b49299252013448f81bd01dd24a648f81b70a52180442a8c99120e31d248fc601123e34141368c730226304c48f8855198a18040db8d28923f09bc1398c510c02044c1378bef10aa32bc30081b718f11ba601c832a8c0318043748ce504de3322374c6e91252247c077492982ea046c294860110aa4d1c656485584ba090c3be824310aa24a40058c2492530964491c52924ca13fc438460185361ba4300891f83560a5a300c91f053603bc2948601123e0a6c3749347052924860208106923f09ac1328d0484c7098c8da491d8dd20a52300c601189e0994628485590aa341412e8cc49233150c2b44917a63605ea3e7c5390f9d24562f89122921f28fc26884d31a2a34241bc919317e51cf639e8b7a902b10ec40a49099a0a4ae465749078bfa4652482ca0508ae282a481c00b1865240626684d116ea118447fc459178523f622b8bd691b7195437b88da91eb08a454948f191d623d45d148d991e2236247acbad09322e42478c49102ea05e40ac48eb91d6127c2498ba691db23a45d68ba3093a27ea474c8e9140212544fc48eb972e12545c748e9892e128c5d348b7916e2b3246cc4cf11b2239647284a127a123964fc849313e9238e28284f70b55237e30286071a224e0c65948d9899a27ec2668d8d1721234622e9196919b133438286870a89232e14b8299054e095a464c5cf09a6444231ac635094a1a7a415c2a30ab220aa428c2a510a24c72463c5f528d1230e042811502f922ee2768ca2916f492c56348b1811e488a456c065023907c60bf81f09153443ca1c469d86ce3a7214fc6f10c5e0a7c34e921926d9228609d868f254a101c161489f811e482a0aac81f02a92276044858903c5226e12b8e8c816702cc0144899854e046a449c18722bd076643e81d926a2143a446c187228d222e294861304fa192a444d15904524c0a443c5030a861504442c0630051220e728802891031a1435b45778a8615da2a2c5452835005600a950090fb00549d245cd802a1732063c015018d21ee00a8cbe8d1300543444873802a51da09ac015026921ae00a8f7490d300549284867802a504a432c0152745218e00a925680e30054038424f802a093a42fc015242d213600a9154903f00549394773802a423a3b8c01523351d1600a884c8de700548854029802a00a2287c0150a1d1a962ab92a886fb0cec1be46a183723b722efcf211b7d07fe0c181fe8bb30a8c352440d884610321cac2fb072915be37b93368a1306248754337813e47ca0e4c19703910c7638093a88603186ca5942fd806e376a17cc5212985082e1008772840f0dfc9a640b1802a081401280b080ab13ac02a41ff8de61a820f8c49d244d07269cc8c7e82c71bbc88a409b85924eb2010c0b3272d006e0c0916e80270684010801310d2006a010c01b0136068444188a88037004c00d819f2942222a009c013115200842e98013004a13ec284888d039216ac0d093891135008600980211256032c2fe81f11151004e009802101360684101858d046a02e40d1919d004a238c3b8892b059216ec9f583011199004e0128021046208d40b189010b7607fc0d082030b1a068c0cf801329de0a6447e89030ca2115c2ec4013804208c400982070135058e0128189041616ec0b1420b8026008411a81a30342026c8ce88ed128a0b2425b93c111b1058e009809b0342080c2c681a3233a434c0b18025277a207c889820b05fa06240b282f90346067c47582b1053219442b7430190fa004a103d0d311fd07fe0d1819f0bbd008643980250036081418e401b90e621aa009c8890602068c0d0809b233a0084009886703fe5284103819d0036241c169948f10c9081e012801310c607fe48a81fe802707fc11a82310602026c0d181a1233a067c0098203115a081c24884b1066e1acc47a892b11c6248448c91eb059a1e5479a8f550e9a10cc4514207833e222c0cf80cb0e8a05246e541ff9152026c0d181a1233a4e24471802509f614240d081c905ae3db444985aa804302e442f81ff00420c040ce8025040a08f400d85fd120d008618081ff033a217c05c8503046652a400d9123120d006e04d8301099a0094102801b00420684009807722f20f2425880b7240a05f20ffc85f0346068404d919d110224540ff8869113d07fe440891510f6081c42f81ff02fe068c0cf829105360bfc3ca82a70e9a22c48b7889c90f7) (ReplayFast.packedGroup 6 0x19ec2834e578192134a728c54518d122ee45d94ee9c773cac0dc8fb29c6706dc7954e2d9c16070c8044de783ee07ac73549c393ca26dc17289c285af0b5c4db4de185960b8c4e44ddba0b24f926ecc2851baf101c33749b585960b8c4da4dbf9cea07b47ad4da19ed207b47434d95805205f407082989b273d9c0fb81eb1cd136362968d569af704d44a349e9894627a26bbcdf903863f6a62ec24d18b935a64728ba31722126c4fd4d5b892e2d5a6abc6e50c89312e2828c4a87a717dc1e94d299e5a06e47e14d2584b21922690ce8b03ee52aa4a6c94d1d09346627984ff0c890ebe0438135075d3456014840b023534469eb8b5a9a132b1c5f48aaa9297252c8024d059b2e07ec6fe4ceb83ee3a0266cc1f903f639d24bed3891efd151e25d888109850f4e06583d307b20f6c11780c90bfa17b42ff80cd19b204242e385471ede25f4651836f16e933660f48ceb10ce05f415e8263051a336267ad4ef1ede328a675d14302f933967b181fb03de398266cd3df03f2373a664cb57226e2c7a662c2e305de0b5c57b4cbf8e061ada4f2c2dd05d20bac4f24cbd9722216c5964cb3963e4eec5ab4caf985a0a52656c045282932a622282628b17162c287461d810a07921a9cca906a61872653c5270b5532763009104991720ec3f44c898dee19ca643c6e50c9531fe61b8f1881cb03943da4c7d8a82510263cc58b10e531de820905e93bb128c4ee4c758dca4a0a639c6ed22c131a6005836098cb30b41314c5998b24fbc1bb93b887f7061c1fd4c5d854e0a5262cce8f1d2a0dc46cd4c55885e2472628c91d08664632627d2390cb6143a626cc591d9a0dcc4a448938a0a079234ec69d1d1e0db474a469d86e61a723c2c18711261b243c24c4b89ee16ba623c3cb23512f5e0ca8618942b39ec3308e7e94172f445eb84a31415283e50a849f141d31162198431205130de214842b084a40ca619c54506bd30b632e86590a1d123609a848c985316141314c258afe143a610c081016d2fce7d483731f5d198e5f986632022199480146638cc619a48034c1d8776445a60bcc171fd20db47f04c1786ce0dcc7f840ab9bae305c0558dd8982f0da41b58dde98272da49b289e898073aa46d08e9297e73edc7d986611f5d2fbe2bc88d90b5d2f9e29c828f0af2143a5f0c18b24352f2e7db82731da92f1635686e497870f1c1f14bb98a5e16aa5d3c11502f92d2e434817c968b03740144adf8de61ad2361c44d0d85292e0458028947f00dc97b4a07a8a2118a502c7e108c5274e04380830c05265615b820292fb25f474f81ed1ef125f60f781fb1ccd1216242872292f74f4c183494f857a079a237c07d08dd25360fc894b83ee3aaa3f6ca27133a286c3f68a2492932d2c139825f1f411b0e3618a511496115c5264137826e04ce0998028928f021c1d64945a43a117424f905c928703ec08180b08153064c054817c92830a9c9cf4851849a214249fc5ef0a4e4fe249ec42108c924e638284b109c524d6222847708f2098c0058c8082eb12940ba492f8c5a1294351492d8162088a495c20f113924a602e817c81a71494069491fa116101a48ec91d123e3c3c2168ef6923f105420b8efe923b3c3478c48e991d22fa2463c08502f9184613993f2843b08749b545a98a5a4a0c984860f0c22231c2d44909870a1132005c00b18f9151600585449187002c461415580160552463c00b118d02b600580ac8af3002c2bc49038016543a480c00b29cd237e005951a91b3002ca86401580160052433c00b264121660058c4a90ab002c68c481f80164f123e7c00b188d1dfe00594188efb002c43346ed801650f2372c00b28751b7e00591d68c33002c653460380164302300c00b193915ee005913c8687002c1a1453980161862269c00b251913460059292899f002c40f44cd801644b2110c00b044111c6005885888db002c8b64469801642ba205c00b2149098e00586ec82fb002c0be41758dde49da067c181059a49748d0401b83020b7ca19801a809b002c63e835e8017002c1b284688017002c067891f0c0211a41c7804d0a2e05d46ad9215125505d6005936118ca033c9af93831af6098c65e400b8016033c0ba840a81df17f4947400b881603bc21d846d0dca002c9b1446d819e102c077843b099e1df402684f10f422034266846d2706033c20583670c0222bc68280cf081613c43d0880d0a2e1804330890888db033c026840b09e21e843f087a50ebe00f41b380ef08761df428b86011ad2198488d86df08e2180c87c846d0af644ea266cc3326be4e0c62292dd1839102e266804d0372102a266c4d3123e0e3c2668cd881df03bc067817586ce1334268817516e903be0678321123e013429c86e50016044c61086690efe24bc0da80ee8eff13445e24539819e145c29c8367064218043bf84f123162f2c3cd463b85462d12267c0cf064224bc207877f26be240a067c0cf123e1334269838b19b1033e0678d1488df43e401b92d288d311a448f40cf819e24bc69288df123e019430088d9099a1344269846f009a145433088550c762f445dc8b75105e01d438a89950f9e027c446446f819e24bc48f838f125a1334268890117a205e622a8bc4819f11bc614846f123e033c62a800b0a524d1c089891c82eb0e3c48f40cf88de236406780e7099a05d40bc84cf126a))) (q (q (ReplayFast.packedGroup 6 0x253617082df13e10b5657882d51691252e4a581fb12992bb658d85591639026e04d839515d9396e96f89ca9a7346dc72d81b920c2414482f8ea91a723c4a72dcf511e923d3c75f8d391cb5411ea5785590ec620fc6444d21a712348225cc4b9155626ec1738acca08709bc820c25d1f313f8e21384111fc512e625c8b3905da275a25cc2df097140ee214840f1dd1278e58e89e2a05b393c0d44bc18d5a1a9c632491d978e12545e0448f826a123a3ebc26d19811706480868904c510c62e0854e88331f5c48e8431083140a6382864894a73f2c5294a4f94a2156452743a78a0a0e9a813cabb27762aa2811ccab0a0a5352242c48514e94076565855d0ab22af27cbd0531f2d40564c48b93165a2e0c7c7c6ff11a531862ad8cce985309ac97849a9a08e31847c747078e0e26a22c0c5811851404e23a8404a00b4c24a4942ef85de0b8c5594ff984e64b127f9c4f326293f2e7f98fc306ce3f2a7f9c36d06e63ee2727c03f1c9d31868238c61085e4192653d411194d3fbe1dd92fb1ac93f6ea45832e9fb312d40ad4fd1a762329a7e7c65d23fd3ede8158f13086641827cfc4a1093e27c2727c0370076393a506c32f29164c0a498c4ff1261105620a905493b73cc47f249cb9396283416789da9f2f2d6c2ac8b589f1f40dc21890309eff27f42ac89fe9efb14b435685790b553de65ca855917253dde0bf873a9eeb13cca334f718a0a52fa7b6c559131d3da68038eeb086240024e8c55913a13d9e585855916113d8e52f855914c13b467b1826d04ba3b427b1cf9104be3bba514c26f1e61227e171889e803b114c00e463585da18d218cc173063126d61ea950a90d7004c435477d83161df24cfc9b5133d27964f28a28936b0b744da4c4588563112352c6f70d49173600985cc864f00fc1934f55870e521a7a6c47509ea0eb400f84f7081116862d0859d0026143a453c17f114d3d0e37885da99f300cc67c4f2d8dee447a795c2ed2a513c9606583f29e431bdc8e94f1f81c6510a78cc65f27f9218e0c594168527068c431424f8526093a432c01310c93c3e52e93bb14753c3659b8b390c5a2cb277cc26d04de3b8263fc42118fd30de77c8c3729f13be6814902f08623be22c5c0130b153c2e8ea8b36918702044614ef7854e0a5a63fc42718fd2846a788b36937f284477b82e105ce26fa783c01310be163a780cf0114f60a8459b4f0194f62aaa62ad37913c5106620c8c55204d3bee27e801722113bde55782ed13bd28465088b4905be2b8a755c30f1d4b2d0c17689da9d47187c88e90f29d431bbc9c34e9986de3ee26bdcd7b02f90386070817c9d234bdc91f90f69d1f115c5c848ff91fe2f4260cc01300e12bf607d811a939b273457e8aaf05a62bc257ecc1905be2a8a4e6c9df18322732067c9ed16fa2c9457e86fb019d3a2e35e88810975395e377862f0cd93776a8a8b2708ba2c8219fc33f1535314604d94fc8ee3416c0e18e368b171dc42c54c4f810a079a3ebd18d18a21f5c48e4a6d89aa29b222dc4d516ea05e622d846102f12afe4dc8aa905ce2afa53ac4d1120129b661d849f09422802529cfd51f920ccc9ca8371257637da11bca39046e3772524cc4f04c5290e5138a6d1435286651b8a1894671c0c3438cbf0d7609e4375916494533a2c96c8a4483ff0b6c0ff40a9832624a40549108935f1c0c35d49ab833e30b246ac2a114f6290a468c0870751158e494910887b7158c28743d385364eea036c3db00d908de4d182df143908d60c0830680db01b411a83d3046e28ea338c6f90c6619c44684859832603240be43d985b628a2117c6e524c901b611783d3046a23540368a7b07b24eec74c47ed82fa30b442c43d980da29ec46a8193045e08d41e993bb144a0b2472b8a3280db0f6446a87ed045e08dc11a83d3033201b44d78a4d148226ac53a834303020a8c37d855d0ca241ba4d7c8d501964eec14d8724935b13b41f948d5846a0f4c1ec880994922024526845f14e9202622d845d14a11fb61178237046a0f4c5298809135e3a2c3f683d3046a3a4411789ad05460624183879510022fa415388d4901308bc11a83d300da202453dc29d05462b2a036c193002601b2529c22f046a0f4c52989af135a11841ec8e8e935b26b41738a7a94ef0b349984a53845e0f4c11a801314ee0f645294e9f89da370253bc19300db01b4080811894db0b9c4ce4809901229dc536926917d120261708a2510122882529ca531d3e0b8453b845b14d93a7e512845b1441294e52982e114393a763438cbe93531a1413148d5845e08dc11a83d31352470446a4e99944a0b7c4d549afa40e29da46ac9a7146a234446a89ae9d2703f408280289d231bec37a8a7a87e70fcc7be4e8f94a60b9c4d14e8b85c20b7c4d749a9892226a445089a7232e46944d74e63837e06d46e1422f8bfa08bc0658a7194e238ee0e08c79837e3832538cfb3038637b2361ce3b038206d479e422f845e08d41e983d907b6032c2fe93df09da0a34361900303863822537cdb1036e3aea535cca314cd29a63708c7894cf299c5348a7508a629ba534ce63089e29c2533ca6b14ce29a2742c10301f600a23f6c7ed159539be706836d1c0539ae27695089cd342fc7ea4dc9837e06d46e44e678cbe0d0a731c45d14cf115c5334a49949229ac2308a689bbb28e46ee8a4c9cbb) (ReplayFast.packedGroup 6 0x2d0422b8b3c95eb38dc0db8f4a955f2ab442d8ad886a712dc009840d2066056c06f818b01fe0564096813110d245c4202850509ee185c226835300c2538c6e54aa395462aba178cf7b20ba2fa47ce82f1055e18b457a50338402103430d8fe7055240cc1538aa5258e0e5443f833ea06710347f3820103d20a6c3489033054e2a9443f82f10f13117456542f19d4e3dec82e8be91f3a0bf4157875b0f120bc2819c201081a186c7f382a91ea5186e85a8ae70c351036a90840d2066103c82b4fe7a00240342138fe6a23f2b1c25089ba8c370b0415f861b223942e600982a7185a2a948ce8299139a441c71650158ab217727d1c5592201122609884889e5b15647964f47967e0b7c50449dd967e0a7c5e949bf83c20f8a04dc09b137e0c3c85a89dd168535ee70e81b71e8d2b960ac812d10bd2a966bd8ae69383056c8ad8cfc85672b844e08ae505662a927bbc8ff16e935ee85a90f290ff3e8c43f49d984ba09bc7d28955838637aa25bc4b71af604544aa86b30d5a138a4aad311096f0a9c08a81131af625542c7815b252a46ec09884b702ee3dc4070840913531ef43378ac292ab35ec4aa82a90226004c4ec8ac30ada40745658fb713523ddc229845f0d6216942cf86ab157207246324f77a4e23edc22f823a93b3255415489d9044e044c10087bd051207841f049d9819608fa4aac2a702260454039806f10d601d46bd806500260aa411f8f77158649c43378acb079240544aa85a50b3e1c148bc86ab185a2bc46324955a02a3dc44aa90b913c20e544ec92c6a17344748de501595ce323c8794f7780ea0aa4089829b0f7a0a241458201047e07840328909109240524eccf7713b11ba629286e89ecb01f47b24fa384de09747d14f8d9f1a4086137825d1f413e3680382611f19375e37086e71491251e2be894691ff05e447f4d7b9bae004c1c280cb055235ea6ebc0cb07cd35ee11f8073022a01bc1f18d7b2145105e20b90209af715f41df8d7a9093375c3de40ad8afa42e40568848978f151428748fd978e23f45e9511b81120ae40f34117835e045a847c24d18ba1b841604f5396663d4c4fd41178efa045a824c2691dd9406e84785949c5713cc27e84ff19fa32ba1b8ce2b2092406c1b89036a22f15cc3b44de19bc24f244eb51159316023c4fd48b1830e22c2536ca6d2a322eb21efc06d07bd444611c85ed0445443e1d184baa217002c0be804d015e00a2875c00b02fa020401450e7985a0a5a86fcb1f16a226045ad8b53003a2ad2684c4911a113c5e78b84e6a18312845f448c78102231a475c8eb1721300e06e87ce82c30d6c1ae84fd2695057e601815f1b4a0dcc6cd415f86ea0de474a410b82c2042c0af50af96b62d3c45f8b1e92d327d41668b2c927724ec6fb89691f7d42961df817c8ff31fe40e391ec9b6b15d43b44abf9b6a10cc71e496986d63f224aad39b12d2255211dc23b157d05867e181611bdd42862ba9066a11f439c194506b810605f22d0cbc50d4e15142d04851a3c242d4a00463b8df24be22e0c5fd211e214484780a9045208cc85091430b8241ac31d508f8bfa33942fe908f015208a42768a5324ea42848a185c120d62dd2850d08f0bfa02a41c8909f845213b2847c5fd1b81422e4fa8b2d059a2c02470c8e1285d1da628f8769035142066ff82731b5d41d63768402a0e71b94a3f4e9984d6096c6f54b29a00e3f9420d8ff6929b272c9c2845d129924ee5948e991bdd18ee93a8b7508b62c8c31d82a308a22f4231dc63b17b524de565893b126d253658e894ca0db500c08e40a98b82450c054906b832e05f253cc55b14f1418e4fa808f1311417e23b82628ac711b42b14e399ede38e282cd1330a0141567638e4d03ea3bc2827cc2d1c2706c414b4c47808a1862535c3791c2521d60ca88748f6b06bc11c45c182e6047a072c54118d102a68a187b501ca17040368f750151170686b850101c9042653d8b2705422aa2072c5c119ca039440490d704721ed410781088f6b37042e0d4dd01cb1c9486b82410bee435c11c90550362413c6728241042e083c08485ff01ca0dfc53540e5833e047462387b501ca197c85b82630b8214cc13d927d256141368268d96a0ab413c6e048d594f6235450d50538706018a827d0d70e4a2bb2826c1c31cfd24de49b8aca9e9f173c85180b5281d3d267988fc29e273cc47df4efba26e28ea734c6010a1d37266e493d89c73422c1ad8549052d33ae8a092e5044507862e781e08f6b1ed46234ce59cd221460e08e3883c302d411141df841e08e442881e11df6077a623cc47072104260848ce480d700cc0354cd98a2e14747ef4a05884e10a477042c399b233ac161463f8f42198450246398c7e13a431c4e83845a13b250aca151d0538e60df8e389d7f14b4471864a9d5333f47464109837e0422752c92923f92d3685b87cc96530dd41b38df09637164c2ee4b0d8a8215a2070c0e104ad2bb62fe8240858739d40fd8fb482670b0416181dd02652b8e58d8aed0ab225324b9c97316712a8e55182cf15c5278e16482e1161925364f18af505b62d32477c30f1d4a2ab211dc94d16520bb44ea4239847201b411d48e7a0da23bc21288e698ff31fc61b4e5b83ee3aca5a4d3cd201d2bc610b829893e32c3459c82cd1401272e72d89cb265a2d0a415cb5f16da2dac59085b91055)) (q (ReplayFast.packedGroup 6 0x47c2045c08b105614b464c801303321924325859f1122022c29681990c96184c30786490b3e1d141b2856d096e004c1f3822717824ed4223845ba07e23fc22d845188be11445ed4745811620ac2968c9900260664324864b0b3e1d14448cbff11211d16045852d0332192c49886490b3e12dc0098745046208945e283e7276a0e423a2c52d0c96184c3248c9905361d1485b8b7519652246307852d17820a6410b823f07a24c3a3a2c60f0a5a2f0414c8217047e0f34987419981161d140cc482b8d664c423a2d3110b671acc8bc419981160aac988852d0026167c2d981991781172e3008545072116ce00982010d4e190435682c5090f11b443e447f93de114c4f5441797ee429220acdd708950dc686983e2861f103408c42bb9c7a06dc7a8423b861e529a0cdc9d927bd033e2938b0c8117033c11382bb011612dc100823b032e04640cd819707c2137c05a81e10b9e05f414688d90e4611fc260423b882e033a0cdc0ff01f202c420640cf85520aec153808b096e0804067856d04764dbc11f848707a2066c08c841521d20d7481f837104de2b2c22c845f15a908ee06782bb054e022c25b823f0336105411f8201090e066c08c90e90b663fcc11d910927bd16ce26f80130b4a167c3558c2d04c62ad49f08f2527be2c8c0c6c2df13cd033e15d856d019e12dc9b782bb054e022c100823f090e03340c68415882a053c08c418d8922004c100858d098612ec2d2859f0d561ac485a8c2d04c627344f085b308b63532067c08b096e08fc067818d0232053c42c40cf84020a9c15d808b096e0a6c243849100260f7426184bb156a16942cf86ab0d6242d45a88c2d04c621242e580e721d2442406746b98386384220bc22705760f9a206c151029e05f215dc08b00260aec29393b1294e30b497e88d88577022c10082a7081a0894113841709c20f2426f84b700260e4408c82bb23521ae47f98f7122320d8c912817d21d204bc07046b98b4a167c35590d3185a098c8748af2857742dc28380df042e0aec480441787c60b1405a85cf051a23642618da9031605f2206c08b081a105c1eb849c8a0f53bc55290b6893b497c11f44879e32186c85b44179b520aa420ac859047d103625b80130b4a167c35586b1185a098c9da92fd07210ffe170850686a337140dc8e18861f14fc46c42d5a2e211dc65482d485770aec8d442c5937e08fa067c56d019e216c6ee83f2857f0f8c1a883c30776292a15dc28d216e06cc82f429f81ee2a8c43f41919ad232f207bcaaf1fcd02ae7c582611fd9026e0be82bb01c102460a18eae811712dc009820103d21634045809b027e056c0c88cdf02b2456c09680db17fe434c94f94a70db602ac42f8f71167a232c8b881af00c246ac1d9823f017202447c689dd26fa1032048c091156902ae9e0809a812331641b880ab00f6148c048409b811608045ff809b294e1c1435c874509c64d4c37183fe8137022c5ff809b096e08042c6829b054e065c27186d90dba1c1408c80f705122a9485b829f058a05dc111823f07ae0afc9b7840c857f0c3c5918f24853f065c27187051ee233f207bc19709c61c1436d8bff057e272c14c936f01ee2adc5b78b6d16d62c8457d867d053d03de9b78bff09aa0f241c891a9087203dc7c68e7108ca1f843d086e91c02070c7f440f7955a2b6c07b8ace881b0f441eb882a87ff05cc48242bf85820afc36c817109c50ff60f0823e86a724b411f42d58dda459a04dc08b17fe080404d82d506a62a941d9c3b308190d4e13b824d1bb202b48938ca285ab026c0458201032e138c36c82c1294e02b616a8aaf15c602b42108423206d0b567f38ae320b641942139030815b4184216902a813745e4045c4b705520a9c20a808b013602b47b88b3c815b056c1008aa50026163414d924719fa2cb414490b71262062c07f815910d202b456190e327761e4c7bb882500424f7c1648b1511222c3a056cad9167e4f7a04dc201054e022c552841506a60aa425b858d158602b404d82d5216e0a2448191d085ab026c24e40ad84020a9c0458aa5082a0d4c15484b71722239485a86850b3646b42438289216e05c40bb80ad01ea038411f8931079a116c1f9408b882a0a9c1a982a9002608042c6841702b641c41ff818b01f203fc0ac813114120b544b48f8d0e1e022c47e891d092a0ff24b4cadd092a2b5a16acbcf15b20b544b48bd29413004c20b815b01fe062c0ac8869082a0a9c2d2859f15863e346168299035e441c45d91ab1eed2776a058b4305922c5a20bc41506a6105c61d449d979e2f4c504849d179242d44b4cb130cfa27745e8441786a60a9c20a8ac3055208048ce8b9111ca1a1435c86db0532441c5808f7912d23e441309010882b0a9c1a9820116322a941d9c3b3082a10b420b4415876610548174b19955e2a8c88f818b02b204c457acac509262b1a551d0210842108c8204905844608fa16acaa305aa0b841648b18920723f42518904811742dc32f8ca329de01840d9802910d2240c0454aaf955e10842118fec955f401c2168fe486a70aa425b820105360d4c1538aaf10fe2bd471b8e0b036e0a2479d4e379d562cf414489311b952bd614d8aaf10fe2a9485b82891b9624c459e926d15ea2cfa59ec18b13812bd61448af5120a0b7c59e4b3f967e3d1c164924716252d0636d8dd6967b) (q (ReplayFast.packedGroup 6 0x40122f4c117141e17d42d185e918e9283e08b852d040240142d9864b0d5a08fc37282170589045e2fb811685672f0413282b293970b6c58149c59d520642243c19f090d21462cb885093570e147f7446f83f611ba175c2eb146d26762c4911a843f160c10f497f83462d124bbc1a11849236e26488da90db1b9c53441d990da076243dc01310f519c622e867092bb23f40a481471c951c9e03d92cd0e4e07324a3c86902b10b46174899f05a22712175c2dd05a20bac57b48fd9daa3ec40a28e7491df16b46698240909337849d3466383ee36fa310c3e3214608f2056c0ad0b5a21dc05682408c3f288450d8a25299a267204dc5cf016a026a16bc99f15360b5c50d461b811e287a10fc21f248118464a3906b2959106657a8ac285e303e407f8cfd059e491c058857f24810b3e46f8cfc84ab379c6d040ad815a257408b40ad822e4e74056411792ee02b408b801321da44cc8d7806f0efa08fa08bc0ad022e3dc4876820104aa2b4436d86d923c233f414a4255815a045c87680ff0316004c12a82bf82b221a4037914284ab080460580f901fe062c11f80b1294e215412a42b384d64032128cacd15560b3c54f419196d63be45e54117815a045c0458b170c42063c8a68118822f02b40c885a50b3e045a0ffc07300de00a208bc01321da439c08b80590ef906460569163047d02b60c88201015a2cfc128852f057e169c178862106162c3c57d87bd15961634563829b16da2b2c0f481ff0566292c34d42f184a214bc15f93ab293a529c7f980ad044a2cfc1c58ad72386370215fc0ad12ee4fea128c2f1294e3fcc04580ad044a065418686db04a20afa178c08b27f602b20c8c191054a02b20c8c2871816064215fce9f072106460c894a71fe60a0414380dd040202b41128b3f0206065418686db04a209568a182be84a347fc14b419199a602b659f82f1032209541f182510026080411f81e10b9e4c1c746870f1fe62f9c297884909860a1c05684191876412212acb3f05e2064414382511596529c178866284a308fc0c88b3f05e2047403985a50b3e0a1c1b2820104a23a341f185cf03c226ac87d811b11b205c48ae90f30b3642446b4884921162c4a128c2f1023a16942cf828704a245340f48a0f158631fc308425180261ac43558b208323302c11f8251167e0bc447e8201032202b605684c3191e186c6b488e111de3ec20c8c8fd04a22cfc17880130b3e16946168bd121ce32bc12a861f042e037447088d9020e01cc8a190bd032123f61288f0090fb074467e46638972198a128cb3f05e2004c14080dd04a223f4297804510fa08fa47ecb3f11fa0bc4140824d12fe02b6a5384c3015a30ec4e58fb091fb08fc59f82f10502094406e801311fa14bc022887d909a02c443e8ff30e1e169c1008be70b9121f62d2887d109a06c4100892c91fb2cfc1788281049a09640f4836512fe529c26180ad1396070447e4bd18b3e1694827887c9787061c9374bc19fba3ec25b6c45d15852dae134826504d63bca15fc013057e0e425a1c39107920d8a59fd25f032e2c5c5b591af00e62cfc08d86db020e037414a4b3f962e0a1c0098b3f1ee2529c58b8b6b235e01cc03780fb181600a483b8b4322e213041d989cb0cc62e525b5cb17167e529c0cb917716d6047c039811b020e130406e948b1d1a0cfc3318aca96d745dc59f8197162e004c143810301f6130408f806f168704d430180b1047d2cfe92f91790d562c5c2d2859f0e0a004c11f8b21985a319410b829692ff2c5c2d2859f002630b49c8887d1c2608fa4bbc2a9162d25761558b1692a725fc4a98977059a257258cd1fb011525a64b48aca962f0bc4045852f239642440218ae2962b480c8a5817c85e30bc41f34b139dda09cc80642f181160bc4a4e837f07c6428c11f4b0fa1522bee145857885e30bc411f4af388ba114c5cd46219816022a178c2010026022c297914d07c60dfc16285cf15e6009c57d8289089a06c4310808b18161ef40ad919d0b3e14bc0f4829b158624dc5078f6905e242e257dc2c518163732579c28d11b12bc602c850a95af2b5c1f34ae5882610ac7ff4ae3832e046256dc37f19452b66504907100c52b5e1bf8bc287eb305c1fa8fe4959f4e341e34aaf80b60e1464046118c2230da556cb6b0ab22db220ac70508121052554caa906f20dd480f4aa99c3e38bc1b48e1492e33dbca65496f8572300a439c8730899259e63e93dc83ff25bc4b8895103fe259a551c25505312a763538c9c8eff1a9c356877e94973cb45654a0fa23e2b0a505ca0b141e12842528bdc9413004c57288628807100c33749eb93ce2d4424d8b5491af3f8c46b42d58dda0b52308cf110c2241724f0c15922b6313a4eecb951d1e2e32243c6a70d5a190424349b9953a2aa416689b893b30a243de441991de0cfc30d84188c4321f43798620939b05dc0b98152938f020c07a491d8516026e04d872302f9240e481891c937f06e46e24969a67a315248ec26f120b39140db8f56920709bc47fc1c30372374235cc6610d7123f692c8fe8872b06e46d5433f867e4b1c1ca8c508dd339c405580391ce202ac37487a50e5e024c9828f64867f0e5419f92c6816702bc05948e58af24ed413148919556275c1698ae88e8b0b244e3418d831a2c7a013c6db004d1746578823e896f17441f04199a7ce) (ReplayFast.packedGroup 6 0x4c457a92b100d6237c0c9817d014e04b4038864921a60d6c115886714723484921844b053d0d6e11c90b705322ac43959242814b00cc03593ed014a41ec03580f901fe04040c982f111be05f45048ad9014e0b5e0d780b9855208e2053c06d0116499c1aa40a580d605dc05280a71e0d00ce035907b00e201ac9f680ff01f20d8c064819305e205f416b82a900e201ac08080ff01f20bc40c9817d025a04c4504804915ea237c05c8239006653bc87990b68067207c558889300650b5e03581310192237c14d806d011608c41aa84fd0a0a45c41ad82d686c701ac9f680c920f601c403580ff01f2064c178817d14122b641b190d70f690d8e03581930262237c080806d044e022c1018355271a4c0c28283c722e23c6422140338766265c9b78033156d0bc660c840c80e301ac83d806b27da03e407f810107ae064c1788c0b2396471427a84f709f601c446f817d081a0b3c0988409216e0d5430e8d2114ce187c7c6841886ab089c57d42f180d64fb407c80ff07ae064c1c883630192237c0be840d025a282457a835505e208ac14f88671bb50bc603588df020201b411c829f08b61cac2d688e305e2489222dc94b159a4f7a1b1c06b01f2040414d819300da022c11384ed019208c446f817d081a04c478c935505ae19249c5924305310b5e1d986bd05a323ac65e40338766265c01942c18d9219b20a5c2911f9e0a5207ac4d9220901ae065806a810b1a1c38286b680d71c9406582a700d6064c42c8177188e452a035c0cb00da02142b682a90192021437480f507a24fb40c9817d081601ac0af936f054e052a11bd2ab1e3e11220a5c10721d20bbc00789390e0a04f43438c33194640fc0fb867480d7039c153806d032605f4090829b046e01ac85b8ea319e901ae5a88b2308fe052c171806b1439052e0c082ff0f2a1d340a584211f2e3fa211bc06d1e4a1c5c6c98a4f143a268c035900281ef15141b040f58192064c374808527da05f4205829b00da08dc1538ca3216e197c8748ea30532320438b84850db21c3c07a82c126de290451a8997133e0b5c168855d0ce2268207ac2990e2e0a6c07a82c11a4228ac46c92bf155a3df407b423784720a6c153810721d2003c11b845b0f9a275211bc0f516ea069481340f5901208da042c6e9032601b41eb83cd01ea0e0c7e883630556528406493ed020603ec0be8ae11a421c5c042888286c71ba407a83cd07ae0324154806d03262c5430c817d001e0d8c38b8fd11262529457b926503ca1b6c370813b0d6e12ec6b482ef24d90d8e0368fd10e8903d615380f4853f299c79240f5879a0f5c37493ed01920aa40c98619001e05f420590e907220d9414d806d01721dc42d68f7511c603d41b190b71d46111488e84091efa1cac23c829f1b260b4407b92bf0d722e523b8c19302fa43a41c8806d0e8a1c5c44994ef25420d8a3a2c06d1a422b82374c0cb054e1dc4036856d04621d141e8806d01164f8c9f690e90326089c3b881e90172080c06485970c3205f401586e906ba253c0af936f207e38a4554857325ee1cbc25c881b267521fe0c693de88870ecc2214745a7da43a40c982270ee201b404580c9046205f410186e9129e116c1b084ed09fa4a8415b8c4e867b26e419e82df0e891dc615383cd07ae032403a8193044e01b4045817d0232036c8748619001e1ba43b883911262529493291670406079c4ca813b097635a41d9887f15851dc6276836309fe1524950899511951ba685b8ea31175187e5338770853f187c14f89a70dd1292e8cc8c88929f2d6c5458f97163e2d644f385bb0546292a391c0850e46161c4a7418d831a2ad257dcc4f04052ab65ea8aac85d348746ba8a2680d701ac1744af791260a6257ac19f00c200a2221cb5117062e4c5c684431729021e04383aa95c3297452f8a5514c2176451d45f58bea35da26cc4f309b1290e09d832e947301b475f4893810a0adc44980e093cb1b6c18649d586c22ac427e92a1056e079219ed39313a902ae12e826f1bd500ce055833d0066098470842ef93ca0bba19ec0ab00663792174c2df147101ae16e82e913a900ce019833d00d50bbe1778a4294f306d47a24a4f949e157453c4ad788fa2342568ccc913ce356c5aa4acd9e160b7449b4ab18f9a088c0f0935a85a30b4416b46378a2a18da1adc3d1216e0d6a54ecab110b62b82534c557284506f68018e09037a3ce2525c181056918de330863681e70db41bc8e2101e636724f1ce6f06f20dbc7f8497393c625ca51bc0391b21270e28b83248157410c05542ef85de270a1fdc65507f5287e31692968af315e45e3463b94ba29544b0863b14c1283e15481170a01250e08b85ac8ba334c454445cd9c5647fa2d9c06f0231166e2518990893f15842a68390890f2b1c561849f1599086e10d8c20858b36c40aec1c31ddd045e08b815d04660c2c04582c5238a14bc11290912622003402186b3153a056c5ff82ab26221acc32584ff0c2644246e58d692296166a162c15d046602b20aec117058a17dc2968201011608fc9888c0b21221a9c35680432406057424385cd0445057664c815d0ba2098a20fd0071fee107c77542c5822e17dc58b417382e6250c08d41178bee045c10080ad26224fec24385b3058917d60df81c11c7d17a61c7811c857f062c07f82be822f045c2f4823327f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25e42cf85a50b1a4c4c8738bd10356174215acb0b11b63d9c57482a3056a2be4574803312ea236c584867303024ddc57f83c9260e3d4c04a8b02856b2ba4019897511b62c2433981810aae221c15185b50569272637d82a320dd236e574884916161bec01989750ce606041148a8705460c1c04e879510c21ce40348cf115f205241ea8a2a9123168c58c4859828e2fa23fcc8490cff216404542f785ee126c33f46738ce61f9e01989568cff19fc26387e68ce7275c4488b0916161fe44fd8673137227c451a874113f2272433f82f50dae0a9ca1a88db13ed28d64eb889116122c2c3fc89fb0ce606142c682a327d5224644889fe9457216c7a948919092275c0c286d70df608a44d9809d0546218418380690f2a1e344f3880122260f2c1ea89f31ea64a648dc8457035650b44fb46738b7227cc33983c913ce117c84548878dae09644dc82a311561e4c412806927b647bc44346738d9e1bfc2e98f67054619cc99a88aa8ff32c2c01985d3031226e44f888491ece0a8c2ec80952462216c4f989f713ce124408b924321f51b5e44886d713920b244dd46d7859a0b7c54f40c39616030c51544db813a0ac637c82b081873d4c37c806d12f226e44f888490b46275c0c18ae904522a2404e80c316560f2c58f82b188c201a490940c3813a1be40c185bd0186052410187f909b5030e2de809d0df20bdc26280c324221cc42d882b10f821ffc36b920f0d36194419c844d23a928ae0198a2b0c463d9c5848f5311ee26e44f888491bc225e41f381170d7a12449b991cf0b6a16dc28d8f850c4e422a515cf67161200cc4bc8a099ea653c4a1249d5806625e24dcc9b92672275a4dcc2e71ab9269e5a0844693472d7458f82e11e61267e1569302915b0a6c45649558b8215b2124c25f049115a63de9258806300c479481b91f4a06dc4aa44198a4e17f45078568833f018420c4031833e3e94018895581de37aa018c0311ce524562a18914921f01940544031833e00c47d2419f92aa14640cf820f1eb2081402c890f03de39cc65c899f0eda426c86d87a31026010c9958c611f31243e7d3890f03823e224cfc037133d26868678cb8933f0d9428c8cb90eda1e8c194838b1f31067e4d081e9133e3e9428c81c31bd647fc2a589a31da600ec0cf87bd0351067e2768f9b133e3e944d081e9038637ac0cf91ff09e613f46578fa106da00cc154823f0ba6152c4d18ed30a6e14643aa875d0eae1e9c39687a30e2a157c4d380071ce635b47ca49a789da3e6c1b680590a6e0d2c22984f11f32142e1c5850a9343067c11c89a11bd647fc27984fd055232ba4d1c113052926864cf81c31f49267e73992011bd600c601889a3037e3e22018c9a11f4e07ec018820f133e3d643b6807b0e5a1e8c04985fd00d2333c7cc881b8712206a4d1c03305524aca4cfc205041e267a4d0c5430be2149c2b481bf1f120e240458fd0933f32e47ac494f88ea0cba487c90f02263b4c7d0876b1ce63e543de8143129e43747cc494f88521f5c85880f0921f39cc0fb8f948ed7032c507472980f61dac39490e526b2025c16d859886ef0ddc7228e1d06e638f21bbc90f06ea0ddc830490fa06e0de481748eb949203da471c44921e653ba465c6db053120f6194883d146d22d601e80391ca9221e8f188aa91070eec1c848798b8208fa42cc53f23f5136630a827b059d041636d887880c700cc03185270bfa14a498084d910b204121b8d0d301fb00cc1f340638bfa4a3c2fe88830066080c2b3854125fa018c42c9163047e08440e980fd020b43fc101832f06e103f62b380f5020a03f44434371a2c608fc851837090b317f410194a521a6216487f832f07c60f1c851864f26ae08fa441c5fd0ada14fe019811680c7056c4e68fd9299217f400990d30ace465497e853f0a822364101928f065e011c1e3806310d235c41f148678d5e1aa4300856690b303d413e815b0d5e1aa464e4403889a100a40dc52b12311f3626484c717311ad695891710d021ad23b8d1630e2d1d9e966923f0b311c9638b82a90e49193645a864c8e8b3d041308f228e6f02cc2f282968e4b00cc392872b8bee41641f347258bee00cc29680ac8e2f00cc28046e9806608f2373c0cb015117963739507078d0f960f083e48b3b1c0c29486a70b3a17945e28e68862f0c5c48746c9870a0f9a053c4d3014d1ae61c287cc8ce311dc53a43df89c61c241f043dd87be0f7230fc0330481187653488aa838b1d9c0e244fb8afa544a15ec867057a1c8c2c18d60845708ac13144d9870615b223fd14d0115073e2ba81ce88b700e45fd922e88a32a24595837d165d110e39b80c0883315041c194d887b31344a6b43638516098a0bccf7716ea05e422841e383ca078c05888de80ef004400c807686b7015c05b435786ae113216bc37505ad0d562fb83e685e3045c58c42d786ce389a15fc5f701150a7e10d817c8457161c0f141938d9e0262064c89302f9029e0708298814b402480083791c1501d61ec8a4480d7217c08d403380da00cc2b68033070601d40358193014a02a4064830f14120b5c56c40a580660e2403a806b032601b400980c9014a218c15f815922b6022ca528354814b01d40358193061d01c689b8aaa8067032c03893ed28064fb40c98033014a032408f806b01fe03e4080819305e2237c0be938b025a) (ReplayFast.packedGroup 6 0x2acc2bb81b51d752ace3fc89d10be2022c76a81bf1b6127462f8928f13a202a2558c21723f927464e885270be224645374aad8066453a4e4c55d13912aa68318a56954f0e3c829422b844e0f8210fc21f04552a7e01982e507cd2a6e09f8910950f34641d74a7580664aca536c6a90d5e11b2350c6a11d7108d637f823487df01ec1f747078e0e02fa534cfdb22b1051e0fe857300fa44a491f8d6c812302440a381451d110246048900886030c043374a4f8066501c78f86de948b30dc6228c7f085e4172520c12b0906530483c4a399eda263251bc0cb06ca501c1fa4a358afa3f4a4e8c033141d273e4e889ce9457032c86289aa8703016c1c090da83e7163482a81f303fa3922513d507053108362dd820c8e971bdc3a544718cbe11c2160c6c1058109163818e8a8273091409c4a199e9a424400780112045214606e907f19fa214405982ce9413520456d93188c7b104431e49f189be1abc26149d98bda0f9a17bc01305ed25d628e90f6859f040416748ad8e0a22b2285c0cb0a150ebe1c283ae80bb0174a2343578cb60d5a10dc05d043525ce0c480331785259e0c58ad892bb147480d491d834243aa242c171090923f6009894691f717c44b345038a0638aa2d0c7030b4104ce009813284a325cc12848b59c72328a456c6852741224633d8ea0910f004c0c589468bbb011483e45a584020dc63928b3a860b257447e8e7d02863b6a0d3c53f11220c142d28849163e168c0f4820106e22d6c2b682a31ec23d2473f8fc300f60b7c0d3845a86e3168c7cb430590922c7c2d18b590dfe0dc44f38181060a1e4c412858d1f2e17721b8c5a306e116962d28330909321242fb88770b5921261198033130216345ac8b19109212448998b57110e279c8b188fb16ba12545aa4887a2662d5c2508b50909344cc5ab86fd030e44ac3ff8825255e0894545435f889611242a4835e907b08944d2447f88fe1be437d8b2488ff2df43808b26883329b461d429f853e1bfc37a8bb0853f2cd43788b3884170a7c78d80ef041636f214fc419053e3c7441e8eff1caa07ec79881c103723b844ec8ec288333c5441e8eff06ea0dcc4ba420b836e06fc761820b1dc10ebe1dd8d64853f00cc1d78dbd115a0ebc6de883d053e3b840458f75083224721d7c29f08fe212472a83e7109203bc78d883d1dfe0a7c2d690d3075e453a23fc29f08fe045c0c8828701de3c6c14f901c907b20f41c492d7107921760658116907b24749488dbc855f146484e88130ab643da14fc2af053e070c6de429f81de3c6c14f805903723b0a14fc83d1e0a0a7c1c5883d1e0a221c14f483d81de3c6c28c806d0ba606e4a318ec31dfe427ca3a88b51d923c7442e83af86e63c5214fc0ef1e363bfc1b48339038206e47708ec3051a0a7c154844d1caa3bfc66787a50ebe01b42fb8f1d21f2096486f429f9dfe03bc78d8369199e1e7c87281b91d8601640e08ee10ba600fc28c806d0026212408b81e91e3a406c87b8f09022a01cc1e5829e855f17f478d420b841617f44f8420ba3fa005c1448031107a3c742f8820b075e0abc764483d8bfa20f24f8c3af041e3b2414482af00610ebe1d789151e390ebe1d7883d851213b478291950a563bfc4f887a50ebe3bcc0fc951119810ebe1078ec91caa03bc6de93590eda17f43d18f1510363bfc28e837510790abe1578ef2853f15c42ba83af053e3b224f8cf151dfe34f472a49b980b2436a4bacdbd01de3c6a48ec1c31e35236e39285aa916b245478d854d109247fc1078ec91caa07b42fb8a4e910f010c86d4849910e03bc78d80cb10923c7450781c11dc1212642480ef1e360704770838501960d940778f1b022a3c5479881b91d86328c45a83d514cd22d612c823d0482085410b830b09361ef2443c38b1dfd2206061823890bb15d472a88b503ea406a424c1f91de51fe629792da8acb15f423a8cab275e007c204890109ee1ac42f992d4888f217437084468477149c9a7823b0ac91fae89983e68fd300cc11f477fa22209021f7c03907dd1676296859d0efd1f66651840685d700cc1f042e583160b668c4818b0026163c94a81ff22950b2e17582d91566289c1658aa685b31a4450c82d905ca2a6a038c071158d1b5e0f4861e8d4b2d7458f82e1156919ce87b807d259d174600984cf023d167e0e08d288a7337fc1308de288a306e4228449b8a722472228c45103f607e472c44519e7e07dc72f444183ee09747984435806e07b498244158afa2ee217bc13722b90b36019840922e201dc08c42b5a21a3c82061c875047902fe36b82a70186167c4dc89f1017e041401986d710923bdc0b5c933047d030e42482290ce60ad416689b913e202fc2cf8cbf01860f5458f803312f201a4585855d2116117c0cb86830e06220442486d7168e041400983cf08a2507c57e8414817f167c33982b5161626e44f8862321160bdc06182cd006625e40bf83d5286a1d0458f8b23165e2cc432a83eb093604a43f487eb0fb21f4c2d893b3088210dc21a816b02860dac05f42f7937227c484586230b3e19cc15a82cd16162c2437b85d1286a1d045978b3105ee126c09485b90fd22cac41d83c90d4a2c7a2e8cb090c4619cc15a82cd006625e45858f671411030e33982b5059a030a2cfc013109226e44f886d70ce60ad416685a316121fe458586f70066)) (q (ReplayFast.packedGroup 6 0x456c47e825100be01bc8388bff00660f5411f81af154e4f7a035c06b0202434c324406b85ca017e08482a7057e017c084811300d612cc07990d3006608dc38485ed00ee24043e78649135108de08482370552187a15fc05f0212044c46e4237821203cc15f81090066080c18181d5046e0aa411f423781e6017c084811300d6062c25983030a0a0b348698033046e080c0ea932f0cde160ca1f84fd23fe054c00683cf0e1208cc1af8723054e0a2c18743038316017c1018109022646ec4ec82290ada017c084811300d6062c86980f32376273410189d90426083c15380130c9214cc26f87ec846f042407982bf02120a9c0c5805f0212044c019806b2376501c86d80570dbe080c259832f060608dc02c8a4f01e6434c324866f05d61c2411985fd0bda126c187d0df0f7a2b2c56a84591a710c0e851862a8213017c0c5810900ae046c07f90da8213042403542d79dea0db477e4109881a43b2035c05f0316138c36d810900d6016414b406b80be062c01983df021201ac8768013015f03fc40d406b8316004c02b80af00d5042602f811302b503ce935805f80be500ca4b405f80be434c07993c10c922c3c02f951d0ad903ce0c5805f09c61b6401983df01e60eec8fa8bff21a64f040848b5d163e1a945aa8a3116a2126472e40f380be03cc431424781ca40fa079c05f031600cc1ef84e30dba1b64a8e8bff002603e407f80b3078e03cc245832f0c22080c12040f381fe004c07c80b3078e062c520817c80bf12cc57e805f292d0396123837305ad017e07f80f90202062c2598b0901ca0c0c02f812f01e6434c0198013061e02cc1f085fd0c922c3a123c24706de0db470c424794d6405a02fc30301ca017c17d90d3292e0404a018b0b04a2091a079c6bf0662520496b80ed09e631a4079903d06de38d2181c3ff01ca017c17d84b30922434c019894124520424181845316ee260c55c8b71030a0b84448430395962dec4c38b8105c2061437a8303243220d21ffc05f096612448698b6f16ce19ec5b782fb1282042491483ff156d0396a4b80e500be0bec019810121bd0396869818b292e04040a79403160631a407291bf161f28c41bb4b03a92e500c81f80ff01f2062c0198013061e02cca6d405fa92e12cc581805f16152c0e07c80ff0066004c0c5830f0166500c58190d707c217f481f8b1e9607435c5814b0b8316004c07c80ff029e1034059800b06b92c269aa9203103d2bf60c58afd00bf004c0c59497061e03e407f814f00be02cc885835f09fe45c2581cb2d166e117c58f4afd8892113432b82cc95f70e1408c41d9a626423c0ec8c5c939306144e4431988920c641e34af7832e0eec1df823702f903d607a85eb045f03d4381822e8b3b004c2ce4aef86ca15b253cd4cf09cd0ff62fb83e104022bb41fe459f9a52167c53c4aed84661faa477c5f711dd2b863788f2a95b3085c8534acf871602a2559d32928fd29de13d907e944710bc56c49d9918e079a4b7c04120fd21f608090ec80eb29dc03a453d8afe00cc08b85ae856f00cc576421f84ee0a2c088821f10fa27644b78931294a33f415c82b704c605f41e2853c92df17ac4b7857a90fb09dc1458111043e00cc2fd830b126221f411f421f8192231c8d98211043e17eca5249d983a2084c6014193a786155c0c9490f82fe06044ea486b8c82190c287481b83162d2a40ac25305291dae5108a250942124c4d28aef144505861dd81608c8f0f744ec83c68703010c1c0462ba6062b3a2b4caab15922b047c7896a8a77109c214820a875b062c435439f83fa44a2179c26d00760bca1a5c6b3294d0b1659e907e848f091c1b783671c01091e7f083751c0507ce2fe881a83e3018464a415d80a63b8c0ae94c91ddd05762a882c500a64a4477140538ed63bc402981fb1c99014e1a58eef03e63b941b4815d1b62014c01f876b1de2147412384fd06523cc43cd87a50f3e070484e872f21ca3b5429d820f1186079c72682892916534c0f883ad1dcd07c62b989751a1a28fc03e85d7073e07c4917453b86963bbc0f98ee506d2091c3b58ef10a3a00fc194879b1e62096427f84f30a6e0c4476385751a8a1a4445c862b0c8e082a123c34b1dde07cc772853706d205746d8805323fe08141078ec70ed63bc42ba803f06963bbc029851d06220ca4798879b0382426c45c8ed503960a241238eca83e705746d880530ed63bc42a684ed070a0ebc7b79475040a3b9c1d88ec703e642321a5c15d01de36c2029cebb00a606e477740539d76243c772856902ba36c4559879b0f4e14ec029834b087200cc1c785fd00ee538c7759161102a3ba2559c03f0ed63bc4537c51d0651243e537890f1ddd29be0dc8eba921f05746d88541070e42122b4c36515c25374777415d82ba01943b58ef11dd60dd42fe890f15ee3b1c0f78a6f0a8644142b4490f9566243a57bc5fd15660194019823d041e29ba57ac1ef2655092e125875495b310b41054ab380ca3bac1ba81bf14de3b542a18cdb03d215a6144832124e215a24e8c5ef0ad91fe63928a348ed71fe477789d115b236c43b58ad91b62393455987f91dde437457a8849148e06e411c81ed1d76083c7634af59dc63bbc570c3731dd52b663fc815c959b0dfc1984ab38ff20b143fc8eef229a17dc04589d183823b523fcc5270be21fe44e8808b1daa) (ReplayFast.packedGroup 6 0x42743f9807f0f9e129a239c4c9098a19841b9846326fe270a20dc42728e50fbe26384c5184e344c68b842307361eec3f984a90292339a078c153019e47ec079872501e215942d683ef09562fbc20d85e7184e314c689853508e6104468786ed22ce196c47d89771a361f5c64b45359a260db468d85ef06e21692239c4cb099211cc64b807f0f6e1ea497383451a3614d48cf4473806615fc8a784730b5d179e20d87250a42179c61a842706ce181403f87e51835181626584c90f6e42743d4879b000300041a345e78a42148ca35836913a251e220dcd071a5e30ac29084270a450fbe0a985ad0e4a12ac07980f123f6033c2f382d507de344c687841128ba1f2c3dc807f0fca325a1f7c1530b5a1c9425580cf23f603c407985e705aa2fbc2a483ef186a30c4756945d08361f2c34887b9189601fc4bb8c1a8bcf314c1f78c148b5b17cc35885ac8957179c972441b819e109c302945d212a1f1c3d0882d196a18dc5ef893f18790fbe29087250a46106c2138d5918c617dc2d692e50d620b52079c565019e054c61791fb1a1603c462d83ef1a9600e46a3842704e203cc6a743ef85f210b43cd87a707de349c2458bf9022612aa1f7c42d00721c946a382711a9e17bc58640f1a3f615940a980cf0d2e18e401a80f11a1610cc6a38271899213141f740f1819e47ec0a985650d2e145431c863f0e261a5c28a86390c7e03c43ad87ec81e318e434b85150c7e1cfc673814304e203c23f6c2fd19cd1f962fb91408deb131c262944a8c731a5c6138433007a145431c87a106560dcc61a46398bee203421985ad0d22308c13886390cc230d234bc6f50d2e30f23e7cc1b0d22354237ac7cf0dea1a5c6a747cf88661c4e2158d128deb1bd429085228deb346c34bc5ef194d18fe21985228acb054c3fc45238736434469644ab899213142908039065a1e6c3d0909d0fc20e6c6688d471a4e19941b3846288cf1c4c97343ef86e618fc13341538066045c0f480cf040247ec0a98c1b184e308c2fb826f0f9e0f8461a8755084e427492c807f06ce30bc1dd8c2a82a7033c019811723f607a40a98ce70bee022c6798cc7084e30a20a9c0cf00660fbc08b91fb006e148c10081e905fa1d743d18467095617dc1f083e701160a1c0a986f5084e34b20a9c4e104de15f45fb83bb02a615946298c57084e0d9c92c4565828610ac4de44ab819e0fbc08b91fb05fa344c10087550aca1f1ca2e909d0955119e17e87550f8e427410084671a261594a2e84aa8acb427420d84ab993e356403f85651a8d119e01b820108ce104421384aa88cf0bf43ae87e30f461d543e3826f006e080408b81e909921314a2e84ab24b232d41b984670cca03cc604811319b912ae37a85651a1d0fbe08b80cf07de47ec10084ab184e169601b86f4895707a410085f70116169421684ab04de4bc22d2c5a518710fbe08b81e9019e47ec2fb83e101160eec1f782b31a2e34cc34b925906ce35aa34bc4271ad50fbe1f78423085a344a1f7c5f7011608040f483ef095605246138c2b04de49641b38c348957339c6148cc687df12ac6738c23192614841f744ab898e131434b84ab0fea1d7c3e7c26f05fa330461346a58ebe1fd22d2c0370dea16946a58ca10d4a33da37acc971a16339c352c7cf104d169617c842d0f364bc484e826f073633b2239c4c7098a434c8fb8bc8819f033c621419f8bee1692067c4731822067c6c780cf0a4e2082067c0cf1aaa11cc608819f1b1e1a942fb87e514691a9637a819f23f6363a067c6f5033e363c06791fb1a45033e2398c110dea067c6c7839b0f6e42742fb87a90f36122c6668d3f019e362a239c19f1b1e1fb449f8d8b103e35548a68d23188611cc352481f8fda1bd4a758d85191a06e46c547ed8dea1fb4a6e8d8a8fdb34fc0cf8d8f229a348c1b492e70f4e1e6c19387ed1aaa1a9462147ed833e363c8a68d231af2067c6c78421081e207a37ac19f1b1e1bd46aa87ed1822032c08b87f88fdb1fb4410c1c31b15207e6b385651b051fb637a8d55033e363c1c783890bde43f460887e5811606fc67147d7a5ce426403f46f58dea310a3e7d0c300fd1bd61b286a51a460dfc1c48d3f1b164b9c3d587b907351a96292946a8b07131c2628ba2893b132c2628b86888f4d74844897487e300e4537436b871e436a0cfc3f1088e348c0cf8d3f06d62084245419f9886111c69183f10a3e1274a3581b703863554646819f1b1512761f884471a460dd46bc448b89961324027836b068d111e22394c91b15111e0e183f19822032c6088c4303f6111c6918d0301de362c1f8875d0f46333c239c3731af1111e1c68d8b07162bc40dc8c8c87e30fc43eb8ce30226082a20fc3cd022d0ffe3e087e507721b2c23943df8da61b1c1ff83df16690ffe2658b2b098a0f3c59943df87be132c59584c507a22cca1efc4cb1656131459983c9163e05940b6924912f10f161c783e6831f0a6c0c788f310fa3c02187c06f10be43b20c7c033047a08fc14d818f0026080c87688c710be01bc576430382ba2b9420f42d98262062c90d84170786111a15fc81f20ea0f141f085c5278e4724202423b879e08fa079c5f10475017e02f818b01e6040416c4109830a28f2079c05f03160b640c580f901fe03cc0a78109046f02c40be410980be00cc1ea849c81e703fc869818b17fe))) (q (q (ReplayFast.packedGroup 6 0x2ff220dc7af0f5a1d7c84a945d0142500c62f43a788360cc41d3441b86620e7c68583ef899613245c68af717050e9e2628b90873f0cc4067826709964d743dd87f328b6054c1cf8d17098e13145c78b9109622e5c34a8ce6873f132c9ae87bb213a204c3f087bf0ebe1cbc2b9851b0da605940b686c709921314a0181fb014228fc87c87870b2a318c317924908c50cc60a980cf06620e7c20d946f2806345a1cfc26702a6033c1f784330a56500c06f839f1a164d0c1d390130c2e11321cfc4cb0ae64d7484e8813073e339a295c433049610ac62994c924d651f40e194708497132c68994031432318c6a3824b014110ce213843318c6037c29580390642146c265853509be15943c38d4708ea4ebc48045658d2a33ca29ac51b0996131c2628ba328f6351c9ae87bf0e5e1e1c9708691261514ae0fe8cf287df0fbc2958039084e51646ac43efa80603b41f7842b1ab114ae68984111a1d13ae26484c517350d3626584c9069911ce9618d2a87df03b462f4331819e054c211842d28da500c689426781e235cc07882671a3e054c0678473066234ec2758c0d0a2a361c29583ee8a2b1324262836d0cc2281c97344eb81e2054c1338d1f08e60cc469d84a789961324262836f009e513c1a3447381e2033c215940318dd0cc607882671a3e0cc41c08c0c87df03c413392bb1a3d0cc607882671a3e054c07883310a56070c6c3426782a603c40678521007235cc21384730a46361c6a9826704e309c469d4267819e109c26484c506ce4e041334271899636141dd8c0d06ea2d7a0a9c0f102a6129c68f803904e234ec6b9836501e2033c213847304ce361c3cd838f0f4e0fba253c0f10b59054e29a81e906ca033c26584c9098a054c1bf8389071615942d28515094e198423187db0fbe1e9c84e87f125ce4d74a2d84ea894f132c2648d371812013c1a387ad0f561fcc3dc935d28b6129a28ac4cb099216ac3d685af0a2a34da2d7c4c9098a1984973846328a634aa2d5c4c9098a42543f0945d08c619846af45a5882216945fe81c31abd15962b28d6e8b4b132c21185ab094e16949ae87b90fbd16ae2658bf5181230149738a190f5631b45fc45a58846146c26584c9098a129c3c3862d08d513ae6938a191a65129e25381c31af9129e50c81c31a9d054e067836509961324253838f0706054c6898bf11a0e013c1a387af0f5a1eac3b787e10f724d7468584eb0822108ca3d8d0f1a2e2b9c4a78cb1192e340467344eb899213142324153894e0e0c067851b06ca131c262803902a629bca3587a10fe613ac6978d27084e0dc4a2d83c91a6611d45d144eb86ca00e4537879f21ca1e6c3d380cf0a3651ac0a984a7071e14d40f484cb09920d1c1a2848b000e13ac5fc8c0108b6351438e8427027e1a446028371079253ca253c0cf0a3614d40f483650996131c26484c50b4a346c01c815304e229bca358d370f361e7c6a787a721ca0d14275871d1afa51e423a84a706e116961b280cf0b4a00e41388a6f08e651943cd45a5819e0d9426484c503862fc41c28d071a264b9c33085aa8a6b14d407885a51a3e16b61c4838b1b0e070c60645a58a6a0d9406784cb099216942d685af07120e2c69b8d6f1812013c1a387ad0f561f843dc935d1a9e179c1d084110846472c6af8f4d1af9179e6b784c9098a51f423245af8b5a0d9426584c91a0e346c1c78bf1009e0d1c3d7875f005a1c6467345ad86fe0e0c68d43a7877651ec1d393428b4b033c29a85a50cc207ec53045ab8f5a1f8423545a59a260e2c2b2c1c3180114f62338a6e8a6b054c1b280cf0a4251ac26584c7098a0e84213841b1a8e11d45c284a787922e8a1f7c48b18190e86262837107922e421b8c4cb170509c60a98365019e1484a35803901e2132c26383830742099c13887a11b0e353c3f9945b07760dc46be43a1819e132c26384270836351c23a83bb170909c6067852128d600e407884cb098e099c13887a11ae6351c3f9945b077635ac1b8c4751709054e1b280cf0072517c0788d6314de1e6c3d381531a560e0c6af84731ab1054e1b292e70916357c1c78bfc81e3033c0a980f107420fbc25385f706ca14d45078c1f099213143928371186a16ac60d84270cca15f42318c2f0fb6427403f4535899613141eb83cd176e14be2138c34894f054c07884a70a5e15f446d452f899613141e583d5170d129e06783a107de1484078836528d600e467684a704ce1e943af82fc894f033c1d083ef084e351a239c42704e10e8629780f106ca054c067837f07120e8451a847287430e241bf852f06ca132c26384c9098a129c6978c2b1a6e01f4330853508c61f6c3ee909d105e01fc1d08c9b09de14f434886368a6b10ac6058c56894f14bc95d84cb0992129c9738515868e013c60444a78f5a1eac3d387e10f72203c03f8535094e145465244a78a6e129a29acc9f0a2b17dc1b844a78a2a14bc26484c50cc2118c2af842b0ba6302c8a08c4888e713242628d4f1a4e351c33092e70f5a1f84231842b1816316a1f7c0f106ca054c26584c90e4a0fbc1c7838317e2341c02783470f561ee42f7914121fa325c03f8d0a87df344c07880cf0996346c33083ef07922e221f7c4c5175503ce48c8c7a81e303cc8fd8153019e1c9407883ef0a42106c2918c35187211cc61e85ef2682131c262879b0f42) (ReplayFast.packedGroup 6 0x23ac1dd84450ae2342c0d68d0e840f2abc0278d8d0be6081a198c0351a260de45f8836d1a0e2abc0278433066216842f98d8c8867013468b80051a3e01246734331809a001468b84c7098a081c3488ce7029212b2103d311009d0136027804d1a3e20ac02685f71a3d013601a8005009a081c1988bf100da0d94862847b1456341c02784331a360db468944338a5217e4212c6010ad50cc619885fd1a35081e2e984cb1a164d742b9909d102617f468d851319ce07f42ca404d806a0014103804d17e20d9486a404d86ca0cc468d804d07330ebc685433186f2344a026cad729c20f7468984e109be0dbc300804d1a0d081e019803506ca0f9c01a8005040e0e641988ce6875f132c9ae909d10261efc39786d302ca05b4363851f03f628fc92490f6873312c468984df009e0eec1de8d0720e60db468d43318996342c9ae87bf0ebe07f401b851f03520cc41768786840f344c01a84c7171e117c5d2403d8d66250a01ac2071a260014103803d18a60e641d7842508660f341e58465027e00d426384c517462ea425a8bad12862e4468f84130b26343c19884751a1511961038399000a00f40ad83ae88671274212c005007a081c1cc83af0996131c1e4949b17090ebe62984cb084a0f241d789f2884b13141d789fa87330e6401e8207000a314c4f383af8286339a1ccc03d098e131402f8b790262163a1cbc3c317c10e36248815a840f00f4103436ba65e269a198c39b21564b82103c3310712013c29892bb06d6013c841801107120dfc002838d040e070c69b4207800a081c3d7875f072e35bc1c18cf2872f013ca2a81c31412357a1c6c38906fe013c29892bb18122fd497387af0ebe2fb41c1c1f704da34721b5cbe3038631aa198d481009d05eea7581b918f503ce1cd87bf0e5e05ec673407f83ee339a024c4c7098a052434c84ac807b01240278529007a01fc5f8838f0226332c0da85fd01e501fe01e804f0bfa06dc63d85432209012601e80491a3607040898cca809300f468d81c317e100f68e2804e800b013c01e8c15000a47146134005986a132c26484c5000a30e4210804918560d9c000893d09ca52543ed4049986a001461c84210992131402483311279012661a842106e60dd461e8bdf007e0e32002c033186a00f460a8049185600141b28375100e2f7a002c0491856004c61a84c709920dac61e851707061f6c3f0909d0f8e1e8403f8c31081e0cac00283f880ff00f460a804f249a184c9588445268611dc617839900fe310460d852d0d6615e42f992a687070dac61e80491856013c01e8c15186a132c26484c508ca11ac20786691862307c958811104fa11e4324817d09620f0c5c3436b809230ac2a0838323be013a024cc35007a305426584c906ce0e5c5ef8041075e1f6c3d392e7068e30f4024836a875f00f460a839717be044c60f810f186a0d9c19c804f00261324262846508d6103c3348c31187a493430980df1e3e14a4226921b26864c342e8808110d90e5e61a8367007a305402784c9098a122c3d687e108ca103c61881bf0386307c4458c3c81b3183406c8396874f013c29685f725a90e7e2be859d2989099e1b98517065502861b9851728c2512201ec0a1187213242628c35084a099c613803d073e30f428b837327020caa1cfc0a1187230d4212839f071e0e0c5ef84a718550e7e61a8267184e00f40508c39084a0e7c1c683a718550e7e61a8267184e028461c842501ce13145ef837515c62da21c6cd85185e033c49f8c4084cf028461c8425009e4af42988bdf094e2b3461540a1809e028461392bd2992099a050c0a1085230d2050c04f0142309c01e838d17be0e7c61583af18821acc2198c3d08c70da420d4433871e2aca20dc46709e10ebe28e83af06ca0e3c195846718790ebe61a83a786ce2d421cfcc27155e0e1426584c5073e31040678c2f075e0eec2a48bb729c2137c131439f986a309c02784c50d662acc61e837316d2137c6c6438d8142309c26484c5186a0dd423283318fc21e8419340a1809e520495e837f17be30ac2538c34809f013c05094c92522099e61e81c317bd081e26584c9288903c61b2837506ce30245fa83bb0a822b5c026400189961324262836708ca1f6c3f087a70f420002050c04f0142309a067cbcd07310286067804f01e231046118695098e13140508b8f172e1d045c840a1809e14bc067404f819e099c28d8331009e00e4a2c8523014203b46a141538996131c5aa8b8506ce0eec69540ed898a0fbc5c840a18662013c06782670a36148c0a980ed040e028462d8b511a8e146c291837506ce2fe469380410497032ca0342078072146c19687a10fe6516c3d2875f05fa33da076c0cf04ce0cc4076804e8143131c05040ed8072146c19684630f49028623a8b8e809f03b41d3839f0662099c0a980cf0496500c0278c6728b61fd43af82fd02b9013e067826706620e7c1d3815301da092ca018433083602843aa87a71ad6081c69984cb099214546be838d180a013c1b7834688370cc4133841b019d118e3af80a08867352c62d841ba8b61a94050424b89921314a018a1918b64b5c93580a11a9e2fe43ae87e3049619841bc846281db0e9c1cf833104ce054c06780ed1a8651743e8875f2806028462d40ed874e0cc41338153019e081c20d84c925ae49ac0768d5f08e6)) (q (ReplayFast.packedGroup 6 0x2e6c2659307170d01362628b57009a00d40028b911756117c631814319e503ce23b844513e2098a026c04d098a27ea024c0050da605140a18d330092477206cc035000a31bc0a28d8080ff00d40018c6b085235ba026c03502b61274027804d0d6601fc027804d093a00d406c86b315d60f9a06cc6b30a5a17cc2e18d56809b12742628583026213ac5c8804d072e00d40018c57085234ba026c04d000613145c88b5701b200d402483671ade17f454f40d9806a000c63784291ae5013626384c5174612741e58365092204fc0018005009e188c36986cd0992131425a80d917362ea45d6834f009a354c7a1851728d5013600280030072132c264851d14de164ca35879b08b6013469340d9896a12741e58365092204fc01a8005000600e426584c9098a0eec23a80d90a3a29bc539879b03d21e9c22d8007068e315ca268d2a81b300d40018321009e188c36986cd0d8e13146378d3b2912106c5e785db17a5020e2148d4680ff0f341e58942806b013c01a861322ce0364041807f099613145c38b9102a6178c07991db23ee05dc0bd83c702d21114383417b8c264e648b3416982ee132c2628b87078e0d3c5ab8bab08be33ca079c083098a036403f81530bc62c1c5c880e7009e188c366816902ca1b1c5d680f3009e00d43098083098a24942658b8701be459c06c813102f5054e02780350c26459c06f8083099613145c3892501b211e40a984c302f72f8407f80b282a700d406c8477010613142658b87009e184c8b386af2732197c131403581b2020c03f80e7000a013c26284eb1722054c0bd86b3098a132c5c3844917560d3c01a8b5682f7039c03f808301b213145c8815309962e1c2758da309861a2c16c4153a41a1314583804f0c461b340b481650d8e20cc2448bad01e703cc4fd40d98106131426384c917b2013c95890b68107132c2638083170a020c02f819701ce013c31186cd099605a40b286c7127227cc5c18b8b1e561d3c16d8ac115fe09eca45408381060f2403f805f032e013c49c80d92732054c06f864906ae004c13e81030632442c1ac813482a7004c224844b0c920d643708103091d0366073804f0c461b340b481650d8e13249268b8d291a2e8490689cb0e9d020e1e483cf032e01fc002804f25621f3422586db09c620ac2638b8f16aa2e9401ac45f006901fe041815300fe0eec1e783c9009e188c36986d10d8e13249558b8d16a62e745cf855708be35fc904407f82a60364027817b04fa06b43a0807f150e46ba03fc0e701b2054c0d6874119be01fca45820701064aaa103c04f0c461b34265816902ca1b1c2648bb514062ef40798b10835b132c263832f1a42080c532417b82a6020c0bd804e8333017c874417ba2f219220a9c4c502a6132c5c3415387760efc0018321009e054c95884830746131449284eb009e11343018b410a52220c1238b5682a70eec22484ea81b3013c2be81610a5a03643099167256212040098b410af2113206cc04f0afa0584041815301b20f2c20f84fa82c314b435685f30b4d0366027808302a60ef406c84eb0afa14b41d386a7002629220a9c57d0a5a06641f640d98afa013c296800306420f3c1e8949309f6022c00987050d4e2f14287846d07f9020e03f804f268a05841de83bb02f60f241e780d901061acc2be949281b3013c26f86e5000a054c6ac8d2f1976036402487d11ade1d7ca76926482a7000c26f804f07de103c0a98d2b096201248398d5e8107013c0b083bd02f6137c37283bb268a01fc00180051a76358c0418d7324ca103c1b38259115e33fa0bdc4c9098a2e6c0b083bb009e4d14224416181ce01fc56b849d09c20584a72817c82c3013c56b859729c20b1c31186cd099605a40b286c7096612c45c189f315fe2e2c079c2db0e9d020e00280030072358c6618d731b0e0364207919104cd01fe02784c9098a068c30a827b196e01fc041934510a2003c079816107760f242248b9a82c32b5c1d58597245903ce02793450996132407990b716c103ce0279345098e132426283bf077611245b88b7308fa13840be4083809e32dc03f84c70992058404192a5035a03cc5b840838106013a0b0c04f196e0584007827b0c2a081c8b3865f058a05ec24e82c5809e185465b8207260e459a103c4c70992131495281ad07760f24103416184f61854162407f86ca013c001832100fe0582103c44917b106b626584c7099242dc5dd4161809e32dc0b08083835a003c04184d914ed06b613d861522ce197c0d683bb089906b61ee817b875640a42c041618996131c95287cd170a03ce1dd844880ff0d9413d861503464d14428804124ca091c85b8160809b001ca2b4049800a000c01c83690a7900d66a383af1ae5000e0018035009e0d94a404003806a0d94002804f009a01fc68d85290bfa246463d80031a160e6c3db87a9069a2c3468340039a2e013c1b286d302ca05b43638ce702920e7c68f804903fa1a643fa87f30e5e205c001924909cd021e2a1919e80ff013468b8035000a344c1bc836d17e2341c0d6803702f6347c03f808701e6342a043c57d0776021c4e38ba682f70d940bd8398835b00d4689836d1a0e0de45f8804d06ca00142658ccb06621fbc84e81ad1a3e4d7468594eb037631ea0d6caaf00b6345c1b2804f0a5a081c35686a70b42004c25b80f704c6) (q (ReplayFast.packedGroup 6 0xcc133895713660274a068775104606ac41d856f1d9e27da14cc29913cd099e4f3826705330a64a4889fa84cf279c4fe855704ce0aac4dd81a51079099e4fe82250ada269413389a50066334c477943114010a660198957058a27f414c82a113750b160c3822d09b626ca14cccd314021be4019895708c24a643ff88250aae440458d8271907a26ca0f1c9ff13ae0a8c0f14267834a26ea12ac2a313fd078e37d803312ae061418387951002078c4fd93cf2531078e019895704aa0f3c1ea89f313ce099c03481e284cf0a6c45a4255854609548d7806513fa00cc4ab81e304ce27ca12ac9fd0066255c14d825504cf0f244f3861d08be27d212ac03312ae27f414d88ab0f26209410ccf2113e5081e0e8824083c7027c43089fe835b27ec1ea89e6834705c408d416f93ba2bcc5cf844f175505b60b6803304024fec280416d840252f2024c03327f6090200cc405264e41d400c93e1053100560b68059035a0054024816e802b016402090db022606540198013002a068c18741ad80b201040ca8013128e044c0d68195061a1b6c14a41ad80b2010486d8113032a00cc0098a7701ba25fc4b789d3118e334c989830d10ea1b6c36c848d081223b4225825502f608f4533820520ba412c8008ea71ef63ad417e404980b2010486d8113032a00cc02e82150a9601240d1c8c7018605ee08b820282df01040098bd70c06334c09a84c082db065452d416994da46fa0b2c0390a3a1d743ac872d0f4643944888847094a1662063c0330026047c225811b00b64314063416188861a6a0abc6fb0211054e2f6826282570dcc1bc89be81ef03dc1ba83731c8503de81a83791c3503c673b83731cfd03b66d381f91b31036602b83c6819f1d6c27790c8816f255c2cd898a81433d3c11e401f803e094c0f340818c2a0284321808104ae04ac00c801f196e062c0be81570d5e1aa49c7818b02360d8c10c823f0b8602da040c12f248e028429886150346237406e80cf22c6062c16780810422133c43c40cf91ba1a1c92380a10c861854088828b09a608444e086af04c621dc2f6823e81431854325934703162262043c6b32782183c296864a804b0814012884c800300040b7407f80021c7a035c0011015014e0008752809f26643b5404d8316231c0f1404992fe0a5201acc7f186e29145118f10801300245bf89ed094a2da2004cf9f13d22dba002c35f06b9000e29486e50a1d00060028003006a028402480010012318c20e944908c61f2484a8d6f0f521e84245834d19aa30046428d73071e021a004c0010142012400280030072132c26384c9081e0d9c02683f907ee002427488bd068d013600180a100920d9c000840f000a00e426584c90f9242543d487a121660d12000c0a10092013c0298001009a138403f80350006317c6ac8429094e118c1b38bfd1abe0e3c294806a8143014c000804d09c2137c01a83bb15ae53840058afb18650126027805300020134270807f006a0014001803918ae34bc0248d2b0852028469b407f88ea53941ec4049800600d462b8429009201340278529019e01ae2638b67009a0004029804f099212c423a890b06d62d92024c05300020134270803500060d941b980f11456315c21480ec800300d40248c6301b201ac0298003009e03dc635839f18de147403f800118ad01fe02983bb00fd03de00180350092318c06c806b01e70dcc5a84049809a01fc1e783d1009101fe035837080930364026805307c20eec95580d900fe01345ff83df006a13243e68b9d293601244fb40d980d60e82067c4cb01070f245c1407f80d6014c00184cb00fe020c0678d6b1afa0dcc2318d3307762d7a067c04d009e014c2be8161253e01ac002814513e9020e0358005000600e426384c51b0235cc6c380d92072099a03fc06b00a6000c02784c7098a0e7c6c08d7301b212a43f987a10f320d9c138406b800601fc217806b1ad501fe035803518c501ae01a80830005014e01a800300a601ac03f808388521084633407f800a01fc1cd909d0f364d04001407f80a600d40018005098e13146a58c5b0106051425487f30f424d02035cd4700a600141cd87bb0fe600d400180051ad6318c21786f480a700d4001800500a601ac6318d4707361eec84a807f1ab21074a24407f800a0e6c84e879b009a12c426f80cf1ade17f403f40cf88ee11e4026803518c6526c26f84e10006013c28b8ccd080230041b28369099a34bc07b8aaf01e501fe0028003073642743cd8039009e14a483993ab1ae60ebc537406b809a014c25884df0922000c002804f00d60e6c84e879b1a82033c214807f0a5217f483993ab000a00d463783af02a5033e0028003009a00e402786230da61b3426580cf17062e5c7a183cf172501ae0268053096200d4a4d84910006001402786230d9a132c0b2816d0d8e316c04189f517062e5c0a183c907a21a7c5a88989109e0dd4a98405380a6131c5c74053809a013c263805300d627e2041c0350006020c62d4053827e130401a800302d2014c002804f0d221acc0bd8c6f03fa06b20b4c00302d200120d6c035000a000c01c84cb18b650ac637417b809a00d400180050996131c0478b8507922d54191817b0286316c3c38c6e82f7132c67f878719d905a60a1842919e5054e01a8003000a316c637851d28d5013602684c50992) (ReplayFast.packedGroup 6 0x5748db8f3508522d42079c11302ba032c8628349252226aca1391b71e6a4f8c9a4888f005610a4196879b0f3e4274872834d0ba60d3c4ba80f327990d3e79b81b91fe90d3606583e107623e5c9ae8ff486934a4436180cb0bee283c045823d0e4a28d41f08ceb0786428a19ad00b03f63a1a199c8c704050abe1078d2084af00cc899887507cd08ae5a481f91cb5036602d80d883e7031c22641a79cc60a6c5388d35037e398c14d8a7103e6384413589151c02383c0d381fb1b31069e7078e11034e109c70441a799821d743d18cd51b3106869268e06826f056c6db819281e3398c7198dec81470d9c3339191064d01460378073026d007e028801f034d01462fb8051003e1acc3b880a30066453c50a8e7514a227bc17187eb164d028e35985f70dce02b2028c5f100a1024e4b9831f13bd014601e86b10d56014200fc6b10d560d9400f80518a4e109200fc01f06ca001c02891fb1f9501462d180fd0d561acc358854510f61384028865725c6047a028c5a30d621aac46c88e5078208aa00fc3650d621aac359801f21a647ec3928a530956151446c80a914a6001c1b292e31aca111407883d111c22aa200fc5f706ca03f2003c34f1bee007c02c850b01260ccc1a78df7000e007c0658051047a083c7af82051fae15dc7ea8fbf0a4a00fc73d8cb90eda426c3d188130652156c57a4093803e0d3c6fb800701961404899801480a317dc00385fd1faa431c0288053948e1574530405180da0f2c1ea834f000e431c31d401f869e37dc07790e0800f0d3c6fb80cb00a2014c7d7834f1bee001c021809314a651d4870400780a6438400382290ba601441008fd7034239ec01b81e9069e37dc199805923fe13f427f8caf003e0a4c44482571f9a096488b409383d20d3c6fb804300823c4c136825480a70d3c0778df680a30d3c6fb80cb00a23f542fe800680a30d3c6fb80cb1ebe154428c805300a217dc00340519cf63f5c2ba803703d20d3c6fb932b1026438484d80591972142c1028fbf09da0142029c5d3000d0146529895c800f001c1b283e10ada0ccc1a78df706ca0cd47df83b103d23f5452983bb1f9a01447eb82011cf63d7c7d78aed25fe215c3df82ad0e5e2a6c05f4051855e4d7473d400786b23efc00380510a4a0f241d890d903d20ca43cd87a50f3e1e9c84e872f21ca024c7e692ff1ebe08047eb85111cf501461ac8fbf21b2001c0f4834f1bee0f84182838f1fae336402883290ae61e946a2872f1e2639ec7d782ed25c1014600383591f7e014428e90d906521e7c872879b0f4e0c440f4834f1bee335c7e6809307c2165c1c783851ebe3f547e485750b3214dc2eb85d50ea2014c5c48fd5069e43840d580a314722a5c4698225166d024e19983b107760f247e483491e5e24647cb8fd480a3147486c83290f3e43940f48b59265625d47af8fcd0792165a003c34f1bee0f141f3834d1fae3f543648fc90a6e0ccc95d8fbf0a2e0f8c1d88a5303d23c4c667879b0f3a1e7c3d3871521ca20441a2800700a20d8c2ac8bab199e1e94397803f1faa145c0f4834f1cf63ebc22d8093029222321b1c98d1752157c1fd84e686b30d3c6fb833325750d5e03b8920869f01946e4834f1faa150c1998870869f15440328ce4863317dc18c91fa80a7194c33b86250dde014c41b434d822e3f5406590be8697200c46883a92796540c0be4005878600121a3c6551391038e071927e86630c2c387432384da09bc10541ef83de36d218cc53f06fe105418280330c410c3e12c889a807b00cc01e430587ae045c2fb824117fe00f601e80ac85fb09a497842d9994642dc49a8ae71176232467a42c7813a03148e6923684e309040ea823e84cf301c995425584ce3b7412a8ed725220b62133c25529923b5a12ac2c704ce3b7c1388daf1c960bf42f782551db20dd41a58191140a496217ecedd04ce3b7c13882d9838636ba133c2671c950b3e1c28a2a84cf0b3c6d780ef1dba099c1678daf1daa07f401c851d058e333c798879f0d4209640c887291d8a083c0b491fe859f0b6419082ce85b30dd476c425583f6095476f42cf9c9607ec76b8f31038606dc0c88edd1a6a3ae2163c305058b056c0c94271858a1a8413885f1071e329a162c5f704e2245414c8ec51c963b740f68f62853300cc107888084e321741388edd21ba3b5c13390dd1dae07a442481a713463b52138c0cb022e5372133c3731db109560f6816d1d89021e5b59080804f490c043802684331aa4357826283c71ed414b41ad846629720ced17d1729064e0d681e313ae064c4fd819d2775078e46281e2832706b40f1806d12ae27fc0c989f70caa0f544f3855d00d227244eb822d136608641be89f284330f3c0f141ad83c6064c4fb89ff08b2115c0d641e3832627dc4ff81e313fe3dfc4fe819d032627dc32a8c891082210c41f88010f2e209412a89d70066255c16789fb04ce0f2410c4255833a22ac3f341e388a627d20cec19d13fa09544eb819313ee27fc019895705423dfc4dd8cd31402497c4fd8457296e0b1c138419d84aa275c14d88748327078c3f382d913fe0a6416c89e713fe06744fd818703260b144fe419d833a197c16c89ff05521134133811f045a39aa16cc1e30cbe242486b42cf88ae50a2121c24329150b1e4fe89fb28521ffc4128f7f1635099e14c89e713fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4c0be81c7040207449048121049e479458040c381062d441188233044a26245c98a9100c2064c0bf94210de221dc5cb4083972a09c45c88083165a00cc4c482b7172e0aec116822517263de452b812d02ce473c061819285770adc5cb827117221be40418b2d00660aec385823314ae0b449ff830d834a2b0a168ca57172e2e444c4816703250aee548803313122e440c38b93047a4884030928103250ade0418877165909c60418b2d07aa2e4c1e48b83172a00cc4c4805f032605fc39d8065055246ba041c0331312079413883d517263de49bb808284e300cc4c481e5056e2e4c5c88b95006626240c293330f2a1f1439c88010df60bec1e58b8304e24a6c94c8cbd00ca05bc248829719462aa419c8229241e2a4215bcb91172a17642848b83260e05ba14bc00b10c509c64c490f51705085610a817c820f05dc9194005a1d2186408380df0009094602f8192849f0dc405f4237a94a21cc0b7422f8016248210ec1d1211d059e25181668427060424b933e83cb0a8c5ca41db90ba01bc08783331d09075e50d8acb144a48c450e41af91ae2ca20cdc00b00660d5a0c7c259138905ee2a1823f0482083c1cd416b838206fc6d240dd81ba002c08341598026084a0a7c3d1032504b684b8a56822f0a8c2ac8895060e1b3ca4241018262498a07fc05f166503e60f086e881c74eec5d540c3892202ce005815a80c3002c17280608117002c8764061846602ba026d497001700cc07f8027001608cc0268117282a022c12b404d804e002c02680f90202062c101822513b20aa44f28bb280170134080818b0026002c0598061041e030a030c033004e05ec03040c387da047a059c02701fe00cc05980c3022e505404540c38166009c005803302d502ce089800b01f203fc03080b30ee613cc8e5849e816700cc0138117009a062c0be8203025a0874107828d0bfe1c8a030c00b00c2009c02f818b006602cc0be81310732191a059c0f901fe017c00980b28017030c005805f0066038c1f2823e81c7002c18d8026816702cc1ee40c3804e002c010c03302f5002e01380f901fe017c0c580330026002c11b88690452030c037802107c5030e00580270066017c027c22907cd002e0c5800b01860134080805f006627840ac850504e2161c09880e3135e4c240a7829b0226259c0c7837f009d063e2c389af287e23c41288e2c829f04040c5800b13c2030c01982710b0e26bc984804d0a0a33f40ac80e3026213d407f888700be3a3445b914300de424c1d9818f1979030e2bf89e0801700cc013800b022e017c1aa400b829e009c0c580130406002c49488c710bd002e013810101f2062c0a780ff040608dc026805f0026030c0ed885f099e002c933850519fa00cc0d781d72566066a0ebc8e3126d06be01981e48187009c0c5814f04060134327817c809f0ecc168404d818600cc00980f901fe04bc02684690166013c013823f0bee06bc10d8202835f040401980c3009e08fc01385f70752013407c80ff025e044c346805f03160f640d781d706ca05e40f2d2b307e5075e324801303ae0df41f9893712064f7a0ebc649245205e415d41af9946247428340c3855201360278027025e03e40c5804d061a41dc2e840ad80660f8a027c12f01f203fc0c58236809b009c019823f0bee080c013812f01f2062c0eb85d0804f03e407f82b7004e237c058824e804f062c07c80ff004e05f405882b7049d009e15b80ff0316004c434802701860c3436d81af052d009e098814f004e0adc080805f0596013446a91731f610136098814f004e0adc056810101f203fc02f8d21009a1414984830f116e0cd2013c2b7015a040407c80ff00be062c019801322c608e412080b10efa17141d4870302fa103400b81310d7a1ad4013822f03ca1dfc690805914e2013c2fa42b78552044c056810101f203fc0c58033002608e4058877d08d2134c20687b50efe01341eb82b709fa13d493388cb15be0b2c9ef40ad815a0aa438b40ad806602b4395424f818608e2056c0330a02040401993fb11e616a405640af80be03f2030c0f901fe004c0308f6f016602ba010c0f901fe004c05980211035078e0f1824e85bb0b7c16e89a48803061c1584221851a08821fdc1f92799028e20780a287f3080414c416583ea0592178c5a305e10fde28f8af480eb331403a43db8db20f6a1f7c1770909032e065942687af05dc1eb43ed822617321f0c1f50ecd0886110856287bf004c74243db8dc619c21ecc65915450f5e0b8889287a3186c4b5416791624a040b388a90ff507660ec931c842701448a141d98cba07620f2c21303ca1a0c13143cd8bee0ea21e2c829210d0ebe37b8fa287534a2c03680811d390e9e1d3929107aa41b21d3d4c925223394054816f045249d21d1cef71e0107de8e2811c81db03b40fd81f71c1d0e86003842904a90e7e34e8e9a8737080c0bd919e873318441978202872f02fc4ed437d8ac20f6a19fc33f06e3074410140038bd6000a1b5c9d31d090da6065807686c7061417f87950e7243d43fb8a80860b17dc1f0830507c50d660f5816d058507ae3318e6103d639d21a7ca5f00da2582174c2e9187d0d3695f81eb03ee39b215ec20f04720d34538828d05120c2c18488c7057a53da1a6c2390226030e01980c2865b165c2c4841681e7044c94880f307ea) (ReplayFast.packedGroup 6 0xf12008c15d210600440119003082628247fd426b8122057450c8ffb2006104c01140918122057201ec26b1fd20b1401e815d04d20fec16092f0858b09ac7f4803d02ba400c214900f033e0d3417e409181220b12135d29118f1096e1b294eb299500f671d8041007a436c02c834904b500f601e825b853609ac0f492910082032c1fa800b1fd23cc412c825b12de3e42135d2910082032c1fa8fe9045609aa01ed00325223fa42fb803d0a7e402421082ca861703ac01140e184220744070426b84d63cc2178c9610406083c1448a0c85a34a4451b42cb8596044c135c1a504b23ecc13588d520224fec32442cba5e20d34115812d057a1b0a160c4292005059e037807302cd08de5d5823713150aee5d6929913210ade0c3926121e9086e15b85fd043621d4a848d11252217dc4a5822b06e60db41cf81fb20310ade0f4806d04f6016410790c51c8d09ee2fb8d20846f2a64430421b8bee0b0a0f1c8e70045031e948806d07aa065c03b85ed226617dc06381e30236010449682030471078e0cb805921b601040d194ff02f9031e03683d5032e0f3c06380590436436c0be80410345031e0cb82372266031c780829104f62262063c06d07aa0f3c02f8197018e01dc86285fd046e44cc2fb81e31a2208a41ad83f5056e17447808281132a02fa15bc1a302f90ac6732837312f908de94880c70bfa294c11b822900da0f541e7913300ca2d6c4c08b1f0df62184469809d151908de06383d525220f3c03281e3226601b40018a53215e26020f1c0ef00da0f541588197218a4a448998237002617dc44c804103c614cc61640c787aa065c1e789b523261524063423787aa0f3c02f929109fa359411b8a53155a28545ad4237879e01b41ea81970e1217dc89982b109fa35942df8077218a4a446888ca3113231cc1ef802300b208dc33a889685630f3c89980651e0217dc2e982c314aa28ec1a788bf14c1012e02580d10e2109065238a3b14c2243452e421792c201a452341ed808229da080c2a7283a061414d93330f1e20743c8883b12262aec170810122ae1a8c16086790cee144c2aa85590ea2204c0d2859482030a9c55d82e105361244004810103da2da424c8b7883db18bc3c2884b16cd06ce33e817482b712c4450412f9b2e07b46e94019825e0adc75e815b03860b440d9866f006a0ac4120828d19460bc410b8ab1003211e4494830914e90ac62fd85eb051a0bc20d9c15b03860b442fe815b03860b440d98241a32a0c2c57180330662005c12041b38a9a01740d9828d02b6070c168866f006a098c23b83db061200cc5719497048212f400b919482b70ac470e8db30856385a097c2b701de0b4475e82bb05120a9c0ad8acb0aba15640978385157904be2a6805d054e0a3456c866f213e3a0c5d383ef0e0604bc93842bb856e3af414680ef15b20b2c15d85ff05e319bc01a86ed04c611dc20142bb85760b467db853b29e90aee1468ad905750b2e33787d902b50aee01a8491054e328c56583010ab2098c26f830b15390ade0d581b7056e0aec16580ef19050b2e0d581b7057606e416580ef1df90b2e21580ef1f6d0aee70b93e91af50ade0dc81b70a763edc2fe928f056314ec55f41b5836a3742138c039192109463169148849f18cc011412f85de04bc16541c5838a178211ecefb14b906be0d780228477070c7594237a04a07ec3264227841e18aa100c04501b9074e0e9813883ef02fc0ae41d58ada294a0b5c16b2099043e08780410226004c4e983bf1a29009602081130066436c02c819b19a609041fe819b0082436c02c8025020a3bda012c0330082501c0cd810f00ee436c02c800b14ee334c12080250d5208fc8b581f709620f9a012c56d0c8619046698033002608fc012892d04020754921854f10d507de03b86df218a04f20e9d24d080e0a020adcecd0a76252207ac5890b91000ea6e815b0006334c07a415b82b600cc0098529124603ec0818d350bfa07dc2b38241047e15040ed80b103a622120fbc0330a5217f497e835282b717a40a6c5290bfa05342fe856d0bfa24c4932827d02b60e3c901415b8bfa00cc49892650556090411f8529232a4bf411181d103d209f40ad825906ca0e241cb85290bfa159c68c854122f2004c11b417b8e1245da001c0130005053649888670c89000e2948d19265e000c2b340cd830a06044ad406383ee37bc6cb80a903d2018c1b28f3104b214a46f684412512378a031d4c912a9005e293806309ea03348fe801724790336293893280c7149c0a686bd26ae0214031817b044e03343758ea484630a6c04542078d821b2c2f041e5840608f20b3c00b075904e600585dc825b0aa4019812d05e21402096d4bd0bee19fa090c0670271000e2fd80028187081c0f0402381862cb40118a5702420aac1864121810600cc0618b2d0fd6020c5a880331312030c596822d22662a445c8809d030e0ac45ca40c383ca020c5a88023006626240348a57172a1bec91891f904a22e42027d1031235008e0618b2d010600cc4c481211722013c0418b5100d22a44011809d08aa13e45c6829b24e904860618b2d006626240c2808316a22e540f293330f2a1ce419b8b83047600cc4c480c3165a020c5a881e5030a2e5499987950e720cdc5c1855d00d21e4c412878d0f061bec4bd81ab032e017c11480b503c2)) (q (ReplayFast.packedGroup 6 0x98412c807680d7366405d8a7127be04b4707804b017629c40968e0f017a4f7c6cc801100d63754a3a8e03051a0a246f2826104be38440ae8e09089a028c0d040c5817609cc05e40bb818a3664a6e83891c020d94096814d0bfa383c0768e1107e24334798879b02ba0984498909b01763792062c1a71bd902ee13b8cfd055a4d6410f8dd480d7144c0fa85750b1a071c2e9855b0aa600cc03581011c02079410182051a920c4c452837f1c0501ae2ea8beb0246182c2eb860900d61de43068e070aa207d405d81b904b2097c062815d02723802091c5511bca29c4090c28927bd0406188913507e10316289855b0baa0fc41388853134102f653893df025a383c05d8101018a02f40968e0f0202004428c8033051a366487c875921ca43dc70281230bfe17b4131812d054a08e40908202824704b403e81e4820304b407640c581762b249ef8011038229c409680bb020213b41468033017208cc0628a7d12ca0d8c1e583cf14fe2a0c4f193ba818b08cc2f685ff04c604b40dc8519018a383c6cc8203006e3a447028121933a2832062c09d02421fdc062817f030e03fc4db4121813a1cc48898209038e080a080ce0f017b08141078dd5108a366205dca7100224f7c2e98559006604b470780bd01763662074c1fb006e147c0d487570e2a14dc70485511c2219840dc855f1b8629c42e980bb017b01f456540bb8b1a37540f28205108901f610782a5047d01de0ae82011bc901b64628013015201dc321807d000608e403686e10de60e140d8843080db17dc38186bb00fa01dc05480c701162314036801304720f2c25d80bb00e601bc0b981350efe180c2cb827f123e123a05dc5f710ca1c0c13186bb0c861904054801300b20a3c53681df04fe0dac2c5407d80ee190c05480c70bee219412c88c50e061a44009821b10124b0400385fd1a2208e403e826318ca541c2b88c7723de0e7a03ec6e11c261bca03bc0a9018e022c2fb8244803b43a42819108803717dc34389ae8013231458f803313020024384801b003a02ec37d8b5a803b065c16c91788037002403b829b0066065c384817b05b20242004c077001200cc4c28b7d003601f45bf401b80ee00241538abb16d21c0c00480e9006626145be8077053627b417d847f003a006c5b98b790cbe1a1413185c3017a2d8a074c00900be2d5a03ec10116d101de0048b57079e0f740cb80c7023d0026004808b00f9002606b93bb10b6124400484d505f617dc01980e900ee0a9c9ea870309aa0d0c131833d0d0a2b4203bc7030bda004c0c5804d218a01dc0bc815507de42da074c0d710b6124400485f7248501f606b93bb10b6124400485f72486124438184d50bee4f54131868500fa1cf206bc2fb1a210026004823100122d7442d84950922002c38d8b548013135417d8d110012216a05ec2fb1a22027c0c2830713da227c52680bd04522a3a05ec7950f8a483c19c8ca28177017c5a882fb1a222d6c5a98185060e1e543d985f708a64a5c31188ad1d3a27ac57c812916a902465ae8b5b13022d4c5a88453143d020e2fb9267197d01f622e8c1280f323a45d6405d8476369a025c02d007203b403c805d026e01f46ea82bd213e012a03ec039064215d49b7895c80f303b40d58a5f0406071c1078a950066263404e82090eee1ce4062817f030e064c02f8ba880bb03b424880390096427c741823d07aa0f3c7b7404b8bfe17b419094cb12ba29c42b985751c0a3754444832f051a432a016c1c3002300f47d9805d00963834744812d201e0fec0088fe900721474016806900ce0fc4798879b0f4a0244397891108b64b847b580791fea162410783ab2606064c1df88de80bb012c9ef402d805a012c706805d036e3cf202ece89007a3ecc096900f07f600447f4803900ba01f47fa87c30f7d01f60258e0d1d1200f47d9812d201e0fec0088fe90a3a01747fa807d26ba33e41d8897080bb012c008803304b62602016c04b1d1200f47d9812d201e0fec0088fe900660d941f88f310f361e943cf93df213a1cbc872808300ba3fd4178802d201200f47d9812d201e3a240088fe907f60d9479883f10f3642743d2872f0f3e4394041805d1fea012c9ef8e0d00ce02440c989110016163c4e688df03163dac60e822715ad02460258e0d1d1202f405d802d00223fa401c8311007a3ecc67d808d0e22048c0748747051201fc06b8f9080bb00e428e807d15424b8497b90f71a1a19ec0bf812715c1012e0088fe9009605748018429010600f47d9812d201e00447f4804b07f60574801842925e23b4414480f2809700f40898fb2805b00b40ae803d1f66012c9ef805d1ed651d4146812101224042090c0111fd200f47d9812d201e012c1fd93df00ba3daca3a94cb1e6209841448f9081233fc40088fe9007a3ecc14490031f22028c7fd844d249901760258e89007a3ecc096900f07f600447f493df1c1a00e428e831100f6059487c828920064dbc7c8842107e233e48a281210f35012e01e8fb3005a044c0ae402d8922039c0484011802247148089003252200f47d993df2396008c27984f70846104402e90091ff645c423c846880233a249488e0d005a00f47d9812d201e33ec0ae826b1fea0c5403e857307f600448088273106211bc3b491ef0eaa1d7405e80bb213a012c3968aa1073a4b8409385b90002) (q (ReplayFast.packedGroup 6 0x11341e3810f00b2500c04783a303a9032e02080ca8123031c175408f80fe035c048407f811e2cbc07f8b1f166e11642ae8161032e01fc3828939004604ec598407f8046023c59780ff163e2cdc22c86550aba01fc574816100be064c59c8f0d0dde20e40d0407f81fe2c7c0b0805f0326023c597807f1662056c59c8b370aba195422c86ef00463c346778c8b0cd5056e03f8b3101fe2c7c0b08197011e2cbc3828b371646008c2ae813b87d608eca6e905080ff023c0b0815b00fe2cd407f8b1f02c2017c0c9890f13aa0a7ca108a89191e187a03fc13b0d1e01fc4ea80ff163e01a40b08197011e2cbc3848e5116460f3c595833b1c460a9c063407f9556071459a89d501fe2c7c034816100be064c4878197011e2cbc0bd83cf09222cac04f833b21ea1cc439987c1103a0ee436286cb00fe2cc449c80230c6a2ce203fc0ff163e023c597833b13aa027c034816100be064c48790f50e621f041dc86d50e6a1ec409383ff00fe10f48ec855d166d071678080ff163e174c4ea806902c2017c0c9890f011e2cbc59b865508b21cec8238b2b04d61fa207fc1610792023c5978b370caa03fc786816107aa2cd42ac829f0046114c335883f104a3c8459540ff811e2cbc0b082630045023e1348161032e023c38482d902f5023e134865f02c2065c0f982a715562c7c59b855d0536328c19c844b13aa01a407f8193121e23dc59a86f70e7650845958a89054206aca5781c50eca1d8c3b086cf0b6a16dc3c58739107e208c3368e5706f603049ed85210c52023c7c242a1818642b2134c16113aa0f246518b2b06722cdc1ea8b35056a303a07fc16109aa03fa133c3a70b81058659b816104ce0f2c595802305420a9c13442a19e022aac5998b370df2058413383cb165627540c3802329e218cc15092f91b121ff40328b2f0fa601340c990b7094203ac1f442a193aa2ccc34d8b3684cf2cdc5088b3513aa2ccc0118559284a099c786426b8356030a0b0cb3313aa2c7c59b846100d210040b080fd013a2a24135819304e30154045426b93aa023c1148a3a84d32ccc37c83a713aa117497c80650b81099e4ea869b0ffe209434888f7166a15643a59015284a16d42db86310c4e1b5c7c2426387922cac02f8193032e24e4598917909220f5459a83eb04c62aac0758b3708a618cc21b87d5104a3c82131c2a707922cac1ea8b3500be064c48789d5235e019439d8b3684c30a6c00c425b8ab252d48a986cf149507860f087e883eb071c52e41b382e205dc08d8855228502be1e680ae83430b6c0d94063829a018a0a9c2492261007e096801e826309640cd4129867e0bba083c57d0695033e0fa8266804f009c17240b3844e151a057c2271465029e74c8538806b0c0401a40838a3e43e406791ee80b70d940578055854e020c00582a900be089c0c5858f252a46ec4e68131009a016c1c095070166029c87990ad09da24cc3de8ab500aa0a6c0058c4d159600642ae89970021029e0c590b7169a0d8427f80a6816754149c58b4d144d020e02f83dd0b8602cc005858f139a041c1e38585010636a2081c5ff02a5024e0c1817f0251011e081804680fb06844b9807d01250926124822682db05b40f5419b8092066a124c12d2265066e113812d049246bc0cd811a8493065c113424584ae187a074c19314c2023c07442278bee012407e41ff8bee4c42024c5f7044e14fc2fb812d009106b60d68b3281a70a842ac874b0d9e395a03ec18501a500ce019807c8027004c0ff40918066024211bc033046d08fe01982ba842f00cc10b40cd806603320edc01303b5030e01980c283cb00cc0f2423d802621aa049c033012501460098050829f00cc0a740a180660282040c033010108ee01982be845f004c749422b806615a2113c03312850826019877e83e3004c39b40b7806602da0ebc0331841071e0199114836b004c87341b18066254a0d4c0332189069e0098d94834300cc18f417380261a220b2c0330dbd05560199068827300cc4b64029802600a209ac03312bd04a60198962824700cc4c9412180662602080c033131503a6019898e81bf00cc4b540d580662542069c03312b10316019899a817b00cc4b040bb805a01aa00bc003002d028e6e080031e6606d46ff409b88a208aa03bd18305ae0d9c1b98f0280ab3d5422282a7070e04b414d85411b7615b41e782a900aa0a240f8909f0f7a34840eb40558ada17ec2bd9329022a00cca7790ad01360ae41cd80b8807f037c117403b80d600fc0ae805500224a4403b803b03823ea201dc15d0076004428c8373038210a419587a50ebe0d2405180d31f01028e1fc80a304b236fc66040a387f22a9203bc1c11f6901560089291025a3fac1b98429269204b49488feb0512034c7c9403f82ba00440359291116601dc02a812d0a323fac01f837306561e6c3bd80a3025a4d22051c12d051209247c940558022070400880771f6a0574035929111663ea40088bf3064e1e943af879b0f4e00ec96480d500660d640b68e75205a3d6c1a4825f00aa42dc35c8fab08760d141d8830480ef3ff409681c11f5901ae0358e0100ee0c64707407780d6380403b9403290205740628e1080ef01ac70080bb00ee47140ae80a304d2097c6f681211bc9028e05d80bc80ef01ac700837f1c060d946cc80bb002200cc70880e9018a) (ReplayFast.packedGroup 6 0x2eaa015c27100ae010400694ff0346064c063821b005601942fb85d3017215c427e92e32436065403f80cf003a095403b94cd10b6419c0a28e80819f09c402b8041001a53fc0d180b909fa4b8c90d8195018e064c10d85f70ba63c04a849275238211c4499810e8173003405c84f30a9a06d205cc27100ae010400694ff03464b8c90d8195018e086c2fb82412a1224cc93a408f87420072027c45d0045003615482710326003414d8065009e01de03f8bab0202010c37d91f9013a23d4120404f855201fc13881930536025a021cbab10c20402006c07704e20aa403f83cf05360194114800d0086295405e809f10c203a2021c2710bfa08a414d870922ee1244154807f0326243c027805700860b8c047820f01e5023e2fb82b10b8d0036138829b0e1245dc24885fd055201fc0c9890f009e0f3c08a8057008600341cf91931aca30cc1af84ff08ee0b32027c193155a291c09082e3009d01de0048271032609c402b83cf02aa2e9c2fe80b90bda1c240218041001a17dc10187230dc20a3461980f3073e050c03b40578bfa231406c824b0d7e015c7808a530011015e86d808f07ba033c02b888901b201643a14057a1b6015c02c80d681b3023c1ee90db00ae033c02c8ba70552035c521888881af17dc1018208811f1afc047824b00120b441cf80770286064a067c5c301b1029e1bc836d1c49025ea668022811307ec6d24087800a2b8a01bce3f06de416a00fc7bd03220a2c12c801f21e62b9c3478103006d007e191801e80c7038410140378c3e323c3f4401f8606008a00ec00f01de00e473b801d0072003c00f8fc5010e4b2401b809705323d7403182990111025e01c859e8113007c7e28f5d0aea39dc01b808725921ba42e980cf07ee07bc409909b22a20b4c7d4407b8dd2231411c4063840a21142ba807b040a073484d88130eda1cb404b859905da3ea200ec039011239dc00e806304a9007601c800f011204fc00f82030b3e010402c820f1372052c0ed82930039022601c8e770072003c00f8fc5010e4b2401b80a71f82035c7d486990112245c7dd408981124b242cf8059041e47fc981854b055a205417980290082095206bc0a71f8200dc00f8fc5010e4b247ae8575259a0f84393872d0d221a4c102875d1f8e43e42cf8259237e47fa053c0a70016064a053cfc3003e3f1406b87bf0f5e095404380a706ca0e147dc810b0762080c01b85971f523eec976838282173f0c29b800704aa0d149ae843908763eec7de8475145e4c9c7e382831ff1035e12a875f07063ea2053c00704aa3ea401b801f1f8a021c9648fc30706080c3aa875d0eb21e9c84e872d21ca14447dd82cf0b2e253c7e58fb907623ef429b92f4803f021c7e1819f1cee3d7401b807b003e14fc0988fa91a3a1d7439680971cee089c0a1808f04a9007e0988e77006e34743ae872d297a007c7e083411f51021e0b68fc503f23ea2031c1431f510116048917e80734a44007c0391bde003c18c8dfc801f00e46f780450216011431180a300c6083c01c8def01ce021c6fc9083001a003c88484fd02d223e40f3408781ce029a031c58d040602a2022cd97006e1634682851f007237bc6ff804504aa021c41887550eba1d6484e872d21ca035c6fd8dc100c6374c422931f040a37e42768df1062614dc18b88b91bea181c50c8de31be6101c56d851080c7163468280d71b82011412a8dff1b2e147c107806b028e1a540a18df3133e0bca022c0391bde01146ff92b700c601ac6fd8d970b1a341468e875b101a370428f8695000e00e46f7863d015237d4499927503a5042e8e2825481af00e4a648dee814f124409b406384b203740534039807237f406b801f297a07a40318dff000e109c09892f081af00e46fe810b297a07a406b825900c637fc6fc842d25e1042e0318dff1bf210b401c8dfd044e13543488d9705f21e843f984af029201aa031c0d704b2018c6fd810b1e6237040f481df025d035e01c819b1bf900e601c8dff01ae001a01cc3210c4600e4051410b86e6001a01ccdef1b2e07ec08585d30072000c6ff806b15de28a201cc5d3035637bc01c851d024a0ca43cd87a521361cbc0938dd3041e435c3f4412783f632e421a8911013a08340bf94b8824b156c6fd410b8b1a365c6828def024a374ca3a806b024e139c87786911bfe018c0858d251e61049e6f788190f4624ec66741258072147403d90f1019e42840f78813027e0964075909b04aa32e40e78205055a0072087ca5d14c61d2451640ff925208ba055c0ab00d5036e0e18f4481af109c01140d397ee105ca4c817c800b024415380051462001406980d7011e500c324856d06ed001606980d700be024404781970e0a45e417589390332500c06583c107860b54002840b08d2003c09e88cd227d034e04880d701ce0aa455a8b5b16b2017c0c9829b032e01fc11a87910f2620ec41280ff01b612448bc80d316b903fe0c9807f046a1e443c08ab516b604940938af916aa24e45ae824304e9036e03f819316b204840c686ff114d035e04882a702f6500c1e78709011e002406580d703920b540cc835e81af023ca01800901960f3c0cc835c819753741234091a35e023e0cb804102ca044c063804100be036c047917705d6009486d8059098211f40f8408f82ee044c06386db0dba1c1438680910196)))) (q (q (ReplayFast.packedGroup 6 0x1344028872103c602fc8ff84bf00763cd481d86911e2d00b600c81670019009e00c800d0452009c114802b0032044c03282a900fe00042fe802d005e053c16e803a805f00b400c802b022600042fb8e971ca610a4011402d80560aa400c800d07aa01f40c982290796019403f829b005a036417182ff0f2a1ce406081a501bd00b61148019001a0f541e5802b00ca0aa414d81fb01b1006600c802b055201fc2fe829b0ba600bc01b802d008608a410b803d017a0f541c8809f14ba0ce442d90e30e0212443ca8109052e20043e281932502084c1da808d14f1010e02685fd0086143401582a900fe0a6c0c9804b07aa23040a482df10b62b1a025c02b055217f4021801910fd010e00c802b055201fc00085fd053606ac14684ed089a01341c88121031a2a2c63885bd169e0f3c0bc402d805e006401582a90bfa17dc6e7804328ea0e44026818d0059010e2fb804d0406064c2fe85f700ba00dc017802b055201fc14d821707aa025c0fa403780560aa42fe85f703d208e401b82af1b9d00de01582a903d208e42fe85f71a42083c28681fd27bd00be00c802b055233a403f85fd0bee4f8c01b85d3008600bc70a8d9b1c3619cc2b9804b0ed1010e2fb80ec805f333c3cf90e5005e06e43d2872f00fe17f401b85f71e62010c02e8e3125c2012e16f806a808717f401b85f70ba643dc2738d9f1b8e0b84025402f8bfa00dc2fb85d31c8638bc04490f6803317f42fb93e3000200dc2e98365001a33a40af80f703f600640178e191c5e111c1d8808707b900be00085fd06ca00340af85f701ee07ec072812b0aba427c530401986ea0de40348e91203d0026021800907aa021a004c00907ba000400c8adb02dd0066015800907ba17b42ff80010bfa0a6c2fb853302de008c8c290b70cbe1bb4081817322e20062004c5ed0bfe010c01582a907960154004802f016617dc02986bd0831014e2fe80a4808700ac0068113071600ac1308022805f0f3c000802b00b612e405f8e6702f1006e1c5800c800300ac154807f0536014c1ea800127760402000c02b05360aa403f805307960f54071801b01ce0bd40c293330f2a01e44938b8700ae027c021815700ca00bc033804d03260504046800101a2043202bc02b055201fc0c2829b26661e5440086fb00a60f5400d929700ae08fc03a819300f20a9c1858ac680eb014c1ea801b00560aa403f829b006e47dc1e693bb0f1a1e0c5d18b071c820a9c563405780560aa403f829b252e18b40114053803600ac154807f053601540c980cf00a60f3c03b8b5680a7014c1ee401b80560aa403f801b0e021bec0298baa8037006c029c3d5000a0034571401b80560aa403f829b0036062c00591bb00a62c1c1538ac705920572029c00b071a2fa200dc02b054e01d401582a900fe0a6c03e83070f1a444c029801b00f22eac5638057049e082a02bc10104522a4c04e802b055201fc2fe829b0226010c034805707962e1c8dc81ab037901e601582a907a601fa03ac02b055201fc02982290bfa01d413e8113238a006c4d68391048e015a03ac075032600ac154807f053609e40ae80bf05ce02bca45807880eb057400dc19300560aa403f829b017e12e416f8d090035014e02985f71295015e26e8b5680a700ac15485fd05363c3c1ea8005001a085c0298db8807b291c1e58a548057099c0458193118a01fc01e8229001a0f2c063806500ae00ac11b885b087e02dc15b8b8a8057015c462807f007a08a404580c71e02052c12682a300562eaa02bc8c500fe00f4114800d0796022c063806500ea024c151805681272314045803d00ca031c00683cb045201d4248801b017e1a440c9807f03d20d941c785f70ba608dc00e84a119b20c943cf90e509ce3ed203ac07f00da216c11b406d80fe3c040ec80bf226e02e201ec8c50472024c10788c5001a0f2c0638065007a0d6406c403d8116064c462800d071e031c2e98f010e8601b403a810f007a035c0dd8e588127231400683cb0116031c03285d30326024c780806d04f6423c087409383d6036202bc19d032500de01b83a7012900de049805704660f3c14d83cb00aa00dc5ab807f012e064a01bc093079601541dd85fd00ae08cc04a83cf0536003403b8179089a112437094811432461c20c80a7006e411203bc07f03264eec080806900ed015e04983cb079e015c1548240812b024c1e583bb001a032c00440938b2e17dc101809300ae02541ea8a5d05360aa4787804f14c10256049829b00ae02f452a8217013e0aa403f886114c1024e04c8093012a2b3a049c5c1011601942cb85f70326080c04c83d500ae0e4c52e80bd14aa024c16390f5142e16c4116879300fe52ec5304099801a026206cca5d00fe02f415b8a54813302a404ac5970635015e2fb8d2103d22274116809500ae165c1e581e922b20cbc34783cf0206194406c81e900aa2ab403e80e90aba02640e340d9801a099a04ac597079600340f4809481af07a407482a300fd025614d80a880af165c1e5800d03d217f4495850c80572c745059136801b0034063827100ae01040158179012a095c03f8f0101ae137405c40d791f202fa04ac02b04e2064c006821b018e015c020825501ae01fc0d6823303062984029809514b1035e0bc80cf17562d5c08083471735033e42c84dc805700ac65140b98546) (ReplayFast.packedGroup 6 0x3c8a021c0191a21010676081b71b7100fe0dc8eb68077000c0174027841e370200cc03b00fe00ac01880270032017c002803f163a08744b4403f86ca5374008836500a500ee92f8018804f00641b2802705520112013c01900be064c1b294dd003200c4027802700fe1bec2ae805f000a060402082e705be0a8c4bd823503561e543c98739104a135c01d81b100b6048a01dc2a30df6187480a8117007e117c041402780fe1bec2ae805f000a0174151830712f61e443ca81ab10761ce401d833700860144013404380fe016c021801080770a8c002803b00a3058c011404f803201941b28086808315741b294dd002100661b28018807f01a4060403d9266370200bc017120d00de4228f72806b09840164033926600c2017c2811d1a006a009c0590082004c86d402d83220a1c00dc01b005a2aac899802d05522aaa016cacb005a00cc06f81850036001401783c915a616e444a402f8df600bc06f8185006a4c5c08b40358066037c00d82e719c21e543c787930f8a20744128023119e12940ba8251125e0f248818ac10d9619dc33c82070b22023404f83b68067006c002819b05f65374028805f006204a4008402f80be006e00d8139006600c443b802f00362b72017c03300362a440178061005a16ec01a88290e962b2a01acac710024a0401b4033806600d201bc01b137900d65558035158e061c5658037005a2b1c24886fd044e1af43118116806f121c01ac02d158e471c4028797006600fc5554033844a00be00d802f1441006e016802f158e00f40198135238e20143cb801b15562354455401b805e00cc5638135030e00b4565845d0ab2509401b801b05d100ce563803500662aac01e823110b500d601a803315562b1c01e802d01aa062489588050f2e00fe53d88aa806700cc01a8061044a26c201ecac70922124c01e8057090d00f601f803503262b1c555831d100a1e5c0c48491044e121c5558acb24861af4999808105360a52019cac7007a12442498033009e015e0a986851589013e243803c807f1e24563403d840a00c401a802f007a04d403080d4807b00b456386fd030e48ea01acacb158e117401a8aab21823c0401ac03500362b1c22e8183005a096c06f4037805a00bc563825b026900d609f8ac7094200d425c8070806b00bc09f8ac70942130c01a8183005a44ac3ff8825044a00dc1d78a84806f19244a28ac6806b19240a782e91d6100be5658ac7044e013c4a5401b85364fea003c007001d00168bc90d3006e006c25881930226001414d804901ce124486b807f121e00bc0428795017e1d3445191a1160900168bc801b006e12c486986a9238a4ac413e814d000a044c87490b7006900de00d9179000a1384899803700ae01d401f803d023d01d60ac916480af006c86981ed235d00fe01b801b22f206cc2708cb7235e0a4410a814a806f015c024801b22f244cc38284b1007e434c01b403d83b600f202bd291235d012600d8049000900fe8b892b10d021ada01bc1af010a02fa00dc037054e006a01bd17909c2046a01ac7050b962d0a00dd17909c201e48bc84e1023201dc8bc84e109621c1401a8037119201d401b80b50b9e006c2f28218806b01dc8bc84e10b6600d401f807300fa015c011407d8d520bdc0ee813304a600a202bd0d322f200fc27080650792497c0fb811b0536064c0758056806b066c38281050d6e008c01a890915c501e6948811880ef45e4270811b055200c203ac66f004500fe8bc84e1023100be99993bf005d001e011800704b2019400e804906ca0b0c798400780ca023c020801d000e103c1b280dd007e39e47c184411f5901b686783f080cf07a40154033840a00c2000c0010065017600080cc804b0004012405b8002030a02bc0010455015600089ce80a700047cb405180024072025c0011261010e0008a12807b000485d403b8002031201bc00105d500be0008bae805b0004564402780022efa00dc0010d66006c013802d09620cbca72822303c900b6000802f005a02b41df83bb01fa000c0138ba707222864224816f07e500be017802d0d6600dc8b2803b000202b41dd8003004e00f44a78897089205ba01bc001005e02b41dd80270d6612440408037007600f44a7844902de01b4003403d8002078201dc2252606080a01bc02f005a49549fd803180021fa2017c0010c3e000405683bf0776009c00d86af27f60c24017849b14d203e2017c00104f20284534919c805b00040b8832d0d6602b45fb8027077e03d4101807a804f000435786a908da009c11e801b043200b404090d3015a0e94017828d04fd00bea6f815101fd00b635786a908da009c11e802d0062006c37286b304324d448b48203005d00c627084b1004e1acc00d821926a21abc354846d020e08f2017c6af0d5211b4013823d005a0f2400082a7048900b6000910f0159009e000802701fa006c9338bf70d520864359802d004224cc14794e8805b1abc354926717ee00ac9fd8195044100ae000861e804f499c27080d2803700041de93af096202b200cc00101f9003612e8030801323fc482400180560a9c0048001001a1c0c29885ed190d0036000801b00560aa42fe804d097202ea000c02b055200042fe85f70ba60064032800d02260454039806f07960f547278027047207a401682031186075c0098ba717ca)) (q (ReplayFast.packedGroup 5 0x3cc400e400b8012080c00d94c9006e001402682ab0062074405f4009800e0014005814d001202ac0db874521ae00ca005c00d00160aa401b825d0406001c002807f00620b2416f893303a201540108de8801b001c3de800d029a070c7684011800e001400d8011003d003e002816b002e0054007401194e2008c0df8010804700140e081c3001d008600381b703863c9a00fc00500d60994007401184ba3e1a006c007000a01ac136825d1b590026003826f0019001e0048615000e0042004c0070012080400494c9000e006c0028323017500469228008800f0024003802b055600ac899822700f6081412c94c9000a37040b581df003d001e00882a70062002400394c9000a37040138933004232b200fc017002a00e200bc005038206fc6ef88451c850056002816b03863f7c4228f608013005400d80090006004c002804b003e083c144802d0016063c05490b5002e46bc25f88ed0565007e00494dd002a006c0018023004a087c00f4025800a0c8c0ae827310dd008e00280f104de028a00fc2a9007d005615380090006001405491af044e005408280171ded0056004801300060a1c00280a9044a09348d78227001624cc00280f1129a3722004c005001207a403382a901510026011801b006e09b41378025006a00ac184812d002608140028289003e373c00e8015001200642ef8cb70aea1434156806d039500d60128289006900de00280ba806b00940118013003604b400293df04da240c00a8615006900560028014806b04440314023804a09dc13c80350045009600280a9002600148d782270079007e10880c8803b00740db80da803b00141a840158082070c1ca40138062004600290d6800f0474002c0ef002200ac01880150026001402f8007033604a401b40078026005400382590122019400a801f003a0044033808f25e1004e009825900ca005400f801d0022019c00c8f308027089c00383690352004401880150086002c012801302521b0a021c01b044e005400f8011006200ac12a826d006f24cc361401f8022010c003c011005600c400a807f00ce4a440328365000e14fc0e0829d01de3cc410280370b3d005615380110062045400a801f00e601bc144828b008a084446181a6808b004400f803f804200aa00fc01b0022044c00f8011002a0da40158031025a4e2c4ca92550c91005600d8015000600440158031022604b44998ed1037200fc1368044807f057412e803e802b044c00f80118552095c00a82a900ca001c0e0826501de004201bc20f206a00dc74a40158036523c00a801b05560924948801901de167c04d8f30807f00fc768404584be) (q (ReplayFast.packedGroup 2 0x7fa000c0050002001c00480031d190026000800504b20042002c0050002001c01d4005803600040028dc1001201ec0ef8205001d002600080051b8224cc009400180020aa401540018016002400d8203000207a400c800d29ba001c0a682850406000400282ab0222011c07d8031118e00a40588aa6801b) (ReplayFast.packedGroup 0 0x1025a001c01782270092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32065 : (runProg 6 (evenMask 217) (s32065,get4 s32065 0) p32065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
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
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h70 h76 h82 h84 h88 h91 h94 h102 h104 h106 h108 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u75 := (R u91 (R u79 (R u76 Z544 76) 79) 91)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have good : Claims4 f s32065 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R (R Z7723 u94 94) u108 108),(R u1 Z3 1)⟩,⟨(R u88 Z1106 88),(R (R Z5164 u38 38) u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2125,(R Z6011 u108 108),Z2125,Z2125⟩,⟨Z2912,(R Z6829 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z4134,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5423,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2338,Z6264,Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z6980 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4542,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1628 u24 24),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2532 113),(R Z6528 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R Z7140 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4859 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1848,(R Z5788 u124 124),Z1848,Z1848⟩,⟨(R u113 Z2738 113),Z6695,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,(R Z7567 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R Z7754 u108 108),(R u65 Z29 65)⟩,⟨Z1174,(R Z5333 u106 106),Z1174,Z1174⟩,⟨Z2147,(R Z6056 u70 70),Z2147,Z2147⟩,⟨Z2961,Z6850,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z317 15),Z4270,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u20 Z1409 20),(R Z5525 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2361,Z6335,Z2361,Z2361⟩,⟨Z3201,(R (R Z7022 u70 70) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z618,(R (R Z4602 u38 38) u102 102),Z618,Z618⟩,⟨Z1712,(R Z5710 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z6564,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z7304,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5077,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,(R (R Z5806 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2790,(R (R Z6726 u70 70) u108 108),Z2790,Z2790⟩,⟨Z3637,(R Z7626 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R Z7789 u108 108),(R u65 Z63 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5369,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2212,(R Z6095 u70 70),Z2212,Z2212⟩,⟨Z2998,Z6879,Z2998,Z2998⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4310,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5551 u38 38) u102 102),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6440,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3232 63),Z7065,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,Z4696,Z676,Z676⟩,⟨Z1783,(R (R Z5736 u106 106) u124 124),Z1783,Z1783⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,(R Z7352 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z5112,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u104 Z2009 104),(R Z5838 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),Z6767,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3680,Z7648,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R Z7847 u108 108),(R u65 Z130 65)⟩,⟨(R u18 Z1297 18),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2259,Z6148,Z2259,Z2259⟩,⟨Z3085,(R Z6934 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z449 65),Z4476,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1513,Z5581,Z1513,Z1513⟩,⟨(R u104 Z2495 104),Z6488,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3253 127),Z7117,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4790 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,Z5762,Z1815,Z1815⟩,⟨Z2679,Z6664,Z2679,Z2679⟩,⟨Z3510,Z7431,Z3510,Z3510⟩⟩,⟨⟨Z1071,Z5145,Z1071,Z1071⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5956 u70 70),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6791,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3729,(R Z7688 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3771,(R Z7727 u94 94),(R u1 Z9 1)⟩,⟨(R Z1150 u24 24),(R Z5174 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),Z6019,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2927 49),(R (R Z6834 u94 94) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4154 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 Z1369 91),(R (R Z5455 u38 38) u102 102),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2343,Z6280,Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R (R Z6989 u70 70) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4556 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u88 Z1649 88),(R (R Z5677 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2536 113),Z6536,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),Z7151,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1856 104),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2745 113),Z6704,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3602,Z7577,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R Z7759 u108 108),(R u65 Z34 65)⟩,⟨(R u88 Z1212 88),Z5352,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2151,(R Z6064 u70 70),Z2151,Z2151⟩,⟨Z2969,Z6854,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4278 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z5532,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R Z2370 u38 38),Z6344,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3209,(R (R Z7028 u70 70) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4608 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1735 u38 38),Z5716,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2569 113),Z6572,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,Z7331,Z3375,Z3375⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z5083,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1919 u102 102),(R (R Z5811 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2801,(R Z6730 u70 70),Z2801,Z2801⟩,⟨Z3644,(R Z7633 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z7795,Z88⟩,⟨(R (R Z1259 u17 17) u27 27),(R Z5375 u106 106),(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩,⟨(R (R Z2237 u75 75) u108 108),Z6111,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6886 u70 70),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4378,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1501,(R (R Z5556 u38 38) u102 102),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6452 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z7081,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,Z4720,Z691,Z691⟩,⟨Z1788,Z5749,Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R Z6612 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z7383 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1025,(R (R Z5129 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u104 Z2061 104),(R Z5843 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2847 127),(R Z6774 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3699,(R Z7655 u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4006,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u18 Z1302 18),(R Z5399 u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2266 u12 12),Z6156,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3091,(R (R Z6941 u70 70) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z465,Z4494,Z465,Z465⟩,⟨Z1517,(R (R Z5654 u38 38) u102 102),Z1517,Z1517⟩,⟨(R u49 Z2511 49),(R Z6496 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z7122 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4815,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1821,(R Z5770 u106 106),Z1821,Z1821⟩,⟨(R Z2696 u84 84),Z6672,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3517,(R Z7440 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1076,(R Z5150 u106 106),Z1076,Z1076⟩,⟨Z2083,Z5984,Z2083,Z2083⟩,⟨(R u88 Z2889 88),Z6815,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3737,(R Z7694 u94 94),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7731 u94 94),(R u65 Z21 65)⟩,⟨(R u88 Z1158 88),Z5189,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2139,Z6027,Z2139,Z2139⟩,⟨(R u113 Z2943 113),(R Z6838 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z268,(R Z4164 u106 106),Z268,Z268⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R (R Z5474 u38 38) u102 102) u106 106),(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩,⟨Z2348,Z6300,Z2348,Z2348⟩,⟨Z3177,(R Z6995 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z603 76),Z4572,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5681,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6548,Z2541,Z2541⟩,⟨Z3317,(R Z7163 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4875 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1868 u108 108),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2764,(R Z6713 u70 70),Z2764,Z2764⟩,⟨Z3616,(R Z7585 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3847,Z7763,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1222 88),Z5358,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2155,(R Z6079 u70 70),Z2155,Z2155⟩,⟨Z2979,Z6861,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z343 79),(R Z4286 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1456,Z5539,Z1456,Z1456⟩,⟨Z2377,Z6411,Z2377,Z2377⟩,⟨Z3217,(R Z7033 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5720 u38 38) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2575 113),(R Z6584 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,Z7340,Z3392,Z3392⟩⟩,⟨⟨(R u91 Z961 91),Z5088,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1977,(R (R Z5815 u38 38) u102 102),Z1977,Z1977⟩,⟨(R Z2805 u102 102),(R Z6737 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3654,(R Z7639 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R Z7834 u108 108),(R u1 Z101 1)⟩,⟨(R u91 Z1265 91),(R Z5380 u124 124),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨Z2244,(R Z6128 u94 94),Z2244,Z2244⟩,⟨Z3018,(R (R Z6896 u70 70) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4388 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1505,(R Z5564 u124 124),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6463,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),Z7104,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z710,Z4754,Z710,Z710⟩,⟨Z1798,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1798,Z1798⟩,⟨Z2647,Z6620,Z2647,Z2647⟩,⟨Z3460,(R Z7391 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z1051,(R Z5136 u124 124),Z1051,Z1051⟩,⟨(R u104 Z2065 104),(R (R Z5848 u106 106) u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2855,Z6778,Z2855,Z2855⟩,⟨Z3706,Z7677,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4024 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1307,(R Z5406 u124 124),Z1307,Z1307⟩,⟨Z2300,Z6164,Z2300,Z2300⟩,⟨Z3095,(R (R Z6960 u70 70) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R Z482 u12 12),Z4510,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1522,Z5659,Z1522,Z1522⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6512 u94 94),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3266 63),(R Z7126 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4825,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1828,Z5774,Z1828,Z1828⟩,⟨Z2700,(R Z6680 u108 108),Z2700,Z2700⟩,⟨Z3527,(R Z7448 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z1084,Z5156,Z1084,Z1084⟩,⟨Z2095,Z5991,Z2095,Z2095⟩,⟨(R u88 Z2898 88),Z6820,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3745,(R Z7702 u94 94),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,Z7739,(R u65 Z25 65)⟩,⟨(R u88 Z1165 88),Z5328,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2143,(R Z6040 u70 70),Z2143,Z2143⟩,⟨(R u113 Z2953 113),Z6845,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4186,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u95 95),Z5484,(R (R u91 (R Z1393 u75 75) 91) u95 95),(R (R u91 (R Z1393 u75 75) 91) u95 95)⟩,⟨Z2354,Z6312,Z2354,Z2354⟩,⟨Z3197,(R Z7000 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R (R Z4594 u38 38) u102 102) u106 106),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5704,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6556,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3322,Z7169,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4887 u106 106) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R (R Z5802 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z6720 u70 70) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3620,Z7596,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7768,(R u1 Z42 1)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5363,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2189,(R Z6087 u70 70),Z2189,Z2189⟩,⟨Z2988,(R Z6875 u108 108),Z2988,Z2988⟩⟩,⟨⟨Z353,Z4296,Z353,Z353⟩,⟨Z1491,Z5545,Z1491,Z1491⟩,⟨(R (R Z2395 u102 102) u106 106),Z6428,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3226 u94 94),Z7056,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R (R Z5724 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6592,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R (R Z7348 u94 94) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z5105,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z2002 u40 40),(R (R Z5821 u106 106) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),Z6745,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3665,Z7643,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,Z7842,(R u65 Z117 65)⟩,⟨Z1288,(R (R Z5384 u38 38) u102 102),Z1288,Z1288⟩,⟨Z2250,Z6136,Z2250,Z2250⟩,⟨(R u127 (R u91 Z3057 91) 127),(R (R Z6921 u70 70) u94 94),(R u127 (R u91 Z3057 91) 127),(R u127 (R u91 Z3057 91) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4410,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1509,(R Z5568 u106 106),Z1509,Z1509⟩,⟨Z2477,(R Z6476 u108 108),Z2477,Z2477⟩,⟨(R u127 Z3248 127),(R Z7113 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4764,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1809,(R (R Z5758 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u20 Z2665 20),(R Z6655 u108 108),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3491,Z7422,Z3491,Z3491⟩⟩,⟨⟨Z1058,Z5140,Z1058,Z1058⟩,⟨(R u104 Z2075 104),Z5853,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2880 u40 40),Z6784,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3719,(R Z7681 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,(R Z4044 u124 124),Z194,Z194⟩,⟨Z1318,(R Z5415 u124 124),Z1318,Z1318⟩,⟨Z2328,(R Z6252 u94 94),Z2328,Z2328⟩,⟨(R u63 Z3126 63),(R Z6976 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4520 u38 38) u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5663 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6520 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R Z7132 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4850 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1838,Z5779,Z1838,Z1838⟩,⟨(R u113 Z2727 113),(R Z6687 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,Z7459,Z3543,Z3543⟩⟩,⟨⟨(R u18 Z1094 18),(R (R Z5160 u38 38) u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2105,Z5999,Z2105,Z2105⟩,⟨(R u104 Z2902 104),Z6825,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3758,(R Z7719 u94 94),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R (R Z7724 u94 94) u108 108),(R u1 Z4 1)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),Z5166,(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨(R Z2130 u106 106),(R Z6012 u108 108),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2917 49),(R Z6830 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4136,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1337 u94 94),Z5427,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2339,Z6272,Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R Z6981 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4546 u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1629,(R (R Z5674 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2533 113),(R Z6531 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z7142,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4862,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1850 104),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2739 113),Z6699,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,Z7572,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,Z7755,(R u65 Z30 65)⟩,⟨(R Z1181 u95 95),Z5335,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2148,(R (R Z6059 u70 70) u94 94),Z2148,Z2148⟩,⟨Z2965,(R Z6851 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z4274,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1412 20),Z5528,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2364,Z6336,Z2364,Z2364⟩,⟨Z3202,(R Z7023 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4604 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1726,Z5711,Z1726,Z1726⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6567,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3342,(R Z7321 u94 94),Z3342,Z3342⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5078,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R (R Z5807 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2794,(R Z6727 u70 70),Z2794,Z2794⟩,⟨Z3639,Z7629,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R Z7790 u108 108),(R u65 Z65 65)⟩,⟨Z1235,(R Z5371 u124 124),Z1235,Z1235⟩,⟨Z2214,(R Z6099 u70 70),Z2214,Z2214⟩,⟨Z3009,Z6881,Z3009,Z3009⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4334 u38 38) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R (R Z5552 u38 38) u102 102) u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6443,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),Z7067,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,Z4700,Z688,Z688⟩,⟨Z1785,(R Z5737 u106 106),Z1785,Z1785⟩,⟨(R u113 Z2624 113),Z6607,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,(R Z7357 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u20 (R u18 Z986 18) 20),Z5114,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u104 Z2010 104),(R Z5839 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2840 127),(R Z6768 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3683,Z7649,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3986,(R Z7848 u108 108),(R Z139 u75 75)⟩,⟨Z1298,(R (R Z5389 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2263,(R Z6151 u108 108),Z2263,Z2263⟩,⟨Z3086,(R (R Z6935 u70 70) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4478 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1514,Z5583,Z1514,Z1514⟩,⟨(R Z2503 u108 108),Z6491,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7118 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4795,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z5764,Z1817,Z1817⟩,⟨Z2685,Z6667,Z2685,Z2685⟩,⟨Z3512,Z7432,Z3512,Z3512⟩⟩,⟨⟨Z1072,(R Z5146 u124 124),Z1072,Z1072⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5959,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6806,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3730,(R Z7691 u94 94),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3773,(R Z7728 u94 94),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1153 u24 24),(R (R Z5176 u106 106) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z6020,Z2135,Z2135⟩,⟨(R u49 Z2930 49),(R Z6835 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4156 u38 38) u102 102),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u91 Z1371 91),(R (R Z5464 u38 38) u102 102),(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨Z2344,Z6284,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R (R Z6990 u70 70) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4562 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u88 Z1650 88),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2537 113),Z6539,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R Z7158 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4872 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z1857 104),(R (R Z5795 u38 38) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2750,Z6707,Z2750,Z2750⟩,⟨Z3613,(R Z7578 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R Z7760 u108 108),Z35⟩,⟨(R u88 Z1216 88),Z5353,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2152,(R Z6067 u70 70),Z2152,Z2152⟩,⟨Z2972,Z6855,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4280 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u76 Z1432 76),(R (R Z5533 u38 38) u102 102),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2371,Z6348,Z2371,Z2371⟩,⟨Z3211,(R (R Z7029 u70 70) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4610 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1736,(R (R Z5717 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2570 113),Z6579,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3376,(R Z7332 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z917,Z5084,Z917,Z917⟩,⟨(R Z1920 u102 102),(R (R (R Z5812 u38 38) u102 102) u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2802 u102 102),Z6732,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3645,(R Z7634 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7808 u108 108),(R u1 Z90 1)⟩,⟨(R Z1260 u17 17),Z5376,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2238 u75 75) u108 108),Z6112,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6889 u70 70),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4384,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1502,(R (R (R Z5557 u38 38) u102 102) u124 124),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6455,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7096 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,(R Z4724 u124 124),Z694,Z694⟩,⟨Z1789,Z5751,Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z6615,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,(R Z7388 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R Z1045 u17 17),(R Z5131 u106 106),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u104 Z2062 104),(R (R Z5845 u106 106) u124 124),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2849 127),Z6775,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,Z7657,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4014 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u18 Z1303 18),(R (R Z5401 u106 106) u124 124),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2267 u12 12),Z6159,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3092,(R Z6942 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z478,Z4498,Z478,Z478⟩,⟨Z1518,Z5655,Z1518,Z1518⟩,⟨(R u49 Z2514 49),(R Z6500 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4817 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1822,(R Z5771 u106 106),Z1822,Z1822⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6675 u108 108),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3521,(R Z7441 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u18 Z1081 18),Z5151,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2084,(R Z5985 u94 94),Z2084,Z2084⟩,⟨(R u88 Z2892 88),Z6817,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3738,(R Z7695 u94 94),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R Z7732 u94 94),(R u65 Z22 65)⟩,⟨(R u88 Z1159 88),Z5191,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2140,Z6028,Z2140,Z2140⟩,⟨(R u113 Z2946 113),Z6839,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4174,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z5477 u38 38) u102 102),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2349,(R Z6307 u94 94),Z2349,Z2349⟩,⟨Z3194,(R (R Z6996 u70 70) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z605 76),Z4575,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5689 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6551 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z7164 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4882,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1871,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1871,Z1871⟩,⟨Z2768,(R Z6715 u70 70),Z2768,Z2768⟩,⟨Z3617,(R Z7586 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,Z7765,(R u1 Z39 1)⟩,⟨(R u88 Z1223 88),Z5359,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2156,(R Z6080 u70 70),Z2156,Z2156⟩,⟨Z2981,(R Z6869 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z344 79),(R Z4288 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,Z5541,Z1470,Z1470⟩,⟨Z2378,Z6412,Z2378,Z2378⟩,⟨Z3220,(R Z7034 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4618 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5721 u38 38) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2593 u82 82),Z6587,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3393,Z7342,Z3393,Z3393⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5093 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1989,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1989,Z1989⟩,⟨Z2806,Z6738,Z2806,Z2806⟩,⟨Z3658,(R Z7640 u94 94),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7835 u108 108),(R u1 Z104 1)⟩,⟨(R u91 Z1273 91),Z5381,(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨Z2245,Z6131,Z2245,Z2245⟩,⟨(R u63 Z3019 63),(R Z6899 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4392,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,Z5565,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6464,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z7106,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4756,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1799,(R (R Z5755 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u20 Z2654 20),Z6623,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3465,Z7392,Z3465,Z3465⟩⟩,⟨⟨Z1052,Z5137,Z1052,Z1052⟩,⟨(R u104 Z2066 104),(R Z5849 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,Z6781,Z2859,Z2859⟩,⟨Z3710,(R Z7678 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4032,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u18 Z1308 18),Z5411,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2318,Z6168,Z2318,Z2318⟩,⟨Z3096,(R Z6970 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R Z483 u12 12),Z4512,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1525,Z5660,Z1525,Z1525⟩,⟨(R u113 Z2525 113),(R (R Z6515 u94 94) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z7127 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4838,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1832,Z5775,Z1832,Z1832⟩,⟨(R u49 Z2706 49),(R Z6683 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3531,Z7450,Z3531,Z3531⟩⟩,⟨⟨Z1085,(R (R Z5157 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2096,Z5992,Z2096,Z2096⟩,⟨(R u104 Z2899 104),Z6821,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3746,(R (R Z7707 u94 94) u108 108),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,Z7740,(R u65 Z26 65)⟩,⟨Z1167,Z5329,Z1167,Z1167⟩,⟨Z2144,(R Z6043 u70 70),Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z6846,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4188,Z300,Z300⟩,⟨Z1394,Z5521,Z1394,Z1394⟩,⟨Z2355,Z6315,Z2355,Z2355⟩,⟨Z3198,(R (R Z7004 u70 70) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u108 108),(R (R (R Z4596 u38 38) u102 102) u106 106),(R (R u76 (R Z614 u75 75) 76) u108 108),(R (R u76 (R Z614 u75 75) 76) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),Z6559,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,Z7171,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z793 79),Z4902,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),(R (R Z5803 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6721 u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3632,Z7604,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3860,(R Z7782 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5364 u38 38) u102 102),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2191,(R Z6088 u70 70),Z2191,Z2191⟩,⟨Z2989,(R Z6876 u108 108),Z2989,Z2989⟩⟩,⟨⟨Z354,Z4298,Z354,Z354⟩,⟨Z1492,Z5547,Z1492,Z1492⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6431 u108 108),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3227 u94 94),(R Z7057 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4648,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,Z5731,Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z6595,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7349 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u20 Z979 20),(R (R Z5106 u38 38) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2004 104),Z5823,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2815 63),Z6746,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3666,Z7644,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R Z7843 u108 108),(R u65 Z118 65)⟩,⟨(R u18 Z1290 18),(R (R Z5385 u38 38) u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2253,Z6139,Z2253,Z2253⟩,⟨(R u127 Z3061 127),(R (R Z6927 u70 70) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4412,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,(R Z5569 u106 106),Z1510,Z1510⟩,⟨(R Z2478 u40 40),Z6480,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),Z7114,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4765,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1812,(R (R (R Z5759 u38 38) u102 102) u124 124),Z1812,Z1812⟩,⟨(R u20 Z2666 20),(R Z6656 u108 108),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3493,(R Z7423 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z1059,(R Z5141 u106 106),Z1059,Z1059⟩,⟨(R u104 Z2076 104),(R Z5858 u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2881 u24 24),Z6785,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3725,Z7682,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4126,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1324,(R Z5417 u124 124),Z1324,Z1324⟩,⟨Z2329,Z6255,Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R (R Z6977 u70 70) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4522,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1606,(R Z5665 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2529 113),(R Z6521 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z7133,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4853,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1841 u40 40),(R Z5781 u124 124),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2731 113),(R Z6688 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7479 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u18 Z1095 18),(R (R Z5161 u38 38) u102 102),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2107,Z6000,Z2107,Z2107⟩,⟨(R u88 Z2903 88),Z6826,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3759,(R Z7720 u94 94),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R (R Z7725 u94 94) u108 108),(R u1 Z5 1)⟩,⟨Z1129,(R Z5172 u106 106),Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z6015,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2920 49),(R Z6831 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4142,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5430,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2340,(R Z6275 u108 108),Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z502,Z4550,Z502,Z502⟩,⟨(R Z1630 u24 24),(R (R Z5675 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6532 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7144,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4864,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1851 104),(R (R Z5791 u38 38) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2743 113),Z6700,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,(R Z7573 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,Z7757,(R u65 Z31 65)⟩,⟨(R u88 Z1210 88),Z5336,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2149,(R (R Z6060 u70 70) u94 94),Z2149,Z2149⟩,⟨Z2966,Z6852,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),Z4275,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u91 Z1421 91),Z5529,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,Z6339,Z2367,Z2367⟩,⟨Z3203,(R Z7026 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4606 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1733 u38 38),Z5713,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6568,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3352,(R Z7327 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R (R Z5079 u38 38) u102 102),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1913,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1913,Z1913⟩,⟨Z2797,(R Z6728 u70 70),Z2797,Z2797⟩,⟨Z3641,Z7631,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7791,(R u65 Z70 65)⟩,⟨Z1241,Z5372,Z1241,Z1241⟩,⟨Z2229,(R Z6100 u70 70),Z2229,Z2229⟩,⟨(R (R Z3012 u106 106) u124 124),Z6882,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4336 u38 38) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5554 u38 38) u102 102),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6448,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z7070,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,Z4710,Z689,Z689⟩,⟨Z1786,Z5739,Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z6608,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3427,Z7359,Z3427,Z3427⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5127,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 Z2013 104),(R (R Z5841 u106 106) u124 124),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2841 127),Z6769,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,Z7650,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,Z3994,Z7850,Z141⟩,⟨(R u18 Z1299 18),Z5392,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2264 u12 12),(R Z6152 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3087,(R Z6936 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4480 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1515,Z5585,Z1515,Z1515⟩,⟨(R u49 Z2509 49),Z6492,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z7119 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4799,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1818,(R Z5768 u106 106),Z1818,Z1818⟩,⟨(R Z2694 u124 124),Z6668,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3514,(R Z7436 u94 94),Z3514,Z3514⟩⟩,⟨⟨Z1074,Z5147,Z1074,Z1074⟩,⟨(R u104 Z2081 104),Z5968,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2886,(R Z6807 u94 94),Z2886,Z2886⟩,⟨Z3733,(R (R Z7692 u94 94) u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R Z7729 u94 94),(R u65 Z19 65)⟩,⟨(R Z1154 u24 24),(R Z5177 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,Z6023,Z2137,Z2137⟩,⟨(R u49 Z2932 49),(R Z6836 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z4158,Z249,Z249⟩,⟨(R u91 Z1376 91),Z5465,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2345,Z6291,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R (R Z6991 u70 70) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R Z4564 u106 106),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5679 u38 38) u102 102),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u113 Z2538 113),Z6540,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),Z7159,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4873 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1860,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1860,Z1860⟩,⟨Z2753,Z6708,Z2753,Z2753⟩,⟨Z3614,(R (R Z7583 u94 94) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R Z7761 u108 108),(R u1 Z36 1)⟩,⟨(R u88 Z1217 88),(R (R Z5354 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2153,(R Z6068 u70 70),Z2153,Z2153⟩,⟨Z2977,(R Z6858 u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),Z4282,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z5535 u106 106),Z1447,Z1447⟩,⟨(R Z2372 u38 38),Z6404,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3214,(R (R Z7030 u70 70) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4612 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5718 u38 38) u102 102) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2572 113),Z6580,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,Z7333,Z3378,Z3378⟩⟩,⟨⟨Z936,(R Z5086 u124 124),Z936,Z936⟩,⟨(R Z1922 u102 102),(R (R Z5813 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2803 u102 102),Z6735,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3647,(R Z7637 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7811 u108 108),(R u1 Z91 1)⟩,⟨(R u91 Z1262 91),Z5378,(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R (R Z2240 u75 75) u108 108),Z6120,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R Z3016 u106 106),(R (R Z6890 u70 70) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4386 u38 38) u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1503,(R (R Z5558 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6456,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z7097,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z695,Z4728,Z695,Z695⟩,⟨Z1791,(R Z5752 u124 124),Z1791,Z1791⟩,⟨(R u113 Z2636 113),Z6616,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7389 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z1046 u17 17),Z5134,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 Z2063 104),(R Z5846 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2850 127),Z6776,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R Z7662 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4016 u38 38) u102 102),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u18 Z1305 18),(R Z5402 u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2268 u12 12),Z6160,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3093,(R Z6943 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R Z480 u12 12),Z4502,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1519,(R Z5656 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2515 49),(R Z6503 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7124 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4819 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1826,(R (R Z5772 u106 106) u124 124),Z1826,Z1826⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6676 u108 108),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3524,(R Z7442 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u18 Z1082 18),Z5153,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2086,(R Z5987 u94 94),Z2086,Z2086⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6818 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3739,(R Z7696 u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R Z7736 u108 108),(R u65 Z23 65)⟩,⟨(R u88 Z1161 88),(R Z5192 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2141,(R Z6031 u70 70),Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z6840,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4176,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R Z5478 u38 38) u102 102),(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R u91 (R Z1390 u75 75) 91) u95 95)⟩,⟨Z2351,(R Z6308 u94 94),Z2351,Z2351⟩,⟨Z3195,(R Z6998 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4590 u38 38) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5690 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6552 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z7166 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4883 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1885,(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),Z1885,Z1885⟩,⟨(R Z2776 u38 38),(R Z6716 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3618,(R Z7587 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,Z7766,(R u1 Z40 1)⟩,⟨(R u88 Z1224 88),(R Z5361 u124 124),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2157,(R (R Z6083 u70 70) u108 108),Z2157,Z2157⟩,⟨Z2984,Z6871,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z346 79),Z4292,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,(R (R Z5542 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2384,Z6416,Z2384,Z2384⟩,⟨Z3224,(R Z7035 u70 70),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4620 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1762 u106 106),(R (R Z5722 u38 38) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2594,Z6588,Z2594,Z2594⟩,⟨Z3394,(R Z7343 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z5103,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R Z1999 u40 40),(R Z5817 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2808 63),(R Z6743 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3661,(R Z7641 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z113,Z3881,(R Z7836 u108 108),Z113⟩,⟨(R u91 Z1274 91),(R (R Z5382 u38 38) u102 102),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨Z2247,Z6132,Z2247,Z2247⟩,⟨(R u63 Z3024 63),(R Z6900 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4404,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1507,(R Z5566 u106 106),Z1507,Z1507⟩,⟨Z2454,Z6472,Z2454,Z2454⟩,⟨(R u63 Z3245 63),(R Z7107 u94 94),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4757,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1800,(R (R Z5756 u38 38) u102 102),Z1800,Z1800⟩,⟨(R u20 Z2656 20),Z6627,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3488,Z7395,Z3488,Z3488⟩⟩,⟨⟨Z1053,Z5138,Z1053,Z1053⟩,⟨(R u104 Z2073 104),(R (R Z5850 u106 106) u124 124),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2860,(R Z6782 u94 94),Z2860,Z2860⟩,⟨Z3712,(R Z7679 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4036,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1311,(R Z5413 u124 124),Z1311,Z1311⟩,⟨Z2326,Z6244,Z2326,Z2326⟩,⟨Z3097,(R (R Z6971 u70 70) u94 94),Z3097,Z3097⟩⟩,⟨⟨Z484,(R (R Z4518 u38 38) u102 102),Z484,Z484⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5661 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z7128,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4840 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1833,(R Z5777 u124 124),Z1833,Z1833⟩,⟨(R u49 Z2707 49),(R Z6684 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z7451,Z3536,Z3536⟩⟩,⟨⟨Z1086,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1086,Z1086⟩,⟨Z2102,Z5995,Z2102,Z2102⟩,⟨(R u88 Z2900 88),Z6823,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3749,(R Z7709 u94 94),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7743 u108 108),(R u65 Z27 65)⟩,⟨Z1168,Z5330,Z1168,Z1168⟩,⟨Z2145,(R Z6052 u70 70),Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6847,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4258,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u20 Z1405 20),Z5522,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2358,Z6316,Z2358,Z2358⟩,⟨Z3199,(R Z7006 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R Z4598 u38 38) u102 102),(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5707 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),Z6560,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7172,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z794 79),Z5074,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),(R (R Z5804 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R Z6722 u70 70),Z2781,Z2781⟩,⟨Z3633,(R Z7623 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7784,(R u1 Z44 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5366 u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2193,(R Z6091 u70 70),Z2193,Z2193⟩,⟨Z2990,(R Z6877 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z364,Z4300,Z364,Z364⟩,⟨Z1493,Z5548,Z1493,Z1493⟩,⟨(R Z2397 u106 106),(R Z6432 u108 108),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3228 u94 94),Z7058,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z669,(R Z4660 u106 106),Z669,Z669⟩,⟨Z1771,(R Z5732 u106 106),Z1771,Z1771⟩,⟨(R u113 Z2621 113),Z6596,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,(R Z7350 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u20 Z980 20),(R Z5108 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2006 104),Z5827,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),Z6747,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,Z7646,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7845 u108 108),(R u65 Z126 65)⟩,⟨(R u18 Z1293 18),(R (R Z5386 u38 38) u102 102),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2254,Z6140,Z2254,Z2254⟩,⟨(R u127 (R u91 Z3062 91) 127),(R Z6929 u70 70),(R u127 (R u91 Z3062 91) 127),(R u127 (R u91 Z3062 91) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4420,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1511,(R Z5571 u106 106),Z1511,Z1511⟩,⟨(R Z2479 u40 40),Z6483,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),Z7115,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4767,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1813,(R (R Z5760 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u20 Z2667 20),Z6660,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3495,Z7424,Z3495,Z3495⟩⟩,⟨⟨Z1063,Z5143,Z1063,Z1063⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5871 u124 124),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6789,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3726,Z7684,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4128,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1330,Z5420,Z1330,Z1330⟩,⟨Z2330,Z6256,Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z6978 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z491,Z4530,Z491,Z491⟩,⟨Z1622,Z5668,Z1622,Z1622⟩,⟨(R u113 Z2530 113),(R Z6524 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z7134,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u95 95),Z4855,(R (R u79 (R Z757 u75 75) 79) u95 95),(R (R u79 (R Z757 u75 75) 79) u95 95)⟩,⟨(R Z1843 u40 40),(R Z5784 u124 124),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2732 113),Z6691,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,(R Z7481 u108 108),Z3559,Z3559⟩⟩,⟨⟨Z1096,(R (R Z5162 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2108,Z6007,Z2108,Z2108⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6827,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3760,(R Z7721 u94 94),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R (R Z7726 u94 94) u108 108),(R u1 Z8 1)⟩,⟨Z1142,(R Z5173 u106 106),Z1142,Z1142⟩,⟨(R Z2133 u106 106),Z6016,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6833 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5445 u38 38) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2342,(R Z6276 u108 108),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4554 u38 38) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1631 u24 24),(R (R Z5676 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2535 113),Z6535,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R Z7147 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4866 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1854,(R (R Z5792 u38 38) u102 102),Z1854,Z1854⟩,⟨(R u113 Z2744 113),Z6703,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3601,Z7575,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7758,(R u65 Z32 65)⟩,⟨(R u88 Z1211 88),Z5339,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2150,(R Z6063 u70 70),Z2150,Z2150⟩,⟨Z2968,Z6853,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z331 79),Z4276,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u91 (R u76 Z1423 76) 91),Z5531,(R u91 (R u76 Z1423 76) 91),(R u91 (R u76 Z1423 76) 91)⟩,⟨(R Z2369 u38 38),Z6340,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3208,(R (R Z7027 u70 70) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4607 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1734 u38 38),(R Z5715 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2568 113),Z6571,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3372,Z7329,Z3372,Z3372⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),(R Z5081 u106 106),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R Z1918 u102 102),(R (R Z5810 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6729 u70 70),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3642,Z7632,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3868,Z7794,(R (R Z87 u70 70) u82 82)⟩,⟨Z1242,(R (R Z5373 u38 38) u102 102),Z1242,Z1242⟩,⟨(R Z2236 u108 108),Z6108,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3013 u124 124),Z6883,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4374,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1499 u95 95),(R (R Z5555 u38 38) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6451 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7071 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,Z4712,Z690,Z690⟩,⟨Z1787,(R Z5741 u124 124),Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R Z6611 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7361,Z3451,Z3451⟩⟩,⟨⟨Z1023,Z5128,Z1023,Z1023⟩,⟨Z2029,(R Z5842 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6771,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,Z7651,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4002,Z7852,(R u20 Z147 20)⟩,⟨Z1300,(R Z5397 u106 106),Z1300,Z1300⟩,⟨(R Z2265 u12 12),Z6155,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3088,(R Z6937 u70 70),Z3088,Z3088⟩⟩,⟨⟨Z459,Z4484,Z459,Z459⟩,⟨Z1516,Z5653,Z1516,Z1516⟩,⟨(R u49 Z2510 49),(R Z6495 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z7120 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4814,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1820,(R Z5769 u106 106),Z1820,Z1820⟩,⟨(R (R Z2695 u84 84) u124 124),Z6671,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3515,(R (R Z7439 u94 94) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z1075,(R (R Z5148 u38 38) u102 102),Z1075,Z1075⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5980,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 Z2888 104),(R Z6813 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3735,(R Z7693 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7730 u94 94),(R u65 Z20 65)⟩,⟨(R u88 Z1156 88),(R Z5188 u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2138,Z6024,Z2138,Z2138⟩,⟨(R u113 Z2940 113),(R Z6837 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z261,Z4160,Z261,Z261⟩,⟨(R u91 Z1382 91),Z5469,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z6992 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4568,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1659,(R Z5680 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z6547,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3316 u124 124),Z7162,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1863 104),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2762,Z6711,Z2762,Z2762⟩,⟨Z3615,(R Z7584 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3843,(R Z7762 u108 108),(R u1 Z37 1)⟩,⟨(R u88 Z1218 88),(R Z5356 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2154,(R Z6071 u70 70),Z2154,Z2154⟩,⟨Z2978,Z6860,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),Z4284,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,Z5538,Z1452,Z1452⟩,⟨(R Z2374 u38 38),(R Z6408 u94 94),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3215,(R Z7031 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1754,(R (R Z5719 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u113 Z2573 113),(R Z6583 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R Z7338 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u91 Z960 91),Z5087,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z1923,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1923,Z1923⟩,⟨(R Z2804 u102 102),Z6736,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3651,(R (R Z7638 u94 94) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R Z7833 u108 108),(R u1 Z92 1)⟩,⟨(R u91 Z1264 91),Z5379,(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨Z2243,Z6124,Z2243,Z2243⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6891 u70 70),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z406,(R (R Z4387 u38 38) u102 102),Z406,Z406⟩,⟨Z1504,(R Z5559 u106 106),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6460,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7102 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4732 u124 124),Z704,Z704⟩,⟨Z1796,(R (R Z5753 u38 38) u102 102),Z1796,Z1796⟩,⟨Z2645,Z6619,Z2645,Z2645⟩,⟨Z3458,(R Z7390 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z1048 u17 17),Z5135,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 Z2064 104),(R Z5847 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2852 127),Z6777,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,(R Z7673 u108 108),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4020,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u18 Z1306 18),Z5404,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2295,Z6163,Z2295,Z2295⟩,⟨Z3094,(R Z6944 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R Z481 u12 12),Z4504,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1520,Z5658,Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R Z6504 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z7125 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4822,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1827,(R Z5773 u106 106),Z1827,Z1827⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6679 u108 108),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3525,Z7444,Z3525,Z3525⟩⟩,⟨⟨(R u18 Z1083 18),(R Z5155 u124 124),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2087,(R Z5988 u94 94),Z2087,Z2087⟩,⟨(R u104 Z2897 104),Z6819,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3742,(R (R Z7700 u94 94) u108 108),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,Z7738,(R u65 Z24 65)⟩,⟨(R u88 Z1162 88),(R (R Z5318 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,(R Z6032 u70 70),Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R Z6843 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4180,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R (R Z5479 u38 38) u102 102) u124 124),(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R u91 (R Z1392 u75 75) 91) u95 95)⟩,⟨Z2352,Z6311,Z2352,Z2352⟩,⟨Z3196,(R Z6999 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u76 (R Z612 u75 75) 76),(R (R Z4592 u38 38) u102 102),(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),Z6555,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,Z7167,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4885 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1886,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1886,Z1886⟩,⟨(R Z2777 u38 38),(R Z6719 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3619,(R Z7592 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3858,Z7767,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1228 88),Z5362,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2159,(R (R Z6084 u70 70) u108 108),Z2159,Z2159⟩,⟨Z2986,(R Z6874 u108 108),Z2986,Z2986⟩⟩,⟨⟨Z349,Z4294,Z349,Z349⟩,⟨Z1490,(R Z5544 u106 106),Z1490,Z1490⟩,⟨Z2390,Z6420,Z2390,Z2390⟩,⟨(R Z3225 u94 94),Z7055,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4636,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5723 u38 38) u102 102) u124 124),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2597 49),Z6591,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R Z7345 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z5104,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z2001 u40 40),(R Z5819 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2811 63),Z6744,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3663,(R Z7642 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,Z7839,(R u65 Z115 65)⟩,⟨Z1286,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1286,Z1286⟩,⟨Z2248,Z6135,Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z6917 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4408,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1508,(R Z5567 u106 106),Z1508,Z1508⟩,⟨(R Z2475 u40 40),(R Z6473 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3247 63),Z7108,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4759 u38 38) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1808,(R (R Z5757 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2664,Z6628,Z2664,Z2664⟩,⟨Z3489,Z7396,Z3489,Z3489⟩⟩,⟨⟨Z1057,(R (R Z5139 u38 38) u102 102),Z1057,Z1057⟩,⟨(R u104 Z2074 104),(R (R Z5852 u106 106) u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2870,Z6783,Z2870,Z2870⟩,⟨Z3718,(R Z7680 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4040,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1317,Z5414,Z1317,Z1317⟩,⟨Z2327,Z6248,Z2327,Z2327⟩,⟨(R u63 Z3125 63),(R Z6972 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4519 u38 38) u102 102),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5662,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6519 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7131,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4848,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,Z5778,Z1834,Z1834⟩,⟨(R u49 Z2719 49),(R Z6685 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,Z7458,Z3542,Z3542⟩⟩,⟨⟨(R u18 Z1093 18),(R (R Z5159 u38 38) u102 102),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2104,Z5996,Z2104,Z2104⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6824 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3756,(R (R Z7718 u94 94) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,Z7745,(R u65 Z28 65)⟩,⟨Z1171,(R (R Z5331 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2146,(R Z6055 u70 70),Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z6848,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4266,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1407,(R (R Z5523 u38 38) u102 102),Z1407,Z1407⟩,⟨Z2360,(R Z6331 u108 108),Z2360,Z2360⟩,⟨Z3200,(R Z7007 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u108 108),(R (R Z4600 u38 38) u102 102),(R (R u76 (R Z616 u75 75) 76) u108 108),(R (R u76 (R Z616 u75 75) 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5708 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6563,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3325,(R Z7296 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5076,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),(R (R (R Z5805 u38 38) u102 102) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2788,(R Z6723 u70 70),Z2788,Z2788⟩,⟨Z3635,(R Z7624 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3862,(R Z7788 u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5368,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2210,(R Z6092 u70 70),Z2210,Z2210⟩,⟨Z2991,Z6878,Z2991,Z2991⟩⟩,⟨⟨(R Z375 u40 40),(R Z4308 u124 124),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5550,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2398 u102 102),Z6436,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3229 u94 94),(R Z7063 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z671,Z4684,Z671,Z671⟩,⟨Z1782,(R Z5734 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2622 113),Z6599,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,(R Z7351 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u20 (R u18 Z984 18) 20),Z5111,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u104 Z2007 104),Z5836,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),Z6764,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3670,(R Z7647 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R Z7846 u108 108),(R u65 Z127 65)⟩,⟨(R u18 Z1296 18),(R (R Z5387 u38 38) u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2256,Z6147,Z2256,Z2256⟩,⟨(R u127 (R u91 Z3063 91) 127),(R Z6930 u70 70),(R u127 (R u91 Z3063 91) 127),(R u127 (R u91 Z3063 91) 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4470,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1512,Z5573,Z1512,Z1512⟩,⟨(R u104 Z2494 104),Z6484,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3251 127),Z7116,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4785,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1814,(R Z5761 u106 106),Z1814,Z1814⟩,⟨Z2668,Z6663,Z2668,Z2668⟩,⟨Z3496,(R Z7429 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z1070,Z5144,Z1070,Z1070⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5955 u70 70),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6790,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3727,Z7685,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5421,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2331,Z6260,Z2331,Z2331⟩,⟨(R u63 Z3140 63),(R Z6979 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4538,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1627 u24 24),(R (R Z5672 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6527 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z7136,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1845 104),Z5785,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2733 113),Z6692,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,Z7486,Z3560,Z3560⟩⟩,⟨⟨(R Z1100 u24 24),(R (R (R Z5163 u38 38) u102 102) u124 124),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2109,Z6008,Z2109,Z2109⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6828,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3761,(R Z7722 u94 94),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32065 ok32065)
