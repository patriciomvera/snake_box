import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s32182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 8560181053094384680996) (lf 57349)) (node (lf 1417261) (lf 7822239221555506102288) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 7822284280641524072506) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 1004410481660166204) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 774711505823563816) (lf 936859778536783928) (lf 13624500363)) (node (lf 16308986035) (lf 8264925057125391384604) (lf 16308986035) (lf 16308986035)) (node (lf 1810525) (lf 9298167936022699835476) (lf 1810525) (lf 1810525)) (node (lf 16980549821) (lf 1044957723055947856) (lf 16980549821) (lf 16980549821))) (node (node (lf 10182981046450943836164) (lf 954870335600754742) (lf 1044946171204354122) (lf 10182981046450943836164)) (node (lf 35738221912093) (lf 9297978760649094119464) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 1044940126306500620) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 7305757406889440149516) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 117658683834454) (lf 1400995) (lf 1400995)) (node (lf 118211393151111) (lf 954857686519414828) (lf 118211393151111) (lf 118211393151111)) (node (lf 2056427) (lf 1044940127917113380) (lf 2056427) (lf 2056427)) (node (lf 3260747) (lf 891820483057057812) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 878294295977984016) (lf 891803990382542886) (lf 1335435)) (node (lf 103915460010125) (lf 8043708236831480463376) (lf 103915460010125) (lf 103915460010125)) (node (lf 102158438020455122562727954) (lf 8265069192104676802624) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077753) (lf 936856487451033668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 95117487743109) (lf 1008913530189774888) (lf 8117450201319434911804) (lf 95117487743109)) (node (lf 31339772796967) (lf 8043708243428550230044) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853205) (lf 1135026961187209306) (lf 14832853205) (lf 14832853205)) (node (lf 2105591) (lf 1044957723861254236) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 14698111115) (lf 14698111115)) (node (lf 12953559213) (lf 9150512894450206359592) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 122608163454996) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 1044912086343893004) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120685952419553314) (lf 136350381572208) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12175328519692063694914) (lf 7084369475098456277038) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 1004417077253636134) (lf 7584210991) (lf 7584210991)) (node (lf 3424599) (lf 1044946171204288532) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 963877532305375248) (lf 7305757423382114566186) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 981863891120898064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 981890279399964736) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 936857586962661446) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 963877534184423468) (lf 8117459212916736180292) (lf 9731956871)) (node (lf 66524279136297) (lf 9150593952646429409308) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 1004392886252634124) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 76971317035020) (lf 8658067577) (lf 8658067577))) (node (node (lf 120958896808090) (lf 107215269527616) (lf 120958896808090) (lf 120958896808090)) (node (lf 1581247) (lf 1116985074618597416) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 120952655151124) (lf 15638257831) (lf 15638257831)) (node (lf 3326259) (lf 1098968476816801812) (lf 3326259) (lf 3326259))) (node (node (lf 1384489) (lf 6715371526736136437776) (lf 1384489) (lf 1384489)) (node (lf 1663117) (lf 954858786031042606) (lf 1663117) (lf 1663117)) (node (lf 7986896947) (lf 105014769631274) (lf 7986896947) (lf 7986896947)) (node (lf 3473761) (lf 765702100364902436) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11342585989) (lf 878304192388087836) (lf 882808885621522488) (lf 11342585989)) (node (lf 7583670289) (lf 9150341751067296202780) (lf 7583670289) (lf 7583670289)) (node (lf 2040023) (lf 9298122896727891165262) (lf 2040023) (lf 2040023)) (node (lf 14020102025499227619388) (lf 990902981514461258) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14026940557) (lf 927848737299611694) (lf 9003056050843736145988) (lf 14026940557)) (node (lf 103916399583387) (lf 9297933724652820332584) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564942032) (lf 882782499154460684) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157563659344150720) (lf 7674593209172499939340) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1826971) (lf 1135020368882270286) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 7822257251347178405932) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 882810541331480612) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522881) (lf 107756703383572) (lf 3522881) (lf 3522881))) (node (node (lf 1400875) (lf 7895981161854204739600) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 927841586313281590) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724918087124272316500) (lf 105015977410616) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3506545) (lf 7453331372673524531236) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3506557) (lf 936838887950123044) (lf 155659)) (node (lf 33538124898341) (lf 837748703044780048) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223377) (lf 9150449853951027707962) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 936853738470637628) (lf 16712130791) (lf 16712130791))) (node (node (lf 24740957921293) (lf 819747502097350696) (lf 990906273405468728) (lf 24740957921293)) (node (lf 133603213598867) (lf 9150404801462079504412) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605909) (lf 8265123247394833252438) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 1099000918584492112) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 1008913531129298998) (lf 9003056054142271029322) (lf 5838921751)) (node (lf 11658630518499585654812) (lf 9150422822457658785832) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1990851) (lf 1098955282677751820) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 7674728317161321299980) (lf 3326229) (lf 3326229))) (node (node (lf 10773348923201055662114) (lf 1008926174237950042) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1035945575395639430) (lf 8265105209906579554348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 1099000915631702052) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 990899676335603732) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1089541) (lf 878297594512916496) (lf 8560136018197622521894) (lf 1089541)) (node (lf 846771849111306380) (lf 9298086833846011674640) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327672045651) (lf 7896161332227578953792) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259417144) (lf 107758515535940) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537246853) (lf 1116999921246863400) (lf 8117459208518689669180) (lf 10537246853)) (node (lf 65424633258007) (lf 8043735265026314502172) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053766813) (lf 9298276029010826690656) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 1099000919389798492) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 1116999922454822970) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472877) (lf 8265096200508301541416) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876165) (lf 122608834625556) (lf 1876165) (lf 1876165)) (node (lf 3227943) (lf 9003056020057410568204) (lf 3227943) (lf 3227943))) (node (node (lf 96218610196615) (lf 1135043458626453624) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 7084387489496965791790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 1044940128051331110) (lf 16040943791) (lf 16040943791)) (node (lf 3359067) (lf 1044949469739221012) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4765048839) (lf 1008913528579162128) (lf 882798990956462122) (lf 4765048839)) (node (lf 7583686701) (lf 1116971880479064080) (lf 7583686701) (lf 7583686701)) (node (lf 65426780905495) (lf 1116998268758130752) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599003) (lf 122608834723910) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 94565516541987) (lf 909834882371895364) (lf 13892706443)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 860280996711710732) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 6272631652368769122316) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 954876381639639118) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 6862972516317008347180) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 127558314950676) (lf 16577781927) (lf 16577781927)) (node (lf 3211577) (lf 909818389160312852) (lf 3211577) (lf 3211577))) (node (node (lf 3825541159) (lf 7822176171160722800656) (lf 3825541159) (lf 3825541159)) (node (lf 14832771213) (lf 1116988373153480750) (lf 14832771213) (lf 14832771213)) (node (lf 16846332147) (lf 1044928579018416170) (lf 16846332147) (lf 16846332147)) (node (lf 3162467) (lf 7453250307880231714852) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1138699) (lf 954852741669879836) (lf 909834881834975288) (lf 1138699)) (node (lf 7583834129) (lf 6862963500321660567580) (lf 7583834129) (lf 7583834129)) (node (lf 2040033) (lf 9298167932724164952142) (lf 2040033) (lf 2040033)) (node (lf 14020102025498824769596) (lf 1044946171204460618) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3422724115) (lf 1008913530592428078) (lf 8560226107782356140102) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 7600842277067709333544) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 1004411577950584844) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 7305676342096147333132) (lf 3260675) (lf 3260675))) (node (node (lf 2214830097) (lf 1008922875703066708) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 7896071249239915102252) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 1004411579561197604) (lf 128108541542568) (lf 128108541542568)) (node (lf 3293509) (lf 5503385620) (lf 3293509) (lf 3293509))) (node (node (lf 90068884532266470469812234) (lf 9297933711458680799248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 9150539923744552026166) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114419) (lf 122608834625592) (lf 16712114419) (lf 16712114419)) (node (lf 3309941) (lf 8560136017098110894116) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 990882084149674020) (lf 1138821)) (node (lf 3020201997) (lf 7896071233846752313360) (lf 3020201997) (lf 3020201997)) (node (lf 14027448465) (lf 8043744288718243676218) (lf 14027448465) (lf 14027448465)) (node (lf 16577880247) (lf 1004423675799896124) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652997286160605194) (lf 878307491728326696) (lf 127550328815672) (lf 9887652997286160605194)) (node (lf 16443138213) (lf 7600923335263932383260) (lf 16443138213) (lf 16443138213)) (node (lf 53332555767837) (lf 1008923971792142422) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007735) (lf 127556167467090) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 1135014320695902262) (lf 8560280156475442823248) (lf 6107389979)) (node (lf 106115557187741) (lf 7896071247040891846696) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 105014500835348) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 909804096046317580) (lf 3359007) (lf 3359007))) (node (node (lf 11611218085) (lf 1117012567442522202) (lf 11611218085) (lf 11611218085)) (node (lf 7047094343) (lf 9150566939844758159404) (lf 7047094343) (lf 7047094343)) (node (lf 1925293) (lf 105014500982822) (lf 1925293) (lf 1925293)) (node (lf 3162451) (lf 936857579513495572) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 878304191582781456) (lf 9002893904764476096550) (lf 2483200005)) (node (lf 7449468967) (lf 954842293356625936) (lf 7449468967) (lf 7449468967)) (node (lf 64327135158293) (lf 9150539929242110165056) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130793) (lf 1004423676336767044) (lf 16712130793) (lf 16712130793))) (node (node (lf 1171471) (lf 878297596391964716) (lf 936852082089656380) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 8043744272225569259548) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103322218653) (lf 12818571320) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 738667307118788620) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 927848738507571264) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 8265105207707556298792) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 114354578513940) (lf 15369543845) (lf 15369543845)) (node (lf 3195179) (lf 846766893925957652) (lf 3195179) (lf 3195179))) (node (node (lf 100617059360903) (lf 6862891436130552741904) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698504331) (lf 7822284274044454305838) (lf 14698504331) (lf 14698504331)) (node (lf 1076488969238724782) (lf 105014769418282) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3178845) (lf 134148203888660) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1630343) (lf 1134996725959720976) (lf 8560226092389193351210) (lf 1630343)) (node (lf 4362461201) (lf 6420223628153316507676) (lf 4362461201) (lf 4362461201)) (node (lf 12618104422856248573974) (lf 8043735292514105196622) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 1044943972181205062) (lf 16846250203) (lf 16846250203))) (node (node (lf 7600842263877932630150) (lf 1116987276527599660) (lf 8117504248913009967172) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 7084324435803647606824) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695248) (lf 1004400582834143244) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657969217) (lf 7305649320498383061004) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 981897979403911246) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 783720900679024684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161895) (lf 860278799299035172) (lf 7584161895) (lf 7584161895)) (node (lf 3522875) (lf 93462246801428) (lf 3522875) (lf 3522875))) (node (node (lf 7046766629) (lf 9150341744470226436112) (lf 7046766629) (lf 7046766629)) (node (lf 1613965) (lf 837769593765707830) (lf 1613965) (lf 1613965)) (node (lf 1126035163149394098) (lf 1004406082942500914) (lf 1126035163149394098) (lf 1126035163149394098)) (node (lf 3211625) (lf 882795691481956388) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033517067) (lf 981870486713819164) (lf 1044942872669356088) (lf 5033517067)) (node (lf 1466419) (lf 7895981168451274506268) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 8043744303011894837332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 114362027753552) (lf 16980599005) (lf 16980599005))) (node (node (lf 5570453523) (lf 1135014320159031342) (lf 1098987168514850886) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 9150368779262130241576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 936853735249412108) (lf 1892581) (lf 1892581)) (node (lf 3457287) (lf 9002776796880513089548) (lf 3457287) (lf 3457287))) (node (node (lf 6509830161) (lf 116555749425219) (lf 6509830161) (lf 6509830161)) (node (lf 14295801989) (lf 9298023798844391161900) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 936853736860024868) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 882808885621522452) (lf 3293511) (lf 3293511))) (node (node (lf 102815948431499) (lf 7822203192758487072784) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 963870383332311094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980582645) (lf 12818464824) (lf 16980582645) (lf 16980582645)) (node (lf 3408249) (lf 882795692421578788) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 9003001990056021557284) (lf 1204359)) (node (lf 11611234469) (lf 9150449830861283524624) (lf 11611234469) (lf 11611234469)) (node (lf 50033618231379) (lf 1135009369001164858) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 891820484734795844) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731940491) (lf 954855485616971816) (lf 1099005860212703288) (lf 9731940491)) (node (lf 16376103090) (lf 864776897878818844) (lf 16376103090) (lf 16376103090)) (node (lf 12839366271999406669852) (lf 1008926170815397978) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974943) (lf 134148203995218) (lf 974943) (lf 974943))) (node (node (lf 14698127515) (lf 954865386523361338) (lf 1098999263142838354) (lf 14698127515)) (node (lf 16980091067) (lf 9298023796645367906344) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 105015306240020) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 8117504218126684389388) (lf 3178789) (lf 3178789))) (node (node (lf 15369347237) (lf 1117015863829921888) (lf 15369347237) (lf 15369347237)) (node (lf 180326886932550) (lf 9298167914032467279916) (lf 180326886932550) (lf 180326886932550)) (node (lf 2072749) (lf 1004410480183771174) (lf 2072749) (lf 2072749)) (node (lf 3293523) (lf 1098987168514752532) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1351813) (lf 927848735286345744) (lf 1098969576328806438) (lf 1351813)) (node (lf 855780147877691534) (lf 8265105194513416765456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 963875880890449984) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018089) (lf 1098986074036666436) (lf 17249018089) (lf 17249018089))) (node (node (lf 5301723147) (lf 878307491996762156) (lf 1098981670956711996) (lf 5301723147)) (node (lf 135252682399910) (lf 981870488190664732) (lf 135252682399910) (lf 135252682399910)) (node (lf 16980353181) (lf 76972189450252) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 882782497342128140) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186381) (lf 981891934036115520) (lf 103914386186381) (lf 103914386186381)) (node (lf 532543) (lf 981877085260431400) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 12818464788) (lf 6912794663) (lf 6912794663)) (node (lf 3244337) (lf 936838887815544852) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707362447522) (lf 702640714223419408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712331) (lf 864786793483468846) (lf 1712331) (lf 1712331)) (node (lf 1990771) (lf 891817740988891178) (lf 1990771) (lf 1990771)) (node (lf 3318163) (lf 747687701855387684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187975) (lf 878297595318222876) (lf 8560172053591711318066) (lf 1187975)) (node (lf 3020234769) (lf 7822176177757792567324) (lf 3020234769) (lf 3020234769)) (node (lf 16711868629) (lf 8043744299713359953998) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 936859785985917002) (lf 2072701) (lf 2072701))) (node (node (lf 5435957261) (lf 878301994572759086) (lf 1044942872669470788) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 8043555127638289121320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450596896) (lf 860290892316508172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050817) (lf 8117306059743079727116) (lf 17249050817) (lf 17249050817))) (node (node (lf 778255) (lf 113260637323342) (lf 778255) (lf 778255)) (node (lf 1597507) (lf 7600878308063751618604) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 1004400584444756004) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 97860293378068) (lf 3375425) (lf 3375425))) (node (node (lf 128104447402149) (lf 6862963493724590800912) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523139655) (lf 9150449851752004452406) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867109) (lf 990896933328093234) (lf 68727597867109) (lf 68727597867109)) (node (lf 3375473) (lf 990882084149461028) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11476787339) (lf 107212853608476) (lf 108857154650168) (lf 11476787339)) (node (lf 12550856883) (lf 9150359765465805717532) (lf 12550856883) (lf 12550856883)) (node (lf 999920078253801626) (lf 981901274516242516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 141304224719037) (lf 990906273606893648) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1243008891726479364) (lf 878307492667850806) (lf 936859778671050826) (lf 1243008891726479364)) (node (lf 68723839311931) (lf 7822239234749645635624) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 76972189958156) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 76971317329932) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 981902377450422358) (lf 352291) (lf 352291)) (node (lf 6912860231) (lf 9150512896649229615148) (lf 6912860231) (lf 6912860231)) (node (lf 8255266859) (lf 90166329491492) (lf 8255266859) (lf 8255266859)) (node (lf 3457353) (lf 103359596429332) (lf 3457353) (lf 3457353))) (node (node (lf 8633913991695816810658) (lf 783705507516235792) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 134153237332024) (lf 16443547861) (lf 16443547861)) (node (lf 3539321) (lf 7453376408669798318116) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 9002902910864219226148) (lf 90117)) (node (lf 3020251173) (lf 819734304535265296) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412305) (lf 7896071256936496496698) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 1004411581171810364) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 878296496611885096) (lf 990902974870536248) (lf 1155085)) (node (lf 16308920467) (lf 783712104586002460) (lf 16308920467) (lf 16308920467)) (node (lf 53332555817045) (lf 1117009263874408532) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 1098992666072973375) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1243039678521843716) (lf 963877534855512118) (lf 1098989367538106442) (lf 1243039678521843716)) (node (lf 68723839311917) (lf 7084387486198430908456) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 1044912086343999500) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 7674692288364302270476) (lf 3227925) (lf 3227925))) (node (node (lf 1466531) (lf 117660831318102) (lf 1466531) (lf 1466531)) (node (lf 1035945575865442498) (lf 9150539918246993887276) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925323) (lf 1044925280483532836) (lf 1925323) (lf 1925323)) (node (lf 3293515) (lf 909834881834975252) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 774708755769425936) (lf 936839987327336486) (lf 1597579)) (node (lf 12684992677) (lf 8265069165716397735952) (lf 12684992677) (lf 12684992677)) (node (lf 102158438020456222074355730) (lf 927847083871420480) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515496) (lf 936856481008582724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 95118293082253) (lf 92369916395560) (lf 8560172059089269456956) (lf 95118293082253)) (node (lf 31339772796951) (lf 8265069172313467502620) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733455517) (lf 9298276025712291807322) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105583) (lf 1098999263142838335) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 1008913531397734458) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 9298086847040151207976) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 107764957872148) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 1098955282677645324) (lf 3326245) (lf 3326245))) (node (node (lf 88859811084653856798556166) (lf 136352529055856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 7822239238048180518958) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 105014501195814) (lf 7449960527) (lf 7449960527)) (node (lf 3473751) (lf 1098989367538040852) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1105927) (lf 981874338628845584) (lf 7674692304856976687146) (lf 1105927)) (node (lf 3154485289) (lf 1008885488885170192) (lf 3154485289) (lf 3154485289)) (node (lf 134155184283844) (lf 1008911877164236864) (lf 134155184283844) (lf 134155184283844)) (node (lf 8255135803) (lf 936857580520210502) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 981891932693938220) (lf 8560181070686570725444) (lf 11745239183)) (node (lf 66524816023593) (lf 9298167905236374257692) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 860278797688422412) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 990868890009632780) (lf 8658067569) (lf 8658067569))) (node (node (lf 990895282651873420) (lf 1116999922857476160) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564859) (lf 1134999473396514856) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 122610311200788) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 91263223513108) (lf 3359031) (lf 3359031))) (node (node (lf 2751782949) (lf 6862945479326081286160) (lf 2751782949) (lf 2751782949)) (node (lf 1712325) (lf 8265105211006091182126) (lf 1712325) (lf 1712325)) (node (lf 8255332403) (lf 990896932791222314) (lf 8255332403) (lf 8255332403)) (node (lf 3490145) (lf 6936741473815424745508) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384581) (lf 878307490923020316) (lf 990895278289027128) (lf 1384581)) (node (lf 4362412049) (lf 9297915703657241051164) (lf 4362412049) (lf 4362412049)) (node (lf 16711950549) (lf 8265123242996786741326) (lf 16711950549) (lf 16711950549)) (node (lf 114852675792889672658288700) (lf 990902975072010314) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114358941237388) (lf 954870335063883822) (lf 909835981883523142) (lf 114358941237388)) (node (lf 102816351084699) (lf 6715398561528040243240) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 1004410478438940684) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 765688906225369100) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 963886879429279828) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 837764096207568940) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 882795693293994020) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 108856349229076) (lf 3547567) (lf 3547567))) (node (node (lf 32438747504683) (lf 8264916043329066860560) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300615) (lf 8043735279319965663286) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936101522781798484) (lf 107764957872184) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3178869) (lf 7674692301558441803812) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 8117504231320823922724) (lf 286739)) (node (lf 24741897609229) (lf 9297996761853464100880) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 8265069188806141919290) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 936852082962071612) (lf 16712130775) (lf 16712130775))) (node (node (lf 80999653353768227677749252) (lf 878301994170105896) (lf 1044949469739221048) (lf 80999653353768227677749252)) (node (lf 8929061901273685835922) (lf 8264979100320919928860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 981902374027870294) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 120959097602130) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 100066497790006) (lf 990906273405485136) (lf 1269787)) (node (lf 11658900736126696652828) (lf 9297996775047603634216) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1990819) (lf 1099000914021089292) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 882782498282045452) (lf 3391773) (lf 3391773))) (node (node (lf 88255274378863047984037892) (lf 1008926176385433690) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 963864885774172204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 860280998456541222) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 1044942872669356052) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1409392645) (lf 819744752043212816) (lf 7674728331454972461094) (lf 1409392645)) (node (lf 1433647) (lf 7896161305839299887120) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 8043735284817523802176) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710125199416) (lf 122608700506180) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11610988677) (lf 1134999473395925027) (lf 8560181066288524214332) (lf 11610988677)) (node (lf 93696104730989123407855654) (lf 8265096193911231774748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305045) (lf 1135043453861691504) (lf 15101305045) (lf 15101305045)) (node (lf 2056431) (lf 1099005865245966440) (lf 2056431) (lf 2056431))) (node (node (lf 18143888187405) (lf 1135009371618508858) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472861) (lf 954855487496159272) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876133) (lf 111055640977428) (lf 1876133) (lf 1876133)) (node (lf 3309863) (lf 747687700647411732) (lf 3309863) (lf 3309863))) (node (node (lf 127005338443943) (lf 6198808649475800924176) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698537163) (lf 8264979110216524578862) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 1098983323579875366) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 1098992666072973332) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9666409167489918418951) (lf 89619862257680) (lf 9002893906963499352106) (lf 9666409167489918418951)) (node (lf 4362461225) (lf 1134986279256981520) (lf 4362461225) (lf 4362461225)) (node (lf 12618104422856248672326) (lf 1135012667536048192) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980598971) (lf 990900782491205702) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 94568939651116) (lf 8117477227315245695044) (lf 11745222791)) (node (lf 33539064487979) (lf 6420241649148895789096) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 765688908842614796) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 738667308461096972) (lf 8658034785) (lf 8658034785))) (node (node (lf 270351) (lf 954876383787122766) (lf 270351) (lf 270351)) (node (lf 4362575929) (lf 7084333445201925619756) (lf 4362575929) (lf 4362575929)) (node (lf 15503777959) (lf 134153237331988) (lf 15503777959) (lf 15503777959)) (node (lf 3277113) (lf 936839987327189012) (lf 3277113) (lf 3277113))) (node (node (lf 7046766631) (lf 7895963147455695224848) (lf 7046766631) (lf 7046766631)) (node (lf 1712269) (lf 1135002771931398190) (lf 1712269) (lf 1712269)) (node (lf 16443662515) (lf 1098983323848310826) (lf 16443662515) (lf 16443662515)) (node (lf 3195235) (lf 7674611236765148987428) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1006739467) (lf 954870333855924252) (lf 936856480001851448) (lf 1006739467)) (node (lf 11215908652483279650832) (lf 7084324429206577840156) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 136354475983060) (lf 1117005965339525198) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980599029) (lf 1044957722653294666) (lf 16980599029) (lf 16980599029))) (node (node (lf 5570207763) (lf 95668451278894) (lf 9002947965552190685254) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 7822203205952626606120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 909832137485139980) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 7674611223571009454092) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 1008922877850550356) (lf 4362346525) (lf 4362346525)) (node (lf 6778691653) (lf 8265006130714777223212) (lf 6778691653) (lf 6778691653)) (node (lf 1117020816129425576) (lf 909832139095752740) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342661) (lf 120952453529620) (lf 3342661) (lf 3342661))) (node (node (lf 102816082665643) (lf 6715398548333900709904) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 9298113876334496874550) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 111057050353720) (lf 16980549875) (lf 16980549875)) (node (lf 3342709) (lf 9002857874867945439268) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1044925280483426340) (lf 1204357)) (node (lf 4094009357) (lf 8043645186436697161744) (lf 4094009357) (lf 4094009357)) (node (lf 123709085573265) (lf 8265105217603160948794) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577781975) (lf 1044940129527726140) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997285959254020) (lf 927833893154439208) (lf 134148203888696) (lf 9887652997285959254020)) (node (lf 16443220133) (lf 7822284264148849655836) (lf 16443220133) (lf 16443220133)) (node (lf 68725987057693) (lf 9150593984532266614870) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 127550328922194) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 878307492936286266) (lf 9003002014245277368400) (lf 10537361555)) (node (lf 139101174472891) (lf 8265006128515753967656) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 91265840758804) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 8117477196528920117260) (lf 3473695) (lf 3473695))) (node (node (lf 11342749829) (lf 1135026965952036954) (lf 11342749829) (lf 11342749829)) (node (lf 7047094341) (lf 9298140892434703007788) (lf 7047094341) (lf 7047094341)) (node (lf 2072805) (lf 122606687027238) (lf 2072805) (lf 2072805)) (node (lf 3195219) (lf 108857154650132) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 8560181054193896308774) (lf 4630683653)) (node (lf 96218744414351) (lf 9150539902853831098384) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 9298113881832055013440) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283625) (lf 1044942878508122180) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1140973575) (lf 878301994438541356) (lf 8117504244514963456060) (lf 1140973575)) (node (lf 135801968418983) (lf 8265105201110486532124) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353237) (lf 122608834625599) (lf 16980353237) (lf 16980353237)) (node (lf 2023647) (lf 765688905285664780) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 954870336271843392) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 963862686750916648) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 114362027737108) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 882795691481792532) (lf 3309867) (lf 3309867))) (node (node (lf 127005875364007) (lf 7084252365015470014480) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 7896071250339426730030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211049) (lf 860290894329774122) (lf 7584211049) (lf 7584211049)) (node (lf 3244381) (lf 1044956066809085972) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11208351879) (lf 1135014318145765392) (lf 882803388063350834) (lf 11208351879)) (node (lf 7583834159) (lf 6715371533333206204444) (lf 7583834159) (lf 7583834159)) (node (lf 16577650887) (lf 8265096221399022469198) (lf 16577650887) (lf 16577650887)) (node (lf 16846250171) (lf 1044957722384859206) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 1116999921515298860) (lf 8560226106682844512324) (lf 1187857)) (node (lf 94902964506261946789871642) (lf 7600833269868454576168) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12986944728738600452128) (lf 105012756152332) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657838145) (lf 7453223273088327909388) (lf 8657838145) (lf 8657838145))) (node (node (lf 778267) (lf 981897981551394894) (lf 778267) (lf 778267)) (node (lf 12953567420) (lf 9150368781461153497132) (lf 12953567420) (lf 12953567420)) (node (lf 8121032807) (lf 1004393987374891044) (lf 8121032807) (lf 8121032807)) (node (lf 3277117) (lf 846770192460890132) (lf 3277117) (lf 3277117))) (node (node (lf 57728185999397) (lf 9297915697060171284496) (lf 57728185999397) (lf 57728185999397)) (node (lf 1810573) (lf 7822284278442500816950) (lf 1810573) (lf 1810573)) (node (lf 2007157) (lf 882810542271004722) (lf 2007157) (lf 2007157)) (node (lf 3260777) (lf 891802890870915108) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9597722763) (lf 981874339434151964) (lf 1098986069003108408) (lf 9597722763)) (node (lf 11289668611578869858322) (lf 8043555121041219354652) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357895706) (lf 8265105231896812109908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598973) (lf 114355585302608) (lf 16980598973) (lf 16980598973))) (node (node (lf 12013756563) (lf 837769597188259894) (lf 8560280150977884684358) (lf 12013756563)) (node (lf 1548349) (lf 9297942731852075089960) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 936825694683004940) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 846753699786588172) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 116561319690324) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 8043708252224643252268) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960523) (lf 936838888822538276) (lf 7449960523) (lf 7449960523)) (node (lf 3342663) (lf 891816085010481172) (lf 3342663) (lf 3342663))) (node (node (lf 129205167038635) (lf 7895990169053459496976) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297806) (lf 8265123229802647207990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114405) (lf 14965948472) (lf 16712114405) (lf 16712114405)) (node (lf 3424633) (lf 8117450188125295378468) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335431) (lf 107215269134371) (lf 9003056033251550101540) (lf 1335431)) (node (lf 103915460059277) (lf 9298023783451228373008) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020456222141603906) (lf 9298276008120105762874) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 1004411581708681284) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049483) (lf 954870334661230632) (lf 7305793462074738245692) (lf 95118293049483)) (node (lf 16376021156) (lf 9150449837458353291292) (lf 16376021156) (lf 16376021156)) (node (lf 15101305051) (lf 9150593986731289870426) (lf 15101305051) (lf 15101305051)) (node (lf 909407) (lf 134155384815698) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 954870335869190202) (lf 1099005860212703314) (lf 12550627475)) (node (lf 103916399599773) (lf 7822347321140702724136) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564517) (lf 12818251796) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8560226075896518934540) (lf 3195173) (lf 3195173))) (node (node (lf 8412490009117514285188) (lf 1117015865977405536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 180326886932548) (lf 1116987273641852972) (lf 180326886932548) (lf 180326886932548)) (node (lf 138554170441900) (lf 1004411579695415334) (lf 138554170441900) (lf 138554170441900)) (node (lf 3342675) (lf 936859778536783892) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1613957) (lf 954852740864573456) (lf 882798990016839722) (lf 1613957)) (node (lf 1071961176664260774) (lf 963849492611383312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832804037) (lf 9150548936441364922432) (lf 14832804037) (lf 14832804037)) (node (lf 1153058410315284712) (lf 1098986069003329604) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5301723143) (lf 927848737165393964) (lf 8560280145480326545468) (lf 5301723143)) (node (lf 1107989974220161190) (lf 9150566931048665137180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9298167940976811344028) (lf 122604941901836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1827007) (lf 891789696731086860) (lf 1827007) (lf 1827007))) (node (node (lf 121508719730829) (lf 1008911880586788928) (lf 121508719730829) (lf 121508719730829)) (node (lf 516155) (lf 1008898683024703528) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 6376013844) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 90165456699412) (lf 3162419) (lf 3162419))) (node (node (lf 8486285992611741450374) (lf 9297861653864642740240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663173) (lf 9150449847353957941294) (lf 1663173) (lf 1663173)) (node (lf 7852679251) (lf 1004411579963850794) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 6936723459416915230756) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342585991) (lf 819744752848519196) (lf 7674737345251296985138) (lf 11342585991)) (node (lf 7583670313) (lf 8043537106642709839900) (lf 7583670313) (lf 7583670313)) (node (lf 1761493) (lf 8265105228598277226574) (lf 1761493) (lf 1761493)) (node (lf 68727732084829) (lf 936859779543466058) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10035389081661512728588) (lf 878304193596047406) (lf 1098986069003223108) (lf 10035389081661512728588)) (node (lf 94905178124557991190806554) (lf 8264916056523206393896) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305041) (lf 846753702135431180) (lf 15101305041) (lf 15101305041)) (node (lf 17249018081) (lf 8560027917512914272268) (lf 17249018081) (lf 17249018081))) (node (node (lf 86441664369572614215221262) (lf 113262784806990) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 7822239236948668891180) (lf 565315) (lf 565315)) (node (lf 7584161833) (lf 105014366765092) (lf 7584161833) (lf 7584161833)) (node (lf 3408193) (lf 846774590507466772) (lf 3408193) (lf 3408193))) (node (node (lf 15637749927) (lf 7084324422609508073488) (lf 15637749927) (lf 15637749927)) (node (lf 61028197556295) (lf 9298023804341949300790) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 1044940128856637490) (lf 68727597867093) (lf 68727597867093)) (node (lf 3441009) (lf 1044925280483213348) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13624270987) (lf 1116999920441557020) (lf 990900775847247928) (lf 13624270987)) (node (lf 12282388627) (lf 9297933718055750565916) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967399051418) (lf 9298140914424935563348) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 17249050845) (lf 1004423677142073424) (lf 17249050845) (lf 17249050845))) (node (node (lf 10182981046450943836164) (lf 927841589735833654) (lf 8117504252211544850506) (lf 10182981046450943836164)) (node (lf 33539064438813) (lf 7896026211044618059816) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 122604942409740) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 990868890009927692) (lf 3326221) (lf 3326221))) (node (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 7896161321232462676012) (lf 5302181895) (lf 5302181895)) (node (lf 7181262891) (lf 122606553022500) (lf 7181262891) (lf 7181262891)) (node (lf 3490121) (lf 990895278289027092) (lf 3490121) (lf 3490121))) (node (node (lf 8633859947400709554314) (lf 9150368766067990708240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223439) (lf 1116992771199991862) (lf 6510223439) (lf 6510223439)) (node (lf 9298276040563618513108) (lf 134155384815672) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 7674755351953225105444) (lf 155653)) (node (lf 4094009387) (lf 9150404794865009737744) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434513) (lf 8265006138411358617658) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 909830485197799484) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 783718705078321192) (lf 1044946171204288568) (lf 15944059559947)) (node (lf 133603213631667) (lf 7084369465202851627036) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 1135023662652325972) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980353213) (lf 1098992671106433104) (lf 16980353213) (lf 16980353213))) (node (node (lf 3691175955) (lf 981884785264377910) (lf 8560280153176907939914) (lf 3691175955)) (node (lf 68723839311901) (lf 8264979106917989695528) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1044957718492545036) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 846753701263015948) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 9298113870836938735660) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925291) (lf 1098983323445657636) (lf 1925291) (lf 1925291)) (node (lf 3342667) (lf 936856480001851412) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 878296495001272336) (lf 1044926379994841126) (lf 1597587)) (node (lf 11611185293) (lf 927820695592353808) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 9150512907644345892928) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 1004417079266902084) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537279629) (lf 107213658914856) (lf 9002893916859104002108) (lf 10537279629)) (node (lf 30239992635415) (lf 927827292662120476) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 1117015860944175200) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 1098999268176199772) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 102265521045562) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 7896161319033439420456) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 107758515421204) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 8560280119092047478796) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120682653817520134) (lf 138549404860528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 819750797209681966) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 122606687240230) (lf 7449731119) (lf 7449731119)) (node (lf 3490135) (lf 114354712870932) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617368583) (lf 981891930814890000) (lf 8560136020396645777450) (lf 2617368583)) (node (lf 4362461229) (lf 9150593946049359642640) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 9150593972437638709312) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 1004417079401119814) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 1008900885470511148) (lf 9002902928456405270596) (lf 13892722831)) (node (lf 1405189058262908968) (lf 1116978477548830748) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 778319) (lf 747674510333100044) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 1044912086343385100) (lf 8658067553) (lf 8658067553))) (node (node (lf 120958896808076) (lf 1135012670153392192) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564855) (lf 9298275998224501112872) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 127556167467028) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 846767993437601812) (lf 3424567) (lf 3424567))) (node (node (lf 31338833174565) (lf 7084306408210998558736) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027366541) (lf 8265123225404600696878) (lf 14027366541) (lf 14027366541)) (node (lf 7718199347) (lf 1004423674591936554) (lf 7718199347) (lf 7718199347)) (node (lf 3514795) (lf 7231889378995314442276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 927831143905607708) (lf 1044938474622779448) (lf 1384593)) (node (lf 7583834153) (lf 6420241642551826022428) (lf 7583834153) (lf 7583834153)) (node (lf 1843413) (lf 1008919573745631310) (lf 1843413) (lf 1843413)) (node (lf 14020102025499227422780) (lf 1004423676739420234) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1204243) (lf 963877534318641198) (lf 9002920943954426413126) (lf 1204243)) (node (lf 138001260109995) (lf 6862972514117985091624) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 891817738975625228) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 6936741460621285212172) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 963886881576763476) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 7600923344060025405484) (lf 1630403) (lf 1630403)) (node (lf 136355080093924) (lf 1004410480049553444) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178821) (lf 111055640920084) (lf 3178821) (lf 3178821))) (node (node (lf 25841543503883) (lf 774698308261478416) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405666967751) (lf 8265096208204882935862) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724936103172250566740) (lf 107758515421240) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3195253) (lf 846766895402549284) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 8560226089090658467876) (lf 77978150488493595035746308)) (node (lf 33538124898317) (lf 7600923328666862616592) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 8265096210403906191418) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 122608163635260) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887580933094851559428) (lf 878304193193394216) (lf 1098992666072973368) (lf 9887580933094851559428)) (node (lf 12685041829) (lf 837755300114546716) (lf 12685041829) (lf 12685041829)) (node (lf 68725718605853) (lf 9150566962934502342742) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 120952655151186) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 107214598438966) (lf 1044949469739237456) (lf 3959660571)) (node (lf 12953559227) (lf 7600923341861002149928) (lf 12953559227) (lf 12953559227)) (node (lf 1597603) (lf 105014366601236) (lf 1597603) (lf 1597603)) (node (lf 3490077) (lf 8117450174931155845132) (lf 3490077) (lf 3490077))) (node (node (lf 10773348921001831055364) (lf 119857707090010) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436399685) (lf 8265123224305089069100) (lf 5436399685) (lf 5436399685)) (node (lf 2072811) (lf 860285396503117862) (lf 2072811) (lf 2072811)) (node (lf 3490127) (lf 1098986069003108372) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483134469) (lf 878301992559493136) (lf 882796791933206566) (lf 2483134469)) (node (lf 3154468903) (lf 8043735258429244735504) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158341) (lf 8265096213702441074752) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554793) (lf 990899682979577924) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11611119757) (lf 1134999473396146216) (lf 7674755365147364638780) (lf 11611119757)) (node (lf 93696104730989123407855638) (lf 954848890426392604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 122606687084582) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 1099005860212703327) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 1135014320964337722) (lf 33537050976269) (lf 33537050976269)) (node (lf 12684992669) (lf 9150539916047970631720) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 111057050353684) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 765702099425329172) (lf 3326247) (lf 3326247))) (node (node (lf 100616656707719) (lf 6346382602065745772560) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772278987) (lf 837765195719196718) (lf 15772278987) (lf 15772278987)) (node (lf 16040911023) (lf 1099000915765919782) (lf 16040911023) (lf 16040911023)) (node (lf 3490139) (lf 120952453742612) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1171591) (lf 107212048302096) (lf 7674737340853250474026) (lf 1171591)) (node (lf 3154452497) (lf 9298275985030361579536) (lf 3154452497) (lf 3154452497)) (node (lf 12617996332616565440534) (lf 9298276011418640646208) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315739) (lf 1004423676470984774) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 94565516730412) (lf 9002920942854914785348) (lf 13892706439)) (node (lf 67624059232307) (lf 6715389554328785485864) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 860285394758287372) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 6936714439023520940044) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 963883580894396494) (lf 778273) (lf 778273)) (node (lf 4362543137) (lf 7822203208151649861676) (lf 4362543137) (lf 4362543137)) (node (lf 9076870068535266164902) (lf 134148203995156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 91264968343572) (lf 3359035) (lf 3359035))) (node (node (lf 57728185999399) (lf 8264898028930557345808) (lf 57728185999399) (lf 57728185999399)) (node (lf 1810629) (lf 7084387493895012302902) (lf 1810629) (lf 1810629)) (node (lf 16577880243) (lf 1099000916034355242) (lf 16577880243) (lf 16577880243)) (node (lf 3309923) (lf 8560054952304818077732) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2885787659) (lf 963859940924637212) (lf 107757643006008) (lf 2885787659)) (node (lf 11216124835161132335144) (lf 7600833263271384809500) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1794139) (lf 1135020364117442638) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 1098989367538212938) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5570224147) (lf 107214061568046) (lf 990900775847346246) (lf 5570224147)) (node (lf 9224227824150620029082) (lf 8264925063722461151272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 909804096918732812) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 765688907970199564) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 116555749425187) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 864785693971841068) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355080093864) (lf 909817291058266148) (lf 136355080093864) (lf 136355080093864)) (node (lf 3162439) (lf 127550328602644) (lf 3162439) (lf 3162439))) (node (node (lf 96218878664843) (lf 6862972500923845558288) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532684431) (lf 8043744286519220420662) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662549) (lf 114355585286200) (lf 16443662549) (lf 16443662549)) (node (lf 3252619) (lf 7305793448880598712356) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1098968476817178660) (lf 1597573)) (node (lf 103915460059301) (lf 8265006115321614434320) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206673) (lf 9150566947541339553850) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 1098983325056270396) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997286160605188) (lf 927848736896958504) (lf 1044956066809086008) (lf 9887652997286160605188)) (node (lf 12617924772) (lf 7896071240443822080028) (lf 12617924772) (lf 12617924772)) (node (lf 68725718556701) (lf 9298167937122211463254) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 127558314950738) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 927843788759089210) (lf 9003056057440805912656) (lf 10537361547)) (node (lf 12685107373) (lf 864783494948585512) (lf 12685107373) (lf 12685107373)) (node (lf 7047258181) (lf 122606686879764) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 9002920912068589207564) (lf 3490079) (lf 3490079))) (node (node (lf 15369314469) (lf 123156241973344) (lf 15369314469) (lf 15369314469)) (node (lf 1477237857751449668) (lf 1008900882047959084) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16980418733) (lf 860290894061338662) (lf 16980418733) (lf 16980418733)) (node (lf 3227987) (lf 990900775847247892) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 8117504232420335550502) (lf 4630814725)) (node (lf 131403384971431) (lf 9298113855443775946768) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 8043744292016778559552) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018101) (lf 1044942872669577284) (lf 17249018101) (lf 17249018101))) (node (node (lf 3154255887) (lf 878304193461829676) (lf 8560226102284798001212) (lf 3154255887)) (node (lf 104465887019174) (lf 9298122869240100470812) (lf 104465887019174) (lf 104465887019174)) (node (lf 14832803997) (lf 127556167467103) (lf 14832803997) (lf 14832803997)) (node (lf 2023615) (lf 76969572204556) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 963875884313002048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9298023808194401632412) (lf 9298122875837170237480) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047274567) (lf 114355585286164) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 891802890870751252) (lf 3326251) (lf 3326251))) (node (node (lf 127005875298439) (lf 7822122127965194256400) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027415749) (lf 8043645202929371578414) (lf 14027415749) (lf 14027415749)) (node (lf 7584161873) (lf 882810541734133802) (lf 7584161873) (lf 7584161873)) (node (lf 3277149) (lf 1098999263142838292) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355835527) (lf 878294296783290396) (lf 7674692309255023198258) (lf 13355835527)) (node (lf 7583686673) (lf 6862945485923151052828) (lf 7583686673) (lf 7583686673)) (node (lf 135254830145734) (lf 954876378217087054) (lf 135254830145734) (lf 135254830145734)) (node (lf 16846119099) (lf 1098987168514957382) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140973581) (lf 1135001675037114412) (lf 9002947964452679057476) (lf 1140973581)) (node (lf 94905178124558541550665770) (lf 7822194198753371848744) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450695200) (lf 76972189745164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 7674584201973245181964) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 1008919577168183374) (lf 188431) (lf 188431)) (node (lf 140750441922748) (lf 9297942734051098345516) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274537) (lf 860280998322323492) (lf 7047274537) (lf 7047274537)) (node (lf 3326269) (lf 882798990016725012) (lf 3326269) (lf 3326269))) (node (node (lf 7046897705) (lf 6420241635954756255760) (lf 7046897705) (lf 7046897705)) (node (lf 990906280788394124) (lf 8265006136212335362102) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 68727597867123) (lf 1004411580500721714) (lf 68727597867123) (lf 68727597867123)) (node (lf 3457387) (lf 936838887815708708) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10403029131) (lf 981891931620196380) (lf 909835981346619448) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 8264916049926136627228) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139035) (lf 963886876006727764) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050869) (lf 122609505812560) (lf 17249050869) (lf 17249050869))) (node (node (lf 11946639507) (lf 878304194132918326) (lf 9003002008747719229510) (lf 11946639507)) (node (lf 35738222026797) (lf 6863008542915004121128) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 1004417075508805644) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 882782497342423052) (lf 3244301) (lf 3244301))) (node (node (lf 303139) (lf 1117009268907638868) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8265069181109560524844) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 1004417077119418404) (lf 7449960491) (lf 7449960491)) (node (lf 3375433) (lf 909830483788398612) (lf 3375433) (lf 3375433))) (node (node (lf 102816082649227) (lf 8043564121643404345360) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125265038) (lf 981884781841825846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549861) (lf 120959097602104) (lf 16980549861) (lf 16980549861)) (node (lf 3449251) (lf 8560172045895129923620) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 734172510832263184) (lf 846767993437749286) (lf 1597575)) (node (lf 12684992683) (lf 7822347307946563190800) (lf 12684992683) (lf 12684992683)) (node (lf 102157552558725185994768402) (lf 7822347334334842257472) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528440393785) (lf 909834889686761540) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537246859) (lf 963877533915988008) (lf 7674728343549600366652) (lf 10537246859)) (node (lf 16376103076) (lf 9298023790048298139676) (lf 16376103076) (lf 16376103076)) (node (lf 139103322218715) (lf 9298167939321234718810) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 1044956072647655516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 963877535123947578) (lf 9003056064037875679324) (lf 14698111123)) (node (lf 139100906021037) (lf 8265069178910537269288) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778560549) (lf 14965735444) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 9002947933666353479692) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1135001672419770412) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 936853736994242598) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 111056177938452) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 954870333050617872) (lf 936842186350592042) (lf 11074117765)) (node (lf 1071961176664260750) (lf 9150548910053085855760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482325) (lf 9298122889031309770816) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 1099000917779185732) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 954870334929666092) (lf 7674737355146901635140) (lf 5301985295)) (node (lf 35737953558569) (lf 9298140883638609985564) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 860277698176778252) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 909804095509004300) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103364630364300) (lf 1008913531800387648) (lf 103364630364300) (lf 103364630364300)) (node (lf 516151) (lf 9150593959243499175976) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 14965948436) (lf 16577798375) (lf 16577798375)) (node (lf 3195187) (lf 990882084149297172) (lf 3195187) (lf 3195187))) (node (node (lf 8486322021408760414342) (lf 6346436645261274316816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713357) (lf 9298023799943902789678) (lf 13624713357) (lf 13624713357)) (node (lf 7852679219) (lf 936853737262678058) (lf 7852679219) (lf 7852679219)) (node (lf 3408225) (lf 7674593222366639472676) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384583) (lf 878301993364799516) (lf 8117504239017405317170) (lf 1384583)) (node (lf 4362444817) (lf 8264898035527627112476) (lf 4362444817) (lf 4362444817)) (node (lf 16711950551) (lf 963883577471844430) (lf 16711950551) (lf 16711950551)) (node (lf 68727329235005) (lf 111057050419274) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956877) (lf 864786796906020910) (lf 8560280149878373056580) (lf 9731956877)) (node (lf 103916399648939) (lf 774711502401011752) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248821469) (lf 1004406080392364044) (lf 17248821469) (lf 17248821469)) (node (lf 17249018049) (lf 9002749775282748817420) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 1117005970372755534) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 8264961094718503436332) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 122606552809508) (lf 8121032745) (lf 8121032745)) (node (lf 3440961) (lf 1098976173398310932) (lf 3440961) (lf 3440961))) (node (node (lf 15637749925) (lf 7600833256674315042832) (lf 15637749925) (lf 15637749925)) (node (lf 100948774286038799349235726) (lf 7896134305132256542774) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724936103172250681444) (lf 1044932977064927282) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3457393) (lf 7231970443788607258660) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11476885643) (lf 1134996726765027356) (lf 1044943972181000248) (lf 11476885643)) (node (lf 16308953267) (lf 6862972507520915324956) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029609626) (lf 1008922872280514644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050813) (lf 1044949475577888848) (lf 17249050813) (lf 17249050813))) (node (node (lf 1243039678521843730) (lf 927848737836482614) (lf 9002947967751213940810) (lf 1243039678521843730)) (node (lf 68723570860077) (lf 8264961092519480180776) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 990868890211549196) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 1098955282677432332) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 1008923975214694486) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 8043735273822407524396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992209000575352874) (lf 990896932388569124) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3162443) (lf 1044938474622779412) (lf 3162443) (lf 3162443))) (node (node (lf 8633913990596238000266) (lf 9297942718657935556624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 1135007169977909302) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 882810542942093372) (lf 2023543) (lf 2023543)) (node (lf 3219847) (lf 891802891676336164) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 8560199067492894195748) (lf 286725)) (node (lf 3020251149) (lf 7084387473004291375120) (lf 3020251149) (lf 3020251149)) (node (lf 7584096337) (lf 864793390553235514) (lf 7584096337) (lf 7584096337)) (node (lf 16712130803) (lf 1004413780195098684) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559941) (lf 878297596123529256) (lf 114354712870968) (lf 15944059559941)) (node (lf 133602945163411) (lf 819740901605031964) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 9298276022413756923988) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 1098992666073096272) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3691175943) (lf 981891933365026870) (lf 9003002010946742485066) (lf 3691175943)) (node (lf 68723570745373) (lf 837761897184313384) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 1098983321835044876) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 8560136003903971360780) (lf 3293461) (lf 3293461))) (node (node (lf 10773096719422698307588) (lf 1135024766928781398) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177349128326) (lf 8043744281021662281772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 1098968476817285156) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 107757643005972) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 783715955024183312) (lf 7674692302657953431590) (lf 7158066364012550996100)) (node (lf 12684992653) (lf 9150512881256066826256) (lf 12684992653) (lf 12684992653)) (node (lf 51132995625029) (lf 9298086860234290741312) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872496543863466164280) (lf 107764957986884) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11611021453) (lf 1116985077504344104) (lf 7674737350748855124028) (lf 11611021453)) (node (lf 65424633258023) (lf 9150512887853136592924) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 1135030259722092640) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 1098999263142862940) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 107214866874426) (lf 1286173) (lf 1286173)) (node (lf 106115557073053) (lf 8043735271623384268840) (lf 106115557073053) (lf 106115557073053)) (node (lf 2007269) (lf 122608700391444) (lf 2007269) (lf 2007269)) (node (lf 3211559) (lf 9003001976861882023948) (lf 3211559) (lf 3211559))) (node (node (lf 100617059377319) (lf 138551552344176) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519691862294538) (lf 9150404811357684154414) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 990896932522786854) (lf 16040943823) (lf 16040943823)) (node (lf 3539287) (lf 990906273405468692) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617434119) (lf 1008895936393117712) (lf 7674728333653995716650) (lf 2617434119)) (node (lf 3154485265) (lf 9298167898639304491024) (lf 3154485265) (lf 3154485265)) (node (lf 65426781003847) (lf 9298167925027583557696) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 108864469614662) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 1008913530458210348) (lf 7674755369545411149892) (lf 11745222795)) (node (lf 1405189058732695592) (lf 1134992876326748188) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1843423) (lf 1004393985764278284) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 1098955282677137420) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 1135014321366990912) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 6715398563727063498796) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 127550328922132) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 882796790993436692) (lf 3506487) (lf 3506487))) (node (node (lf 57727112241189) (lf 7600815242275805528080) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810641) (lf 1008901981559586862) (lf 1810641) (lf 1810641)) (node (lf 16577896691) (lf 1044940128319766570) (lf 16577896691) (lf 16577896691)) (node (lf 3539297) (lf 7305676355290286866468) (lf 3539297) (lf 3539297)))) (node (node (node (lf 92368641507460) (lf 927848736091652124) (lf 891820483057057848) (lf 92368641507460)) (node (lf 7583637521) (lf 6715389547731715719196) (lf 7583637521) (lf 7583637521)) (node (lf 2040021) (lf 9150593980134220103758) (lf 2040021) (lf 2040021)) (node (lf 14020088513050675216444) (lf 1044946177043005514) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1543675923) (lf 981891932828155950) (lf 8117504250012521594950) (lf 1543675923)) (node (lf 138001260109979) (lf 7084333443002902364200) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 891789698409218060) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 7231889365801174908940) (lf 3219847) (lf 3219847))) (node (node (lf 122058542629006) (lf 981901280086278228) (lf 122058542629006) (lf 122058542629006)) (node (lf 1663171) (lf 7822284272944942678060) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 891817740586237988) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260741) (lf 114354578456596) (lf 3260741) (lf 3260741))) (node (node (lf 90068884478223274941366282) (lf 9150359758868735950864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858267791) (lf 954863184077553718) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028083) (lf 122608700391480) (lf 139104933028083) (lf 139104933028083)) (node (lf 3277173) (lf 8117414159328276348964) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 9002947946860493013028) (lf 1106053)) (node (lf 4094009381) (lf 7822284257551779889168) (lf 4094009381) (lf 4094009381)) (node (lf 15101206735) (lf 954865383100809274) (lf 15101206735) (lf 15101206735)) (node (lf 16577880279) (lf 990895278490615868) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652990688889487364) (lf 864783498371137576) (lf 120952453742648) (lf 9887652990688889487364)) (node (lf 16443220147) (lf 9150422815860589019164) (lf 16443220147) (lf 16443220147)) (node (lf 68725987057749) (lf 9298140915524447191126) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056863) (lf 122610311200850) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 1116999922186387510) (lf 1098992666072989776) (lf 6107144219)) (node (lf 106115557187757) (lf 7822284270745919422504) (lf 106115557187757) (lf 106115557187757)) (node (lf 8929278100447367282850) (lf 122606552645652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 7674737324360576057356) (lf 3522845) (lf 3522845))) (node (node (lf 10773348923200854310916) (lf 119859854573658) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047012421) (lf 981879284283686956) (lf 7047012421) (lf 7047012421)) (node (lf 16980467885) (lf 1004400584578973734) (lf 16980467885) (lf 16980467885)) (node (lf 3539279) (lf 909835981346619412) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630618117) (lf 837759150552727568) (lf 8560172046994641551398) (lf 4630618117)) (node (lf 3154436111) (lf 8265096187314162008080) (lf 3154436111) (lf 3154436111)) (node (lf 46734814781461) (lf 954868681635692608) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130805) (lf 990899676537126980) (lf 16712130805) (lf 16712130805))) (node (node (lf 6346382602072256233604) (lf 1135014319756378152) (lf 8560199080687033729084) (lf 6346382602072256233604)) (node (lf 93696104730989123407757334) (lf 9298113862040845713436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 105015306608690) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 1099005867393450088) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 927847087293972544) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091053) (lf 9298113868637915480104) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 122609103093780) (lf 16443547813) (lf 16443547813)) (node (lf 3162411) (lf 90163711868948) (lf 3162411) (lf 3162411))) (node (node (lf 127005875314855) (lf 6420169578360718196752) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197963) (lf 7600923345159537033262) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 860285396771553322) (lf 16040714415) (lf 16040714415)) (node (lf 3539291) (lf 127550328815636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1368199) (lf 1116999919636250640) (lf 8117504234619358806058) (lf 1368199)) (node (lf 7583686697) (lf 6346436651858344083484) (lf 7583686697) (lf 7583686697)) (node (lf 12618104422856248672278) (lf 7896161339924160348238) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 1044943978019749958) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892968591) (lf 107213927350316) (lf 936856480136167492) (lf 13892968591)) (node (lf 32439015923739) (lf 6862963506918730334248) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 801717705861644300) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 7231862344203410636812) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 8657575993) (lf 8264925065921484406828) (lf 8657575993) (lf 8657575993)) (node (lf 1908841) (lf 134155384815636) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 1098969576328445972) (lf 3440955) (lf 3440955))) (node (node (lf 3825541157) (lf 756683909751963664) (lf 3825541157) (lf 3825541157)) (node (lf 14832672909) (lf 7822257256844736544822) (lf 14832672909) (lf 14832672909)) (node (lf 16846315699) (lf 105015306289202) (lf 16846315699) (lf 16846315699)) (node (lf 3342691) (lf 9002776810074652622884) (lf 3342691) (lf 3342691)))) (node (node (node (lf 5033271307) (lf 963877533110681628) (lf 990899676335603768) (lf 5033271307)) (node (lf 11216124825265393434640) (lf 7822194192156302082076) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 51133398278219) (lf 9298276019115222040654) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 1099000918181838922) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5570256915) (lf 1116999921649516590) (lf 1044943972181098566) (lf 5570256915)) (node (lf 9224227824150619963546) (lf 783718701655769128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 1004413776973873164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8560054939110678544396) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 116559172206676) (lf 4362346513) (lf 4362346513)) (node (lf 15369674949) (lf 9150449846254446313516) (lf 15369674949) (lf 15369674949)) (node (lf 136355080077480) (lf 1004413778584485924) (lf 136355080077480) (lf 136355080077480)) (node (lf 3211591) (lf 134148203675668) (lf 3211591) (lf 3211591))) (node (node (lf 129204361732267) (lf 7084333429808762830864) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125297862) (lf 8265105215404137693238) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028069) (lf 122609505796152) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375481) (lf 7674728330355460833316) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 8560280132286187012132) (lf 1138823)) (node (lf 95119232770189) (lf 864770300809052176) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329751184) (lf 9298167921729048674362) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577650871) (lf 891820491177246788) (lf 16577650871) (lf 16577650871))) (node (node (lf 95117487743115) (lf 954855490918711336) (lf 1098999263142838328) (lf 95117487743115)) (node (lf 134153036513444) (lf 8265006121918684200988) (lf 134153036513444) (lf 134153036513444)) (node (lf 12839492374438441861204) (lf 1117010363386036310) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974959) (lf 134153237332050) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 927848738104918074) (lf 1044956066809086034) (lf 12550643867)) (node (lf 12685107357) (lf 9150449844055423057960) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 105014769303572) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 936825693810589708) (lf 3522847) (lf 3522847))) (node (node (lf 11611185285) (lf 123158389456992) (lf 11611185285) (lf 11611185285)) (node (lf 180325276237892) (lf 9150593961442522431532) (lf 180325276237892) (lf 180325276237892)) (node (lf 1876141) (lf 882810541465698342) (lf 1876141) (lf 1876141)) (node (lf 3277139) (lf 1044943972181000212) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1155205) (lf 927831143100301328) (lf 8560226090190170095654) (lf 1155205)) (node (lf 131403384971407) (lf 8043744265628499492880) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 8265105220901695832128) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114409) (lf 1044957722250641476) (lf 16712114409) (lf 16712114409))) (node (node (lf 5301739535) (lf 864785697394393132) (lf 9002947960054632546364) (lf 5301739535)) (node (lf 135252682399922) (lf 8265123215508996046876) (lf 135252682399922) (lf 135252682399922)) (node (lf 139103053717661) (lf 105012755857420) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958111) (lf 846753699786293260) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 963877535526600768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 8265123222106065813544) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 122609505796116) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 909817289648668692) (lf 3211569) (lf 3211569))) (node (node (lf 6715398561535624495238) (lf 8264843985735028801552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832771275) (lf 8265006131814288850990) (lf 14832771275) (lf 14832771275)) (node (lf 13577380161132323209296) (lf 1004410480452206634) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3293533) (lf 1099005860212703252) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13356032135) (lf 878296495806578716) (lf 7674728338052042227762) (lf 13356032135)) (node (lf 4362444841) (lf 7084306414808068325404) (lf 4362444841) (lf 4362444841)) (node (lf 15101255893) (lf 9150539936938691559502) (lf 15101255893) (lf 15101255893)) (node (lf 9298289549712696230074) (lf 1099000917913403462) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214731789) (lf 1135014320024813612) (lf 990899676335718468) (lf 2214731789)) (node (lf 94905178124558541550665754) (lf 7895981175048344272936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 122604942196748) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 738667310205927436) (lf 17249050849) (lf 17249050849))) (node (node (lf 778263) (lf 1008919579315667022) (lf 778263) (lf 778263)) (node (lf 17181450430) (lf 7084369473998944649260) (lf 17181450430) (lf 17181450430)) (node (lf 8121098345) (lf 860285396368900132) (lf 8121098345) (lf 8121098345)) (node (lf 3350935) (lf 1098971775351734292) (lf 3350935) (lf 3350935))) (node (node (lf 11342766245) (lf 6715389541134645952528) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 864791191529979958) (lf 1695823) (lf 1695823)) (node (lf 68727329415253) (lf 122607492546610) (lf 68727329415253) (lf 68727329415253)) (node (lf 3285391) (lf 90165456863268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476770955) (lf 1008913529384468508) (lf 936857579513495608) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 774704905331245084) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1126021967399051466) (lf 8265123246295321624660) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 141304224719069) (lf 990906280049344592) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46731190509587) (lf 864791194952532022) (lf 9003056051943247773766) (lf 46731190509587)) (node (lf 35738222026781) (lf 7084369471799921393704) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 105012756365324) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 936825693676175372) (lf 3260685) (lf 3260685))) (node (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 5839118407) (lf 927836088755142700) (lf 5839118407) (lf 5839118407)) (node (lf 8255266891) (lf 105014366978084) (lf 8255266891) (lf 8255266891)) (node (lf 3424585) (lf 936852081955274772) (lf 3424585) (lf 3424585))) (node (node (lf 6862972516324592599178) (lf 8264925050528321617936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092016033906830) (lf 1008906379606097974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549845) (lf 127556167467064) (lf 16980549845) (lf 16980549845)) (node (lf 3506553) (lf 9002893903664964468772) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204363) (lf 878287698908119056) (lf 882796790993584166) (lf 1204363)) (node (lf 11611234445) (lf 7896134284241535614992) (lf 11611234445) (lf 11611234445)) (node (lf 102158438002440724053245970) (lf 7896134310629814681664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926621122617) (lf 909834883244310596) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 11610988683) (lf 981891932425502760) (lf 882808886561112124) (lf 11610988683)) (node (lf 1499191) (lf 7896134290838605381660) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 1117012562409291866) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 1044956066809110620) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 981886984287633466) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 927833889731887144) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908965) (lf 103360468844564) (lf 1908965) (lf 1908965)) (node (lf 3260709) (lf 990868890010140684) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 1135030264486920288) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 6863008546213539004462) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 936839988334166054) (lf 7584211023) (lf 7584211023)) (node (lf 3408215) (lf 990902974870536212) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221601413) (lf 963859940119330832) (lf 7231970447087142141994) (lf 13221601413)) (node (lf 1071961176664227982) (lf 8265123208911926280208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 8265123235300205346880) (lf 16443416773) (lf 16443416773)) (node (lf 8389615707) (lf 1004413780866187334) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 963864889196724268) (lf 891820483862380612) (lf 9731956875)) (node (lf 66524816023607) (lf 1008892085954936860) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 738667311078342668) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 936825693675880460) (lf 2105473) (lf 2105473))) (node (node (lf 120956816408716) (lf 105564055928896) (lf 120956816408716) (lf 120956816408716)) (node (lf 516143) (lf 9298167911833444024360) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 120959097602068) (lf 15638257863) (lf 15638257863)) (node (lf 3309875) (lf 1044925280483049492) (lf 3309875) (lf 3309875))) (node (node (lf 8486322024707295297670) (lf 6420223621556246741008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810635) (lf 927837188266770478) (lf 1810635) (lf 1810635)) (node (lf 7986896979) (lf 936842187357421610) (lf 7986896979) (lf 7986896979)) (node (lf 3440993) (lf 8560036937906308562980) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1187973) (lf 837759151358033948) (lf 8560226096787239862322) (lf 1187973)) (node (lf 7583834157) (lf 756690506821730332) (lf 7583834157) (lf 7583834157)) (node (lf 1843415) (lf 9150548944137946316878) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227619420) (lf 122609103159370) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14026940559) (lf 878307492130979886) (lf 9003002007648207601732) (lf 14026940559)) (node (lf 103916399648923) (lf 9150359772062875484200) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821457) (lf 882810539720867852) (lf 17248821457) (lf 17248821457)) (node (lf 17248821441) (lf 6936723446222775697420) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 1135020366734786638) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 819749697698054188) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 860290893927120932) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506497) (lf 103358120001556) (lf 3506497) (lf 3506497))) (node (node (lf 127554691580068) (lf 7822194185559232315408) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465358) (lf 8265069186607118663734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936103172250681428) (lf 1098983324385181746) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3482023) (lf 7305757420083579682852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624369291) (lf 1135014318951071772) (lf 1098987168514752568) (lf 13624369291)) (node (lf 12550824083) (lf 7084333436405832597532) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331803290) (lf 9150593983432754987092) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980549853) (lf 1044949469739343952) (lf 16980549853) (lf 16980549853))) (node (node (lf 1243039678052057092) (lf 954863187500105782) (lf 990902974870601802) (lf 1243039678052057092)) (node (lf 68723570860061) (lf 819747498674798632) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 1004423672578670604) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 7231970430594467725324) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 8265096202707324796972) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958123) (lf 1004423674189283364) (lf 1958123) (lf 1958123)) (node (lf 3244363) (lf 1098981670956531732) (lf 3244363) (lf 3244363))) (node (node (lf 8633913991695749628042) (lf 7084369458605781860368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 7600923351756606799930) (lf 5436465169) (lf 5436465169)) (node (lf 8121147507) (lf 882808887433527356) (lf 8121147507) (lf 8121147507)) (node (lf 3375485) (lf 8117459195324550135844) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p32182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d463b1875082b71f140ad470d8f8a1c323c6c7c50f191dee3e287ac8dff1f1437f47578f8a1dea3aac7570ea91c8e3ab87228df71d5c37d47418eae1d023dbc7b90f6d1be63dc86f88f331ee43cc457d8fbe15f2025c7df00951f763ef87dc8f171f7c3c547798fbe1de23d0c7f50f411dde3fa87768fcf200c40047ab90061eaa3e4c80f0f911ba640786e88f53203c3d4479d901e1e723c3c80f0f0d1d36407874c8e87203c3a147d78fae1f9a3dac7d70f691d4e3eb87528e971f5c3a547b38fda1eca3bfc7ed0efd1ce63f687388deb1fb437a47498ffa1d2239bc7fd0e6d1c5e3fd87168dc71fec37147918ff61e4234ec8150d391f5640c869c8f9f204434e47cd902e1a723e5c8130d391f26406869c8afb1f542be44ef8f9613ba38bc7c909dd1c563e784ee8e271f34277415b8e2a056a388c71302b51bc638b815a8dd31c440ad404b8de2012a006c6e900191b8e371800c85b70cec16d42d386760b4a16bc33b05ad0b6619d82d888e31304238444b8986112a227c4c3089d1136261844c88a3130c22843dd898a0f721f0c4c507c10e8e1af83a2874f0d7c1d343a186be0e82210c3610841475625f84d489a312fc26844d3897e134a8e5c1732395471e0eb91c6a0230d0c808437386c60dca8a1c4c92285468e0bf91a2a33b0d0c8ce5195814a46528bac17122e9454e1ad9152a2bb0cec8ae46538686194a11dc347047509061a3824087ef13341fb41f7830207da0fdc18103f507e60c081f888ef132423b43b386ce0eca1f8c4cd07e10fbe26683ee87eb13341fa42b9868a0ae215dc34505750bc61a182f085d70d0c17542e986860ba20dec17f037906e60bf81b8837f05fc0df41fd830207f20dbc17f036d0e261b2838888ab132c22a42b7868a0ada145c183051507fe0c081fe87170d941c5438786ca0e1a1c1c36507050e161b2838488ff132423f447b899211ea23cc4c908f111f6264847c89c3131c27051a986ca47528d3c52b235146460c091908a1b14348d35155868a45528edc053037508f60db81bd0a8a08f2383c7b90e0e03fa3a3c7470f4b1f143d247458fea1d12818d0310bc1476608b813ca0631da43f44f4d9e9a40c28ebd1850fd1475602b854b0715474e06580c7004d474600a84f70335473e27f801d037547361a2860d056d472e25f86d309a9472612c825b142d40b632484a90d0d3d368e48f4d087240b28e4c431085a3d1a8e3c17d0072468c278819aa38b05ac17b8135821a04d28e1c43121ad470621c843121b146fe09080bf02cd46f636584c3236e10643d487ab101e200c3dd879f09aa052422751bb8a3e15aa8dcc16d0f8e04d4387c7630e1d46de0888643083211c2808c64b05d53fce8088ff11e6610ac7f944d9897e13621b9c03b06e546d626584c708d50ad61a282b4a367044c01351b1897e1b2c26a91af8c4646b63df87f38fea1fca8d5c0a30289460e2a08566a17314c48c150a59f6a437c2179118a0732c5c53082f71611026e08a809b027940c67a79039085e40c27bfcf7f217210bc8524f059e0a3adc2178efea35300f4112819aa34f13fc00e81bc85db0d0c17647358eae1cd28d2d1a12347013c0de51a18a92151435e427582f609d28cfc2551775467632582eca023404479d84271e79404621a842f2021466e1b2853f070d466686290cd07b243528cbc17f0a8206e28cac31f0972050a177c34305dd464e1a1864b05dd050e08b8142a323162c04081fca31f028c071423f868e08fa1a9c34106a5463611d918b8b5a16a428743578dbe0d5a89cc35f0af644e40bc807103d11da63dc8768a31303ac0188431229e461e8a480fea30b1ee438347098eae1c228c1c0410335460627d84fd0cad44c62a59130a2ff147c2a09164a2fb1b7c1aa517b8186038a8bcc6d906a945de3638350a2eb12fc367840d09ad45ce3978718a2e3459436a86bca2df0d9426684cb071545b603881e68e771fec39d516b849e09944f742ad867a0ab28b4c52503350a1e0138287056d459e01e819a8e171ef4401870aa2cb191c322850e833705f40cd41bb82fe06ea898c17f2261458e1a086dd06ad45861a0835687e7133406783f2a2bf1d7c3e1c7c50f854576321811105ad456e26483430caa1af28acc5170319455e0e882030315455630b82b68efb1df43fd8764a2a71464019843906d9454621880eb0201453e28d818ea29b05b40ad84d50e22203c3dd514b8202452638f87058fae1c128a3c77d0ff61bca8a2c62d0c661af28a1c64908f545062b2913f8c6218e435e513d9ebe0a4c7b74f5d85260a347ae46538ca60baa89dc73b0ff61f8a1f9c5af07e51f461a3823c8f2f13342d783f68e5b13341f946ef8dde1cb23b8c72b0f721dc23b6c7e30dcb1fec3be40078dca1db2000c007000214dc0d1472f8ff61cba375c6eb0f2d1b9e37387d08edf1b9c3b7473d8efe1fb43ca47278e4e1ff439e5139874a44de37687328f071ff43934239868e08e2376c6ed0f0544d639387fd0e611c963fd8724a2670d8c1b946fd8f821f7c37e435586820d52898c057037944be3a6880f0ffd018602d8061004d44b60ae8142831705d40c5512b8d4e1a7c08b82eca25344944a0883504aa237a892d12511da0944426512784a609a44f6512584a609a4414512380a6059a890c25304d227ea88fc17306a1) (ReplayFast.packedGroup 6 0xa4c6d5828d1b1a364429292f725e61c1a97cc2931b563644975834506822dbc5ab8621058236a40ee8ad0a5eb330c1068d1100560a346c680e9052636ac2de86a70d6a186c31d92f525da4bde1498dab25d614646cb81dd21714bd614986a70d6a18ec2928dab1a224bce21284391b2e0104899420da5d6330c6ca820d1b22057c1a08d11027a04b41a58a6aa2d307748b4420d841a4bc66c592ef86860d1c90f52eb8322469c0c892eb04463652383c5bd01d21c1c15f92ec8e0f09d4383873ea5db03fc8eb85e0a5d736446888cc302be0d1c1a082f3025a0d2c09e8a5714fe093c54c52e99b2236ac35386b5068236a431d81d50c422c5a973c06d01254b9637a871ca5ab4b540c647478e8e4aa2971c07703ed4b8601880ff22921ee296fc0eb0a364b7601892db81fe45240c652d98a5a10fc1b952d7831e4b562f092d38fae1c7a968c52d06e54b3e2918372a59b0d141a392cb809e06da964c33b0c821f2293dc15d24f54b1e27e838708a94b160c0817f0475287e962840907f6287a962ca3907fe316a961c91712a6190c08882da8b9b173c2e652c18c82199295fc28301e9497e01391d324bd4af60188186a5771f4411f81ef0356143a3c5c6010c451a3605b87a30f3a1e2c3dd83e10d1a4aaa95cc1230caa11ea8abc6c522ad030605f80c1004d4ade08a8113256b017c02c8026a3e31b5c8f852b3821a4ac632082d6a55f1b1424284d6a55b1b4c955c17108121362954c60502120aba911c30703c6488a953c493026d4a9608d81fca547124c59751ff85fe47fa94fc02704f60ada942c40725092a9620383fb15491c2e38591d4a52b019494a4bd18aae2f4294ec16d092246c62ed91b0a52b458406186a3047e013c352869f0d424a541a0805f06a60c8c1868321253a013c94f8166a54313ec278859a94e729cc5c9848714f529ce242849314e54a7e03e81fd024a13ec07982b703794a768c8818108fe01f408e81fd0a0a009a94dc55716894a6631f91f6a52f180431252958fa24a4e3519160a52316140fe528f864a45e2946c32306a54a2e08b831702794a261a1811702cd289e51383ff081631aa513ca4907fa289a943c3fd18cd4a161fd8c6aa50716bc06783f4a4df0424937519380ee15be2c281fa89630c7c8c941438962050a2b6c56d09e215ba0d8c0cb036208fa940c037015d49ce2d79272a4ff18fc332527d8f161f0293dc0ad027949e6133826115bd455e8ea91570cc547de36291f6a4ef474c11f527586ce11e2939c0cf047d49c608b8140a4df1814156526d87e646448b652678756499a90ad2150f111e3e378878ea4d704740b352698dbe1382933c69f0d46499623e926382ba1cb260ac6410c7e3052930d1610d42495a8fed1fd026d47fe086864123fe04da92fc1ed0fa149760ae847ca4b7069c11d86b1057149661db847ea4af069c15c5255a30a1cca929c54b00ae0e22928c1eb22db033c8b6524f8df61daa926d15723a9478e32491e2a49702fc07152498f421efa923c3d309c149163d587bca4871c343af51f38dae47ca920c79d0f761362910c10d244148fe0898115004d48f608d8166a4430bfc9105193822e464a91dc60f0d7917362e686bca4731b9c38d52378ebe1f0c26c5227822e489a91ac02f012548ce3718719031d48c60f5920102ba464a917c7770731481e17f9206a45b124c915c6c509ad48a60f5869f0d460bbc0ae9200a44f07ac90092258d560bba911c10d2443190416c521f8b0a07e290ec52d22653bae1088eeaa437132c0b3475b8fce1d6a90cc7790f81485e3c687cca42b1e8422851c9816205448e451598d9e45648ba52138dae12b48c45211847208fc2d481fca41f05748a1520d817a0f82050c65508fd025e0508097004d482e1bb92098c0a042422852078c82124c3629158a34b167c8d252058c9e046c14482f0a407030c900c1eb0fa147fe33291fd8e1e202a239c11108e5463e061918ea3f7013c0dd51f987821cb28fbd15909ad47d62a081baa3e712c427051f1895a13828f7c53f07dd47b608c847ca3d7167c1ef51e98862433a8f3c10f091a18fc23951e58ef620228f1c3ab08f947861d583f2a3bf048c32a847ca3bb029c07151c985b207843e851bf818a038a8dec0c30fa11c2e3858136a36f457c26b51a5816e0f7a8c6c59f06ee0f828c4c41509c145fe1bb8398a27344e40335177821e18fc20c8470a2db16bc3e8516b8dd61d9a8acc66522af1f9c3de435786820d5a8a7c4af09c145363e487baa27301340b3511f82b61f3240cc6c509264752143c345050d205e25f914c847b05fc11e48158c0246f2409c347231920460bf91a489ab1b2c26a480f84ae4722406c4c9237d200e26091b6900301c489c47fd84ce45aa3fdc17f22fd1fd619c91768fdb05d48c447df8af645b23e2c031229d1ee60ba91588f5b145c8ab427382f609ca0c3c175030d07a60bc81e883cf05e40f343a986be0ea226bc4bf09ad0abe19e82ae834b05dc0d241a182ee06820d1c17703450e961af83a485630cf415842ab867a0aaa16ac33b05a906360ba818c831305d40c4418f82ea063a13bc17b04ed1d8e19c911e86a30ce41a8436d86b60db220fc361083d0df61ae837c88370d8420d442386c2108a20ec361083911ce260847287bf13141ef46f18ec61bc23b0c7630ec1)) (q (ReplayFast.packedGroup 6 0x109c72353338e421be466f9319011e024c06c8e21078e38b40978d22a663393c1068d9726664cc470b533583a2062a999ce4f041a365c1c9838f07963902988c20d1c9e359c01680351b2e4c4470b8cdf26630f2c1c88e20a62308347278d67005a365c1e883c319ca0e446784e7d81d203fa727ce4f1ace465c01a802d1c660f446804e4fa622083496681c1232e365c7278d67030e4cc468083d1079638cc1c68e7ca663465c9988dc700da359c0169311030a1c6439086e50df21da4047809301b239f41e183b9078e4c3c7198e671d3a0db42bd848b074d4cc6988820d068a0d1c02781bf09f6465c96681c11ace0d0c688821d03fe087c70980691a0200b40c387210df2023c04980d9265304cc73e83c71d394c468cb820d1ace08041018d111b8d359e10693291ace4c441e88d60a65f091c12e8bb8a65b0afc5014d67841a4c446b3532b8de61b941d24d67a652465c1068d970d72058c6c08d671ac232f41e183bb07ea35c46b583d901c616d406c8a24a653465c1068d97262236041c78d66a64308341008d110422080c99083d119914c9e290843f22654c9607580fea32f0d14106834703b6465a991c3cb1c414c8610082031a2236d298fc0eb263b0d0c1a2828b0b963a5a98dc0eb1aed4c66036806f1b6a4bc470e5317845216140ff53158c6e1592688c343068a0d1c0fc8d1103ed4c4e10c92eea623075c966530fa61e145c28a8d60a61f38cc28e8d80a61b2b2c1288ad0a61709a412a8bb097d30af45f45309885e35da983c527260b19fc2fd5239831248e42af4da386860d141a381b7037200646d152ff80ee07fa97ec06d011d4bee27d81bea5e30d0c1a392eb8b1602040ff4dab8e3206226d4c57b0749369e1ec8e7708de39c26d1c4fd0515367635c83f902c60fd46808ce519d60f642da8a249b2f0d141a38d918a96015c0df4d1189f6005c0df420d841a34426a8c06f25fd08361068d911b5610e46cb85291aa136466a8820d0a5a36426cac051071135461068d511b23365c2178da29b1701c42bd83a69aa30834661c42506e50f3e0378092841b4bec1068d5100620f3c6d39187198608346a88031260a063a661c20d1aa20d0c1a082011b224bf46ca8d8b0416330c342813b06690f3e1068d5100620f3c0ba8da91b56146c6ce92eb0f8936766d48dab25e208346a8851b25f600c4390871f230a1f5c6ce4da9841a354401883cf25b2365c28e8da90e42063c975c257031936a61068d510a3a00c454ec76906d90f3e1068d51153a36a428b92eb1a2200c497d818f0e42461407f8d11260e36ac1e78da7084a10d49688d96a60f0f3c6d3820d1aa22a746d4851725d63444018818f0e3e1f5c390918525f64bc421b8d9d8202178c32c930a879f367498483cf1b5608346a88a9d1b52145c9758d110062063c390918525f610e407f43cf879e36546ce930182760d0c1a092f98d064c1a6cecd9d1b2e0f3466183cf1b2a08346a88a9d1b52145c9758d110062063c39086f902be0d046d3813f025e29ac10e93009b3b330c1e78d9525f20cb454e8da91a224c340978da707263672986ca9d1b5208346a881d10682077c52b52f9841a354454e8da90a2e4bac6888031031e1c8437c83cf1b2a4be46c5834306821da48a992e71b56049c3408334a5f34bbc1e7821d1b290f3e6d183cf041a354454e8da90a2e4bac6888031031e1c848c292fb198604b407c43cf841a354454e8da90a2e4bac6888031031e1c848c292fb25f20404217842b1b2e0f3c6d352f9841a354454e8da90a2e4bac6888031031e1c840988da725f210bc984c3cf1b2d4bfe39086f901254bae10692eb1aa12a761068d5125d62a7297ec20125dd2a761068d5125fa147428d8d971b562a7497f930d261e057c984530f868210fc549530d82be0d041e7844116ce2a4c196813ca5ff08346a892ff25f94c2e0938343068204bc0988cc31b2a4c1e1138334953b4bf454e820d1aa24bfe28e8d971a224bfc1e68da6a5ff08346a8851d1b2e04bc1e88cc2953b08346a892fd0a3a365c0af92ff153a4c1c984c3d1027d4c1e1068d5125fa4c1628e83cd1b2d4c0e09e83cf02812a761068d510a3a365c1a08a9d079a08346a8851d1b2e1a9c1a08da7091e2a5c1e184e0a5ff08346a892fd0a3636ac0af83410cfe1a040a0859914d54be68c292f8a5fb08346a88d110062063c390918525f603fc97e92ff1b554c069738d8aa5ff344421285211b4610bc1b98d96a5fb08346a88d110062063c3908769230a454c6cb92fd084a4b3a97ecd1125f34be497dc0eb1b454be61068d5125eb00c407f52f18b76368a975c20125de080c6c54d9d878e3672974c18725c74b940474d91841a3544100820925e10836975820d007a45a46c892e325d20a4c1a58d94a5d34b8c6d48d910d4e1ad46d5863b0c424ba4975834725e74bcc122825d00ca27ea979cb5300ca09444f352e9a34e0832971c20d007a4bac971819b0a5e4ba2971d2eb068e0d0403292e31696276c12a8b6ca5c736a4975820d1b1a362c6c886a70d6a0d1c1a082051b2a0a4c6d5863b0c4228641238bba9b1b0d0c1a392e2841b083466192eb25de081c6c5420d99860834688802b052636ac1468d8d1b224bd497c92f31b52144c38384250872365c97bc0410a6244ca979c20d25ea4be46618d110056) (ReplayFast.packedGroup 6 0x3a41068ba3034104ee39e84b7041a35dc09d8dd319be348c686803101d236d45e78a9d045a068254ec20d038a378a0d0ca9d0e32063427384e304ea1c9c0d04a9d8e4a1cec54e4bcf896e374c571820c974734346784ae38542378a341cd551b6904ee6bb873d096e083401a851d0276333465b80e919a60a840e2818d0e321cec13a85c519ed04ee1a18341174604ec68c8435087237645e78dde82772e8c09d8435084e34e209dcba31ace04ec69f842f1d16359c28e80351c9e063438c873b053608340ce8345068e1a0c1168d4b1bee077c1508ae29a9710e421780e9041a14847488df10bf60a842dc82749a7f34fc9808d4b085a34e209dc13b041a14dc0e3851d006a346c150818d0e321c946c6413b841a071c28e8035086a10e40c687190e4a373c09d820d0a6e370c6fa4dcf86860d0411383350d020d041a183350d0a3a926e1c2a11b1b08b40d04d679a1a0d0c1a08d17086a10e46e18dcb179f04ec97c4ba3979e34346d78d671b6208341a2834706820a845d18bd3048a2d6a6b3c51d006a359a686c21b1b192f3e14d8d0d1a32147401a8d67041a2f3c1508d1a9a1b147401a83430682373c07482270d0234325e7c343068a0d1c5e78ba303c62d6a6e7c51d006a08347208dce9c2b147401a818e9abf147401a8d5e9aef12dc14a4209840208246c68db49acf08046afcda7031d1d063b087f88e2b09dc3a087149aab08b4106473d896e358439e8d5a9a1b0cd409381010e0a1d9c1b6473f9a1a10e46c2473d8e7e1cf2675c4f3197b140c2fd473fa612343239ecd57197a1cfc2738ceb1aaa35dc078873c9a0f11bc210473f9a1a355c39f8d76953b068427582748e7f00cc074820d0542171413a8a9d0e7d12de6b384b71ac232f46bb8d071b0a0a3c6868d5b1abe10bc6758d551c2a08341a18347068208b41a58ba9176229fc17f85f7177938566af8ceb1aaa057c0a08d5b041a0d1c1a0822d069610f45d84d079ace12dc6b08cbd1a0e34340198343068a0a2c0728d77085a465a6e0c76b1ad71c2407f4d079aee10b42dd85031c8e3554683873d87a60f046be8d6b00e215ec23784210e7a0e9a683d31b1a1912de1488d671a0e12dc72c4cc9842e363225bc4b71992334a66cc725034533261469313199208341a3834119b237040e4822d069606445734dc1a626385466444b7a6260a3425b8d171b8200cc21c80eb232f03fc382876722a512de11285d3041a0d0c1a38341232e346c6f08439040a08b45a68b4b1692110c17c82f716aa12dc5325197844a469c8cb820d045a174c35386b5068e0d040ee863b1c2618849798bbaa32f089470a4e5999be4c4c1128db5051a37f4716cde31c2b08341a383411c59341e106834706823614683828d2626089470a8df91b9638b61028e589acf08340c28d670a224c3c28e851b19be389c71c828f0b9633ac6f18dfd1a4636d40e280312622082495e8721230a03fc212842b260a38b274bc36d0ed61c8c01a8e4f03193a4621786371d2d382601a8e089b3b45ac20f4d679b3a00d46b3820d232e07147488d451a724c746a5842d1c114c7669c820d038a00d42e5818d0e421da41b68521084a109c9828d3e9d2308348cb81c51b3a00d46b3818d0e421da48a9931d084a10bc21a8e911d2e3a2c29085cb260b18dc982531d841a00d4720531181ca4c7a8cbcd9d1c9e465a97fcda70315465e68d80351be210bc7044e718a3e1592727c1c3041936761068cdf1c4e348c0188d9d1ce2393c21880eb230d39c60698031041a38e41478de31bfa07140c6871d0e72083c73891969b3b36748cbcceb1b69367610681c30062465c100818b0e321cbc6ce5197841a0d1c1a08d8d1b6a080c1168e7793aa2d2c1348b509ce308b41a5826a9b3b05dc11687df1b393966116834b1695393e0e1818c9c8f0d0c1a392fe9c830714704cda7031936f631085e09acf359c106854f030a06741a183451b7a34e465b8e41085a352c2e5828b00263822720c20d0a9e06140ce8343068a00dc7208d4b0b960a2c704c019072638246994e419a7216ec01a820d038e1ee438f87d70bc2188468d4dbd9ace00d410681c70f721c843b49153006a08340e387b90e4246146de8cf701d610bc07f4dbd806a08340e387b9030a36f498e80130032153c106819d072639c4704c0e103be019a6dec7210ed236e6217836c9b4f2a743904d9d878238726b3c20d038e359c3dc80311a45359e66f87190e3a1c6c39287390dce083429b81c719d636d46b3855f041a14dc0e38203045a09b40d082bf1bc5359e2da932299e308b46da4ceb86860d1c2c292fe99cb01bc23783a6841b391c1e88e471c9e465c1068d970d72058c1a3834107860eec1fa80e31ace33946788ceb1b3a16d41ec8c2304a22efa6b3ce4707860eec1e693212622359c7278517041a365c1a28347259a013c0e081bf031613ec38c87210dca1be47048db900da4bf406c8e411cb215ec1d38da7074936e6727820d1b2e36e41c88dbc9c13391c1e183cd26424c441068343068e344410e81ff00d2023c04980d91cee04cc70453219c8e0da49908d669c8f359c10693311c8e0804688933304063322999c2111acd392e66f820b1b69391e9888d671c9e145c0c793312622359c7278517041a365c390876926660db41c9838f1c8208346cb83c71c96))) (q (q (ReplayFast.packedGroup 6 0x18840e9818d0e3e1f5c0958e6a82f7366c02780b309e2075c01c819b1b26153c6cd8e370d4a1acc31d817b0d760594359828d042a0adc11e417b8c42058410c817b234e04f20bdce030d4a0d54356816105de075481c40b38a9e21c46cd817f009e02cc6568e6b1b2605ec6b4871303ae00e48d191fb04560a4471b86210b7609ec13e835f0a2610c42f08e1b0fc60d8c29890b90e5e009c287820100d207b42b881e71b750d7e2dd80eb0a2a00cc21792ec82f7153c38988711b26074c28b8e6b00620634390876902f636e470d417b816632b47358d9310e2153c0bd916f0b7638da0bdc36303a6145c018818d0e3e1f5c38c81751cd60d846cd817f0f1e1c5c2b885290a1e172c71b8621025710c42f040b390e2366c02785550f1e1adc0b284bd0d6605ec1388d93056e06f40df81c103ae35a43e88517010238fc1af91d701d200c40c687190e421cec37c8e6b0b8a09d413b8dd9054633a4108806f0dc6024c047810d025602cc6b54dd9810238fc1af827102f601dc757821b0e7605ec38b82770ae237628ebc54f0e253abe03b80811c7e0d7c35681611c060bb410781890e321c5c2b8821f03f9363e59d83fb163d32ce3e881be995b132c2668d8e8aab132c2668cb3235232b22a9c4e309d6154c2aa92d49bab4b4c0c64d8f9baa46a46c74e6b899613346d291a91c91394e0e9818c8f1f14d405d8e491cd6394c3c780eb0a6e364c271854f01fe1c148c287670fd2475c71b8eaf22df10fc8b751d789c613ac6de516f8d4a1acc96892fe9ca714d429b8425085e10c472992d11c6d1e3e8b780310f1d45be01485370a6a02ec6cd804f0a9e1c4c0eb802b006633a472990b9014e019a757c36d1ca5364e26584cd1bd246a46c94ce989961334674478f899613343c74ea587a235923e9c7d30abd370e29b8dc2994332845634ea18b761782650cca1090e329a74ac02d0a2e084499a4e91878e3892740c36d249e024a6a9c38f072602ec722478f8a6e14d46a991a91ad11c4e021878f0e260e3c6934e6b8996133429b85351a2a46a4694478f80860f0c69b83910e2702ec69443df8f1e0f7a005c46f06be33943c086ed0dd61c4c00584209ca7132c26685370a6a36648d48e1a9c6f132c2668dad2352395a6c6c4850bc9352605d8e4c9a3314a48994d058b0a166a0c7c517005a063a62ec1d30f711f2e31187f30f9531462dd8c5d22a12abe26484cd07b211bc5504aa9a35a18a250fc4f303f921c6028916e8087010c6828a1f155221c421291d71cd610f474a8d491d4203ac019846f155e0db42738d1908412abe4388e951a9200cc07584251b812aa60218d051552120443880431a0a0f44221487190e23a52554c3d31d4121c60218d0507a63a840218d0523ae39ac2378871084e287e1e88e3690e3010c68284c70992133463b8c5107963a92021d1d71cd62abc6c68ea115523a546c68e811d42475c735846f0106058409f84251c6e00bc037835f143e132c26484cd1a9204bc0758871154203ec38083770dc6010c7294e81887e363475091d71cd62aa674a8d4901060584264812f027e11bc2158aa89b1b36346a4867f087a00ac8eb8e6b00de131c26484bb1d220f1c0938e8102061c0438187050dca1bd43b3808d06da13941ff83a4955f2abc7578ea0a5ff18ec8da4eaf9d5e3524980802b1d2a03ac1e692fea60310e46c6c3cd1c6d31ee04986f70e0a040a557caaf00563522557ceaf1a9210dc6a491d71cd6363474a458b898e13245578c7b090e3202040c4c9099a02042c583b2a3af0ee41dd8e811c6e0e348eb52ffa32e38da97cc033232d02ee26584cd1c9d010e0218384817302e405d86e2a5e71fcc31451d79ca6132c26484cd07060e1427d801707653a5e01a92fe98bb475c2f14ab5856e0ae413e81af0a1d287e97c84c7099613247508ab51912287c559848d18ba325250fc161143d2ad60b08ab5143f04fc0528a1f26092ad67508ab518bb4bcc2fb8c5d0786110a55ace970996132455a52f3898e132c26492f325f23a849808c891d2a11bc2138e6b077638da980cea1099613242668483092231645589301014a28dc201930587963a02980c4cb1d42120c26484911562058409f52f9878e3172979d2f30992132c6388ea125f239ac2378e94a5f30ee426584c718e613347528c4ea5e7132c2668c4f098e31cc1e38ea587f63a0255acc8f090e2ad274bc4cb099212142498ab0943f131c26684cb143d3a462178e9498bb3a0426384cb099a317462d83fd192131767408407099613341fd8c5c9d1708b40d147d38fae1f4a72cc0eb19f535563b581311aa933a667491a9198d393e02883849c8f12145544e418caa048c1774e2782fe05f40ef4df5897e123c2ed84d5235a18926f8c3192339377e36d91889bb30b240fe4dcf8092068a6c6c06f01d604bc23781010e021b943c883a71aef13b42104d6b80961c426b3c08d0746100c24c4d558e1203ea6a5c64908ed34fe037808e9a73046423f4d199ad61e6a67bc61708a9050e18f814299e307c408f82e8999b070c0c54cb78f061c6a5e7c7210ed21cf601a82098a3a0db209dc20902761cf428e8035084a3a5a5d1c6cd153b0d443a0862484131cf425b820d1ba6337c6918ae3041a070c0188a9d1bfa2e8c1048186974703a438c873b04ea17147134a9d8062) (ReplayFast.packedGroup 6 0x435274ace951fdd4f8e13c8df0a7c3155c0b993c6a7bf280c12e8bd6a36f1b4c8db8762a7bb1b3c26c53db8d9e13429ecc557278d4f5e0aa83e0a7ab4cbc9d2d34b13ca4cee99d8b6ca6b74e949bc935b16da092c5a853d387f64d629e8c03506d94f3e14d93cd84fe0cd29e5c3fd18414f261718166a78f1b3c99f84d8a78b03cc0b353c387fa101c5ba5135845a373c89a87dea78314e41be53bf8f0e1dd26d5cdab1b9d4ef665b8dcea777101c4f153b9806a063266cccd90e311d5e3ab87e0a76f2d9413489dca76709a45b293b316d14ed620486cb27614ece1bb8dcca76305c426c86fd8dfa036a6e7c5391b9d4ebe20583fd13b94eb65ab826913ad4eae3a182aea75305ac18287f4a74f1ac422a53a5a6f24d6c56e53a3882a038a6d5c7251b554e8601692e525f9000e016800325cb4b940c55375a2c615b29a4c4391abd4bce9a4825b25e54d264d58261149d4d169a4937515ba27941268b50a627203c9a28add262627929cfc3870197032c11c5321a70e015c990539d861a07f29cdcc83185e0afc5f3539984be0984507539784be098450c5395823601829c9c2dd05354e461608bd6a71f2c5415f8afea71b2f241238a48a71727441308b40a65f4cbc12f8261049227ba99cd33904ae096c6244f2d845a3cb29bbc07526ed4e26524825d18914dee2ab8af0a6934dec130824904b626fa407d349101e097c13089c4a6f34de412f824904b62b9a9bcd379162a0914577538780ae06ea9c2cc2307f6310a9afc0c726bd4e0e12e8c230806310a9c0c3510e8218a29bfc6031be94df612e8c43184631240b880b708061b2c1f0927d09b14dae0ae936b04714dee9bd89cf048627e29bdc24704b22bba997d32f142e09144fc537984ae090c5dc5349a692203c4e74eaf9f163abc7db5377827202ba9bad375049e099c4ea41a3a26a068a9bac9bd04aa2b2a9b9c75d0e8a4aa2917c28f056d1e269178788a6e301949a5536fa6d209945b2837716d14da69b48ad2a6db486426c536b85c201f4908536986ee2b5a9b3c76106a14d965ab826515994d8e0b98aa8a6c305b4554535f80ee08e29aec37708a149e693c89e6a6b74d6c129826515954d6e568824f16954d660b99236a6af157456e515fa396457c3b152378da648dc3b1535596de099456f535389b6105a9a8cb6f269f09a44f3534d8c8645325a9c25516a54d2e9a5825504a6276a9a5cb4b04d22752554caa909b14bce13389ac812b180c31440918c064bca001c095000602428cdc05123354d2612e825916294d1e2018b76a68b4d144ed826513794d16133826915a146b68d684d8a687045c1765341818608e299fc7c1267b1f742db533b84a22d4299ccb4104be2c5a99bc2350b614c7698e8adca66b01441c3533387263bfa998cb4306062c52991c5bd01d209da990c5af22954c7e1f2914aa63b155c56f531b820200240494d5381d2354a989c26316d9497e962925ea577462c95d42878a120a1a6dec5131b7935de2418d769b87072c6e1417b821205ea2a9c0350aa536e60198db89beb1b046fa5299890a4a62346c3ff0d194a9e0b692a690234b3440851738a7645ca71fc16d1c7d4c46018818c9a0f10ac6835309805e0db2913c31b244d46361fe918ca2ef122c8bb44d5897e135296dc1db25b54ace17f92b2a45b05b491651e3894a478a3efc1790fbd1d8e3698762a2d300e48b44dd9881e37628c9c21f23254116107820320894c160ae80e2a603083c10190429fdb0e441c98fec98a310c462852ffa42207da1d7c3af01920fc2729c515006a394a96dc5210c6e460a96ac53b0a7a1af2969c719030d4b1e30182ac9c8307ac720526b80ee01cc3e8526789ae49f41f0524fa49e10241ff8c62a49f28fc1fd8a20a3af13fc27b8564a2df15742ab88a298cb00649634a23a2de288c1ff840b18c9288e8b78a2307fa290a8b9c57f0a3e143a8b7c409080e0fec512514b8a860e1a81cc05502cd06b60d682b89d5f10cc21c8fb29d2b0e3c1c98ffa9d233a441c7838d22293a4687b839321d539ae26680c502cd39160bf83650a96459271fc48723a938de3d98794992712fc2618c929c07169c2874dd98936375e93384e09b9b02dc2028dbb8b3e0f826d3c5cb0bf5368603b81fc901b203495a84c924d5364e20880c523b935de401924509a535ae12f826913c502e605b80b90de6023a628c03118a1020673780811b99354e2de82749a0f03ac6834ce98f22107a656c0eb01d2375a35dc031229606322aac0eb25b9113635d92d9195a15546b2851723ae11340188e2b01d64b6a672cb1b1652100459545558aaa02ca656c0b30aaa1aec96c81d11ac91f16660812f1afd1e3e0eb8066816702cc3e2878e90e311bc6bb8ce48f8b0f0c05983911b411e3e1c78d988e8f05d43e291730fbd1136059838f089a02cc715842b1c620e4474846bb871e02ca2aac52f02fa1adc0b086b30072013c0eb829103360adc07a850d24be06da226c529198505ee3a3844c816702ec0598d690a2e1554722854f07960f1c1e18ce91c9a386c389802b1d2a10d46d340b38176366c027817b016613c435981d700720a440cd82b70d76059410c823c8aab02ec0bd83f90a9e354c8b78e1a86bf1c848c280f882f738dc1af80bb02f50d7e2dd8e6a82f7153c389817b1ad238dc28980311b26)) (q (ReplayFast.packedGroup 6 0x2b742b49357058641f22e1d407119e462c2d78b770b5a15a4351859d0d620fec369817326422e2c1bb84d90f7e1eec3d0878724160f845af815526ba18042e18b9aa64305cc36985af16ee0feca0388cf23162b742308b9b26ae0b0c554860326422d7a142d293262605ec2d685690b5e0a1422f838326aa4dbc132855b16ca0ff4a0553558b5a16bc949828508be0e0c0bd856908d24da456983fd26264d549ab940a850b500c0bd85ad0ad24a4c35186b1050a09949b2941116dd4d962d79293050a09945b28b6b0ab608ac9f3817b0b5a15a49b2838316d24dbca0b81cf200200e40cd54178c021b3c554862902961fdca0ac78d23194d96949828504ca2dac367855b04564f9ca01931301861ae435b921b282a4d941608603012a2aa43f7814902da1d0c53582af251204540ce9210a82b4a4c9909312850b4a4c11593e7280605ec2d685690b5e1a8c3588ad115b62b4c0b9828508c22b5c9ee87bf0f42482c9b285c3a39a172c31d428595b64a4c56881730da216bc569822b27ce500c989859d26aa4d5c9ee87bf0f761e843f9878714264d941428cf726d2170c56b5403a5264c4ca0385a90b5a05eca01850f04ca22e2a09c49b08ed50462f4863aa64333dc142c5a90b5a16bc3589321070e4d0415d8017050a07f2315c6ab0d621d14315540f84fa0adaa06c8cd1715502e20a90e8a8130ffc05b88cca6af155c9ab5407830205fc9a0462ba4de09c42e846278c561a2c3135405904a208c28754039102220c8c55279a4f22e6a9d9d3b31779500635186b10be618ea9ffc37708c22da29fec2c101294fee17c864127f3176c33153f581a2059a9f9c16d13654fbe1fd89dca7d701e40fd53e9a7de0b341019050a7b302f4466c10911994ece5dd85db17614ec6181935885ab190416a524da49a4b02466c3770c0a23329c5d08b20ee0e3c83546bb81d61aea748ce9121c20e44862530da3da40340e19036a3db07440e58fbc895312a48f64b4b85ba07e24dec6cb09b1096612c89bd1696095c12189ee9697276c12589d4937b09644de89bf048a271212cd30d04b2098c1268b4aa61b4c3412e824715cd4e2613c915482f74a4c0bd53478212113a923d35f242146e68dc84d69f9f3f3c1038edca46f4d1c4f25219a4f2096c9c5521596820964524518985160a6a7e0cf1b0c423c72771cfc11d96080c7714fc18422081c7e0503d861a2d8a620c2071d9d232602883f08fb3092413089fa8e2b0e347fa4379880e4f62155c2ab04c209545a742ab93ee09244f1417b82f64d6c98980c30d46462415584f102f64d6c2d793350fb2147c29386a30b3a1ac41bc8257163e2cec6c781730da64e9c599837709b21efc3dd87a10f0e0f840aa935d0c02491a1bcc2ab09e205ec9ad85af266a1f642958add16ee2e540b986d307f64e9c5c5837709b21efc3bb839903aa07447e942ab89e205ec9ad85af266a4c4c06187d90a3e149c3518b1518460aac8c48c4285574e9c61c83fb09f213dc35c86b70d461ac431d8167101a312495b8c410aba1b2c54c8e3f243245fa0bdc51f0a4e1a8c358863b09e20aac1bc85af266a1f64295851f0a4e1ac438a88c9271240f412e8a2524ae280c15f845f08ca077c51d8a31033a0ddc0bd907f08623d8a81ec5af0b3a1ac46118a1724ae02dc1ff8bd70c06117c61c83770212233690a83e091931f6415587150d460aac9fa83788e2b13c41bc85af266a14a4295851f0d6201949c4841714460b3410782110e2a0974521925702e64cb491b47159446310c6118a170d9602dc9d845c387c218040aa935c86f3019499742cd9d2a4032155c7d916da14ac28f85270a2213c403289e504a22d442d793350d62495c5af85af16ee0aac23482cd057e2e6a166c45f03be2e2c0ce837702f641fc7e987ed1ec50aae358925716be27942d78b7707fe02dc262816f06722334464859d082e2e5436992ad0f7e1eec3d087450f0e482c1f08b8b06f211840ef8b9b033a08d415f8603055640f491b8f670f92170c16680e90af21c523edc493060a457a3ecc51f0a4e1a8c358863b0fb6097c3ec935b0b5e099456983fd2626030c351859d26aa4f848c48ada8fb71f649ad85af0fb6096c586851f0a4e13c4351859d0d624cd49d38b110eae491e31d93388eaf0ff436485570b6e1d5c8bf47db8a3e149c35186b10c762d941fe8ad10ab613c499a859d26aa1b242db87db0eee4e9c9b783988fb3147c29386a30d62491c3ec825f27d21f6492393f70da2097c2d7859d275e155c2db87db0fe64fcc9d68a13857e02523ecc51f0a4e1a8c358863b248e4fdc2d793eb0d561a8c2ce86b10b264ecc1309397141a286c3648557098a0ff492b85b713fe1f6419e86030f924b2431f8a071426048c24d847d077213829d9c5af0b3a4ebc4ed93510d92155c2db87e10f1a117c9d953f7a65e4d2a923d3eb09e613c435192470b624fd60619189a7460f4c8c452478d460314209924701c54fae295851f0a4e1a8c35893eb00ca4fd431d9396a7eb098412f8a15265e16bc5068401082e155c806820303be08d482853f38a56147c9f8c1a703bd4fbe74a820327db41341c79046a7d7147c2938065269616bc351859d0d62288c9f58d6b27c24fa29f5c6a30b3a1ac45b589db02e24f649f4c63b26a14f9e2038b4f0b5e0ff45ba53e59d22) (q (ReplayFast.packedGroup 6 0x2854521519f988609445e35121a8864484624825117914486890919ea887510c524544584aa2eda50ac9f704a62852a21d1211431311e3608c46a88306440ef524d89264932678c31504f233c2a0bc0c5282d50fe35c86b727894e5608f9394a87b031420980e2a6db4db41cc4c058d9a0d4254bca97180a0bfc623542d818a0fc29efc6cb0d9a310a9c0c6cd27014f5e300860317e106b60d6929e95032a0454b53838a42380a99cc5231c0541362a183828b6313c42d84ffb98962a6417f8c06984b147c7014a8195022afa2d8c4f30b612a061298a808f4f30ec61288cd17b1159e35c86ab0d6e1a8ca1e4395a1be44741c790f480eb01d40398166850f0a1c1ca82850d46458440743e180aa0e1a143c395050a05ec35c86b70d62159c1a4825704be017c02c819b0f4e16bc0619407163e452c99c921923164e0c07193d716660ddc1f084651656059c406807516720a1c20c938f20f10f8612b825f0b5e2c7c1bb86b11676363c1f08ffb15fe080c826823505714f5e35c86b12436319403a92b4a7070a14366825f04ae16bc58f859d07f24e0c5998415167605cc26c87bf0f761e843c39210a70701649bed14b274d4846300837727ae11422b3c395050a05ec35c86ab0d6e1a8c358856700be01643d380c3280e4a4c90c918b2746059c03a8027050e046c4089210a6cf157458a4567872a159c142825b0f4e16bc061940725264ce490c8b0d16261ae42ce83790eae05b45888a57256e486a9aec58703f5159e1ca828502f6017c0cd87a7280e4a4c90c918b0d620e541429339162a05ec2b386ab0d6e1a8c2ae940f17ae2044160902503863f6a3d3c3950d4645849ad47a381864d6a3bcc07d02cd0e56142839504be019412e8a490d621a8c8b0932f24ae280c30182bf0d9a16bc512936702f6509ca12918b0b5a1aac2ce8e0326fa117c51d838306ee1e9c83e846507260dcc833439580ca1a8c8b0828527064e5c358932f24ae09844ff86030d9216bc50693670b5a05ec701845f07fa155c508838306ee4d7487487a30f3a119426d87790fde4e6487983950866188a9c1d3670d620a14351916100ca4cbc92b93df142e4cbc2d78c23016e167422f83ff119a30e29b3c17b050a1a8c8b08065284e4cbca12918b0d62495c2d786ab26ce097412f8a4914062894a1682bf27a64df618082f513724d0c50453678d464584032828526ce098450a932f0b5e2834200939702f616b470184170aae4df4508838306ee43a29bec5ad0b5e1ac499a8454a6cf1a8c8b08065142e0a1499785af184602dc9c186b124ae4f7c2ce88cd26fa30e41ba84548f4f23349ae814b26ce1e9aa1ed1a1037d50ee0a0806300ba044c08a8027287305f40c18294a86f44441c790e6a6034c047f182051f9550d60ae82f0a867128423b534d89260c1c911912f258138fe25f934d1c7d205e243810f102d50c625092b8a85f4ae44c9542d98860974521542b89364ae2a14c6ab0d460f4c3435343862e0a049a15427a84e212c12e893ea84f097c1308832a84b50944a0825d1099509612f82611069486690c894104ae229290cc25b04be224290ad219242950861fd837728421362a11c53b0ad1508693e920ca7cb10249f7537180360e1a05ec0bd07f62332748ce9127c94cee12889d6850b4dc414286a322c24d6c99d806513c91d060b583050fea1d046fa541f89fa140c2d8541d864645f2a0dc25111614dc6142929326e24d6aa0cc0c5014a505e20880e2a8230eac23b540d8afe166aa05c27905d950160bf81830575500e964864105fe4ffe3ff8662a7cf130c8bb863f276f1eac3e752378aae18a22b3c53b0acd380e29d85649ad7155c31348c78b56380a393c255169118ae12a89d887c305cc3154285918e16bc393817b1196233c8c582850d461ac41f0916124ae2db45af845b1716119c5cd8d6b08ca2e526b5c9e502de48dc315c6d3057e136431587be87c31c9c4f28d6b07c14eb653b8305173937d636085db0c4935ae39382850b5e2ddc05b859d0d62495c22f8b5f1716284e1ff88cc87c30a1439383e10b5e2e5491b8b7713ca02dc2ce86b124ae1184a068b5e87c316bc5bb8b95246e279405b859d17022e6c0b886cb09b21eec3c383e106ea1f1c3b087bf0fe61aac35186b122c2495c5b68b5f057e1d8c3018a131bea1894179854f173a174c3438417079a4e2a393c72708d235aa9a8c3c31ec135ae14280650e4e0a142d685af02f6167435893af0aca35ac9db93510aae495c9d6845f07064f9c4ed89e1057e0ddc83e53e784d202dc4668b68a6bb04249ae4d6b86ae1c9a315c7f30c56174c94b4727850a4a4c3938b6b00ca35aa9b7c557142523461b288c119ee22ca393c727118f0194142472782f616b42d4929311a216bc11593e7050a1ac4393826902e64f743df87a126de4d9423088c6a6cb069c9b2536f84564a4c9f3872702e64f743df87f30d9e0a1435893510aae284c92b93ac8e4f4a4c2d793b70d9e276c95587bb0f0e37349ff929313b616740b8837926a109de3938276a6cb09f415d53218d461ac4a0848d1a80a09a445b88b90a1d231e4ee89d724162782462c8d111a6143a2e1c8c5118e143a142c17b25264c4c1428b6d0b862e54990935588d22e6a990c5af050a2ddc949931302f62db42e18b9508be2e2c1bb85ad0706) (ReplayFast.packedGroup 6 0x155ca1d94f30662176c50d4a2596e20294056941d06ae12bc9cc8469050e117c04e80a9098e485ca12825f265e53d4a1d8a491476033c1988e4f144a53ec5255217814a02b423486d1067250741ab845f013a02a425784c713ca208c41289e113ce4d2ca1d84c30c0253c48d98331062e277405889e913b2167c8c68641242d2dc6056941d095e4e6422f846916e209a412e8251119e2e2c5a88b9b28760cc4a788b9d1c9e2ddca7dc5db06ee53ea5b8c0a5015a50741ab84af273211a4143845f013a02a42638b6f29ee53f45b688b90d92155ca1d94f30662176c5b854fda84a4cbca7a82612876033c61c8c230662393c1bb8c4b0bb653ee87a8f99086a43129ccc35708ca02b40529247a48e4e64134825d1701491e9238a0e8da31b4436694f9949209745cd52479462097c4ef51b3868e4a240b391b3248d53de058941d06ae11a405680a5013a02a4263828729ea276c5b6934b016e53c45b254f5a84e50949978347047e059c8d9c1a9236553c626394f0a9e70d5c22f80ad014a131ca798b6926961e2c3fb878d231a53c45b254f386ae117c05680a5098e4cbc1308a110f161fdc3c6918d141a53c620780cf251249b29cccb67273230baa5dd4bb21c12dbe5b7939718914dc62809370a9df285c5088a1929db167c3ab54eb89fa0f82a74c29d052a539e2e5828aa83b02b4052941d2625539624485db21490156826925307060e1427d8055251207f412054e38712015439654e180a2019aa6fcb2d0aae2caaa6ec5810b350ca6194917886670ccc25c94db815a0512226c44d0085040e28e842f0aa903f6081800501f9536629f8568a9af294452f825314ad535629d931494ab0be452a54d3864245f2a65cf85071e3e425ffc36529952cbe5488bff05fe309a593ca5716320bfc5814ac794b62cbc2428b26952f0be45634a8b95162a5aa68c6cf0d8a312aa67cb37167e123452e4a5b8922296a46fcc4311bd40a60e481d520514e2e9c5947f20e20e3483e54818392075481b533795e2094c58b4c518a36314240ac4831029161e2c39336988f1b2c62353df8c9652029b2c6c927bd4836308936498cb1694906460f8c1e3192a07c611281d4d0e32793428953192425453878c2e0ae205cc54b270d01ae03580b887bf13141ef54798b3251e26cec5bb01d6367260dcc1b05864e12a3cc065291e51e2a66c2950d020a6aa65c5430a1d53268459023038e3f52a63d037038a4032a62c0392965530e2918568a983260c4c7841912e5518ea31918aa97f01448a554b98da62c5a549cc2d1526121c6154f479e9a3d1c1c994b9297542ae1c68393215552f60279496a977446c2178fb6a97310b421c94b7038e3eba7a3cf4d1fe23d1c0e391c121c14056a5b90151e8152de21684391e753d1e7998f47038e3e2aa5ac033006a3ce2a59c52b033552c61258265178151e6a3c828697f30afc57c4bd597aa0af41618bf8a95f15140dc4c439886092c1328bc698172a8c17b8c0a91bf237c58954ad8d9e4cfc26b548ba9162c5299bc545266d52ae29d85250ad131161e3868697ab31141608bd4a9532c4c57e82bf1679529e0b9816d14ad52962ae855b190536a60388da8a9470c045b64b6196ce29bc17b8b6094b7120c52d54a195d62c3c1298b2aa93f146480d549d849e099446e549b9ec23dbc2168f68a93322a444582bf1121525e2a281baa92b525421c842f21255256839843120d940562179014a92716ec2f14ff19fe23ccc2188ff6a92305ac30082c32701523e29d948d8a3e15a2621cc43049e2edaa45cb0705ee297a46fcb3b04a62bb2443c8872916250412788dea917099412588ec910f229444382531121522622a846aa90f4e3c5a054859626297417b8b04a8c3060ca3052e98b761772105c06d04164ba2a41c17d0326009aa40c31905dd51fe9c593cb87260e448334301860229dc17a8a8c9f5b3eb42168f88a70b4e1420393caa7c3101c9f0547d8be20a72158c6050e8a0ac2a3dc407278d51e635186b128ef17c431d53a187560fc2180c30105ee2d8a348c69105b12ad6a028ab4982f082c9d0444b8c02112a545cc1705f20c145454c17982e0bdc561547583d6045c18d82eea8c70cbc0f5828120214a1e05393a298374a149438ca4951f306c17c8305151d306e56482f7183546268c4829c97af019435191610afe518c35882b9035e50148948287281e2f5aa31c287184a0644a31546b9362286aa28d46b04d25142a39c5db091e455aa38c455126d51be431825110b151b60c0817d0451069602481a497af165c28749b1936226cc17f8a0694072f5c5014c478d9a311a4d8c2f9060a26c2a34d30b28d230baa35d45104a22f2aa34c251178127c65078a3104a627c2a33c17309b1467e8cf8a1aa8cb1654287546383be013c2b354458fce197a5ebcbd704d25112a30d43f004d517e0ef945d80ba06fa37ec6fd09ad516e36586011551513e12989ae97af513c5eb545986420d528c4c3152311515e196829ca8ab095453f545384f20adaa28cc4b04aa2ef2a21c603057e4e029e0c0492781280e4ff94431405513e12a8ba0a89b1b14933544b82e2512a9b1c6cd26c5512e365840915514d8636583fb26c1512636686c9142d511e4258253106551161288ba4a887094c4f5519f93fa094c5254a15942a467c1349444942b))))) (q (q (q (ReplayFast.packedGroup 6 0x315c6eb84c5097e54941fc879b154e315c6eb84bf181a1cb41f7815d06ca546423c84a112d1303655386ab28661aac358879b154e315c34a868f097e25a44b588c708ee34e423f85d109022aac0918271181a4acc17f874d0ffe19926ebcc57098612fc637cc73098612fc62b83f9154e131462d8c6f0e5a031451c840b192131be26184bf09823224355943298af11a422f851118ae126c26084c3191a12ac2568c710bb6323a62bc45f1bbe0fe46eb83f908be144426284c318de13142618c5718bd54661f7872d06fe0574326847e9c534e9c1f7464d8c9a19442874aa7898a130c553951b075638a462f83f9097e316c28891f118c2176c6374e29898612fc262846918b531be2328c4e98af176c8f88c60954f546c1d5879b0a2213141fc95292a3238a422b845d23e2315c637952d0866125432e8373154e37fc19692a11ce154b6a9484c52a360eac714845d08ae315c1df95210a2138a6a94951b07560efc28884c5097e319c22c8c531c52548674684311a8138a626284bf2a360eaca948c6708b2314c3cd8511086610a41b98e28aa3354a4a8d83ab077e316428895212a56131422e951918ad54a6a8d83ab077e316428895292a42117ca95552198b21094a908e92aa57131425f951918a554a6a8d83ab08be186c2b680651445549e29f8564aa4b116c629551b877e377c22f83bf1bbe316428884c1097e546c22d951918ed548e728838d1c69548662c85111caa1bac1dd83c10ece38d468185192611547e22d8c76aa3712fc260951b098a318c3cd83f91932380c2b2840b0a7e28fca8ec0c507e9546e1df84611bbd546674f84371a8d377e26084c31916130c26083f9097e32242888ddf191a54642328c70aa33130425f84c31912176c8f88c8e9bbf130425f84c31912377c2058a36aa2f380c2b2853f07e9545635883e908a9544e07292dc9d3300f40574c5998b214441c98e989c330e4470c4cc39c5e10a47144c5987a20f341dd879b19861e6c28883f906e6130425f8c590f2a395467c8e8d1cba34ec6a69511825e1e04a87c7b50931316626284c1098612fc3bf87b32a1e33f46768cb909320e8c1d4813100d2332c66d821d0ade4a441f991df18c6115c62c550f8f661dfc26084bf1a9a398ca858d2ca26700fc899550d8b02160c23b55078b06143a756c7990fd10ea626284c100e215ec1d44e999d3238a42188d249d33379471485bb1caa1e443f18dbc8f3714a43cd85109a9b13142608d4c9cab130426185bb08351e6e28f8e5507263a4c26185bb098210b420d879b0e12351c01993249cab147c2788e35072238646ca8e29097e118422d845f1a4a3794218862118fd361e0e993109a9b01bc1d145119a9a541c71d803307260e347568e550a7e365474c842f2a121bac3b3836d0a2214746c381dd08c215aaa83cd4d0076541a71bc12f2a1238dc24c550b825e1262a84c4c1098603ac20e5507898a130425f852907a244cc68483cd077610947538e6d025e01bc24c950587461ec637287b0aa07117c62c4ccd8a3a33328dbc173236d1e3e01c804f0f1d540602b95009f9f182c31d4ef19f9e08441018ef0a247448c0df55018a960e1a96bc51b25ad44be2a081bc85b344bc16c54ff8d821904910912f0cc553f62e485c70d7953ee0b48307011204daa7bc64d282153d631f84890cbd181e30486070a1d53ce0c8829ca8cb163ca32502d8daa17c481654498c1a495aa12c6cf02e2103426c49bf937e2bbc4e78251162927c6a3489f080ab0154257813f08d243640a28331064650949d1944900c64c4aa78c583076551265b89449262553be2a386bca9974b542b2544980ba48fc28084f90aca389aa12c4af00aa50760ae813e937f50741348253137d5076573825513894136929823f0b5e41329ccc40f25054d2e962802723a6013c11f51b380aa12bc09f846921b246ca757d4bb23823aba996cb1713a209a45a052178386073c81251b3822a045c0ae9291050e1f42120c17f048143661968144997b442488e846f22352d4620c837721d9289620783f29423532c7d4435f80620d7c0c64a0da1ba10ac86c405580aa0f445124055a83a0d5c23480ad014a027405484c700aa28340ae828729ea2794411882523664d2a506c4af283a11a4232809d0152050450684f709f20a3c02e80f5004d28360a083310bf6017409cc5091979015602a826916a101562348139078a103c1fc85d306ae117c0528055141a285c5088a190b3e1804a2485570c461fdc873c7a50f1a484209cd41d06ae119422f8469015a029404e80a9095e13848f986a116e250ec09c8293051e0adc02e92d9197a17ec278852128be53c4873805529de2832873d0e704be09a490b50e7815a02a404e941d08d211948f984af16e250ec09c805d197a17ec27884e10d420a3c15b852108be365496c80a516a24e2c9968a48997b142c95f80269873149c65e859a96e3141427b859a96a35074056809d015212bc263825d04a2233c4658b51236605748e98141051e03d202ad39906ae117c05680a5013a12bc2638b7118722db499794f100aa308c1ff8377284a0f2c8735425a84a0f2c7c85425886a0f2c85e4b7186ae11a405680a516de155c51285d30d9253dca794a3b89fa1592512d41d06ae11a405680a5095e4e645b88a2516de53dc50b88352892) (ReplayFast.packedGroup 6 0x117c61a8c8b081628dc062825f250e2e1a1f5c11507d6045403084c1097e18d464d43eb88be130426184bf19121b6c6464381822a01842e985cb02a60e0436d86d70dbe117c35086990982053434784c3191e30d464683eb153a130c2608c35057e0adc5f643eb8982130c179830505f22ac48958c108703054c08a80610c6a4b6426084bf1936130c64484f509fa32642b285571c6a3a4c22d8c77085e351a0a9c1150d461a7c1fc83ab02a50dfe1118d6282a70fbc1f5872c822b018425f83f9022a054c305837f070213d42e485f907e638a428583eb0e5a10f463e94d51819142e03084c1097e142a2fcc0610702054c08a84c1097e0eac285c5ed18ed0e061bf860b02a6045403084bf07f20e04285843d12d22a9c46383ab2a31142e1b383651c510e061bf8153022a018426084bf087a31da1bfc0610c16142c1bf838102a612fc260897d1312045463b85ed13160eb42fc850e8a17130408a84bf02a625f463b80610bda054c305897d098212fc28583811312262c1d6850f0c261152285c50b00c10e060a9897d0982045425f8c7700c217b40a9897d154e12fc26089891316231c1c04aa78a4e01821c0c4bf12fa054c26083f9070125f61fc8650900b0eac932460b8c16054c26084bf098632241d584c1097e130c64483f918d11ae695e803101d2461a305c153098612fc08a8c7309821284644415382a612ac22f81150982130c6ec8c7082a70fe4270411587f2182c2708115095a182a08ac4c302a6045430584c11bb2323a0a9c60b1bb2054a296c2bf0e81054e030842502a6186c29685fb1b4e182c08a84c1097a130c1fc914f0d722014a7e8c8b081628dc6c98286900b1a6426084c306820d141068caf186a2fb415087408a5b045403085210a5a13c46ca8c588d7313042618dd91561182e08a83f90c16130c25f84c1191219461d58c688c17045426184bf0c1632540a980610ba61a6434a868f0902197c40287f31922155c311460b898212fc26181151912129426084bf09863224324941087d3048c32a82ec82a70fa42618115097e182c5598c9300c217c464a84950ca2054c1828355186d054e08a83e9192612fc261860b156601842f88c95092a25fc2f4897d0be6231c2608c890ba61a540a9814d0d1e0fe433188090e1a0eac09b872d018a036451c4651898612fc03085f1192a174c34a8153029a1a3c179828f0cc6473440487ff10162fbc386874d0ec204dc3288c3706420c345c48c1329f6488c51c9295178519460a6868f098612fc1a880d9057a28e40328b308c170fa425f81150986324c1fc9163186e182c1968317171249b41228bc28c17130425f84c3191204641f6c4a702810fa66ec81150982130c35c411587da0fa422f84c1097e04521f6c3e902c612f403083ed29fa03140ae84bf07f20eac6ec91e307de0d941bf8aa70c161af432885271902143a553c42500c21e6e29385fa87db0fa435883ed08a9142e2968ca487d32a9c1fc879b154e2ffc62b806107f2118421286ab07d211fc08e812118d216bc1b284bf094a142c95a91611429315e1fc93a08a1713e428585fa97ff3764553c3f9154e315c39683f108be169c03084c1097e26242938bfe994b148462c4c9f8a4217ea62cd5230726386262bc45f00c22a9c25f84c113120fe4a8a83f506fe2912553caa700c2172c26084bd097e117ca8a94fd068a08346578bf3054232c2553c3f907e61cb403084f529aa130425f8c0d1932117403084f529aa315c03085cb0b722a9a62bc06109ea535460684c1193e15745eb8b38981b01842e585b90b6a2a9e26084c31cd2377474980f108461e543bf83a91a9a37248c98d02948b0d9c2939506933b047401349998a7e36523cdc3ab0e590fae0ae83eb08fd1ae62348c8c8a23490c1a8406187f22a9c62b84c5098212fc4cc8c6300c20e063968115818a28fc2058c9880c312fc4cc8c5709820fe455384c3191213146318e2906fe0e0422983f31312262c60684250f361aac35c88c707da32642e8840b147e39aca1f8511156e48fc08a8373007201848fd8b3729b23d1a288c4c1097e315c4cc8c99081628fc6068511024e51e426084bf156e109464e84bb092a54824ccc99918b2315c553879b097e0fe45228e2906ca3294396951902ba2674324847e994b2a9c1fc8c5918ae26645228e2907da1ae463484bf194a102c2528a47133a375a652caa718b2315c4cc83f918d212fc2528ca6948b0fe463484c3097e129464a499998b230342128c57154e0fe44cc846b148a1aac2d5847f02ba36541f84a458e5a0fbc0ae80cd08fe0e24354869f0a7e18ea4cccaa707f214443cd8c57181a31642ed84bf1c520d9452289992a31291662b8c0d18b214442ed83f9154e38a465283ed0d7212fc2058a451bae266623089989baf0d944064ca5897e11846524a45897e11845224c81908e102c4ca4c6f87de0fc4355925c98d311dc23c86ab24c5316626284bf18ae130c62d8511181a316463485db08c2319a050c1230141316662b8c0d154e31643cd8511094a12fc26284a90986316c2128699029a477c230952b18ce4a3c6108c0b28864e045ef82c3270e2c740d78564981b315c26184bf18de375c6068c57154e12fc22d8c811bbf192425284769baf315c26084c3097e547c6444c0d98ae130425f8dd72a3e)) (q (ReplayFast.packedGroup 6 0x369a022c213008930de147828d203507e694881f900f208fa61ac3d302813086a07850e983f3b6c0978f3e9827030c11f4c11816e463493e9424981b161410f8da0937b05c44de4c0b8aae4d9a5ffc1ef10252fce297819a97df13f427a856497db461407e4bdf834e08fa5eec60d05712f1613c91cc9787180491b4a1b9436274c1348b18943709941338a1a974f10cc9844ba1999204ea5cfd24124152e26265923a970f17341454ae381864a1a559c59528c52ac62498aa985fe4b02553c5bb01d64bb208ec11d08f10b7e16f828a953f0c547204143a3e60f2c0a14a9d8dba0d5253ec32106a527ee95091ba86271b64189835493df0c341a9477983ee01e43bc49b7a92a526a466c731215642d23d6c51703111e0e35894bd05711cc6851909d0722426a341c3fd0b3e23322bac5610ac6143a274d4f107a9138e28e851720e10f8e28a949e87bf13ec2798564848306041204337868a4f148e642cb84f60ad2045d23f02790116015812d01250006000804525de38b46da404580020bcc0af83470682011410c82250d06337c691813d025a29fc1a58de2808b0d0c1a380450d0616140ff801f00020bcc1a294e8808b35840008343068e01146da92eb0b0a087c70e81ff19be01bc016820d038608041798343068e0d04691809b025a061c53f8a7d011609a4541408b8e3a1ce439086f904d60bdc0454045841a0bcc1a18345068e07841148083096e374c1658ae3173d00066fe80470d0636d410683470682000402291691ac2070c1018acb00ca39da022c0470d0636d41068201044e088c66f8d6109c600b40e18e1d0fbe1cbc96940019bfa08340ce8001008a088c0ef4045800237f402386831b6a08341a28347008a081c5a383371bc60a344db4337800208340ce81de808b08340ce81df096e374c719820d0d4e0d1435a83470526378c31d8e39054218845d34001841a38cc0e58dfd008e1a0c6da83470002337c8d382271ac2080c5654001841a38cc0e58dfd008e1a0c6da8347008a387410387df15961cc439782230f061c646b080010f59011e10e92ee808b4c64041820d1c66072c6fe834302c60cdc1a38341073a4bc46da8683040e2b2c5728ae70446358401687ad09d21c643908049008e011439786f91c2e079c2ba89bf01a6038c04583f907c605ac08683df15d1138e97880831ac2392c0169319041a138c0248e1713de378a271cdb5041a1a0c0e184e293df4bc43418345068e466c29f805107c60e247108a9d13de2a7c06c89eb057e11844fd4a9f8782337a4f7c20d068a0d1c1a08ba113de0a8406c84b71ba52a760328a378a7e52324dbc2a11ba5067e2d293d882931b2c2ae82c1033e025455487ef02924eaa4bec165136d1eae3d583f912fa35fc0b284c7099a28dc02181dd234e038c5114a378f560e446a447ab9cf60f0c71887ab146e010a4c4c219296505e60bc806d0dc51eae3d583b91cc91eae1e18e31153a0f2c67f806f1a8626243d58a9f232e3aa254fc7ab12fa35fc1498e11025a040438186f5012608048b44a9d878638c40198d42933b132c26684bc92fb25f471883d1133928de1c78d48933b2674718897d931225f46af499d933a05941fc89b781c6131c2668a22933b0f0c73d4989898e1acc266842513123aa4747842f0e26466c31b9488931310b4747497d92fa080c6e2497d8d6e059426584cd042233fc8c9823f07a20f2c8d48e311cf60e3472649698a363754a4947ab81d63a3a3cfc0eb08621d0e2dd842089d301b4271c4e909ca138c0d1c1a303cd13a60c5870b0e3213a439781e68e1733640c546db8172033ca804699892605b48ab46958912200a345c68b0d121064227847102af1eac3cf411582da1c2a030c4c30982131408a81572a06055c22f80608a17102c62a406187f2055c24d850b022a018423492690986131460f8c4f0d32317c8f8805509c2318454f86a1060a14b424a8bdd245e383a285c46502ad12f629f8382894b04844ce4157898612fc262811518b6116c0ab42ad8c6e549a0abc4bf098a04540ab8aa712ae25542608c6300c24cd427e82ad0d4e18d451185fb101a129490742ad822a055c25f84c5266a13f4a5f84c318b6114c55384c118c6018425e82ad0bf6192425286bd02be450a156c115097e1314261846118b5055e03092d9098a12fc08a80610a161a5455384c318b6116c23085fb251e308463384c118c6174c34c814d02ae1a3c62c854f0c461fbc3a186db27020bcc6058123233a4f8c13882ad17bd1b6e08a84c5097e2a9c4ab84c318b60afc1618bdf163a185c2c68ab48d2b12fc26284c318b6171c22a450b822a131426084bf18c6129c28584bf098a04542608c63023204fa305ce0f1bfe10d468f45f985260a44176450b822a131426084bf18c604641e0847887d747f43314153957e102c4db411582a6142c08a438183b615b208ac4bf0982130c644845b097e130408a83eb0bf21a8434a8bf3070230fc1618b3724ae2f140328251147d0e0608a83eb0c360e0430580608d2b12fc260811507d617e430d838100c20afc61f860b8db21e6a2fcc3eb0c161fc43f3850b022a01842e9869509821a3c25f8c99081617e451f86d91b2632745c694190cc20c1c55b460b80c2174c34c868f0c4917e61f5861b022a018433a86e08a17045426084c30dbe) (ReplayFast.packedGroup 6 0x1ea44a18863094e12d4a3a89391266244c40194709287250441a82611172250c2cc8946928720d424089411c1e2244403893d22ea1ef43f386cf07a60b6c6eb927f1271201e1e984db100d0aa641a89411c1e224413088b90552250c2cc83c70796175e4a38dfd1bc625043618e0f11223754498883506ce0b6c24a89370cca49fc2eb4937906a02dc404878d231a117c49b4dfd88ca24ca4a1cdfd1282098445c8599128e1b0c403808307a6352410f822710c61f440ae927509c224e4914848d23fe244a403c94104c222e42cc89470d863754498859f080a0d8c1b383d50902126c257893910c60b6c93f88070fba11a42db855712850aa64a088351c1e22446ea8931080a02dc49e81710d9e0aa44318e11128e124c91687bd0fce385c16d8dd7253224e270bc1710dfb020c37e4e11928209842cc88b89baf0d9c0508ab1122523e60b8894104c222e46ea8931080a0d9c2cc83c70796251c24982db22b24a642ebc63d1bad0b6e4a0826111720bcc17f8913032207ac11442a982e2250413088b9112237544988405016e175c15484811b7624e42cc8485128d0aa63678dd51262167c26b87bb0e9a02b46ea8931098a16641e389471b7624e431f929905e644b4900823f0fa2244c0d381e10676044496482db11f20aa437445d79282098445c80ad0d9e05c4448859f080a02dc40d835906c60d941b383d50b32120425384b5128e135c93394ad127224cc3dd87bd0a9e14d431f87870fce197c8f585d70a260e7c38b871903220624166449f893e36ea707c94104ce20d26fec1691bc746cc4314ddf86ce377a6eec4a71b7537562d78dd49baf11dc49c468d86ee1a349054dd586ca0d9c06783f69ba70d8c6e490d708623e226e4c3651b8a0e3c876842f1f29371688b842f1f6536ee08c9274848b36ec4128245105136ee12e941a9b2735fc4354d8f86ca0d9c2ce859f07ee252a6bfc145014a20f40568d6192e6098445e4ce586ca0d9c05a80b719c935260568b709a471a8c1e584e08f2f033c3cb4d1f920233dc4b24ce592961e5c4714c439eea3dec2378f78984318fc8bb86c10bb61ea49ff4113822605025d7d39305392d060ea834b1fd1151e2a3901303aa3f5a2a3c1d1039e42421ccc2f928e50e2e92992731c9d07be1cc8baf00a20d941c59273019e45b40bf92532262151c5a08c43262607bc610821d0a4e0a72621c05106ca0e641c5927302fe033c92991310a8e45b45a0806700224e2453e929087170e645d780bb00a2393c1c39501229613ec605823b02ba031c061838b188629f49ce835298874c4c0f583472272118400984fd09e20a2c22d829505360cbc2fd4a5b94b6533a611c4b308852d061a3805f1682486a5d7c051007253840618baf181749cc8a5823e975f0d1c028803929c2030c826921b02fa0d94a80913122da151c5a0c07d253d2c8633d86710d792bc62938c1887330e64578934514fa0932578c399268a0e6453e89be8d7f0ae42a3c5470c2e36520a4c60302910e661cc84110d7d2b9e367855726d91afe1cc8d230172031407186bf018a038c8b086a323f11dd624881148d7f029c66443999afe352469180b900a20dd4727838709e20e6406f86bf15ce01441c391610db229f495046bf80be2bc460586bf08be310a35fc55d099e347c81b81c921150e6602883871c9e35fc6a48d2301720dd435f845f16422d0468f8c0b26ca35842ae814b07321dd43c38baf177231946114baf849e36ec5d74c0b9892093c5dd4b4189e2017c5784b2189e2017c46f8af198b22b1e53e819a8d7f01441c384fd09e2393c9b88d7f00be3524691837506ca2b9c1a0921b101a48fc22f845b06e6458435f86d90bf612ec5908ac7167a2cdc59f94e516512b1e5638af09643363c67285b51d5d2bc626887bb0f0e364c4db8eaf214a18845788c6516412b9e58a8ae716822c3460583fd0f131e246324db59f5610bc8874d7f9a460d2405c8cc91afe029ca1e8da188be393a6bfc3491a4602e41ba8cc911be05cc36980a71b4235fc5a084d926da1eec2ab878715de3194a0b8b1e9b430fe48df8d1e9b272c6c6328aea96834cdc5a04d7f8da605cc132824b179235862ae936c9a93348c29f91ba9a87124c0b691f69a47348c23084111c9d348e8b18d23018a47749ad4d2388c2393a68fc8df07f64e142038bbf0496363a67fc8a3110a094c4474cdf8afe160435e4cc999924d6a66cc07527e93326989828718250e2e9399387071632c62a382b8995f165c2c8850e994b12ec2744c95846648f49484c93a42a49e2625ca4b04c6312a647c6a122c132361328a0e9833462c28785850fa1174634f85d0952f15fc2c291bc951b3fec54b8a8d060a306254bc2f7152d322e4dc8251150517be2f385ef0a1d0c9e1938352990349ac94043ad875a1cb2524d32d1492099c1328a18949329241318c4896df2dbca7c9397269d31ce5188b2b04c630ba62fc26704d22c3a62ccc5903aa317a62ccc7318b23efa639c1c918bd2ec6a588bb1049e30ba638c23f02f650320fcc58503f12ffe06c92fc942f08742b747fd8a062ffa126c7fd18e209341258a1698e327e41318bb898d3369c14a4c6783ae066a630c5190a2a4262610c36502fe152c610913098bf31647dc81cb1fb531660e8921698af072c81149c1938a0afc4e04c3f8a4e))) (q (q (ReplayFast.packedGroup 6 0xd4c53e832310ae2164259c24910f1128e12b806510a624f408888f1060f09544d34257860e26a422d89870eae1b2c457855d04ae21fc0b684b30586044447884a306b225842b5c5a5284112ce0b6860106ca0d9c9b0944b28b6258442983f92859095e45784b3251a095a259c4a3024e235c19684b32355128e00e801500cd0c1e3ab845b003a00543628307094615ac454889f090a019c1b283670bfe1eec26883f907f650b444a45ff913a1e1c3ce8359112a0fec908859f114915ae2b585ff09de09944d145ff86920c8c632456b89ee13fc2ae856b0bfe0b0c160811109de473c8b086a10572243412788d88bff049c212928d09de05cc1b18365271642447b683f901d603f49b1945b0e0217fc6744307860e2154472826510f1239642a811110b2093c43c43078eae1b1422d816d092647543df87f311ce0bcc1838305022213bc8e783550d420ae44728e39110523960888c651c62239447688d905822f0a718c55d049e4ff44864c659c62093c4d148e78eae116c28484f70a0a13fc85188e7130a23144548c6512ba3754477824b1c71319624986c502da47543dd87870f7e1ddc1fd837718ca23bc08887db03aa39a2473d0a308b61d5c73b84ff09ee15ac24986c502da47543de87e70f761e1c3df87a10eee239c44e88831c720d243ed90c3112a0fec9088e690d26188433150c39baa221a734c3fb22fd239e24986c502da47543de87e708b639a4861927f11cd430e08891cf06ce028486191d118b1430e2848025022213bc8e7832106aa0a6435082b90515239e3df87f312f618042ae8629058604444c7824f11cd428e22d87571cee124c362816d23aa1eec3a687bf0fe608048e890c321e6227c8518990a1e7124c362816d23aa1ef43f3927ea1870d8c2508442a14725ec300855d0c520b0c14d829d09de09c418692b3124139de24986c502da47543df87f306ce174c21e91570c7a18fc23b897b1322227c2ae878a9cd30b0c3ed475788b625fc734899b1142265c732826710920d643ab89569cd3265c734811111d2019473b4e6980ca39a23e5c9431d1e39942ab87caa1370644a2b44a3894636ea4a1c3650c02180c4a1504d862e49c27fdc4c3098225ea7ebc41516e10d661b2836706b12dc61b1836707aa029c5b8413585fe04d27dfc36511fa33dc4a7493786ca24da468c8b1067e16843e686010c0623422a8c6030aa13ee62ab890c9f2b0d9446c8cf711c93e266dd848511863d1e05690d89d5351143de4e9781422182749c6d30d8e267a194c32909dd095e12b84ee9d1f0ce419f811111d139ee4c580a1124539de12a88489cd309a44244e658b3e16844ab8dd511d139361348255022213bc8b188ee9c9710042cf94ac9c83210471ac26904aa38d2259c4b5096621fa71cca7d09dd38d608888e49c6737544714e31822213bc54e88ee9c5b16844ad4e21923a02844bd4e1d8c7e1b1c3314e1982c21af2708c51d27710aee30682ba9a870444471470780561c1a4a3c4f709fe15a24a0c26909dd24f613489a690c70bcc4314939a982102c420493182ea00b403792329227147474b48b9a2c613ba431c34b06a613ba40dc26904aa0444458480785e60d2c54e84ee8fbb22741bb88948f8309e415a47378a3a062a2dfc5a10b3e25746ea88ee834b14e40d24551922233dc4c344e99bbe008c1b184b9014a13a2277c4ef0222019444344ef822244a21acc41128590aa6249816d0d8a45dc92291d482230d641548111252a251c2a889130c82218c27789411baa24c47088ae3127a10046a1455186b213dc282859b055204441ac929509de251c4a088631baa24c41b380a112722b8c49e816d08024a62277c2a902220d6494a894710c6030c17982ff060e244c45c920303d608e435582eb04f214340c88473814e08a2238c49d100d0e7ea3c9202822304441acc5991c21044615492951c22030c9138913231e0fe41008dd51262131440d80d304560d644a386411282167c3618ddd12720444571893d090a13443dd87bd0f821ea496487e70fba11cc238865f0b6e0e7c2df85130aa2156c277873704d5385ea3c91bc9c230aa494a8e1100ca0aa2708d2191171348e53e885685530aa46918a7d16e1323e64782b69c1f12fc26184c512ae117c4a74dfd86ca261c8b086a108a9378e1b3810f021a230c05088b49baf0c348be4d23a51e0aa24a1c90919ee25fa49bc82d19ee2102499c6cb09a123e61b1836521e6430c21390ee912322444cd86cf1345224636486cb132d20d6a1b90d08dbb1b74a2c480786ce352a37ed2072459175e947859a888f111c24684931315111e43b848510e90b6e16d8495092625aa16dc86b091e21da154cdd506ce20d449882a90d562504707889104c222e440384771272111c43185d7127a1bf42cc89470d8618fc24682db126e199237ec83505521aac7078807088e218c2eb8d231279175e1b38477127205a44a088911baa24c420280b70d9e121c37e836306ce23e41ea444786ce0aa4355880708ee24e44a0883504c222e46ea8931080a167435880b728ea166448989470676190c08886c30bae24f40b884468baf201c4a0883504c222e405685990bad111e2628365255e1214a2687bb0f521f24238844728e1201e1548941106a098445c8e0f11221aac35883650902201c49e91750f76) (ReplayFast.packedGroup 6 0x214c7eb849b1326200c23bc45f130d04de262839f0122039c23f833b0b3e1f343c680b708be46344c3413588fe0d941b38481091612444c9899f08ee37647eb86a90c7a258442989a708aa13142cf84050d92261c87387cc81cf049c048833b073e095c1b283670c821b04073848105b6123424a8fd712ce205441e897324ea11dc6ec815d0d52252c6728d8f08aa13143e6941512c9039e468825701ce05b40b5886312d5039e4728e0f11a2095c4a5881505fe0e7c3608641021a0cec3e788e3022217642ce85a3026a1d4407391c90de104d61cf86c110162aa2073c2ff021a1c3c3a88137026a4884036802b01ce081c0f3925501fd176617f86c10c82043419d87d528061c3c3b087510bb204dc09a93a90e0e4aca3e7c641067616943e787e715512396468825711a737541ac88e3107a09544b948d184ae142427b80910bf60e7c1b182ff0bb63dfc36086410cc61ffc3a692b304e2049c164829b11a20d24111833491a313dc28284ef0642166a048cddf0121112e21888e48123095c048921308960ca641e89731ac209a419448afa76e200a225c091089622bc256845f0916475c6e4839f04ae0d8c86b90dd0aae5302457c8af01220e7c12b84ad23ae234402a886b10f221bc2ab837711f1234622f8090915f22bc04888d1081e219e02a886691a3112c048839f04ae0d8c468894b091612b44ad91d70aae372486e48d1915e103c04848c58832253a457c5bf012120561cf825706ca23ba3f7cf0911a63c5a225c091089616fe1b18367095a22bc1ea444b873e263c12b8967012212b420791d712a6155c47c837708be25ea195c5a50f921eec1fd84d081230e7c12b8365012225cc4cb898f102a120c4c18cf7121a128c15f915f05ea166446740918122128c12f859911850246448833b073e095c1b284c10c8602444a1896b1cca1f343d2832b12ae16fc4848cf712fe10641bb844a8b7f13044488e65073e250c3e487ef0b7d213e20c934686570d644248dd504aa23a2048c891073e095c42788d106b20cac2cf85a11296238440a848302223efc15f91cb0f7e16cc048432b9122213c468839f04ae0d944768401118a0cac477c6010c06347a195c64309820cec3e48e3f0f7621aca3384b91afe0cac27748c59122213c46888ed0802190c260833b0906134446287ba91db0d6432184c106760e7c12b894b102a120c7df86030f9238fc3dd886709a20fe427448d18c86130419d839f04ae0d941b3883d102a120c42089370c0620a43e487bb12660fe42008e29107120a62cf85a110723754414484f8c86130419d839f04ae05c420694250f76213c3008d7711a1213e427839e91a31f242cf85a11c66252a427c4c11c6a50943dd8365109e23443e488e78bfa1152468c59f0b423efc6ea8f94909f50943df87f30b7f4dbc25144dd8b3e1694476439f89ba266c25f884f0f7622444d185bf11ce0e7c462c7c90bfa21ee12b836529110e7e4d188ef02222344477811110f6264432189290c7e26a44d1850909ee141427f825f073e2312477c9a311de23f412984ee91fb21ec4c88643125218fc18989a891cf0ce419f811111dd213e26e899b04ae25d443d8991090622444d1942509a2213c200835912b921ee4738ddd10f5239e26e899b1bbe26a41b380a1125222440b682ff2499235e1ec88d691cb0d8c8678439221d2366216838d1f55235e1b183651f3210b47c048d3885a3c7226ec4dd10c70d5c27744dd9346137412f88d289bb13744d18ae304a623ba26ec8631346213c26e91611281218e43189a306c60d9c93484ef07aa22bc5b888d184d2213a457c023002a47cc90988a58b3202ba431c25712ea142427b91d7114a17ec4d488631322127c43d849509360d8c1b28dd307292296238899110c7103c4ae825712ea0d9422f898506ee106426d90ed0916015443d485da8f2304a3abc55d0582512a313c6250c4e180c7dc46938b32206c467466587f6101c4ad425784ae0d8c2fb8c228bff064411445518f221f8ca4944a3a51e13ba23fc3650c021542223c407134d0b561b387c9259218fc73d425788ca1d5c12b84a30bfe22946ea82d5088e11fc12e825f00ca213223fcdd50a1213dc011850509fe231445d93d3057e22cc0d382b504f207f492d444782e61b1422d82f3060a0c0c17c8857118222ec45a83fb209a136421e87bf05321e8413c920b11650b5645281730d8a070422d8201032211fc16a82f3060a0be414e843d088e218c332444786ce3e2474b84468ccb0d8c837908f1ed6040c7ec447f9baa26144ae83fb09b21efc3dd87770f421d34905847f121d0b560b9836306ca0b5415f944327964d6216ac19104021b1434991d50f761efc3a68665120622a40d3925b05aa2472349c3670902124c7c4844710ba11dc35492568ccb1e843bb8dd50d8a47543dd87bd0e9a1e1c3f3847f11fa0fec90886930cc911fe0c88dd506ce22a492b81a727e2496c35486b1056a08fc2a781e104e20574734847f25850b5615a81e104e20b52452c349114922a618a82790529229603291288f3b233c12988b08bff128c3ab84ef06a617fc277811106460c3419086c50f3a21e44768927269a233a3cec6c5097e142427b850509fe101c9ee87bd0f861f9c3ce88c5116a1904468479d8d8a092442c8ab111b517fe277811102da)) (q (ReplayFast.packedGroup 6 0xf6c18f83c721f9127e1b380a1093e2182259c30701220ddc23fc3671c41112e75184db1d05111e1b290f509b643aa1cac33f073e176c195850909ee095c2fd836306ca111c1ca84db21aa43ac887842f11b10e5628484f704ae17ec1b1836523ae0e5209bc365089633dc267813688ef43d41e390ea839b07347a6444b873e0cac19f844b091e24cc3df87f3012211dc47a86031bea0afc08884ef11b6249c1248a7d116911de1cf832b067e112c24789330f7e1fcc23b860308fe37d223bc36701420e7c195833f0896123c49987bd0fce11dc36594f5120d11fe15f89ef09dd11de1cf833f0bb6112e1cf832b067e0d9c048892d0142264c24189330f761e1c3df87f30f421b2c267830706ca269c2cf9211130e21ec67b86a122c224449b784ee860f0cfc1cf844b0bb60c1c4b0444b889611dc6ea847f11d20d644248255132d11fe23b844b067e0cac1cf86cb060e123c49987bf0f7a1fcc3f3866905e611fa183cdd511e20d641838852895f024449388db04aa20c223fc39f04ae0d94a44846b0bfa1a8467b86231bea3ee415f835509dd11de225833f065602441cf836712c2245c4ab86c10142123c49989530f7a1f9ca7a444b88ee0cfc195850909ee095c2fd836306ca475c748844b142111de19f850909ee095c2fd8091073e0d9c207895b23ae258448b85570bb602844a984db19790cfe12b833f11a6252a19fc32b04ae25dc23f847704ae0cfc1b38091123602844b3863f09820e7c36088150f9a1e943c6921108be259223fc25712d60e7c195897706ce024448d80a112ce121449984c10d821eec31f8815067e1f2423bc59f12e50cfe19c833f1a850cae12b832b07f20d941b38477129650b44b9840b107911de12b83fd12e50cae28484f704ae17ec195847f08ee0e3421783651f3111de195836508fe142427b82570bf611da23fc32b06ca10b421c838d1f2511de1c690f0865711dc23f84a708fe11dc195850909ee095c2fd839f06c60d9425985db132612bc4cf84d1217e0f644b0835910a610344d344d18bb60fe41b28367086210644c38e2911ae2582259c50909ee095c2fd836321b611dc23f836707f20d948cc84d1083212bc12b84b30cca255a259c3f906ca0d9c1ac8e29108212cc4bf44d187f2095c1b2836712a612bc1ac8e2913162114259c40d298111fe23b83f906c60d9c6a483d488ef0cac1fc850909ee095c2fd839f06c60d941b3847708fe12cc26885db10fe50bc24590d7218210641ec89871c522582268c36321be436c2378875092a50ba259c50909ee095c2fd8091073e0d8c49689210bb6122486f447f8a1213dc12b85fb01220e7c1b1836506ce0284637892d122e176c8cc44778656142427b82570bf60e7c1b1836508ee436c85f85db07b225841ac88530816269a23bc3f90a1213dc12b85fb01220d8c1b2836708ee466423f84bb0142245c491835910621034493447f86c6142427b82570bf611dc1b383f906ca466424d845f096610644a9835908fe2112259c36306ce0fe41b29199129e0d6449c447f8816530223bc25701220e7c1b385db125a02844c984bb083211da195c50909ee095c2fd836306ce0cac86490cd08623e0a195c36506ce0cac216838d21c50cae28484f704ae17ec1b28367071a439218fc36306ce432c87f842d220d0c4e1b390fd09b6441a16dd0df09b6435216cc603057e18920f1c117063e05020a3c1fb096104d6354868681cf097c124811109de0c4c46d4091812201540a34091828e039c28484f704ae02442fd886b026a0e7c2ed81e309de0b241b182f91efe0cd416c89b705862154032946f103d0b66571881f04d221e20f1c0e70692044442c917d064212cc42b41478656039c1cf813510ee095c435839909de176c16d86c10c82078c53e885705fa51cc331814705b1078e073839f026a21dc12b886b0732044442c84ef03c6348a195c257065636ec23f85d912d511fe1958dbb026a039c1cf825708fe364c4b38485088e240434a832309dd11fe1cf81350a1213dc12b80910bf60d8c2ed848f21490cae240839f026a1b04320833b04ae111c268881512d6240425f869508fe04444a5832b11c513462538137073e04d41b285d911ce120426884bf0bb61b04320833b0f921ffc32f44d1873213bc08885db09021b04320836506ce137471483f909a211543de86a10fce198c179835489bb137471688e0873319040b983988d2b0be415f915e8bb304d41cf8641131613044cb85db0d821f2a2d1c84f02ae1a5223fcdd506b2238c41e8973284a16848a6444786ca33dc09bc25708d504d604880e710fe168c04880e710fe04d41cf847f04ae25dc19d84bf0d9617644c98483026e1eec3e486f112c2375422346f18b3e269a2ecc09101ce377443f45a380aa267a223c5a311e104de365844709a104d61b3863d0c8634e44c940e784ae02440738137026a13bc6fe844508d504d61cf809101ce04dc4cf816d0d960cec12b8977026a47543e3876106ca0bdc3b182bf122233dc23545a38b42269a09bc39f0122039c2d181370d92269a2d1c3670c7a190ca098992826f0e7c19d809101ce095c4bb813508fe0d941b3813712c237542078dd911e2269c7148ffb132616844578986826f024407389a7098a0e7c19d809101ce095c4bb813508fe167c3e6877b026e) (q (ReplayFast.packedGroup 6 0x10bc1cb4023802a022412f88b8803b0054203840b04ae212200ac2d306ca0d8c04483132716007436e84ef002a0c7c20b8dd5224900560328014803b233c169836506c60224189938b07f2007445c82d301124ec42348996803b269c2518015003a0194122401d803a0c4c044801505a6186c011802503f642441958c6121320c0c974432b81120b4c189836703f64214848836306ca17c44c9938b08de0f1c84a43038456070416987e30fd61c943918dcf277240940eb8fda83f700941c7801c804b00741898089002a0704169861b06ca41f483c8515004a17c483f85bb0bba1f94373855f06ca0b4c83c842d0a6e154c81081d71fa500961b282d320f20d9c83a831306c6264c9c5846f078e41ea011cddf134d007619f82d30a120094011850506c60d941b3906720d241b41bc801d045637541cf81fb08da028414581fd20a640ec07885c506560c0c4d3432b91761f7c1bb87330f32108a181c1fb003a04446ea82d306ca0d8c04490670606256c1958377132e11744c141fb873e00740888dd506c60b4c836836720d20c4c838836503f6269c4c7895b060651fc23793d320de136c4cb439f85a60d941b18089002a419c18990710a6a41b40e0861b0cb217c483985bb0a261f4c2ee41fb86f2233a00ec379004614140fd801c86f30b4c1b2836301120054833831320e214d40e0861b040206447e884e3247100761b1801505a640ec19f801d09fe06fc80f831306f208b4044846711c50de616983632076407c4db81df045a064414988b1040a4182189c0890c6e0b4c1b189b70112119c4b94015802a0cfc426801d09fe06f4169808909ee0d8c1b2856906f213bc44390c30186256c11f86b10d464e2c31d846108d20fe42f889971d2605cc1894379a2c6022200ac015003a034c03340bd8b4a02f219fc2d506ca33dc19f8378872b076c2b4437985a602241b1836508ce25cca6089b720f241b431b838f21210cfe04483670142249c234899706560bcc17c82f7134e40b443c432b85a60d941b3935922be0fe4332848118dd0ca6302884e81cf16ec01a80e6860f0fdc20b42d3811222e400a82d3003a019c183831f88d20222183c31f1baa0b4c1a7834d0112186c51183071c9a256c230944906250c1e6ea8a23011220e4424884d08c251249ee8841060e20b218fd12505a70d240328887011211a4061834900ca0d3c04488070a1213dc28284ff08ce486416983f901c6029404180a7063d0b4e1a480650652022490c82d3237a4d0435886a3050a143431d91cd05220a3c23942d38692019419490c30112118490c846701860d1c1a7834d100e0784195833f113a2254450889b111a13646bb87bf0f76227c3d0874d0992482c44591cd04e2059c08582d2867f008c28281fd0432073c011850503fa08745a0432b86ce02840f588c323a2220c45e88c10832151a194c065128d0c7e2e188bd10ae378c3ba4313921a265c5cf8982860f492490542d59172022212bc36506ce0fe41fe8407285a255a0f1c6d528ed051e65b8e1082871d2438d41378d561a1a073c42d25ad024618883548113050c0a38089026e142427b850509fe02442cc85c3132e04dc12f84a281230d640f181370122166445d80e712b5078e044825706ca522409b83fb03c64a3c1b28257011211ac67b86a10bfa04dc8eb839f0d96192c27794670f7e1fcc16a85d3060e0f1c18c8686860f13bc1cf836306ca01949c582c329310b563138623057e3ee20f1c359011202444918861122e05b4048808912460e7c493859f06f1051e0a18089026e02441cf825706ce12a41ac84e9232a0fe448d89231242249c48b889109064f6c2ab859f267d050e0a18147026e024425c859903c622d20a3c201011204dc048839f05aa20c442484b1028e21348c9882927c2044216ac137012212e416a8261124d0b560f18136828f022409b80230a0a0d8c1b384b907aa105c6ea8147095d050e0a1881f026e1a4c40f826110f1050e044825708d6022409b8143082e375494791288287475c0a18089026e0e7c12b850900460d8c00a836506ce38a451182d5015e4c1c3428e91271628447e08621025a233216ac599026d050e09b814300460d8c00a8367114a0f520a1c36508aa1ac40448367082e37541fb815d095e022420b8dd5026e008c28293df0b3207ea044c45f026e16fc0448143026e11c41cf8257081e12b44a5886712a6256c8eb848b0aae445a0a1c089026e11c412b840f129623144a94089826e11c412b8089242612b4a6091d706520e7c2ab88f906ee3902044c13701220e7c12b8023002a0b541bb896508fe24742cc9213095a2304420814323ae260c43780af0aae122c0448f2485ab0d9426d90ed026e11c41cf825700aa475c877855712e6263c2458878826f02441cf836506ce0cfc18382d5125a02844c98137130e10644d391d70aae0ddc877413785aa04dc22f899e85ab0cfc04882d5063e125424f831305aa0c7c19f849500aa21d218fc31305aa0cfc1cf85db0656142427b82570bf6111c22f84b286270e7c18384c50d8218fc28484f704ae17ec195833f0bb60b54244844b29ea1ffc223831307b61f243018601072a117c48142d5867e0e7c2ed86c1026e0c1c262832b0a1213dc12b85fb01220d941b389231d1e250c050898b091253d423b87ff05aa) (ReplayFast.packedGroup 6 0x476a3b8c0a502791d8e05c875b87e654023abc0eb08411d4653f8a851522067c54a47498d4a067410681668e6f1ac4351863a872b15041ca45438a8653ba399c539009208b41be87711b9d055e0ab8328802b005460c470f802a2bc22f7c0150bdd1c1e00a8cae8de30054a3246e9802a49da367c0150ff915d600a85748c9b005432644a5802a1292045c01501151a5600a934a8d27005491f4607802a181a345c01528c11a2600a8ab48cd30054a414667802a4e520d6c0150359199600a943a8cbf00544634649802a2032321c01522e5189e00a92b48c4b005495b4609802a497a060c015018117f600a92ba8bbb005494f45d9802a462a2e1c015102516fe00a87fa8b4b00548b845a3802a4592013c015004d143e00a850e8aa7155c3c5431f860a4ea43ad831e8a9b1f649c645478a8e080c77545479f96081c76a4535864a235215dc18302fe0aea286c17d02fe3162284c15f1c3110060b6840086cb0c141b245058c061d5a18ec31d246113fe3648bc289ef00d466644ef8a425352274c0350e6d0b7e07982de89bb14645d343e38a3a0f8a268c5171b0d12ce36994d0895f1284a7b44ad80c234d2254c0611c45128e0308e7e893f018473c449b80c2367a23fc0611bd911de0308dbe88e701846b9447180c233ca225c0611cb511260308e72888f0184743442380c2390a20cc0150456006c8e9440382da46e2200c6c52499082e016820a86f31b149a643638d8e4fea17acfed1d290b5e00d82d704a2095449f42d7a88e006a168c0c50e590b3e0308e0a854f0b3c153893f003608aca4e42cf803608ac67f42a78496006a152c4f90a0215a200dc36302fe06049a0801a80430ad4444401b86c6008400d841706c60a9c152940708020b3c201884a854b0a9c1b182d1030605fc0c09407258a08e4358859d0d461aac42580b102ba501417891610d9e20cc152825f10450a964198173105e20ac25f82f5054a0cbc42882d7065a207216bc64102e60cf425f810d245a124c3dd91b70e9a1ba415182d6854b0cf40c1817f0302415482182a5204d0bd6179837908310b46168842306c64b1435182f5111e0d5427c850706420c942cd42f586c60b4496286b1280a1a8c17a916111ed0bd61b182a705a20bd422392c50d561adc351834709f2389ca65868d08c224d2223d29325890bd696286a30042458449742d1854e0d8c168826905920d24167844705f20bd42cc89a4888f4b14358940512164d6415f89a108c21a344c042d186c609a40c1817f03024b1411c86ab286a2492167c02112b10a9e00d8363132a501c96288470d4609a48b0893a854b0b3c16882a5054e447a211c3630042501c21184470802212c2018958888f13e428081c102fa05fc2b4930c88470d8ca03801b132a099c423440d881a05f40bf94c902fa05fca63440d82fa05fc8f6440180360d8c010840d0802211a206c01b06c60084206840512a91066419882f05ee2072200c401106d0bd6465893f05ea2492120c48b1005008606785af0481006e02a8363258a06040bf823902ba1aac93980210a0e006c1d9849b08f5006e1b19407258a05fc9398181047202c4358940500364df420c8837109620ac341883e88330d8c96286a3030205fc11c842309c2006c93986ab02ba4c7c23e80b10d625014232818305e2167420c84c3088e05a422488fb129224544a8833d0c0a0424086848b0c861a2c88f44499426241447f848b16a1055e0ab8802888f2194509885a88330d8c962817f24e6060411c80b10d62501423284230d56057400d847d26fa060c178859d129a258c436898112f2122c20c859904c222fa211c363280e4b140bf9273030208e405886b1280a11940c1815d0d560bc42ce801b0902136c8f8849b26fa111c20c8851105620bc421883b084620fa223c95f11f625244a689150846254220cc419088e216c42f887310d2108c43e4447888e247c4798919124a24ac19e86050d864f9a223c4f90a0e166c223890b131a2694211896e888f09a422394d31289111e086833b02d2131432086c3155220243ff878d02b61f242248dcc884718142d14419930213e4283859b04d2534c49a43db9d9a081c7e1439f8406084477243978c921a1a1bcc0ad28d90d8e1b188dd11d60994134888500ca209a1b3c18302fe0ad21b2c48d1c390d8e53e928f06b313e4283859a867f060c0be829a8657060c0c083192021025e00a8059256a025c925431f8cd21a2433343138d420c341aa4303802a2aca04ac6cb01290b562a081db23450b4e31786350d79095e92986be848b10d4217908e83f718242a641118076019a044c48b092a124464e40259e0642cc0978f76804709344df401d98e6317c64689c8802b0224234801d05aa0054132802300ca2282011c2d5003a0054044826908d2212200ec0891172008c012879d03f6008c01284cf003a005436780891baa044445d946704ca0a143df888318261e840d388b32416118446041fb8046009400a881b1049009604480250dba13ba012c025099e007400a82d301120d8c1b29359224a09a413282f31baa208420b8191271618dc14e4025802a009413282d4804b022445c802503f63754032889483f70054129835911c1009600a86cf099e0074a3387bf0eee0f5c00e82d301120d94230846700ca226c3ee8f6320f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20604481e506de17e421f899d084a02346f48e571a5239246cd8031010207144b4408d8aa200c404481e506de17e421f8481098e058426683d107760f0c104813f1be63a6c6d28cfb1cbe39d428d81c5025e01bc1ec818d15461c8420486f9011915462a88d3c8bf3076c23391828413020404481e5087e120435b86ad02ca1a940b083d107760f0c09f82090aa217e43818d6f05e604c48b481dd01c60d5434382190de917e604082090aa217e4240816103ca0f4409f83c30d6e05943528d7519ea45a40ee80e3025e166410c91610deb298c3e8824c8bf311bc0f283d10786059426384c9099a038c9274551810208240f2808906e21ff4687420983ca0f0c1dd83d1011210fc4ce8425041234a46a78cbb1a6e34bc28d83d908de01bca49876d074508262408161011207941e8813f07860eec21f899d041204bc6288e571cde2abc7444209811210946858cef0b76146c2a88d06810307941e880810cba17e404481e506e226742408161027e1bd438183c30ffa35a41048aaf1ae91ff68b481dd04461ff2381cd6f1c0e088c8b446f587760792040c5f90112079421f84251a9e362440a80eb22d2342c100812f005604043808703101a1bd497380808bf302240f2843f084a12040b0881b027e204c28d85f91a1603ac018812f07760404737880d0e01206e1e881e4902b07941de83c5011210fc4ce84c70992133472b8e891cde11bc1ec924f18c602942498aae902702240f2843f06de109423388131bf6353c07592dd038207148c18dac902712040b0808903ca04fc1b784250bf203ac40992dd19ae07040e29183198d17e60f2899d098e13242668d2907760f0c6978d3708de0f642fc8aae902708443f6480d8dca1e4443841e5811212040f284428bf3124c63141e589021adc0b2816103ca4b6c2fc8de71a4e3664018802b1aca338c149916903ba05047008217047e04c46db81c9045a29422fcd2db0112120435686a502c200cc01a8d1d1a2a343c14981dd22c2050469085f70bf207241a58b2683cb204c0f288151ac907964098d27011238ac0758de7101a0d74212817525ea4b6c38087051b321c9438f8049038a373c95e86e30456079410080690ade36da409c089101a109440a881b102614749e88e090ed61c240e086370a4202242129183103a207e97a828f1959204e31b8089084a35ec68780eb01fe1c143b3838d1025206e31b8089084a4b6c1c688130ed61c24391881b0a3a0634228881d9a3a071468a44518112109497a80fd01d6114240dcd7b264a343a409c089084a131c266836d0a3a35d420b80650ad920364ce880d1ad2204c40ac63703ba15b2409c0890902110a406c99d1c360224212851d1c1226746f48089090207146cd92db0885202e05280ad27a9201e2a085688ffb1adc0b286a507a20f0c071898906aa1f4401147fb805a4b5a3f2c0090e851f762dd8d7a8fab02242128e5925b91f4e2ab855b14c11f1628a803306d9097e35b816507a20f0c071823f0045022612f8089098e132c2f8846a8bc32f3c708458b85862fa2104c7c51a1d022610480890bc2162a044c4c7099202243e9848309122b0a3e9c4c9098e022455e848f156d097e10484c70992097c3e987dd0faa1f943fd849119311fee26384c907f62ada3f2c48309162afa3eac7d50916131c26484cd1542124463147dd84be1f4c26384c9099a1f74245849107fa318a3eec25f0fa608241fe87d5898e13242668aa309062a823e9c7d30852109c74483c31c791f4e74d8e7508660f0c715425f8412120435686a5098e13242f0858b0d0e16643e98aad14de097c1928a928fa71a9410485e10b16166426384c90fa6121c5be8c7904be458454947d3841217842c586ad0d4a120434384c718fa16645bf84c7064a097c61645e18412131c26485e11c8e2aaa2f0c4c70992124c2468c7684131f4c104828f05260cc409387d900861c4c2268cad0bc2145c0e3835e8bc31acc15b84c7099235646bd8d5d08560a845f58be3090a2f92104c7d50402131c26587dd04121c4c6a7846b0c3645a46878d3d0b7617849678d268bc3146481893d0841308243ee848102c204fc3ea8201024e1a9426384cb0d6611ac30d80fd0c761c148b492cf0ece17848a985bb1c5508263ee87d504021a9426384cb0d661f9438287670ff611ac31d9169259e08246c447fb806600c471e92f71b111f963ee812701f91f763ee843708563a6a3eecd4f085234f2104c2091c79178638291850ece1fa48a985e10a363a923ecc63723691f563e984c70fb21f543ee8489065a0cc45cc47dd8faa1f4c26384c9065a2e323eac7d90fa6132419683310fa91f663e984c90fb20cb45be47d98fa61f643ee832d17091f7619887d28fb31f4c2638485065a2dfa3eac48f09062e4a3e9c48102c205022e2c01700cd11460988e0c84ef181493787cd08a2171413b8dce8f9f4fc40d3920d0326065416585d90dd11f36302934686270c4ca2945358b1a164c30345078be617a4287441f81d610bc20f42d7a8720b5c2838851064a0cbc3e6450785ae006c12382510a0e50e4190832f1289141ea1c8535116d0b5e32c84f90a0e166ca1c832105ad00860c1817f00411f36a1388228f97048c32a831528151e9605284b50f3b1a4c09f4799819a009a3c5c17128e51dd617881670466) (ReplayFast.packedGroup 6 0x80400188270382077430e8009879a0f441e192cf087e0404004882d025e444c3f6910a82033b5478e87ed1e2d002601583c3259e1094080931b01261c14037871f030e0022080c6f70df21c143908101030e03ac804461d904e4b3c03288468afb087414e45779076206a2b9d3e507fe2dd223ed3ef13c50d76357847c845f146c98840ef8a82076ca6140038076000c07793271edd03be00180ef07863d9a077c00301de0eec7b240ef8006209c0ee8f2f104e070428d800b00060f4475a40ed842203ba004c3c307764012001c3c3104e07740e092cf087e000c1dd80091f623cec7ce851b00160f44760400b84222122004d19b259e209c0e081dd03b610ec001884b00120eec16b803b00163cf479a8f2b1e6e0f6423783d1184a3ac406c806f14421bb408e847923be543439586e9024207fc7968dce8017466c9678425104e07040ee81db087e10ec001884b00120eec25683d1184a002c1008211041e080c75b8eb3272607e2005c17506c203b40058f8f1f463d246958ebd0a3616ec024853901b200b43fd818904161c2c4b4861f0c3a1c64118865b0d3a15f438b400b88de002c7cc8ec707b203be42484e51099002e28d884903123aec38c83d9001503b67da8ec31f3e146c424400b8dca1e443f283a28007209c0ed81dd0382466c7c88f4b1e720d74024853900060eec7cd4003a59e3e9421f8fab0b76146c21d8fa71a6212b421283d11d7e00b4108893100164b5c385800301de03b42b985770c3e187411780d7223d212606c802d25ca2122426c0d900de4cac424400988c6288a001c02d084a10fc21d8fab1f4e3e9428d89690006062c24687190e421e4437c80090e85212e03288268e07161438146ed87b21bb41d1846f1e7521260168d3e908f11945114845a8f20cd2421cfd50386408a420c56d22c6008a0bcd2fd02f21bca41fc1c9039e3ef241ec9c706ee272a41dd38511be092c13283fb87f62efa41cc3fd07f6329a41bc3fd154520ce037812f005631ea418c64d08f91c06075812f005620343808100905f16ec683482da01604bc76a482b876211e2414c0e3260a03d40604827a59e119c2b64825823e208e08d802690430f4407145d589d617542af481f868a059a40ec0c302cd206e40d840707fa2734a8e8b1c90372cec4e783fb2a3a2c7a40ac1f5023e48943e84813892a0712408d38f05864e423fec05302cd1f76015812f22a11f6601c8bf28fab1f543ec8fb108663e1a3ecc42708523e323eacfad1f691eae8aa8d908ef317b438745f981be47340b38649066e17e4312807d02491dd603e81668edb190417f86988e27045c188813c8e0708745a545bf8a3e16fca6e46f5947617ea021c0430ee91af602190388a87010c2a142d380860b4a35bc04319291ace0218cd88d5b010c66f46a580862c822fcc04327911736021913e8b4b010c3bc455180862e1a19bc043066d144602194ca80eb010c03a44cd808653f2265c043224513260219138898f010c96a445180861732226c04325110fae02191a0878b010c40843558086169212fc04322890826021914083cb010c35e41678086059a0e2c6c127f102ce086864107d502260b582f70a224712004c009000a023a040c2dd04f232ca021c081008602cc266871323360e346944043810200cc05984cb099a0e341c98e4f0086022472b843922a61dac38493251c9102ce05984cd0996393c0408713008600cc1c78e49085e03ac6e0808c816702cc69b8e7501d60224744808108724be20c7c04f03b647d20b0c305236d020604087ab079a02cc0b04165a5c6063a0b0c0810f560f4c4be8e2481f713f427a8568817716f41508d53227636f2059c081078e1eaa046c5151b71022604087ab087a1f62040c0810e260204059844d008602340e38517011210949888721230a207c22840b38112120422180bb04be020438980890086023428b842503a61344390918501fa04bc1e887d4811b02cc96c86b3010202cc226819d05720714389808d09021adc0b286a5098e132c0b084cd1bce0a4c1aa81411c0208fc0988a8106962a1454a8a7f017a2a42059c1c50112120422180810d661a9431d80430112109426384c9017603ec1e281e50166082428986210bca12342498c9a816707941e280fb017602cc104c2091a1502ce04480810e26010c21285130c4203f42f287010cba1cec05941e5878a03ec05d808901021acc352863b0e26010c2128481098e05842648083025e04fc1e181e50a26188455d8d8d1581079672b81e51d110f1605d825f9bd207941e18dee83cb02041c8804281f702ec040871300861fa48c2825f03ca37a407d8cd7078a0e446f740fb81121094097802b01f603ac6f9425f8fd2461404087130112109412f8d0b025e00ac07d80eb1d35097e05d82099cae020402183c507223a220f2c7e9230a1f8c39d808901021c4c21280fd025e04c4059c3d101021c4c02186b702ca1acc66e828d056e33446a982a10166471c02781d7042a1f440db41c5811a02040218089084a35746b292d91b120f443ee8cc10e2604bc6de8bed0fd10236040808d00661c4a046c0810086023405d838f1ad1023604483690902110c040871300861454044842506da1dac38480fd02620a4473e82931ba1020604481e506de17e404082091af60774352916104bd)) (q (ReplayFast.packedGroup 6 0x1cae281828a846b0f2422140818456006c10082350e56077c0bd8080909f105c7484081835206ac1ab9261011a080494680811902211a395d295046b08040ef81ab109e0194395852907a208d423488468e57019442781df0352069c0d582010456006c0bd808d010245b4a8084690e56211a040c851010121567e88fdb071e3f4a427c1df0352069c0d582010456006c0bd808d00ca018c427852907a20dcc232884710a23412427c2010456006c0bd884f011a19f41a3867303ca08041988c8110a21f44423815d0832117c95f861890a30c6433e83472522007c2a894cc909f0804115801b02f60234040916d0fa2540420c872b108e119402a8c39279d1cae8b6820119020f2c02a8a2327d10206115801b0b0a08cc682872b09ea0a6c040828b003e4a42426cf0f1e120e3c78d484b83f208ea423d16d1446105c2a3483b9f9a081c76d42358456006c1a38585046a084a170c2e100fa4a423adc2e102cd051e339867d03c90236100808d028e5312398c5a90bb24d0c0fe46b7a8f250320a3c08d040245a40a3466780f2034217dca9905f6301a0a3c14700ca212a303c731215642d41c790a689df4fb482841938c0e18ea0a3c201287202340ca8147032613bc0eb808c8bcf3f0477b4379937228245218a4b06f227e22bfc17b09df08fc374815d04760f6c0fc827f1be10f6e2958d0484270d542cd4209833a083422882b30d5a143a0bdc17b028d081608d8166828f0a1c99085d88197006434a408d811a20ec1008147040a4d7c109885b019505060ae8140828f013c046883b0402051c935820904250e7e354869f0c75084e01b9439108e02ba104d26b006e1a541a382010d6e46f2102c0c310a9051ea1c817b050e15fc1ed408d828e0804102858504120f0c1098ecf287220ec04680c309de107c4278347071e0e7c76842138402051c1028585041250e441d808d018613bc20f8213109d13bea1c8c71047e1a8c35582870b5a17bc6224213828e084c10483c31fba023441d80c3040a0d1ca1c8201071e3f7c1cfc16703de01f433392908413051c104851f011a20ec06182050b0a50e410085e68413023441d80c3028e213c1048ed507260e447678ed100a20e7c6054209828e213c109875a81df0144a808c0a811b051c102858510760d1ca1c8201109a147c046859b083e49cc20b86d70a3e16141e3859b01de07e432584c7041103be35584ef0d0d02360a3808d042620ec42688511d9e000c077927290a3051c04682131daa2134102883b040250e420f927323360e34768472b868e1caa426c84d028e02341098edb07863b3c7588ed7085e03ac01983c70f8a355476c484d828e02341098edb10763b541c983911d9e3b44294837308b60e2a395c5270e1e21442cd408d828e08142c2883b040202349398fbb109a147c42b859b082e0f0c1e388590dae3f747f381c10e56466c7ef472b828e147c10285850402166c766883b068e08ac6e7872b0ed213747f586370cd6144242bc147109a20ec04692731fc6466c0018fdf071a3f72426c84d028e0f0c7ee8147109a0ee47f08fe91d9a14547988fe501d610bc6dc8765101a0f1c7f3484d828e3fa43adc83b011a49cc7f1839307223f747ef852906e616fe028845b070902360a38205107650e4100808d083f147c2c285be811b051c7f4875b011a3f7c1c7884c811b051c7f4875b0a96494c2228147109a051c10285852872215c28785b91e623f94046916b083d215e0a385270a523fac7ee8f311fca52dc6ce91528eb7051c7f1839307223f747ef852906e6116c929439f87761d6a107c5ed0539051e41d8201028e030c107839f10a916fe2df859a90ab50e442a439f90760e7c107823500ee0d1c10080370d6e1a52107c83b028e030c1cf858528720804107851f0bcf166c2df9479047d16fe1a382350a8216fa107c83b028e030c108820f28720804783885718e208fc35186ab02f60a1c2ec85e70d0e0f1c1e693331e05215e107821110ae3c1a144c2890a1d051e1cf8201028e216e03b8c0d2502045c61a485598e208fc2c982870bb2179ca1445bf8aca0d563038354828f0844107883b0b7e49cc42a814700063bfa0a3c20f04223b7c0e1883b24e608ac8cd8f01028e373a42cd179101d215641d85bf24e60e7c2c28211041e080442a8eff0a52166c1e18f0323e2288a42ac20f04223c1c2df81df10a916fe1cf8211041e20ec1a38201046a215c783851f0b7e150410448578422083c41d88571dfe0f0c1dd8f0307e654041c88f0090af0da428b81d10422083c7828e0890ab0844107838f03de3c02429c281052d214633a84cc873f083c101839f07a240fc41d916d07964c041c99045071a466c82043dba81a15142f79428840b0f6c10282131d91213e7f482131db521361e18fdc907720ec425c353265d21262838736908f1a4c61a483b86a601949bc482d9db6188476e47e58d26059a376c04d119115ce1a1827f00ea009a23ec9db13ae0afc4f3447b8ae611f2080c4a508f5002633984c680074b3c23286ed0e1639c429e8c2501de212c1e883c3104e070408091690006288c004854703f24bbc32581e50cfa19d414e470b88ce4b3a376c84b020203bc29186ed281a166c2c286f784764f52376c5232542458c2b2465b82c6038a30fc1cf2579187610d829c8203) (ReplayFast.packedGroup 6 0x1f4e3e98ac50aba297a467cc3f0529233656d8ae110fa2b3a464ca4507a9182652f8b43167621f458341b183621822463c55b0aae2c5a462d4d704962a0a461d4d7049e29fa44ad18107d521860d98860847b4b3402792cb018608f243dd40f0e0d2186119870e828f2184a3c814690871f7c89b8d8a8487133c12145d58a26175200ac8c100291c3e460870e811750e4045432b8d4221ea0bdc23302f50b6636682d886070cac18145538d92154a374d2c50dd11b3e27986ce9057185c34445fd918217f22e1c8c10b8509ae004826a84df0024137426d801209b2144c64f0511207644a884284b71b2412d481982da20621edc21907b50486090882a902b031c40a45cf868e2072202c405234913de00484f685cf173c17348c1a80e0b5a1f5c19d07d522fe2188aa6917b046c07a48bb8916308245cc40715cd22de01c8ac6840f081c5ff48b585fe53fa2eed4050bb90a1600482849167369c07a41f3823607ca2c5c58b17a60b0461848b19e1a036486848afa16e427421c8f76914b07247a645c585360b7c14e401180221712450cb1106ee2c3244fcc470d8a313244ec42b10d6436a44dc1d121150bbe5968bf9161d07cea1c81f305dd03ce0798166912308a44489316912b072410640bd964a2c6c57c80bd15d5210e421820c91230b9414a475b95360b045424401910e023423a94a90802223a3a8cb2f0eb61d4417f86c502da2ea42b58c02839740740e590649117315c84548879116221a447cb0315ea0afc584488d82d6510c9c0860115f5222e593830505ee2c2a444c38d2065221e5318a5514ad221613f82e885130a0417541f383e60a241764883a14a21a48e187d48c7b1b1431e8ea909ad21fe06f816690cf219c0f2487d85fe100243dc17f0d5218441e248438386356a41fc83f1085084608c815f0a12045c10848718236189a437c81f00fe189a407c34310dd1afe05c86be82cb00b40b243b38d260eca1f5c20d07d5081601b8205004d129602791fb259613f41f5881f101e1294013811b0cad21be412816690af129423c435d82be0d72380c42b0e0120ee9518a5885cf0b9c079828a901f048408f86568eb7309c5ed8c3d017a2ef23a4c491091e298a38ac0331d6111d65308a53057e295a1fdd2d90c750ece4128334848f13c427e85fa846f01fc25283b2842711d425d408d96022c6415f8b44810314f430c400984260fec100808d010200248b1880e8427020428f83fb05ae023410081db0e2a4dac123856100ba018c10982390b86031c09c4213868e161411b8212848f0d1c123471581020fec046820127aa0d048b182468ce7184415b42db85b647a47c24669886242fa2d2c10d080508de11b81668ad31b2c8d792aa8a9b007c0fb43fb8102023410080650a3e00248b19379068e2a5c2cd867d0ce6131c2b440098a3e27ec8c1867d19920d04004432580fa07f2004c00913f50a1e28f82f0801300248dd425b8d961b0465342478a3e39c4950867d0ce61442121cca10926121455c420384f60302040c08d040202041238203006e090c12c937706821322121c2470402531410183d10102464c06e80e101a607bc1e9937924d24fa41e083f1064a0a1c40d825b04860fec5e34325848e02048b193788407091c040820104064d12170c75b0b49080e1238201298a07bc040808d040615bc17092ef017e059a130d06b0c424352124cf67210e3bdc84087012111080e124820304c20e441e18546848f0204100824700ca458c9ea42f18d5a166a123c081011a080403293d5064a0804040806527aa02348b0835700ba1a7c2a683db05e2091a2a6c201010201949ea92a10cd21534a2f8c8f01020234100830d051e20ea334c201010201949ea808d0cd219f48b0466984020194046803726ee0f4c04093d5079649a438a852b051a19a4123c323048d1c5610092a10102019404693d5006e0b5c0ef804f037e1d248b080730d421772130c24904c20e3c10142118d5a195a101c86f0406084477446699a0a215a166c2f5059a1c5480042f1851a0bc408f811b0cd121862c9858d0c2120ee90f8ef1049218847714379a2aa494a130c8710406084477342499076080c1088eee848f0234179824906f2091c5e38bcb150610045d64249811a0bcc1308249135e27f44f6840113ed211e35e83888a5b1ff40db41f98c0614b20bdcd1127d613ec2654081810207e4100817b10c2458c143800f0476019c3c7803706ae211a0bdc08103f208ac00d8201262605ec8de48798c220792021c279008521de283863a801f005c00743858d7a0e12439c22b00360d1c0f2823f0c2215240de41f9811a07e41928201061a4a440638c71002e0b8404092a1103e06f20fcc585010208ac00d8347011a080443983190cfa19cc2c9929126261adc00b81f910eb07941f58611037921ce100808110e631c4061880e90e708cc100808d05c20d1c0b3487198823f12437ced1040e3f1a436c43508724062435c4350fa921a63ea84392149032e07a8026801f003c06548679712184c28748658a0607f2431ca0f14660afc5004861a52646f242fc5ef0e6d216642c885b90b610d421b907290b741bc21c909690b344f47b0857f88663daa040c081040208ac00d803903ae15fa42bc2f106325372308c6150c22143a3a4c03726ee1d248b0485183fa))) (q (q (ReplayFast.packedGroup 6 0x26a603292cb234608f42e784fb064920ee41d89a10fa52616831890b212921c65398984907320e4591411f823e21c24d3c0eb25c1269626c945b0f7e2bec3f98094934703d43cc49a1891a124c59b499f850a2f7c9ea499d834e49ca4cbc99713cd266e14293d5068e07924cbc00916a62e6a4cacb5514ca2d2443e8b4e80e701cc0684993885641b24c7c98f13e1264624a9402931f251c2ed912091db12fc26184c518b50826104891c913723b444d475b8d621f42378c7490eb62cfa2c7c6750cd6163c2938673123a172c37841f3803e07cc0ff40cb8d26032a104c2090ce5199e1198666931b31a414e48778b1e0d52435c5cb0e0d064e2c7867b03250aee15d88768e63060439845678f2e159a132c17f04c907ee2d681fa90d321a4240886a8f9f23043e7417b82ba05ea367c8c10d9d12960bf84a48aef0fe42bb4277821209da102c3430409010e1a2804290ef183443b47318e624d722b9c1830ae508260c182088ef323043bc46f58a421bd20e5d0290395262e5ea94a890d30da4434486b86d221aa4c3c28103e926165cc8b8d091a29d24c1c2ed07e20a0c3cc491992322b045648485157507364db81cd124126060048b5513d209545ce4137826e50324bfc97d026604c475a4015a54213d400a49199232124c2438ca2918b0024532825514ed009601288c492fb3d7c831812f1de525ee13489ac8def0a1437b497993c62e541348b6a872f1b5c24e839692ef069c9c3497584aa281a4b9c5db149125ae0b893f284c3098486946898dca0e8a308c6110d111b2636485b692cf0b0c16089fe92cb51ac4d88a0b05ee26ea4acc72d070d24ee4ac843708523e921fbc26928a90ba60278110851344c43cb83f6836b0a2417481b50a1d02e61f980b91275258e3cc865f0e59258651883fd1439159e1f783f100a6159a35dc517025e1aea4a0c941005600c476a49419e7200b475f4025928200924afcf39201210c4807495d9436312c5a1495b92b2442c2188fa68e8f43ec805904f22261d1c7d349599f56443c215911292af11bc520495589be1b824a9d0a921760e3c85048eba2a6284444ac39311d50f8e44a83e31fee144c7fa423782ba0fd411b4951847608fc10f89348487101c121420b9e32402c105904e924b03b47d1408f805e0db43b586fb0e46023c97e84e912490e167358384929f296c296494d926e36424a5c12d118525261908022928f51448cf4937a2da24da4a2c5c3240a24fa49bc9372a0213c49cf494385ee303a4a0c13102663afa288c66b0cea14423a4c7490a5924fe20c823892332464654493d82da136218eccab189a09a4526430386060c72066c0cd037d22760ce820d030208cc0d481ed1139099633586750bd61bc2125c8c305ee0994a45824b1759099613288e692770fc41f780cd292d24e654688871436099c4d84937a2da54042e194eb047124d60ae813c926721f4473493188321f421fbc0b9036e52bc02983f6925f102420389ce925b12d4a6d479981921e6209bc6a3026d24ae0798550826b1a8409a4929a7ae2fec3028c968de30fac3784927941e28d418289b486c30d6c1b090ce912b0f8c28d851721c106ee44a81ba90774a6c5a1452d90762ca2183c3b9060d06e66d181b90a5a0b9c1f5492580de3f22491c02f1da90bae13c94530d520baa490d4bb23823ebc2168f8a92070c3454e44758026007c50f819a824b049423a42ef8b160bba3adc49514b904963ad82c3057a2a2200bc903002e006409246cb985a2f9415f8c7e8c471b2c8d686cb0c45247e5b58b97057e2d7248ec61105711dd65ad8b83057e2d9a03cc0790ee9246e7bb8fe3213a040c85842e1a7d60b822c4c2e50b11216e4e689ab13a621f44e1457f90b63d842bf8f6e9233123464d44bda9c612f2482ca8f1209245e2ad8b9a82870b1c0a1818c8b13162432b4383aa020e0a48ac53f07ed24464e089d087074e1c65883828d7b14bc8b345e581e60a2a092c1250d79177e2f284e70bbd243e8d3829c900b128440247fd8ffa47d2411c48d147d0bb632f83ee83eb0bac17681f51045242e4438a8d12161564482c90518120bfc62642e999e2208c174490da0b6415c1c7905e89eb140c27a490392060e22485c887151a156454748f191e217ea484c42b213d241e80a8ff08423084409e4905951e2a6a481d1810a8521e633a866b10f12406a0f8450849f002412748ffa6b60a1460948fd868a03cc15a424f8036220412788ca913b03cc01342fb86020beca5148838bee0a723eac8830faa10dc44e48e58e7209aa31dc6b50d4e18ea463c8c711c923ee29386ad0cd6166a0fdc1b303f523e611e934091ef1b5431d48f58d0245e2479c1b30e0d23c6a0f84cc91df0a148de935a91db07540e7900c91d70e347cb46a58b320a1435247838bb21e0a474c40711b9226e44d8fd4832716540c948e79606094c57248d5806a2352463c55d118e3122472c8c71629238e129937a91c31b540c94879868a21e2462d0b31e3204b47d341879c2a23540c348c3918a230c13294d685b70b6c867842921a923765998b1f167615ac57748dba2da46443cb48d98c1a177246bcbb12941206e1fc881a8e2b00bc38a48d5805a00c475c48c5918a2a62469c52906e520de5528837157d0596037816491a30b240ff44f589ea166a466c8cd149d) (ReplayFast.packedGroup 6 0x4944078149027601d43248627066e26a462c8add15b6101c2844149823e208204cc06502920d5c3d180650ada0024092836f02920d5c22f805f00b20234407809904b61f6485c8920824b05fc28040998292047c071805f0106026409d91f100ea059c1ab80590c4e0ecc09240998292047c0718357011a4b64899809923e213e431383350a8f03cc14d425b97062d8456a8b6714de52445bd4205a94a537a0a4c0650ada047c046846b08ea0814004836f11fe4a3c8b086a31826052412d94c518b1096e12d8adf149e2b6c5668ae102da180c8d8450182fa3164440414982922dfc2038b8088eb019423a80c30db633dc965447580ca016423a81bd2262152422a447580ca4b340bf915519ee03cc437876283373d9c835842f210d047e032847522d21f6408f91630c7623fc8b4806500be066ca0084f102fa471c8fd85f92379047e2808065011a11ac2a392cd0822047a2a3c00900ca11d485c87d902fa037c1fc808d11fe08141a0928f252a192425d87d5029111d603284750ada4dd42d8817f259a151c16a45b180ca23fa23ac0df00ca017c02c847522c623fc0bf92cd101e26a42a3c5f911dd14265688ad515b62b5c5678ad902e635da280c0df01c24e8a23ac0df01c24e8c032847506824b3447f447588220194004836f011a11ac08f8c59040a23fc56f8ad5149e2b6c566928f0c064a74570411f90fe05fca80811f19ee26a20a4cad502922dfa12dc25b0922123c53d44018cee19b4284433586860cd414e42e398662fac15f8c86856b10d4484425b9732125453a424f95da2bf45828b3d167e2cec52e85a10c06096c2ed899082af2cc452e8afd166e2c142458156849716c4a11423da0de09147b54149969a2d6c0a48b82840b4e1c5ee846a817b02f459440c18caa0302062c2bf16c9030692c92b880fb01f407982e310a1028e07982e30aa1023604680c100b2017c051832d01150306032824f00b2023402f87a4811b0234060834500ea016402f806501ba119c2b680c502fa009c10280f3047a0adc3ad8202847b085c23a40c5811a0374060834500ea03140bf808d01ba016403280c1068a01d4102805f004e03cc10182b70d6230343e840c580ca0a7c47e8c590042189a060c08d014e023406e8059018250e411e8077040a031211ec0c106a6019411e88fe824b03cc14a40c593524bfa060c08d014e0304046928f06ae01949ba80dd00b2531495083590132468c102867c81830314046808300ca037406091c711fd0306060813b00ca017c02c8167024a468c47f412589fa14042e285f707650316053808d811a50e409280bf0186019431380c5037309ec10140c5824a0234a1c80bf00ca119c2b680c508b6393c1a984650c4e037c02f80c302ba03049ad81f71312221407a85990dc24e2c3038887183606e20fbd31704fe0a52092c08d28721194233805900be0194407812514fa038c0fb8345281e19241e3824b0a4e17dc37085910e0e24740d981ba83ef038c0928a7d0402017c046943900ca0164407846708ca116c0608425056a10f429385ed0bee1b842c883b90e0e07dc42b85ad230221ca0fbc3f90ada50e41dc841110ae393c46f840103ee20ca200c56d121620ec4a942b581c603041e38442828f252c68d412588ce01942b6805f011a50e402c880f08ca52cc14e85270bee4a8400a86b6811b11940a385470802037c061816300ca017c060845b08ce0e14046812504070ad415b854923f504960c18202811b15b410e8223047a316453e856d0b324e2c092898b011a521c18a89328803151c032814701c6088c40f83f905e6116c233816706820d0c40e888d065e10022a3c7890682019402f8059028e034c22d846702ce0e142b685cf10fe39ac05f91610d421a8c2ee81b7298a15bc62c881b0a8e0dbc3a845dd817e17723c4c0651356051e232805f00ca051c11194b28ea32b2c56993690f110dbe1b7931c828f01940a38a7d08ce4a3c18692950ada4a8435bd1fb0cfb316400488cc86df4d5c48b433f96462bcc2b58b34828f116c032846705e64c141e381470b320c542cb85910496174c2f6828f054e1b8498283f900ca15b40af815d0c92143c32b867307d631644468125131602343b6888e849703042214147828e060ca668358828f017c02c815f02ba047c1d988450bee051c33e42498d521a7c47d40c181820294060805f00b210fc21d833f0f3903061e88065104e017c1b780c102fa066c53e859907861194071809708ce030c062843b10520a3413d827f0776047446188df004a090c9428407102226120dcc1b90417237c0e581f784961d42060c0c100ca209c02f8059087e109421d846508ce0f0c14e833f14fa0cbc18a829b01c6025c05f80c3018a09ec96583bb142e3164304885703ee20e441b893311bd07de06982490416230c4d0808c81830f0c232836f00ca209c02f843f01a6116c23380e3260a196c05f80c3018a0e1419f829b018209ec13f92cb03ee31643f685470d6e206a33ec29b053a1714495867d09e91cae16e872b169516ce2ab85b30f4d1fb698e93690fd920ce85d8f7d1e0e20cc857419f95da2cc457e819f163922364d2888d26ca52e24d2c88d294e4d6446389a5162d223659e8a5d16262cec2ab888c9357173c9ad47eda1ee43bc7cb87ed200120ee48c855d1075)) (q (ReplayFast.packedGroup 6 0x1efc3f98193033e0bcc01089ad02e2176ca3982d90c8229ac1868a68832729ec3df87f30326067e22d8a6e8327176c16c835314d505e68b18021135a09a453540bf817e29d20b2c8d50e29055e10e8d04828f146c28e9072818714e402480c280b314e402c41258de214b2033c02100cd047e016818a81ef18dc37a401989720512009c0130032019a077cb4726762d5a026c04d01a1038e0ae89a281bf1a842e840c39d1608b44728728817f101c53b40bd9276256a052c01f04fe4a4204cd3ad16d9019626d87d480bf11442c481e480b308b402481a2804301640af80210ee2019402c820d033a0d04010832d11fd016601080a50132019402c802100be022c19683230f46038a04cc0df00be0164010808b065a0cc41ac862502cd025e21c866880d7150c1c4402180d60264053917b0cb60082046c82707f5008604c80a700d6019404680d3260a038c02c805f1cd602fc010809708c211a48b18385018602f407780f7049615da077c0e3017e017c02c80ee81e709fc45e40bd817a18dc3fe88d7114a066a05ec0bd01df236496540c3904e03ca04bc0210132029c035930500ca15b406180ef08be0e14079811f040609ec0c18096823f15b496580f7a71607540e48889205d03ce04692f706e6316427891fa81df01942b68099014e01ac02f808d08d611d462c817d25ee20a414881cd14fa235a061c0650ada0264035840d012e06e42b692cb017b520444540218132029c03593051cd60194010846108d2458c05e8837270a05ac2cc88390d8e23a446f40bd8132029c03593051cd600848b18065054e0264035808d00ca029c02f93051cd6038c05f80211a3211a42cc8461070a458c02c809711b203dc0cf94a7096613643df87770186153c3188639073602f4125915a818703dc06180ef023e174c149829107d203ca08fca111d2210e48f440ef818607dc18a80f3017a47a4508402180ca008407788a307fa224a077c0ef004202640358065011a025c08f812506ae06e42b6938b290e0ff4574825316190496069846b274e206a08fc06503dd03be02f808d1a310086032856d00d6017c04681ef1a3203bc0bf8183114e0084486916f27160a8481b40ef8132019403580970372023404c806500d6029c02f80e31a3207bc07781252426117c1ab80970ada02c4982938b290e051c0cc88b3023e238c2d941479422025c05380e3017e017c10081f7059a4af439088290ed20a3c748915305b504960358099012e023403281ef08d6183ca4486130e0d03de2cc8ca481df15b40538201011a034c10288971132296458d8f1b1f5243a48698097025a00ac1bd891301ca181c0bc900d042a4142061cb2916362c3c5758b25294e1b4c2b5406b8186458c234846107f2019404c808d082201ac1a3834506860f0c00080f70c6e03bc10683470392235c68d84391bf103be2cc80bd817a221c07988df118603bc21984390966169207bc343068e1044070863b0ba603dc31d820d068e2074149814681ef1664079c8df118603bca5384b30eda0cfa035c0c301be017c02c8065013201ac460880f0c9203cc07d80f681e7030c23080df013201ac02f80650822393c079833703f606c435185a9057503ce46080df00be23e40f6862701e6262410e829480d7019403582a5018601ac03280fb01be017c02c8099101e192407bc599291e1c1c8c085cc80d701ac28680df00be030c8b1846900ca023432480f70186118406f805f00b20194407806b0822458c23483f901324b2c62c85990446082a035c0df00be030c032809900d604940ab8337291e06c20abc05f00b2019406f8099018618dc47c912f03da304c34594ab0535049604680c308c201940358637259e1044234818f17ba02f4085c3c70fa901ae061916300ca0a9c06184610822393c06f806500d6042c47c87d103f61cdc2d48506821701ac06f864900be0164032880f0186458c2348099011a07b431380f302160f1c2cc821d110e253c0c9410ba5b24bdc14d406b8186118406f808d0c92017c02c8065101e059c085916308d2026403580f797ba18348fd84f109f60dcc0f184a5097618d43ea88d680d710441fc83c3078e02f40ab94a704021f542e98599110e253c25988c301de0454201876d005603dc59188ab160222b459a806b0d062372077c8e7160d030e208808d082a11ac061838319ed030e04c8a7d011a0194208841508d6030c0b283c7011a019404c80a70822105423580c311ae15b49658c590332017c02c80df02fa203c97b859912aa03bc1068125028f07240a341258ada0bcc1498859024a3aba077cc590822023411181cb121623c475740c3818603bc67b84550d421aa435883c518250596046841508d601940b286bf19ed059602f8059011a026403283c702c9051e6f0814719a5059653e80df082a15b40b2817d25ee203c2cc88870446064c29687490c16093a0c9c1ef12a5059620a84110ada080406983c30b3225542cb83b9032621fc09d835d129e35f474e81651cc1064e0af88f102be1714480829a829319fc0c94125918e15742ad82bd17f5047e7d4911521a610e446b409980ca531404c8065023e030c8b1935a823f019409282a5023e038c041808d024a4b3c09d8075013218dc2a38626824b047c07180830132458c004846908c2019402f8059011a) (q (ReplayFast.packedGroup 6 0x1abc3538345068e4b3c1b740478002148c0b18003062e545a000c2a5000208342a7819d068e0d040ef82868003000407780471b8e029c680834706864bac7338e13001204ec40e8d81261e002c99481ca808f0a04023808f014f020c5d0408f811e0d0c1a28347262e166400f829d29ce070a023c2811b66011c09e8228808f020c25b80a7008d04f61a1815f068e0d04112813d0042166412684bc81df03bc09dc001068e0a040108191049d03be0f08001068e0d0409d808304520852047c34706820084153400181de0004010822304b5011e6d781a11b6100060048001068e0d0409d8021008e0934118835913e2244c22184ab1b0a0efc1e38a150a32023c2048d7086b304ec004800106d61cfc3ea8525078e305c06c835884630a042cc828f038700840048001068a0d1c1a0824d1406070c489842501ed080e02e8063004d06861068345068e0d040d041c3841a355c1508d5a83430a8450140ef81de08340ce8347068206840ef82028343083400080ef1b0213dc38c873b1a8a14b40178009065a0cbc0d093491d5506861068d81038632d40ce83450682174c1478ddb03be37dc07482a104e6068413a8a5315ee2c0411885c1025e0d3ca0140ef844600241068345068e0d046fb8021051a376c15080ee8a5b00241068345068e12dc6808ddb1a1a04ec6e38221045a2d1c1508df681f303a407c45259a2e4d246e545119ee23dec7bc8427122514363cc83f08a13009400480be8a030e447bb44ff89fa503c0de44f983ba209a26cc0210f1d12f60c88886896700744b9895c8963008442044a5886a1f121b3c3670c2100f6112803c82cb0da40b2447582362212226c0530ccd107e0b9802112d509de13b92a888330da447541838306260a16dc06505b510460c0841e881b14fc25e41f5a87207d2201c52710f10ed619e86c10c061a7218bc52300060ed418b42e192fe25f477d812d1ed5011e2c2821d008e0b821fdcf7107263df21dbc3b7201a14547f743b78a2e1474869437b82e222e2174c46506e50b462d582d107e60ba49ea84fb09e2175a174c5ab05a20fcc1748a7d00450ba62d583ef0a9614fca20424f86a6008a0e3c525049d042e0e38f8d00120dec7a083b705d23eac0858912876f0dec7a081d107f50ba60e384031f19085601093d4838f08541db802107863eac1dd8fa31f6e0dec7a0851700160dec7a08fb70382071c1748f4e88070e4c1fdc2151f6d0ede1e88ec686f70edc1bd8f99032207ba1bdc2151f6e0e441c7837b1f550ede01c94b3001208547db81d71ede3d3c01083fb08060d5c1a991610d420ae42069273076e155c4cb440d88f6105c7d5440380122dbc9ea855716da0afc3e78b5e87f700848b1846708d211849ea92f724e60e2c42743b796be0a847ae43b38f1e01da007c00f00cd0e1e0eb83db00ee0e1694793d4842b0ecc7a081dd070a3eac1c38f8d007208541db43b387660e1c7c683851f5607bc1db43b3870e3e341c28fab0766466c1dbc38d1f310ece1c38f8d03b63d3c27b87190e5e002493983b31d8e464c7ab822d0fbe0f047d143b383b60f5c1c38f8d1e9e13dc390876903820e147d580ed1f461cf41df8868870f0e147d58003104e0f5c0e081dd1e820f441dd89251d8d0e161bd838503ba3d0400481c112260f1c43443858ada008442081ef22c6119c234801d082e21a41c1c3b70f2d0dee1e18f8c86df077c1f5945e86bb307c80b43599a664d24742433f804a02fa19bcef7025e3d9a19ac6970c450c6e29380570a960e2422983871b2e05fc31a86ad0a1e17242e58b890b5e1eaa18cc49310450c5e70189150ac906d632981b50f810aee54c83f713650a9e0c88022854b0d1c1a08021004606449ea42878042008a140c02104b71abc35386b50682266a12cd2fb03fd045e0d7891c81e700bc74040c98a4e1442054c51f254202a42b2409d87164a0a048c44d0122027406480cf04b60964230802105ae03cc08b83430ade12c4950884707de0f041df813e81e7169c2d5884881230274067825b004218e404893d4815318e43188286813b0c5c08b813d015202740798418813b045c09e809d0042013212dc31b24f5096682683c9251504ae2dd812a84a708744a8424f83b2201a125c5212629085601094e08417013c01b8066840b452407e407f80fe059a101c8ff04b107b6433806a839b1b6498941cb805a354408f41b9a68a07bc3cb41b180420d5c989417980424c4a089d273082d0296010803903ba538203bc077050a212a03bc0390a562304a5980770d561764a068281063201740fa40778a562514374811b014a37c41ed403d8a5623048d3803d036205e4606858500ee192c18c81b910ba3a641e98731022506e60d481ab130e143a089c84b0dd20c5c08941b18a56469c27a8d0503ae170a0bcce1707a60a1401e926b12623a641988112817f29dc05f8a7502f20d5c53541a383b649ca0cfc19d24e505e6010897a817f133c05f817914ed064e031841882f300844d6817904d24a3c535417982f2299c01089ad033e29c430b819324ae23120cfc17914ce00844d6825518222994536899d03270084979417982f229e401089ad02e24f743df87f30f42064c538920906ea13fc15f8a6b004226b412a8c1114ca29b41a9830d11b5064e53d817914f200844d6817127ba) (ReplayFast.packedGroup 6 0x14a408fc373084a35343c086eb1caa1122030c09300fe0f4c0308471095211fc28c802f01b6112c09984a30a3e047c0e081c9100e126a099c06107a6024c23884a900fe146406d844b005e11fc0ea811f8a32080426084bf06da244c1df876708e6127c3da8223092e197416740db9a9a1df4984406180c201fc06d8de504020f1c1dc8e2f1c3e35343c287230266047c1bf8dfe81b701841e9820100fe130425f80da82671974099830a81b7146401783c707720db43b287670dca1ed46a68deb1cc6036c24c82230266381206dc02f0a320ee41b687650ed61b943918d4d023e35b2030c09307a611dc0c080610a7e39c406d853f1ce2130426184bf02b21164644814d11d9056626284c1097e31dc629814d87ca0a9206dc3570299018604983d308ee3384673806106ae036c0a6c4c50986118c22e8c2918ea313c13484131455036e28f8201098a130c2b68565038214cc2a08cc500921ccc1be8ccb0ee6086439184e9197d01862a780610d3605340ac868f098612fc266845b192216dc3f086ff0042036c51c44cd8a9e018434d814d02b21a3c25f8c7d0b6e1f8401086ff01b628ba23bc07f012608041e98ce119aa340c0ea8913197e08641118ccb19b60f1c1dc8cfd19da19741d487b1070906060c0817f0036332c1168cc487a701fc1e984a9078e01fc1e98cc2861708043918755023e358c1118dff06960c2a08fc51b039e047a1e9c3d30291111e1e3847087a710e40f1c3c70959024e03f809303c50e1626084bf092d078e1e583c107a211dc22584a907521b943b29153095901c61e083cb001211dc22583a900e215ec3c2873503ce08ac1c24149886610e46a0409380120f2c8c9821f098a13041e083f316e630341e991de80ff111c1e18e3b0012111c1e383cb07723a9c6848e6d00de00bc6a687850df6024c097810a80f701ec03f4135829217c409a81e28463008416b806300ba08c2265c0210039131e26384bc89930c84a7944c786a600241908b4c897b00844f8435590be0d5225bc3c323e1114614287d127a903f607e8960882b02fc0b5816913b5000600085e48153000405440c98002032203fc00100fd01e6000807883db00040f6406b800201aa051c001014501f6000807c80bf000402f43fb800221da178c00105e10926000824887b7000435243d78002211a0b3c00102cd0d560008354873b00042a142d380020b4a1b7c0010d650dae00086ac86b300042e643478002154203ac00100e90d1600084cc8687000426543418002132218cc001098d0c5e000845084bf000412f41e580020792153c00110e90a9628f853f0002159432685cc853310fc90e4281925e27342058b3a84f3458c010931328924f52110c3ab0f2d06d60eb8076832f085c1108197033205f413c81b484b7174c14c424d8eba1d643a2874d0d220aba107c20f1319090e26d8952846300043f2420d843201da0ffc32f0be253ca0f9d257034e1ac40c9c23f0596064a0ecc5570ad105862498160838711a423285fa8373316401c81c10042004c2958989116e24fc12641a18002147c319862d0ac21ab42f782f082bf50e428781ff0c9e07ca02cc3c700b103b602c80ed078e3dda076c05907a63adc0af8f71077e3dd41c98f7d071a3dcc8cd80a501da07ba0afc3cd00b301640af8f7d07a23adc1e183bb104e000c27c8f771eea03b60e083d701da3cc20afc0590342057c1dd8051007614a41b983d1028a3dec004943925b2119c085885718863d7c31089190b322e420d0cf73078614020afc05902a714a4174413d87ae03b202cc13d22fa0164142815303423cc40af8f77082a4f543c7823a8343054c7a98059027a3dc40d0815f1eed06868be8f7b00120f2c1dc8415028a3dd498993d5017e070411589130916210a0a9c059027a45f40048021262607041c3815280b304f40048f5f02be3ddc1e583b9082a103c7ba805904323cc40e7851080b33adc0378f5f00123d4c114857b0f1e3d140e480591b423dca0afcf7100120fec1c68f73146e02940e081538a223cc209ecf7b0012008409e8f771446057c1e083ab1d6e051406c81630b32090c0a98319148d058e9dd89e482bf008409e8f7714460f5c7b880091eea0f541f991931ea636a43c287350e461f7c1168f45017207042748f3103b20fea09ec0211ee23dec00483cb0772105c75b81451eea0f5c037813d017e057c6d483a31ea6121c24589e3172a099c004891315b60e1c798415f80121e1437286ef0e461d9426e810b037207042748f3122d20e1c3c78291227a3df47a98f451b863d6a09ecf751ee20f5c7bd85991ebe057c79883db06a604f20afc06f001214740e781cb09d2244c38c848b0d1104f603783d700123d4c8b68da9142a251c3c284930df648d209dc1eb128903f61ff850a802f119409d822b002e117c20583ff01f9005e000802107f211940af8a2d23e228d402a89b5027625849cc8a25073a479c3d78761027a1b7c22f8016827b008451a89b5124e04f20afc465004237644b0413d8042283c0b584690fea0074431899d12c104ee232802106ae27c200bcdd7002d03f65e08c5507164e62077c05d00c62092053c6210215023e38f87d70255011e09780fc80030084000808f08ce011a047c2a5041a06741a3834103be008a000c021068e0d0401182a50002))))) (q (q (q (ReplayFast.packedGroup 6 0xddc1ee4223a3020c62109c349058d078e18c8564839b00dc2b9413f9df63be477e813f1d9504f64888967027900f628d803c838f0fbc22c840c8363148c99c91ef0ac905e60108a2282ef1b742b64141867a0ce419d8bcc827b274450c82bd1409045e075814082270e0c9a940a58cea0792017c117027a002408981c1014a00ba089c13d1ec2008428f81ef1ec60e347b3856d072a12c42348112827b04f40e08826822f3db408b8f6307220e3c9a88f66822f07bc0e0813d1ec23db41c9802f805e3d9a07dc02105ae13c427d8116805f0f1c1e583b91eca00bc797800902f100be7b0852b007206c40178f6d03ba071c07d89890b8612c2017c0090a560f2c75a83b91eca01bc01783c706b614541b680f30eca1d9c17087d704460a4c04a810b03ae0a347a18f5902ee14dc2de87170bc615c432c859a83630f1c7b58f61084e3da20bcceb51ed63d8428e84e91226072c38c857f05c2122c37285270d02362c0ab8f50814b3d841c9838d1eda3d8c29f80a504963cbc4db8912827b0f0c1e883bb1ece3ad47b2817909f2000c09e8f2e82f300847b68f670b6a0f341e883bb1d6a03647b28f6b05ae00ec1c88f6300a23da442b8956812b05e48b18009012a06c40bc928f06a64a3418688cc812b07340108c93036205e4004826713c61564133800903c6275c1608095251e1fdc94689e90f86206405f41e380124a3c189928d13d2276443e80be839b002456e81c982f207241868179001245f45ca9163173607345af850503ab00844f241cd82f20c4c0e4c009039202fc9468178839300840048b63036205e40048b9522c2073443e8b9c83030cb42ff41638b2616341aa415b88523a820acc383082d01ce200821280a7014c039413f806204fa0a4cead1a0d050640686f3079d04fe1178721230a1c643c889690f3e12348a84133a09641242188f5481ef0fdca27407f866e4222030c2cd06be284200dc22b0036176200cc33100320a5403085f50bd601fc01082d70cfe050482680010f061634201401980fe0ccc03086bd0031001e00383b481c3001c38840dd800e056a06dc0070f91024e33c866f03c901fe19884b90cc9018625c806106621992038c1630812102c5ca406b827e0574118406180c20066198801880c30cc448740338a420d1428740078066001c03085210559001e003807f084500f6075842b25b900ce019803d079611fa01ec06b012600f403f8473095a134438c879103021122035c093007a001c0198e510946360c06d805101c200dc28e94e11d3e0b5c03a81c11a8e009c21a951280b70de44a6403d806608941e091a7000e0a1403584fb007a0374070805b12b2108a01ec03300c2089401e829306a64f52035c033044a0a1401e9193234e0184297806b006601c42cd406b800e00cc03080e100b6166c03584228127024c07b411f8a7e26642308e70807f190c2908e71023e143a003c07f089200cc003803f05320182003c00701ef01fc25440db879200ca049c3d10065001e0038427085e00cc25683c91a81001e06d8765000e1e44a84809281b7130426180db083a106c00284e706d9024e1c7809300c2351c96d8d1281b70e3c3c9876f0126018403f849b25b6128a03fc3cb00670524099803300fe036c7318d2d086a03da06dc133006601fc03084c1098635343c086e50dd61ed43b2815901b61cf4273841b039218dc064856d015206446bc41c980fe00cc06d85151d3e0b3c6a34159826601fc0ac8d41084e34ea0acc13300fe10d40ac4181885e54220acc42f1d1904ce1e38132829b008420b4149877204ce2568449006601fc21795090f2a1dfc3d984c1097e353422583bf2a16127a07bc4c1097e398c6968e371cb901fe07b83bb01ee00cc03f83c3089501fe03f83c3095901fe1e1806125a20184212844100fe127a07bc1331c5e00cc692802b025e12a41dc8e1f001203da035c6750cd601ac22981e482670f1c25441318cfe10f4169879a81ef35348a383ce806732e423884c5098203dc212813119c200cc1dc8ced19f254243ca86eb0efe1d9c1d084e506d903de03081331a0603dc31b80c88267111c67e806125a2338421a87c50eca1e44a848cf882630f0c238411f8b02097a049c4c509864f0203fc06f098a1304a8282ce80c3047c03f80611a4901fe098807f0a32024c06d814900c2078a049c061012632e2098c11f0266024c03f8ced0896387c09883c71cc504c621984dd0eca1e4472a8e5c80c3047c0998061012601fc26084bf02b204c40a68e1f087206020a6c07f01260184099811f026207542898159029a0a940ea8513026205340e48158859f130425f950a8263056426284c1097e33846768439078e454c67e87650ece1cec37287b507520e8c1d08499199601a42b8813103fa336c16482dd2646333a0eac159059e07546708ced1a06147c1e3915319fa1d943b386e50f6a0ea41c28ccb0cb234120eac2cf098212fc0ea8e1f03030f1c8a98e6303021d9a167c439054b10dc1e38e2e83ab072428c80da8393130425f83c71a9a54447174181825e543a0acc471089612a428c814d8872036a08fc133012601fc1e1852908e2047c2254133812601fc1dc847102660eec25441338266130425f84dd08661d9c3da8499025e12b2099c3bf093d0186049807f00c20f0c23883bb0896) (ReplayFast.packedGroup 6 0x1d1422780f1085210c404440d38376026608d81c501a602fc04a928d16da026414281c9057e2d7c0d3819281a7075408d80d302e606f40e2c467173506f69ea8b6d0132025430d82bf16be03ec73887ce82e70d4c8b086d9173a21f481e411b8236458c5c0811b16da008413c89e527aa2d7c95687bf0f4211842678b8b07160ca49058b8f05822dda08dcb811736046c0e48b6d00420d4c8b089e505e61b640b88b9d037a51ca08dcb811736046c01089e502e213543de87e702e62db41a9916105e61b645ce81c5037b190481e41739736133c04a8099057e2d7c4bb846a8133133c1a4809902362e040de80bf090e2e3c0e4802102e650c417d935883930d2410a41bd82362e0400c8b9d090a2e3c10a84cf0042116c0b98b8b071608848f0907706ee2dda0b9c3f923c211ea08dc491091e072405f40998692457c04a81f701322d7c3e081a7042902668af91cb0f7e1fcc0fb82c90e8a1e8417980a302e60d2401089e504a202645cd82d90ba603c45c5811b08b62e049bf8b9d0c960072078d26f0f9a03c413b409985e6024404c864b037907de1a482fb16c6006417c8b9c839300645ce411b899e0d2437086a3099e0d24010807126b20bcc00c830103ee467408d81c883ef09fc0e4c021119602549ea881500c604920dec6d50be2007600e8686837701545ca4197832e22a20dbc28f088506a60db80ad035106de0108055026d06a602a81a9065a00245b541a9926a08c4009419b86220d4a0bfc1dd0451059676c8f271d863c7c0e9808e82631b4c44f4125804e06a437440d18042094a060c621201d00ae0b2802a8173002430f407d82ba01f2051c1c10391028601082d6803f007c0fb40738246030202cc59507f5004e009809480533ce40e98fa8802729f4008c0290042004c16b80110046003c02784ff11e64622014c021002600e410c84d9127e008a008c059012a004401094d30051019e098833680b3025400d80590c6a1b8419080590c6a006c1a986e080b300448b080210053003c011401b8b320252008c0950146149c02781bd003618bc02c802108d20c6c31a84d90022105c1e3830707720574067828908f222a40dd40118a4e013c0de801b0416028c31a862f00b24b6c169806702fe0dac287802108d20c6c233861b0022080496c8125077e02e4039816701a207ec0144067865a0842014c4d925b24b6c01080b914460edc02780670052004c25d80a1068e0ccc44d819b10b61824166826902850496010820b09b2013c86c83d5036e288c44d8125106906de1d592830cae514c0db40a38b32149c02781bd0b220cac198845b24a61194212833b0042004410584d904024b6c0bf92d9054a29f437082a701460c541478657056e0c7c96582210667226c48682cd0d7228420dec17f09fa0ccc0de42a5809e1a8c355801b0b960a92051c4d90452224414a823310c2028c0b3433b8a4e10f433f8330866f13d495088c8849309247d98f8b084e3eba124ca0d086a3712098c67f09ea092409843338a06172c339433189fe17ea18fc3f90ca2288a055c3ab023a12bc32f8963100a0dc432683d501564a82185c09514fa008452442e198022a7c61542dd8bd217cc2fe401b8036525a0d2d02b034a42f2167cbe7092a2a1a160c22101390ad663e826918590ab661d8269192d094e004899683cb079401a802d1e1107964918fee83c71b5429a81e483730b441c4402b91aa3b3c0158f3282bf18dc64f413d80422dba08bc009022e275a09bc00912f1045e5ab826916bd03b625a8372804b009409b83bb07a20f0c29488d30076045c27c80ec822f0fcc2c8943905a208a422d8d95075e057c28640ed80760f0c1dd80250dda019c1f992d903721cdc5eb402591a604dc21283c307a20eec1e68201027a03b48598f03215a0094858802b022d04f60f188d2826f0f341e883c311a604dc09e81e388ca05e209bd2d9079a14a409b81b991a60eec1e183ef08b60b446ca413d828a1422071c2ed07e2172c071413b88c23652047c08f045d02962908564811b0c1c1fa40598cd6029200ec67b0ce2007402c851f03c501661e3867b0ce20f349c5839d1b2a114c1ed401d803a01642cc828480b319c41ac401d8d0a50e433f853511ed003e010809500260ab40f79273003a003c11d803b03d60874129835300b2119c23484cb082e288c41f808d28fa221a046c6070c6e22ba02cc095047608741a9825303d649cc4608095004215b40dc808d08ca132c09d860700b20ad4121413b910e0a7414a86d70b1e0d1a046c56d082e4e2c303888706965214a458883161a231c4e28b0f14ae05c42488e4a803b008404a801324e61ac4351948f0372458400e803b0a5202341e18d19127e04ec524859908ca288c10e892d0c1224e42ab90b4803b0254a4785ad0d9e230442480210d464584a4781b90d620ae42ce92731492007409e9487081609a42ab86c9161a1f84a7687c31622117ca128b12803b523c0f7938b0d46025401081ef24e6007420b9161118e119402a859909961f4c4ae84b3092a0c7a156c03900420864009893e803b15b483886a322c216bc0108113005e425420b843508ca0072152c17f0ce60f12122c03918cd071e0e381b0847b08f412289928443088420b429980361f4212fd39b185e320c1618b2b03e6092ea348a30844b)) (q (ReplayFast.packedGroup 6 0x35e00480c58b322b72061cb3b0042273c0b4887d160e006c595938915fe1184185937f13de521a057cb3913de028e010800901462b7200dc0c308ca2cec00d8b43015e21f44f78b06818702bc00d8b43162a119459d8467004220643ed9487012a008c9038b07062a07ac17540af8042273c05780810186097458a40c3a51a297a057ca5f096a3d1a051ca9f0045020e00c8b4280d3001c0108069010628cc16189c903e627c2041c00704d201a60108a0f00d202d405b84c701063072034c021141e005c0348c1d2616020e9cc845f04ad01a6618855704ce2c3c9858977185246349df917e800f008443180690d96020c5e9939b000e103c60e80b708be1a0c61440838042218c134939a80d301a417781910042218c041832f27360a742e9826918622f4c30181d881070084431946927360084431826905de133c09882e30042218c204819118622f4c04186030aae0cf44de85690f76174c06d859f183a0a7410e916c80d300243ba40538042491a003c053098e47c417182ef2736005c01088630b16491c1348c3117a6155c03480070b3e307416a9272800f020c361933d000d020e31f864105c101a62ab819100c640342f08d1921a5014e9cd802104aa218a022c31510a500ae029804b25060084013801300d20ebc2cc8083053e06440ef8567077e4364030894700560b5c1018045003e285418a887d080e1024504408380d2165c01082d70096020c941801300a60d9c501408389e6140c2c182ec80d3012c94180828097012c01581790106004c0c8804503bd018607b82ba808b020c2cb85990b22013c009805300421194061402b804e020c100801303220b340e0802103be013c0c387210df21c64397802b00c2014c0578045045213bc07885910b32165c179806d25ce035ca28812f014628540348425018711a41b3898f037e091c74840a3a3ee1bf42bc81e880d327c42f084ab1161011601382010026064416681c1030e1c7c3a987210df201849c58585043a181c1a5812d008a0c2403488d08107014c10a404b8106004c05185850b0e008422682d700c6012c0b38079254a0492057c0271099028e05181df0025028e04184d90419020e02980210146020c26c86f6810700249c582cd004e00ac051822b0026070402980210102020c0c384ef076e1c6438f872f0e961f7c057861b08c2050c162845104d202c44ee868313c102be040925b08fa02bc2cf84050f0e1eeca12891f08be045c134940916d102be5ac80c516f1028e025801280a7004c0e0938b00a60d24013800900c229f41a980f901020b341db81e50286155c0744083a75e0202029c02106ae002453e8070804f004c013804b00a501860708a10804f009c0108075006e02bc004805500e1009e0108075006e02bc0938027050a02540e0916327aa1a54072811b00c1009e04a81c1001202040108075006e02bc093808305ae017402a8231004e02c4072806109b2046c9ea82ab04a60d241a980a30aae4ed427790e9018640da08dc0210765038644a80e081f300841d9809f801202049ea928f251a0c341ab8981017e265415586fd0c55012e010819103be06ac16b809f040207040c882cd00f61c7439c871f0e964e2c115804b04da09ac163855708162844074d0d302064432025c7cf062a0cbc19682f3040207040c882cd03be01ec38e87390e3e1d2c39087690e321cec39781ab27164a0c115834f069a012c16280f90e7a10642128e91051e046c1c98bd10aae28444868bfd04de2a1c16780e904ea05ac45a84ed010a079a08dc02104020b3403d87210ed208ac94180f908323a4414787190e760b5c0948a1102362432094c38d1f2e040c87740f9a7160804166807b0e3e1d2c162832f065a0c54179871d0e721c6439d80e101f2434c0bc80172382008416b8e91051e416408dc0e904ea16e438340f98c422f442ab8bfd17c209bc543864107fe1a6485e8bf706ee117c5f840e194223e041c88f8a80f71eb470a92bd1f15012e03180210322077c0d5938b04560b340e08201057e012c2e9851b0536062444e87190e421cbc37c8769083201ec113851b1e16023c75c407b8ba6013c10082d7005a1c1c2dc82830ff6009c099807b0fbe081c863404ba7160afc1a68a7d0f9e0c540a080210322077c0d5819d25060b340ba81c104020b5c748828f0236020c01681870e321c842c88707043a461428385c7144e115450880f106c2243415680f904d2021406a80e9054604a463586e301c20ddc025411b9d2200840c881df03564a0c16681c105ae089c2c88507144e284478b81031e11027e0c894f310d60a52029c06300ba06440ef809f00420b5c013811b044e53cc14a84750b96165c1e0827b0002060c02940f781ee322a0b9d127175a0944504416b80c2243405982728237064410d8295039a227413d825880c30edc03040f1859a0edc2778c171099034e004808081470c3490f40998a7e39c2044c53d1ce1020604c8b9501020d5c04a82850042267c9ea80c7034e018c165869481032d7c04c8b9506ae2db404082bf26a9020604c8b9506ae2db401089e504a2034c05f8b5f01460254232845f08d22e045c58b9b12521b4402e81f9173a1b5c04493d5012a0bcc17d864b133600742e380810c3206ac03181df052207d2044c10902d60d445d1875d0f42) (q (ReplayFast.packedGroup 6 0xf48804085a52608ea039c23d005d017e31b803f0ad901668b182b5145d007600e800914fa2e0200ec4cb01a600360068c2f003a4a3c642401d801a30bc05280ad155a0d5c1a98c7d061e1bf4607400d801a021c00e846118e900761a48021146251a400e8c7d0da611140068087067202b45568021146251245f3810900b20e2c346881718aa31e41109282803b00342348086801b007464186cd00e61d743f9809118ea4a5c2e986010c52153c3a280ad155a00840c8800d01363214937832f00bd00761a48021146251a44b780ab0ac615842348c7d010a1b5419785f10b460072055c1f317ce06440488c75015a2ab44b780ab03be32140ce9373275102462308090810b32140568aad010a0582048cc8300e61d7c22f8c830d9a1f0c63e80ad155a024449e40738d9a0d240108a31015a2ab40b493a906a227c40398c84815b008451880b1003232140568c2f02de1b1c02a80af18fa120426b87c70ec200245c080b501660d44179927b046102ce05980ad185e118404340b5815a132a059c021146202b461780b304c6006a059c05518fa31d40108a31015a30bc0b78019190a1b1c05880af0902135c3df87a101662f9c346920918aa0dd405a8251098d02d60ac809c81670084056805508d651244f840ad815a015463e40ad80323214362802114624aac3dd87bd0e9a1f9c00c8c85015e0c9c2408081094e02b463c87130c7e303c17e915d0cc609c4191825a815b02b406940b180aa0242057c0091e8e2e02052c0170123021463e408780420292042c021081228c2039c3031285016602c8a7d185d01660a58151146202d426380b718aa49446079273033a45b40f08073155a06442d7809101620bdc02c80a505ba0a6c0ff827108c232149588c7505621d3a02cc96f049a1fd46028c8500b2320a039c07300324a346428c2f0d8e0be41268350801b28c49d4875d0e8a026c006860302aa02d405b82af098e067c62a400da7521d743a2809b001a053c086810f258e303c63c8271062a0fa2006c09b27521d7c3868305146205bc19c80dd015e04140848c75001a4a9c22f8c7c801b25b44b88087010a003438280ff005d02be083809b81362f9a055c32f026902961a4825e81371f3c1a489f080e70cb44b78019064e30bc05280ab000e2f9c15e801b00ba018c230809b29e619940398693071604e40af93030792009a055c0a503e6004a052c3270042092a051d00d222a443401e9110812306ac939403b8076149c1b982d70dda0b44071845b0711022e0a2833e8107191c3228575073d01ce02e80630115017e1388296806700cc31980a4809b2fbc04c82ec80870e3c801403f814200fc2b08043048e01cc95081910a8213f427d8521004211941b38a7d0dc20c6402f804d043e089c1e085c3052a0b44173805d06dd017e1dd81b100050136050803f00864a8453e8561048e10f403984650dc20c6427d85210042150429f853d0a7613f42e983d500c6017411b805f02ae0c542e1822301560ec4026816680bf3d1c53e84650dc200840c881c10a9e0a540bf805f05ca0c7c48d8a8b120a25945468171066a4f1a039c043014200fc950819100e60f2c11485210ac20ee41e3853d0a7613f414a81c306a6018c02e86e110ae017a039c3c70086028401f92a10ac20ee418a832112aa088c090811d040500fe73885e9007d010e06485990d0250e40d0401b8086297c04180a305e601cc59c804314be015459d801b165600844e7863f0f16024418540a380362cac0218a5f00aa2cec0398b39090600844e7817101462c5406b8b430c7e024418584d507321e2c2ed87bf160e4cc43f991d915ba0b640cb8afe8123010c52f8091160e01cc59c8021139e015459d817100362cac1408d7708c22cca051c0a3251e2d0a051c01b1656010c52f8055167601cc59c8021139e2a741858327010218fc3c582fd03362c1a039c04314be04641f6804314be0cb404a404380862c1c0398b3b10fa0392039c04301862ccc039830b00362cac0938021139e0d5c58a948b0146521c0578b39091622ec12e8b4315ba0cbc2b6825711a6090c30340af815e01cc1ab830b162a1b34093804329162c1c0618b330042273c0b4801b165611b40628b43092a0d8c059825d116a20243c682511bb2036406a8843044a2c7a062c6d7093a13841dc8d4a815f01cc185801b1656176c5a18357162a00844e7825d0189028e039830b06ae2c5436681270086522c58380c31666180400d8b2b0042273c0b483510e822e8c3af8b430ba61dec05182411671028e1cb832f0129010e0618b3300362cac0518b4300862cec15480ae8087028c5a180c3166601cc185860100362cac1ab8b150e820c14a4388bb28a61f0459c86a90a92048c02140a3812a4a3c01080e080e7030c599801b165611a459d849100e6240c5e28b1515fe472c3df87a10652028c59c4073960e0434039801b165611a459d8491024e00844e7887d168617c49478b1529161b4c004811515ba036419788d3115d01ce2348b3b00e6240c9478b0710fa2d0a039c021139e05a400d8b2b01862ccc2348b3b09220fe426987bb0f5201cc583880300462ce41c5822080e700844e7816900362cac0618b3308d22cec24883f909a61efc3d08bc515fe0ca40398b388187117c06180e581ae2d0a070c3030045) (ReplayFast.packedGroup 6 0x8401d407f836e522203bc06b0129019e043829c807307bc01540359b6a10b421c8fa4804702d401c8ed50a3a0da40f2802303820634390876900ce3c7405a91531d7d008e010806700ee008c9ba8ef700723b5478d85e70069019e03b802100fe0bcc1278067040202d401c80b71da901fe0338201016a00e476a807f016f070448980b51d7e10bc78b407f9e06019c01080771291019e004808100ee02d41b4802105ae0a149fb88f500cd01de03b81ef00fe186c01c8ed5016a0da4015800900be3c740738f1680ef08ac03b8f0f038202d401c8ed50a3a0da40f28009016d01fe11580b500723b5428e836903ca002403b8f0f00fe070405bc18b0e321c946e78ee1016a0da40ed802a80ff02d41b4807e80ef07bc05a80391daa070478b81031d7d00e600480b7016a0da40158021017200e4230916307164e9201cc0b9004200e40eb8009016e3c6c040855700ee094a05cc1910073008405b80b506d200ac01c94e0816f07740094035816a3c7428c803518ba1c7c3eb8f1d016a0da478b87ef1d4102d60088f08813b190440940118786004404e40b3825e10dc102822e816319ac1f540af81f6082204ec0130382027201dc15307f2004451183bb07f200ec37681110382002a056c27d037d02ae96c829a80070f0c1dd92cf038e000a052c46711a5023e7d391132016442c28d808e813b4b64005409b82563ab43a1408785362ebc2a6872a80df155c18540518c9a0402014c029005d01060d1919a801f003c02080990082003c023c461133101060078041008e24dc10c81ef03be166411981ab0432087414e877905ba233a023c04700820644007804703be3644020804d835e012601082d710f5011e0f7800f80560104023800f004205dc0114047805601040c88fef20d6070400790bd0012063c023902b031214e402487190e4a069474582a1208e415c3818041007e53ca007c00f009a00e40108041033201bc028802a80df0864020405180a205741a0405184720a64a0782d4809b003c0c88040801f00ac00781db0099003e028820b001d0146028806f00ff15b4015406f9fde41ac0f290bd0056073c115800900dd01467f7906b039e079411590bd001200ac028806f808e062c38c87251b9e076c8154051a506010436e8fef20d6073c85e802108c2006c45082691079011e28d80508083025402081d7008e0084869906b1fde3e14268871f0e960104037916327aa1184015809d235101be0048081008e41ac8698557004202540e0821316dd014601f90d4808f01040ed80948083025402081dd008e0136939822b1fde40ac0e0906b233642f46e787250e3202e47c2404780120104040802127aa0d5c155928d251e02fc4c0922d0f7e1ddc2a7839a808300848158041208e08b4142823b012a077c0ca81c10012275404093d506ae4a3c94682ab1302166c05f8171092648ac2c186fd0f76431c3c391351b9a2002020c09503be00841c340118082011c0c88010808f29f4020c0090a62091485c84f9008205f4010805d25ee0ba4212843f0876011c1a98323251e4584038828d017e013434f807f020221c47d39113206a444405d905c808f14c401082e925ee00240388047004214c414282450012010421d804d01160a3402880f50dd24f52028d36b27a9013603a9280808f14c485c804102fa03b402e806b0cca01d414680ca8087406c0218ff6805b479470e402582e62ea44ba8173180d002e1e683bb078614a41b98425009a021c012806f013600b4005851b008e00bc0c687190dca02947d78fa91f6611bc1d183d900a23e5a052c51b031a1c6c373871f0fae1c643728dbd0c4213b427585bb0abe0e941fe8fa4808f026c005852906e6109402683c30776021c012806f079a08bc38c87210e3e1c6c37291850fae1b9c96f80470a36445c885908f1b7a188427684eb0abe0ff41d2400b8a520dcc212804d07860eec0438025079a042c00591130e02443a005c52906e6109402683c30776021c012809b079a029465e851700150296085802d00de0f0c1dd852906e6021c21283cd014a4464849911b025e134438c87210dca1be43db8d66814b042c03783c3077614a41b98087084a0f34052911d212e134438c86e50f220e9c2768756814b1c04085409b809a14a41b9842507860eec043802507860eec2948373010e026c79c8f3f00a20e4479a409b87860eec2948373010e0f3404d901720160e440288ffe81371c0429483c307760dcc043901320120e440288ffc804b0f341e880251db63b2c758882d1db23b7476b8513025616ec0a4402587a200940858f23134e3ca2012c3cd07a2146c0128ec5005e3b0c76086210b7611bc0ad87e30fd61e443918421000a1ee2012c51b079a0f4409f80251e4a18840b24025845e1c6c373871f0fae1c6437283d1078614a401e8f171e4218846de85df0cb219742ea802507fa055c6d48eec810f000c23381b0809b0f341dd83d1009a3c547898ed31e2200f475e404d8a520dcc21283cd07760f0c04d802105ae021c00184670099021e05280ab010e3e3c7cd83911f41021e28d822f0e3e1f5c04390ff21064414310812a810f00f404390e3072243e2055c10b220e442435d9102814b40147fc8391200d026e294837307760f0c028c0510b7e116c0dc409181463ea2043d1091f42)))) (q (q (ReplayFast.packedGroup 6 0x4100822b008236ac833400f802202e40078fd120e2074400484e307960f1c1dc8ef520de41a40e5812f005d003e00290711fa2074400785b50036009e0ef802b08be494a010c2ff01390066037801a8003001404a8019050a00843e880b902ba031c09392bf00c624dc11d81ab0012020400f80010f9e0d5c02a845f08ca04f430c8557004e0384014921d05360a7425b93cc8053014c01584db0a4e3aba013c4f306e600ac26f836a8043007c00c809500021f3c002845f08ca028c0d5817b02ce008403c80ef10ca1862010c01f0032025400087cf050a02e40b380ef00fa0c9414a829b012633aa00fc4690009006600682148003025400c8001003e076c042401f80324a3c1ab80090102048c083928d13de02fc43e80090e4e038a000c01913de02e404a8019000245843509257031e0ae2000c05f053600641ab9163001202040338001019e4f0c0a6802880032fbc00040198032085406780090102046c00f803108d2053200fc095042a0a140ed823b018e07741ef81fd00be2eba00cc111042a0a14208823e802b005405d83ff18d9005620583fd019500361ab800580320034054800d0032005400292a10275001600a800d00324a84002815d07c20f5c067801f01460d0c30b802105e21b841a9800900e2027a010c015000a003400c92a107c2033c00f81c107ce149c294852b0012034403880af04c200d44894005801a00240388081050a005400f80a32a0207041ba801909ea4a840088005078e00843878215013e0d4a010c7d508862dfc072837b17050016010872d0a4e0efc00240218b3650341d64015804200341e583c700ee0052010c015001a025401583d1079a01aa00ac009002a0f2c1e88026802b003403880150042029402c4021801a085404f8a9c802b00340388081017e006400a80950146069c0688107024608542ab86fd02da51ec18985a116910056006807100324a8404a8285014600840a6804b077614a41e68d05011602ac01d822b002a0574080887101721d1a01dc00d28ba0252010c021019a023200cc0190076003404c8009007e01c40a680308033003400f80a30b1a164c01d8019008a00fc0a6801100950116027800901020a141ba8e45021a1b6409e8121022a22e201fc00d00424a3c10a403b803e1b5401d80a30b26163408c80b1021100ee00f800d021e020c142811c803f0254006c0b9001a007c00980a3007e0a72006c01f01720034197831506421b8400980a3002239c40448099007e088c14d807f0942522200fc013007602e400680110702011407c854b0356011c14a804d003e08a414581f1024d01361e58026808f011407c81ab0b320c54196832100c2009407a887d0209011605c800d0b2e013c1c080110b3200ec27e81bf041e087449b8058807700ec026803b0b22165c094827d01f206cc048403b8572503c30a80f8801b004c36e84670322011c01d86310c720dac07b8599007e0a7410e8045004205e40a681910c6218e41b580f7007e153c14d909b062e16740068035017a0f34007404581ea04140c88045004a21f4030880b0301011e023803b811e0fe401d80570055023e2c880a3011e1cdc2a280fe811f458c233859911a6026c02b8059005603d408283c70796045c247941d083e1f542e9863d05a5015e05192530a96015c18d8fcf01f2037c04780ac8137234c05184bd035603e404d82d300b2023e49b82190af90166010808e801b003402c841f278d02ce03081050dfa0092051c0b903bd00862d780cf0041026e2e4839e8123025453e8286811f0534015408780ca00d416d403da7520362018c05f0053000c0078013038200a401a85e08053000c00780b9296a403c79c91530ed61c240434023869203b2002c0b9000a0244057803d014d001605e80b9000a00a4805900f20124034289812b01d61fa404d918508de1f7480283c1004500a605c80050052226c05140298172001401885170052074c84388bf211900a628b80b9000a02f404780b500621ee43908769005202cc011402987a212940074005817a00bc0858fa71f523e9479c80290a26056c3f187eb0f221c8c3dc8e53000a25040078743077a11bc7cd40af815e403201ec0bd0172024428b80b50c42421c01e9088816b155488740a7814e00ba057c0c11fa9000e38593390005008601080b4814302840574129814219ca028c0a100a100960108024811b008404641278142080a02cc02100b100ce05080328107028404141258042263a04fc021013d048e01082aa8243008409b411d8142078a08dc021275d044e0108112823302840b1411780420c1a08ac02108290446010845081fb008407e410f81420682038c02100e103be05080ee80c30084030410d814207b2084c0a111c1041e0108980820b00844a3410380420c72080c0a1106103fe050850681f3028438340f7814215d207ac021142903c605081ac81db008489040e98042289a073c02113d9039601089de81c700844ec40e18142143a06ec02113e9036601089ae81af00844f540d5804227da065c021145103260108a3c818b00844f940c38042281205dc021149502ae1478293015502e601080b9002602ec0da93d48177064400940b980260644004802106ae01c41a981b5013d02de4cc925303bd02d69cc808c810f257c99290088077) (ReplayFast.packedGroup 5 0x7c0208009003b01140294015853a087400280a309b6013c1c787c50b2e16441dc8765002a00e43c88043004e20bc00e404d8172013200bc22b002d006e115801a8013002405740438012010a010c11300410156004835c80a724dc01040518012241a027c00910d90136004885480971f3c0104049801230da023c22b0979011611580ec8083002417a403f80123fca01ec23b004100e60048ff8805f00247fa402d80123f32014c0091db5009e0048ffe804b002479a402380123cfa00ec0091ff900660048ff680230acc078400980220004020818500120a7414a85cb003e009c3cd4009800a0074a6982010012008c00f8027004a00a426d8019049100a6002820129a6007c0138025003a008c004807b0e3a1ce438f874b030a0174031804108be019467582470ba60c5417994d3078e165c3cd836700a20924039814128be08ac26f83450b3a00a40258103058e30541a786610ffe036c302892904d20322014c55704da0afc5e88bf117ea00b45fe402788ca0012012c023122600fc014401d830a0024002802700710056929882b1299002600f81850026076c00a800506ae005c02f8008802f015402080210006005c23286f5053a3d343ea800101da01840828125045a120418a88b50049006e14e800101ea426c18a832f0165005600981db24e600540a681790061005602f801507f200261ab8465030a002400180871abe0074034801a802b0104011801303b649cc8cd822b0012000c0188465008a03f400a86f50bb6042c7a68047277a4af2011c1c10025008601e8357004201242634021884a008c01e8041177a2ee4267804d17764ecc0278bb30aa61fdc3f8877b0fce00bc8bb8020809f117c01e404d88d200f2010c021176a50ac027404988ca00f60268023001a2eda011c023009a0d2407a40238046119426380530bb6012402b82691ad61fe402a87610079015e15f804900ae09a406b4057898e014c2ed804906920154134800100c2015c3f887e700420d9407387cb01b9015e02484c700a6176c2a9845f0189014e02083490209008e011804d009209a423480d4809301240208bca809302440298ba501f601240694053803e01345e48bc700a61194263405383f201345418055178d013e012804d17561b7ca2c800916910136267800480972f645fd82690185011e04b90f1085e4312022c3f9250603a2016c489005a200a020c599000100fe034801c8077017c01540338a7e0f7c0194035842e1872017c1a914fd00a6002800f801e02e400880288037017c00d402980be119400dd07300260d5c000801b08d21664092401b9fa2051c0ed901f0382)) (q (ReplayFast.packedGroup 3 0x2400f83df17de39c428f8c250772028411182df08f100261fc84db00360082003c00925b2028c003803b016e007c00282650a4e115c4c68da7043a016a003c0a300124b6400f800d000a099429384db007e070c232845f281e001c05b804c8013070400583e30992080414e829b001e0024002821d00520124011802f005a10e4036801109b600ac05b805308ae011a008c02900aa03ca007c29b0146132400f803500ea00dc008894d00a200ac0268235000d002614e829b0992007c002821d0012003c00c8621008a012c029802b00a2136c0db800680130a7410e84c9003e0e3c1c98009002a029c00e80248013) (q (ReplayFast.packedGroup 1 0x7c0038003001200149c18033007500162648009000e0a7400f838100620014612821d002e00f2004c00700be0a6c14e801f001a166418a8955023e) (ReplayFast.packedGroup 0 0x80130322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32182 : (runProg 6 (evenMask 217) (s32182,get4 s32182 0) p32182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h76 h88 h90 h92 h100 h102 h105 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u68 Z600 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z606 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z609 68) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,Z7262,(R u1 Z3 1)⟩,⟨Z1076,Z4831,Z1076,Z1076⟩,⟨Z2038,Z5656,Z2038,Z2038⟩,⟨(R u63 Z3024 63),Z6496,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4190,(R Z7660 u92 92),(R u65 Z239 65)⟩,⟨(R u90 Z1268 90),Z5098,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2348,Z5849,Z2348,Z2348⟩,⟨(R u118 Z3221 118),Z6644,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R Z484 u26 26),Z4444,(R Z7805 u105 105),(R Z484 u26 26)⟩,⟨Z1514,Z5246,Z1514,Z1514⟩,⟨(R u113 Z2533 113),Z6090,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z6983,Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4682 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,(R Z5400 u120 120),Z1809,Z1809⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6222,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3666,(R Z7128 u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3984,(R Z7334 u92 92),(R u65 Z29 65)⟩,⟨Z1119,Z4878,Z1119,Z1119⟩,⟨Z2108,Z5728,Z2108,Z2108⟩,⟨Z3086,Z6542,Z3086,Z3086⟩⟩,⟨⟨Z285,Z4240,Z7693,Z285⟩,⟨Z1343,Z5167,Z1343,Z1343⟩,⟨(R u102 Z2379 102),(R Z5867 u120 120),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3249 127),Z6692,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4496,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1537 90),Z5290,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2569 113),(R Z6128 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,(R Z7024 u105 105),Z3495,Z3495⟩⟩,⟨⟨Z939,(R Z4722 u120 120),Z939,Z939⟩,⟨(R Z1892 u38 38),Z5432,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),Z6268,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3719,(R Z7149 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,Z7435,(R u65 Z71 65)⟩,⟨Z1181,(R Z4895 u120 120),Z1181,Z1181⟩,⟨Z2179,(R Z5744 u120 120),Z2179,Z2179⟩,⟨(R u63 Z3128 63),Z6574,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4292,Z7737,(R u79 Z331 79)⟩,⟨Z1403,Z5188,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6036,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z6895 u74 74) u105 105),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4544 u120 120),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5310 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6155 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3561,(R Z7052 u74 74),Z3561,Z3561⟩⟩,⟨⟨Z970,Z4771,Z970,Z970⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5491 u120 120),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u49 Z2927 49),(R Z6326 u105 105),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3761,(R Z7190 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4144,(R Z7633 u92 92),(R u68 Z179 68)⟩,⟨(R u24 Z1198 24),Z5071,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5827,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3199 u54 54),Z6614,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u68 Z392 68),Z4340,Z7767,(R u68 Z392 68)⟩,⟨Z1481,Z5207,Z1481,Z1481⟩,⟨(R Z2504 u80 80),Z6063,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R Z3316 u120 120),Z6925,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u79 Z750 79),Z4648,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5356,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2682,Z6194,Z2682,Z2682⟩,⟨Z3619,(R (R Z7108 u74 74) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z1023,Z4793,Z1023,Z1023⟩,⟨Z2002,(R Z5629 u120 120),Z2002,Z2002⟩,⟨(R Z2989 u26 26),(R Z6450 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3831,Z7240,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R Z7272 u105 105),(R u1 Z12 1)⟩,⟨Z1081,(R Z4846 u120 120),Z1081,Z1081⟩,⟨(R u36 Z2048 36),Z5661,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3049 127),Z6506,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z261,Z4202,(R Z7669 u92 92),Z261⟩,⟨Z1280,Z5125,Z1280,Z1280⟩,⟨Z2354,Z5853,Z2354,Z2354⟩,⟨(R u63 Z3232 63),Z6652,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4456,Z7816,(R u15 Z531 15)⟩,⟨(R Z1521 u26 26),Z5256,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2537 113),Z6099,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z6994,Z3420,Z3420⟩⟩,⟨⟨(R Z886 u26 26),Z4694,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1815 u100 100),Z5404,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),Z6232,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3683,(R Z7133 u74 74),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z35,Z3992,Z7350,Z35⟩,⟨(R Z1123 u88 88),Z4882,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2142,Z5732,Z2142,Z2142⟩,⟨(R Z3096 u44 44),(R Z6547 u105 105),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u102 Z291 102),Z4248,Z7701,(R u102 Z291 102)⟩,⟨Z1357,Z5173,Z1357,Z1357⟩,⟨Z2384,Z5871,Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z6700,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z676,Z4508,Z676,Z676⟩,⟨Z1541,Z5294,Z1541,Z1541⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6136 u74 74),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3501,Z7035,Z3501,Z3501⟩⟩,⟨⟨Z949,Z4732,Z949,Z949⟩,⟨Z1897,Z5443,Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z6282,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3733,(R Z7155 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R Z7447 u105 105),(R u1 Z104 1)⟩,⟨(R u24 Z1186 24),(R Z4901 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2209,(R Z5750 u120 120),Z2209,Z2209⟩,⟨(R u127 Z3153 127),(R Z6580 u105 105),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4301 u120 120),(R Z7742 u105 105),(R u79 Z341 79)⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6042,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z6902,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4622,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,Z5315,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z6160 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3582,(R Z7060 u74 74),Z3582,Z3582⟩⟩,⟨⟨(R u24 Z975 24),Z4777,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1965 102),(R Z5506 u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2943 113),Z6339,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3765,Z7194,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z194,Z4162,(R Z7644 u92 92),Z194⟩,⟨(R u24 Z1202 24),Z5076,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5834,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3203 u54 54),Z6619,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u1 Z414 1),Z4356,Z7779,(R u1 Z414 1)⟩,⟨Z1494,Z5214,Z1494,Z1494⟩,⟨(R u49 Z2514 49),Z6068,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,Z6937,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z760 15),Z4658,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,Z5367,Z1712,Z1712⟩,⟨(R (R Z2696 u100 100) u120 120),Z6200,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3639,(R (R (R Z7112 u74 74) u92 92) u105 105),Z3639,Z3639⟩⟩,⟨⟨Z1048,Z4798,Z1048,Z1048⟩,⟨Z2015,Z5636,Z2015,Z2015⟩,⟨(R u90 Z2995 90),(R Z6460 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3848,Z7245,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R Z7279 u105 105),(R u65 Z20 65)⟩,⟨(R u24 Z1088 24),Z4853,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u102 Z2060 102),Z5693,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3057 127),Z6520,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4212,(R (R Z7675 u92 92) u105 105),(R Z271 u38 38)⟩,⟨(R u90 Z1323 90),Z5140,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2361,(R Z5857 u120 120),Z2361,Z2361⟩,⟨(R u63 Z3237 63),(R Z6662 u105 105),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4468,Z7827,(R u15 Z634 15)⟩,⟨Z1529,Z5262,Z1529,Z1529⟩,⟨Z2541,(R Z6106 u74 74),Z2541,Z2541⟩,⟨Z3460,(R Z7010 u105 105),Z3460,Z3460⟩⟩,⟨⟨(R u90 Z901 90),Z4704,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u36 Z1824 36),Z5410,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z6246 u92 92),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3697,(R Z7138 u74 74),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,Z7361,(R u1 Z43 1)⟩,⟨(R u24 Z1136 24),(R Z4886 u120 120),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2146,Z5736,Z2146,Z2146⟩,⟨(R u108 Z3105 108),Z6556,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z300,Z4256,(R Z7712 u105 105),Z300⟩,⟨Z1367,Z5178,Z1367,Z1367⟩,⟨Z2390,(R Z5907 u92 92),Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z6884 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,Z4524,Z690,Z690⟩,⟨(R u90 Z1545 90),Z5299,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2577 113),(R Z6141 u74 74),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3519,(R Z7042 u74 74),Z3519,Z3519⟩⟩,⟨⟨Z960,Z4756,Z960,Z960⟩,⟨(R u102 Z1906 102),Z5457,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2855 u120 120),(R Z6302 u92 92),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3742,(R (R Z7162 u74 74) u105 105),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4046,Z7471,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1190 24),Z5058,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2214 u44 44),Z5818,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),Z6591,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z349,Z4306,Z7750,Z349⟩,⟨Z1465,Z5197,Z1465,Z1465⟩,⟨(R Z2475 u44 44),Z6052,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3273 63),Z6908,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4630,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R Z5324 u120 120),Z1629,Z1629⟩,⟨(R u36 Z2653 36),Z6170,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3596,(R (R Z7070 u74 74) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u24 Z983 24),Z4782,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z5595 u120 120),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R Z2961 u105 105),Z6408,(R Z2961 u105 105),(R Z2961 u105 105)⟩,⟨Z3794,(R Z7228 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4169,(R Z7649 u92 92),(R u1 Z213 1)⟩,⟨Z1235,Z5082,Z1235,Z1235⟩,⟨Z2318,Z5838,Z2318,Z2318⟩,⟨(R u118 Z3211 118),(R Z6630 u105 105),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4368,(R Z7786 u105 105),(R u1 Z426 1)⟩,⟨Z1499,Z5220,Z1499,Z1499⟩,⟨(R u113 Z2525 113),Z6074,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3345,Z6945,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z767 15),(R Z4663 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1756 102),Z5372,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2700,Z6206,Z2700,Z2700⟩,⟨Z3649,(R Z7118 u74 74),Z3649,Z3649⟩⟩,⟨⟨Z1057,Z4806,Z1057,Z1057⟩,⟨Z2025,(R Z5640 u120 120),Z2025,Z2025⟩,⟨(R u90 Z3004 90),(R (R Z6470 u92 92) u105 105),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3859,(R Z7251 u105 105),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,Z7289,(R u65 Z25 65)⟩,⟨(R u118 Z1109 118),Z4857,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2084,(R Z5706 u120 120),Z2084,Z2084⟩,⟨Z3068,Z6535,Z3068,Z3068⟩⟩,⟨⟨(R u102 Z277 102),Z4227,(R Z7686 u92 92),(R u102 Z277 102)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u92 92),(R Z5145 u120 120),(R (R u90 (R Z1337 u74 74) 90) u92 92),(R (R u90 (R Z1337 u74 74) 90) u92 92)⟩,⟨(R Z2370 u38 38),(R Z5863 u120 120),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3242 63),(R Z6671 u105 105),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4486,(R Z7839 u105 105),(R u79 Z648 79)⟩,⟨(R u90 Z1533 90),Z5267,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2549 49),(R Z6118 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,Z7018,Z3488,Z3488⟩⟩,⟨⟨(R u90 Z908 90),Z4714,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),Z5414,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6256,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3704,(R Z7144 u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4020,(R Z7387 u105 105),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1176 u88 88),Z4890,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,(R Z5740 u120 120),Z2156,Z2156⟩,⟨(R u108 Z3114 108),Z6566,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z315 15),Z4272,(R Z7722 u105 105),(R u15 Z315 15)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5184 u120 120),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u102 Z2394 102),(R Z6031 u74 74),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),(R Z6891 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z705,Z4536,Z705,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5304 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6146 u74 74) u105 105),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3547,(R Z7046 u74 74),Z3547,Z3547⟩⟩,⟨⟨Z965,(R Z4765 u120 120),Z965,Z965⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z5461 u120 120),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z2912,Z6314,Z2912,Z2912⟩,⟨Z3756,(R Z7176 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z4132,Z7594,(R u76 (R u68 Z172 68) 76)⟩,⟨(R u24 Z1194 24),Z5066,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 Z2271 108),Z5823,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3177,Z6602,Z3177,Z3177⟩⟩,⟨⟨(R u24 Z369 24),Z4320,(R Z7756 u105 105),(R u24 Z369 24)⟩,⟨Z1471,Z5203,Z1471,Z1471⟩,⟨(R Z2479 u44 44),Z6058,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3294 127),Z6913,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4638 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1659,Z5344,Z1659,Z1659⟩,⟨Z2665,Z6184,Z2665,Z2665⟩,⟨Z3614,(R (R Z7095 u74 74) u92 92),Z3614,Z3614⟩⟩,⟨⟨Z1000,Z4787,Z1000,Z1000⟩,⟨Z1978,Z5606,Z1978,Z1978⟩,⟨Z2976,Z6434,Z2976,Z2976⟩,⟨Z3826,(R Z7234 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4180 u120 120),(R (R Z7654 u92 92) u105 105),(R u65 Z232 65)⟩,⟨(R u90 Z1262 90),Z5086,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2343 u105 105),(R Z5844 u120 120),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3216,Z6639,Z3216,Z3216⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4428,(R Z7797 u105 105),(R (R Z480 u12 12) u26 26)⟩,⟨Z1504,Z5240,Z1504,Z1504⟩,⟨(R u113 Z2529 113),(R Z6079 u105 105),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R (R Z6976 u92 92) u105 105),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4674,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1771 36),Z5395,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2718 49),(R Z6211 u105 105),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3656,(R (R Z7122 u74 74) u105 105),Z3656,Z3656⟩⟩,⟨⟨Z1071,(R Z4810 u120 120),Z1071,Z1071⟩,⟨Z2030,Z5648,Z2030,Z2030⟩,⟨(R u90 Z3011 90),(R Z6490 u92 92),(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨Z3864,Z7257,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,Z7264,(R u1 Z4 1)⟩,⟨(R u24 Z1077 24),(R Z4835 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2039,Z5657,Z2039,Z2039⟩,⟨(R u63 Z3025 63),Z6500,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,Z4192,(R Z7663 u92 92),Z247⟩,⟨(R u90 Z1271 90),(R Z5099 u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2349,(R Z5850 u120 120),Z2349,Z2349⟩,⟨Z3222,Z6649,Z3222,Z3222⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4448,(R Z7807 u105 105),(R (R Z485 u12 12) u26 26)⟩,⟨Z1515,Z5247,Z1515,Z1515⟩,⟨(R u113 Z2534 113),Z6091,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,Z6985,Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4684 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u100 100),Z5401,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6223,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3668,(R Z7129 u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3986,(R Z7336 u92 92),(R u65 Z30 65)⟩,⟨(R u118 Z1120 118),Z4879,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2109,(R Z5729 u120 120),Z2109,Z2109⟩,⟨(R Z3092 u44 44),Z6543,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z287,(R Z4242 u120 120),Z7694,Z287⟩,⟨Z1344,Z5168,Z1344,Z1344⟩,⟨Z2381,Z5868,Z2381,Z2381⟩,⟨(R u127 Z3250 127),Z6697,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4500,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1538 90),Z5291,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2570 113),(R Z6130 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,(R Z7026 u105 105),Z3496,Z3496⟩⟩,⟨⟨Z940,(R Z4724 u120 120),Z940,Z940⟩,⟨(R Z1893 u38 38),Z5436,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6270 u105 105),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3721,(R Z7151 u74 74),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z88,Z4030,Z7437,Z88⟩,⟨(R u24 Z1183 24),(R Z4898 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z5747 u120 120),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨(R u63 Z3140 63),Z6575,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4296,Z7738,(R u79 Z334 79)⟩,⟨Z1412,Z5189,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6038,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6897 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z721 u80 80),Z4548,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5311 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6156 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R (R Z7056 u74 74) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u24 Z971 24),Z4772,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5495,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u49 Z2930 49),Z6334,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3762,Z7191,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4148,(R Z7639 u92 92),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1199 24),Z5072,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u108 Z2280 108),Z5828,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3200,Z6615,Z3200,Z3200⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4344,(R Z7770 u105 105),(R (R Z403 u80 80) u88 88)⟩,⟨Z1490,Z5209,Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z6064,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z6934 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),Z4650,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5360 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2688,Z6195,Z2688,Z2688⟩,⟨Z3620,(R (R Z7109 u74 74) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z1025,Z4795,Z1025,Z1025⟩,⟨Z2004,Z5633,Z2004,Z2004⟩,⟨(R Z2990 u26 26),(R Z6454 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3842,Z7241,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,Z7274,(R u1 Z15 1)⟩,⟨Z1082,Z4848,Z1082,Z1082⟩,⟨(R u36 Z2049 36),Z5683,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3050 127),Z6507,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z268,Z4204,(R Z7670 u92 92),Z268⟩,⟨Z1287,Z5134,Z1287,Z1287⟩,⟨Z2355,(R Z5854 u120 120),Z2355,Z2355⟩,⟨(R u63 Z3233 63),(R Z6658 u105 105),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R Z4458 u120 120),(R Z7819 u105 105),Z618⟩,⟨(R Z1526 u26 26),Z5257,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2538 113),Z6100,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z6995 u105 105),Z3452,Z3452⟩⟩,⟨⟨Z887,Z4696,Z887,Z887⟩,⟨Z1817,(R Z5405 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6234,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,(R Z7134 u74 74),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,Z7355,(R u1 Z40 1)⟩,⟨Z1129,Z4883,Z1129,Z1129⟩,⟨Z2143,Z5733,Z2143,Z2143⟩,⟨(R Z3097 u44 44),(R Z6548 u105 105),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u102 Z292 102),Z4249,Z7702,(R u102 Z292 102)⟩,⟨Z1363,Z5174,Z1363,Z1363⟩,⟨(R u102 Z2385 102),(R Z5872 u120 120),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3254 127),Z6706,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,Z4510,Z682,Z682⟩,⟨Z1542,(R Z5295 u120 120),Z1542,Z1542⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6137 u74 74),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3505,(R Z7037 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z950,Z4751,Z950,Z950⟩,⟨(R u102 Z1899 102),Z5450,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2849 127),Z6290,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,(R Z7157 u74 74),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4038 u120 120),Z7452,(R Z113 u4 4)⟩,⟨(R u24 Z1187 24),(R Z4902 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2210 u44 44),(R Z5751 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3154 127),Z6586,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4302 u120 120),Z7744,(R u79 Z343 79)⟩,⟨Z1452,Z5193,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6043,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6905 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4624,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u24 Z1617 24),Z5316,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2636 113),(R Z6166 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3585,(R Z7061 u74 74),Z3585,Z3585⟩⟩,⟨⟨(R u24 Z977 24),Z4778,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z5507 u120 120),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u113 Z2947 113),Z6346,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3767,Z7195,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4164,(R Z7645 u92 92),(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),Z5077,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5835 u120 120),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u118 Z3208 118),Z6620,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4358 u120 120),Z7781,(R u1 Z415 1)⟩,⟨Z1495,Z5215,Z1495,Z1495⟩,⟨(R u49 Z2515 49),Z6070,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z6939,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),Z4660,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1726 36),Z5369,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2697 u100 100),Z6202,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3641,(R (R Z7114 u74 74) u92 92),Z3641,Z3641⟩⟩,⟨⟨Z1051,Z4800,Z1051,Z1051⟩,⟨Z2016,Z5637,Z2016,Z2016⟩,⟨(R u90 Z2998 90),(R Z6463 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3849,Z7247,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z7280 u105 105),(R u65 Z21 65)⟩,⟨(R u24 Z1090 24),Z4854,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2065,Z5694,Z2065,Z2065⟩,⟨(R u127 Z3061 127),Z6522,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4222,(R (R Z7677 u92 92) u105 105),(R Z272 u38 38)⟩,⟨(R u90 Z1332 90),Z5141,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2364,Z5858,Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z6663 u105 105),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4472,Z7829,(R u79 Z645 79)⟩,⟨Z1530,Z5264,Z1530,Z1530⟩,⟨(R u49 Z2543 49),(R Z6107 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,Z7012,Z3464,Z3464⟩⟩,⟨⟨(R u90 Z904 90),Z4708,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1830 36),Z5411,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6248 u92 92),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3699,(R (R Z7139 u74 74) u105 105),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,Z7367,(R u1 Z44 1)⟩,⟨Z1167,Z4887,Z1167,Z1167⟩,⟨Z2153,Z5737,Z2153,Z2153⟩,⟨Z3108,Z6558,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z305 15),Z4264,Z7714,(R u15 Z305 15)⟩,⟨Z1382,Z5179,Z1382,Z1382⟩,⟨(R u102 Z2391 102),Z5918,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3258 127),(R Z6886 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,Z4528,Z691,Z691⟩,⟨Z1546,(R Z5300 u120 120),Z1546,Z1546⟩,⟨Z2594,(R Z6142 u74 74),Z2594,Z2594⟩,⟨Z3524,(R Z7043 u74 74),Z3524,Z3524⟩⟩,⟨⟨Z961,Z4757,Z961,Z961⟩,⟨Z1923,Z5458,Z1923,Z1923⟩,⟨(R u24 Z2866 24),Z6306,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3745,(R Z7167 u74 74),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R Z7568 u92 92),(R u65 Z126 65)⟩,⟨(R u24 Z1191 24),Z5060,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u108 Z2223 108),Z5819,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3165 127),Z6592,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,Z4308,Z7751,Z353⟩,⟨Z1468,Z5200,Z1468,Z1468⟩,⟨(R Z2476 u44 44),(R Z6054 u92 92),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3274 63),Z6909,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4632,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z5325,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u36 Z2655 36),Z6172,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3602,(R Z7071 u74 74),Z3602,Z3602⟩⟩,⟨⟨Z985,Z4783,Z985,Z985⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5601,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z2965,Z6410,Z2965,Z2965⟩,⟨Z3797,(R Z7229 u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4170,(R Z7651 u92 92),(R u65 Z221 65)⟩,⟨(R Z1256 u26 26),Z5083,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2319,Z5839,Z2319,Z2319⟩,⟨(R u118 Z3212 118),(R Z6631 u105 105),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4422,Z7791,(R u65 Z449 65)⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z6075,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z6971 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),(R Z4664 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1762 u100 100),Z5392,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2712 49),Z6207,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3651,(R Z7119 u74 74),Z3651,Z3651⟩⟩,⟨⟨Z1058,Z4807,Z1058,Z1058⟩,⟨Z2027,Z5643,Z2027,Z2027⟩,⟨(R u90 Z3006 90),(R (R Z6472 u92 92) u105 105),(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3860,Z7253,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,Z7291,(R u65 Z26 65)⟩,⟨Z1110,Z4858,Z1110,Z1110⟩,⟨Z2104,Z5707,Z2104,Z2104⟩,⟨Z3071,Z6536,Z3071,Z3071⟩⟩,⟨⟨Z281,Z4228,Z7688,Z281⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z5146,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u102 Z2376 102),Z5864,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3244 63),(R Z6672 u105 105),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4488,(R Z7841 u105 105),(R u79 Z656 79)⟩,⟨Z1534,Z5285,Z1534,Z1534⟩,⟨(R u49 Z2550 49),(R (R Z6122 u74 74) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7019,Z3489,Z3489⟩⟩,⟨⟨Z913,Z4716,Z913,Z913⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),(R Z5415 u120 120),(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨(R (R u118 Z2801 118) u120 120),Z6260,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩,⟨Z3706,(R Z7145 u74 74),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4022,(R Z7424 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1177 u88 88),(R Z4891 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2173 108),Z5741,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3119 u92 92),Z6567,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z318 15),Z4284,Z7727,(R u15 Z318 15)⟩,⟨(R Z1393 u75 75),Z5185,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2397,(R Z6032 u74 74),Z2397,Z2397⟩,⟨(R u127 Z3262 127),(R Z6892 u74 74),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z717,Z4538,Z717,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5307 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6147 u74 74) u105 105),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,(R (R Z7047 u74 74) u105 105),Z3553,Z3553⟩⟩,⟨⟨Z966,Z4767,Z966,Z966⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5462,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u49 Z2920 49),Z6316,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3758,Z7177,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4138,Z7598,(R u68 Z173 68)⟩,⟨(R u24 Z1195 24),Z5068,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5824,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3183,Z6603,Z3183,Z3183⟩⟩,⟨⟨(R Z375 u4 4),Z4324,(R Z7758 u105 105),(R Z375 u4 4)⟩,⟨Z1473,Z5204,Z1473,Z1473⟩,⟨(R u108 Z2491 108),Z6059,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3296 127),Z6914,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4640 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5345,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2666 36),(R Z6186 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3615,(R Z7096 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R u68 Z1006 68),Z4788,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1989,Z5607,Z1989,Z1989⟩,⟨Z2977,Z6438,Z2977,Z2977⟩,⟨Z3828,(R Z7235 u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4184,(R Z7656 u92 92),(R u65 Z233 65)⟩,⟨(R u90 Z1264 90),Z5087,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2344 u105 105),Z5846,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u118 Z3217 118),Z6640,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z481 u12 12),Z4438,Z7799,(R Z481 u12 12)⟩,⟨Z1508,Z5241,Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R Z6080 u105 105),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z6978 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1772 36),Z5397,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2719 49),(R Z6212 u105 105),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3658,(R Z7124 u74 74),Z3658,Z3658⟩⟩,⟨⟨Z1072,Z4811,Z1072,Z1072⟩,⟨(R u36 Z2035 36),(R Z5650 u120 120),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3012,(R Z6492 u92 92),Z3012,Z3012⟩,⟨Z3866,Z7258,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,Z7265,(R u1 Z5 1)⟩,⟨(R u24 Z1078 24),Z4836,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2040,Z5659,Z2040,Z2040⟩,⟨(R u63 Z3037 63),Z6503,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,Z4194,(R Z7664 u92 92),Z249⟩,⟨Z1274,Z5116,Z1274,Z1274⟩,⟨Z2351,(R Z5851 u120 120),Z2351,Z2351⟩,⟨(R u118 Z3223 118),Z6650,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4450,Z7812,(R u15 Z524 15)⟩,⟨Z1516,Z5254,Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6092,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z6986 u105 105),Z3417,Z3417⟩⟩,⟨⟨Z864,Z4688,Z864,Z864⟩,⟨(R Z1813 u100 100),Z5402,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6230,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3670,(R Z7130 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3988,(R Z7340 u92 92),(R u65 Z32 65)⟩,⟨(R u118 Z1121 118),(R Z4880 u120 120),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2136,Z5730,Z2136,Z2136⟩,⟨(R Z3094 u44 44),Z6544,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4244 u120 120),Z7696,(R u102 Z288 102)⟩,⟨Z1355,(R Z5169 u120 120),Z1355,Z1355⟩,⟨(R u102 Z2382 102),(R Z5869 u120 120),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3251 127),Z6698,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,(R Z4502 u120 120),Z669,Z669⟩,⟨(R u90 Z1539 90),Z5292,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2571 113),(R Z6131 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3498,Z7031,Z3498,Z3498⟩⟩,⟨⟨Z941,(R Z4726 u120 120),Z941,Z941⟩,⟨(R Z1894 u38 38),(R Z5440 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6272 u105 105),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3722,(R (R Z7152 u74 74) u105 105),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4032,Z7441,(R u1 Z100 1)⟩,⟨(R u24 Z1184 24),Z4899,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2189,Z5748,Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6576,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4298,Z7740,(R u79 Z335 79)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5190 u120 120),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6039,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6898 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4550,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5312,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6158 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7057 u74 74),Z3575,Z3575⟩⟩,⟨⟨Z972,Z4773,Z972,Z972⟩,⟨(R u102 Z1963 102),Z5499,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2932 49),Z6336,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3763,Z7192,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z4158,(R Z7640 u92 92),(R u76 (R u68 Z184 68) 76)⟩,⟨(R u24 Z1200 24),Z5073,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5832 u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3201 u54 54),Z6616,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z406,Z4348,Z7775,Z406⟩,⟨Z1491,Z5210,Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z6066,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,Z6935,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),Z4652,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5365,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6196,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3632,(R (R Z7110 u74 74) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z1026,(R Z4796 u120 120),Z1026,Z1026⟩,⟨Z2009,Z5634,Z2009,Z2009⟩,⟨(R Z2991 u26 26),(R Z6455 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3843,(R Z7242 u105 105),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7275,(R u1 Z18 1)⟩,⟨Z1084,Z4851,Z1084,Z1084⟩,⟨Z2050,Z5689,Z2050,Z2050⟩,⟨(R u127 Z3051 127),(R Z6512 u105 105),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4208,(R Z7672 u92 92),(R Z269 u38 38)⟩,⟨(R u90 Z1319 90),(R Z5135 u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2358,Z5855,Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R Z6659 u105 105),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4460 u120 120),(R Z7820 u105 105),(R u15 Z621 15)⟩,⟨(R u90 Z1527 90),Z5260,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2539 113),(R Z6102 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3456,Z6997,Z3456,Z3456⟩⟩,⟨⟨(R Z888 u26 26),(R Z4698 u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1819 36),Z5408,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6242,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3686,(R Z7136 u74 74),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4000,(R Z7356 u105 105),(R u1 Z41 1)⟩,⟨(R u24 Z1130 24),Z4884,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2144,Z5734,Z2144,Z2144⟩,⟨Z3099,Z6554,Z3099,Z3099⟩⟩,⟨⟨(R u102 Z293 102),Z4251,Z7705,(R u102 Z293 102)⟩,⟨Z1364,(R Z5175 u120 120),Z1364,Z1364⟩,⟨(R u102 Z2388 102),Z5890,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3255 127),Z6707,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,Z4512,Z688,Z688⟩,⟨(R u90 Z1543 90),Z5296,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2575 113),(R Z6139 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,(R Z7038 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z951,Z4752,Z951,Z951⟩,⟨(R u102 Z1900 102),(R Z5451 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2850 127),Z6292,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3739,(R (R Z7159 u74 74) u105 105),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4040 u120 120),Z7454,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1188 24),Z4903,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2211 u44 44),Z5752,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3162 127),Z6588,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4303 u120 120),Z7747,(R u79 Z344 79)⟩,⟨Z1454,Z5195,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6050,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z6906,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4626,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u24 Z1623 24),Z5320,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2645,(R Z6167 u74 74),Z2645,Z2645⟩,⟨Z3589,(R (R Z7062 u74 74) u105 105),Z3589,Z3589⟩⟩,⟨⟨Z979,Z4780,Z979,Z979⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5587,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2953 113),Z6348,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3773,Z7199,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4166,(R (R Z7646 u92 92) u105 105),(R u1 Z200 1)⟩,⟨(R u24 Z1204 24),Z5080,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2295,(R Z5836 u120 120),Z2295,Z2295⟩,⟨Z3209,Z6627,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z421 1),(R Z4360 u120 120),(R Z7783 u105 105),(R u1 Z421 1)⟩,⟨Z1496,Z5218,Z1496,Z1496⟩,⟨(R u49 Z2518 49),Z6071,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z6940 u105 105),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),(R Z4661 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1737 u38 38),(R Z5370 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6203,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3642,(R (R Z7115 u74 74) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z1052,Z4801,Z1052,Z1052⟩,⟨Z2022,Z5638,Z2022,Z2022⟩,⟨(R u90 Z3001 90),(R Z6467 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3854,Z7248,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R Z7282 u105 105),(R u65 Z23 65)⟩,⟨Z1107,Z4855,Z1107,Z1107⟩,⟨(R u102 Z2071 102),Z5700,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z3062 127),Z6530,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4224,(R Z7682 u92 92),(R Z273 u38 38)⟩,⟨(R (R u90 (R Z1335 u74 74) 90) u92 92),Z5142,(R (R u90 (R Z1335 u74 74) 90) u92 92),(R (R u90 (R Z1335 u74 74) 90) u92 92)⟩,⟨Z2367,Z5859,Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z6664 u105 105),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4482,Z7831,(R u79 Z646 79)⟩,⟨(R u90 Z1531 90),(R Z5265 u120 120),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2544 49),(R Z6108 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,Z7015,Z3465,Z3465⟩⟩,⟨⟨(R u90 Z905 90),(R Z4710 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5412 u120 120),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u118 Z2797 118),Z6250,(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3701,(R Z7141 u74 74),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,Z7379,(R u1 Z45 1)⟩,⟨Z1168,Z4888,Z1168,Z1168⟩,⟨Z2154,Z5738,Z2154,Z2154⟩,⟨(R u108 Z3109 108),Z6559,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4268,Z7715,(R u15 Z308 15)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5182,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u102 Z2392 102),Z5943,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3259 127),(R (R Z6889 u74 74) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,Z4530,Z694,Z694⟩,⟨Z1550,Z5302,Z1550,Z1550⟩,⟨(R u49 Z2597 49),(R Z6143 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,(R Z7044 u74 74),Z3525,Z3525⟩⟩,⟨⟨Z963,Z4761,Z963,Z963⟩,⟨(R u102 Z1951 102),Z5459,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u24 Z2878 24),Z6310,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3746,(R Z7169 u74 74),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,Z7581,(R u65 Z127 65)⟩,⟨(R u24 Z1192 24),Z5061,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z5820 u120 120),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R u127 Z3166 127),Z6599,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4310,Z7753,(R u24 Z356 24)⟩,⟨Z1469,Z5201,Z1469,Z1469⟩,⟨(R Z2477 u44 44),(R Z6055 u92 92),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),Z6910,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4634,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5326,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u36 Z2657 36),Z6174,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3604,(R Z7072 u74 74),Z3604,Z3604⟩⟩,⟨⟨(R u24 Z988 24),Z4784,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1972 102),Z5604,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2966,Z6416,Z2966,Z2966⟩,⟨Z3806,(R Z7231 u92 92),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4172,(R Z7652 u92 92),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),Z5084,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2331,(R Z5840 u120 120),Z2331,Z2331⟩,⟨(R u118 Z3214 118),(R Z6632 u105 105),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u105 105),Z4424,Z7793,(R (R (R Z455 u74 74) u75 75) u105 105)⟩,⟨Z1502,Z5235,Z1502,Z1502⟩,⟨(R u113 Z2527 113),Z6076,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z6972 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4668,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5393,Z1765,Z1765⟩,⟨(R u49 Z2713 49),Z6208,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3652,(R Z7120 u74 74),Z3652,Z3652⟩⟩,⟨⟨Z1063,Z4808,Z1063,Z1063⟩,⟨Z2028,(R Z5644 u120 120),Z2028,Z2028⟩,⟨(R u90 Z3009 90),(R Z6478 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3861,Z7254,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3978,(R Z7332 u92 92),(R u65 Z27 65)⟩,⟨(R u118 Z1111 118),Z4876,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2105,Z5725,Z2105,Z2105⟩,⟨Z3075,Z6538,Z3075,Z3075⟩⟩,⟨⟨(R u102 Z282 102),Z4232,Z7690,(R u102 Z282 102)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u92 92),Z5147,(R (R u90 (R Z1340 u74 74) 90) u92 92),(R (R u90 (R Z1340 u74 74) 90) u92 92)⟩,⟨Z2377,Z5865,Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z6690,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4492,Z7850,(R u79 Z657 79)⟩,⟨Z1535,Z5288,Z1535,Z1535⟩,⟨(R u49 Z2551 49),(R (R Z6124 u74 74) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,Z7021,Z3491,Z3491⟩⟩,⟨⟨Z917,Z4718,Z917,Z917⟩,⟨Z1871,(R Z5416 u120 120),Z1871,Z1871⟩,⟨Z2806,Z6266,Z2806,Z2806⟩,⟨Z3716,(R (R Z7146 u74 74) u105 105),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R Z7427 u92 92),(R u65 Z67 65)⟩,⟨(R Z1179 u88 88),Z4892,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2174 108),Z5742,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3124,Z6568,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),Z4288,Z7734,(R u15 Z320 15)⟩,⟨Z1399,Z5186,Z1399,Z1399⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R Z6893 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4540,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5308,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6148 u74 74) u105 105),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3555,(R Z7049 u74 74),Z3555,Z3555⟩⟩,⟨⟨Z967,Z4768,Z967,Z967⟩,⟨(R u102 Z1957 102),Z5463,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2921 49),Z6322,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3759,Z7181,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4140,Z7614,(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1196 24),Z5069,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 Z2274 108),(R Z5825 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3196,(R Z6607 u105 105),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z380 68),Z4326,Z7763,(R u68 Z380 68)⟩,⟨Z1478,(R Z5205 u120 120),Z1478,Z1478⟩,⟨(R u108 Z2492 108),Z6060,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3297 127),Z6916,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4644,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5348,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2667 36),(R Z6188 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3616,(R Z7106 u74 74),Z3616,Z3616⟩⟩,⟨⟨(R u68 Z1012 68),Z4791,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1999,Z5626,Z1999,Z1999⟩,⟨(R Z2987 u26 26),Z6439,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3829,Z7238,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4186,(R Z7657 u92 92),(R u65 Z237 65)⟩,⟨(R u90 Z1265 90),Z5090,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2345,(R Z5847 u120 120),Z2345,Z2345⟩,⟨(R u118 Z3218 118),Z6642,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4440,Z7802,(R (R Z482 u12 12) u26 26)⟩,⟨Z1509,Z5243,Z1509,Z1509⟩,⟨(R u113 Z2531 113),Z6087,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z6981 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4678,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,Z5398,Z1791,Z1791⟩,⟨(R Z2724 u54 54),Z6218,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3661,(R Z7125 u74 74),Z3661,Z3661⟩⟩,⟨⟨Z1074,Z4812,Z1074,Z1074⟩,⟨(R u36 Z2036 36),(R Z5651 u120 120),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3018,Z6494,Z3018,Z3018⟩,⟨Z3868,(R Z7259 u105 105),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,Z7269,(R u1 Z6 1)⟩,⟨(R u24 Z1079 24),Z4838,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2047 36),(R Z5660 u120 120),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3045 127),Z6504,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z258,Z4196,(R (R Z7667 u92 92) u105 105),Z258⟩,⟨Z1277,(R Z5124 u120 120),Z1277,Z1277⟩,⟨Z2352,Z5852,Z2352,Z2352⟩,⟨Z3226,Z6651,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z529 15),Z4452,Z7814,(R u15 Z529 15)⟩,⟨Z1520,(R Z5255 u120 120),Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z6098,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z6989,Z3418,Z3418⟩⟩,⟨⟨(R Z885 u26 26),Z4692,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1814 u100 100),Z5403,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z6231,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,(R (R Z7131 u74 74) u105 105),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3990,Z7346,(R u65 Z34 65)⟩,⟨(R u118 Z1122 118),Z4881,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2141,Z5731,Z2141,Z2141⟩,⟨(R Z3095 u44 44),(R Z6546 u105 105),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u102 Z289 102),Z4246,Z7698,(R u102 Z289 102)⟩,⟨Z1356,Z5170,Z1356,Z1356⟩,⟨(R u102 Z2383 102),(R Z5870 u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3252 127),Z6699,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,(R Z4504 u120 120),Z671,Z671⟩,⟨Z1540,Z5293,Z1540,Z1540⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6132 u74 74),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3500,Z7033,Z3500,Z3500⟩⟩,⟨⟨Z948,(R Z4728 u120 120),Z948,Z948⟩,⟨(R Z1896 u38 38),Z5441,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),Z6278,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3724,(R Z7154 u74 74),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,Z7446,(R u1 Z102 1)⟩,⟨(R u24 Z1185 24),Z4900,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2203,Z5749,Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R Z6578 u105 105),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4300,Z7741,(R u79 Z340 79)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5191 u120 120),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6040,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6900 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4552,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5314,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6159 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R Z7058 u74 74),Z3578,Z3578⟩⟩,⟨⟨Z974,Z4776,Z974,Z974⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z5503 u120 120),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u113 Z2940 113),Z6338,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3764,Z7193,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4160,(R Z7643 u92 92),(R (R u68 Z190 68) u100 100)⟩,⟨(R u24 Z1201 24),Z5075,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5833,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3202 u54 54),Z6618,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u1 Z408 1),Z4352,Z7778,(R u1 Z408 1)⟩,⟨Z1492,Z5211,Z1492,Z1492⟩,⟨(R u49 Z2511 49),Z6067,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z6936,Z3320,Z3320⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z4656,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5366,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u120 120),Z6198,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3637,(R (R Z7111 u74 74) u92 92),Z3637,Z3637⟩⟩,⟨⟨Z1046,Z4797,Z1046,Z1046⟩,⟨Z2010,(R Z5635 u120 120),Z2010,Z2010⟩,⟨Z2992,(R Z6456 u92 92),Z2992,Z2992⟩,⟨Z3847,Z7244,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z7277,(R u65 Z19 65)⟩,⟨(R u24 Z1087 24),Z4852,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z2058 102),(R Z5690 u120 120),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z3056 127),Z6519,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4210,(R (R Z7674 u92 92) u105 105),(R Z270 u38 38)⟩,⟨(R u90 Z1321 90),Z5136,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2360,Z5856,Z2360,Z2360⟩,⟨(R u63 Z3235 63),(R Z6660 u105 105),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4464,(R Z7822 u105 105),(R u15 Z622 15)⟩,⟨Z1528,Z5261,Z1528,Z1528⟩,⟨(R u113 Z2540 113),(R Z6104 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7002,Z3458,Z3458⟩⟩,⟨⟨(R Z889 u26 26),(R Z4700 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1821 36),(R Z5409 u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 Z2788 118),Z6244,(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3688,(R Z7137 u74 74),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,Z7359,(R u1 Z42 1)⟩,⟨(R u24 Z1135 24),Z4885,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2145,(R Z5735 u120 120),Z2145,Z2145⟩,⟨(R u108 Z3100 108),Z6555,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z294,Z4252,Z7709,Z294⟩,⟨Z1366,Z5177,Z1366,Z1366⟩,⟨(R u102 Z2389 102),Z5903,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3256 127),Z6708,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,Z4522,Z689,Z689⟩,⟨(R u90 Z1544 90),Z5297,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2576 113),(R Z6140 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3517,(R (R Z7041 u74 74) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z952,Z4753,Z952,Z952⟩,⟨(R u102 Z1901 102),Z5456,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2852 127),Z6298,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3741,(R (R Z7160 u74 74) u105 105),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4044,Z7470,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1189 24),Z5057,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2212 u44 44),Z5817,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),Z6590,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4304 u120 120),(R Z7748 u105 105),(R u79 Z346 79)⟩,⟨Z1464,Z5196,Z1464,Z1464⟩,⟨Z2454,Z6051,Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z6907,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u24 Z1624 24),Z5323,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2647,(R Z6168 u74 74),Z2647,Z2647⟩,⟨Z3593,(R Z7067 u74 74),Z3593,Z3593⟩⟩,⟨⟨(R u24 Z981 24),(R Z4781 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1968 102),Z5591,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2956 113),(R Z6402 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3774,Z7201,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4168,(R Z7648 u92 92),(R u1 Z201 1)⟩,⟨(R u24 Z1205 24),Z5081,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2300,Z5837,Z2300,Z2300⟩,⟨Z3210,Z6628,Z3210,Z3210⟩⟩,⟨⟨(R u1 Z424 1),Z4364,(R Z7784 u105 105),(R u1 Z424 1)⟩,⟨Z1497,(R Z5219 u120 120),Z1497,Z1497⟩,⟨(R u49 Z2524 49),Z6072,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z6943,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),(R Z4662 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1755 102),Z5371,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6204,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3644,(R (R Z7117 u74 74) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z1053,Z4802,Z1053,Z1053⟩,⟨Z2024,Z5639,Z2024,Z2024⟩,⟨Z3002,(R Z6468 u92 92),Z3002,Z3002⟩,⟨Z3858,Z7250,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7287,(R u65 Z24 65)⟩,⟨Z1108,(R Z4856 u120 120),Z1108,Z1108⟩,⟨(R (R Z2081 u100 100) u120 120),Z5704,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 Z3063 127),Z6534,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z276,Z4226,(R Z7684 u92 92),Z276⟩,⟨(R (R u90 Z1336 90) u92 92),Z5144,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R Z2369 u38 38),(R Z5860 u120 120),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3241 63),(R Z6670 u105 105),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4484,(R Z7837 u105 105),(R u79 Z647 79)⟩,⟨(R u90 Z1532 90),Z5266,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2545 49),(R Z6110 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,(R Z7016 u105 105),Z3467,Z3467⟩⟩,⟨⟨(R u90 Z907 90),(R Z4712 u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R u36 (R Z1840 u4 4) 36) u44 44),Z5413,(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u36 (R Z1840 u4 4) 36) u44 44)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6254,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,⟨Z3703,(R Z7142 u74 74),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4018,Z7380,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1171,Z4889,Z1171,Z1171⟩,⟨Z2155,Z5739,Z2155,Z2155⟩,⟨(R u108 Z3111 108),Z6560,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4270,Z7717,(R u15 Z309 15)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5183,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2393,(R Z6030 u74 74),Z2393,Z2393⟩,⟨(R u127 Z3260 127),(R Z6890 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,Z4532,Z695,Z695⟩,⟨Z1553,Z5303,Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R Z6144 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3546,(R Z7045 u74 74),Z3546,Z3546⟩⟩,⟨⟨Z964,Z4764,Z964,Z964⟩,⟨(R u102 Z1952 102),Z5460,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2880 u54 54),Z6312,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3747,(R Z7171 u74 74),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,Z7590,(R u65 Z130 65)⟩,⟨(R u24 Z1193 24),Z5062,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u108 Z2269 108),Z5821,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3175,Z6600,Z3175,Z3175⟩⟩,⟨⟨(R u24 Z367 24),Z4312,(R Z7755 u105 105),(R u24 Z367 24)⟩,⟨Z1470,Z5202,Z1470,Z1470⟩,⟨Z2478,(R Z6056 u92 92),Z2478,Z2478⟩,⟨(R u127 Z3293 127),(R Z6911 u105 105),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4636,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5341,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u36 Z2664 36),Z6182,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3613,(R Z7081 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z999 68),Z4786,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,(R Z5605 u120 120),Z1977,Z1977⟩,⟨Z2971,(R Z6428 u105 105),Z2971,Z2971⟩,⟨Z3823,(R (R Z7232 u92 92) u105 105),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4176,(R Z7653 u92 92),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),(R Z5085 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2342 u105 105),Z5843,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3215,Z6638,Z3215,Z3215⟩⟩,⟨⟨Z466,Z4426,Z7795,Z466⟩,⟨Z1503,Z5236,Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z6078 u105 105),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3376,(R Z6975 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4672,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1770 36),(R Z5394 u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2717 49),(R Z6210 u105 105),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3654,(R Z7121 u74 74),Z3654,Z3654⟩⟩,⟨⟨Z1070,Z4809,Z1070,Z1070⟩,⟨Z2029,(R Z5647 u120 120),Z2029,Z2029⟩,⟨(R u90 Z3010 90),(R Z6482 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩,⟨Z3863,Z7256,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3980,(R Z7333 u92 92),(R u65 Z28 65)⟩,⟨(R u118 Z1112 118),Z4877,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2107,Z5726,Z2107,Z2107⟩,⟨Z3084,Z6539,Z3084,Z3084⟩⟩,⟨⟨(R u102 Z283 102),Z4236,(R Z7691 u105 105),(R u102 Z283 102)⟩,⟨Z1341,Z5166,Z1341,Z1341⟩,⟨Z2378,(R Z5866 u120 120),Z2378,Z2378⟩,⟨(R u127 Z3248 127),Z6691,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4494,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,(R Z5289 u120 120),Z1536,Z1536⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6127 u74 74),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3493,(R Z7023 u105 105),Z3493,Z3493⟩⟩,⟨⟨Z922,Z4720,Z922,Z922⟩,⟨Z1885,Z5431,Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6267,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3718,(R Z7148 u74 74),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,Z7434,(R u65 Z68 65)⟩,⟨(R Z1180 u88 88),Z4894,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2176 108),Z5743,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3127 63),Z6572,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4290,(R Z7735 u105 105),(R u79 Z328 79)⟩,⟨Z1401,(R Z5187 u120 120),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6035,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z6894 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4542 u120 120),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5309,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6154 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3560,(R Z7050 u74 74),Z3560,Z3560⟩⟩,⟨⟨Z969,Z4769,Z969,Z969⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5485 u120 120),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u49 Z2926 49),Z6323,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3760,Z7185,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4142,Z7615,(R u76 (R u68 Z178 68) 76)⟩,⟨(R u24 Z1197 24),(R Z5070 u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5826,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3198 u54 54),(R Z6608 u105 105),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u68 Z386 68),Z4328,Z7765,(R u68 Z386 68)⟩,⟨Z1479,Z5206,Z1479,Z1479⟩,⟨(R u108 Z2497 108),Z6062,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3300 127),Z6921,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4646,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5349 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,Z6190,Z2669,Z2669⟩,⟨Z3618,(R (R Z7107 u74 74) u92 92),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z4792,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2001,Z5628,Z2001,Z2001⟩,⟨(R Z2988 u26 26),Z6446,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3830,Z7239,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4188,(R Z7659 u92 92),(R u65 Z238 65)⟩,⟨(R u90 Z1267 90),Z5091,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2347 u105 105),Z5848,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u118 Z3220 118),Z6643,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4442,(R Z7804 u105 105),(R (R Z483 u12 12) u26 26)⟩,⟨Z1510,(R Z5244 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6088,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z6982,Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4680,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,Z5399,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6220,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3665,(R Z7127 u74 74),Z3665,Z3665⟩⟩,⟨⟨Z1075,Z4827,Z1075,Z1075⟩,⟨(R u36 Z2037 36),Z5655,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3019 63),Z6495,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3873,Z7261,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32182 ok32182)
