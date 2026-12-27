import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s27452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 837765199679471754) (lf 783712101364776988) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 9298276023513268551766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 6936804515414115024916) (lf 7718199347) (lf 7718199347))) (node (node (lf 614411) (lf 1116999920441557020) (lf 614411) (lf 614411)) (node (lf 64325255864357) (lf 9298239962830412316700) (lf 64325255864357) (lf 64325255864357)) (node (lf 14161584277) (lf 107758515421220) (lf 14161584277) (lf 14161584277)) (node (lf 2056315) (lf 103361341259812) (lf 2056315) (lf 2056315))) (node (node (lf 12147990677) (lf 136352529055808) (lf 12147990677) (lf 12147990677)) (node (lf 138001260044443) (lf 9298167918430513791028) (lf 138001260044443) (lf 138001260044443)) (node (lf 8657838173) (lf 945863680263340100) (lf 8657838173) (lf 8657838173)) (node (lf 17249050873) (lf 846774592655032370) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 8043564121643404345360) (lf 1319063) (lf 1319063)) (node (lf 15369576645) (lf 1117024657037197376) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860028488) (lf 891787497707962376) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3440955) (lf 909834884116725828) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 11142112669538808283150) (lf 7527091322972686172188) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879339945998) (lf 860280996443275272) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798452) (lf 1044916484390486036) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 630813) (lf 1135002774548742190) (lf 630813) (lf 630813)) (node (lf 134702859493557) (lf 8855337970971087274030) (lf 134702859493557) (lf 134702859493557)) (node (lf 999917328870719638) (lf 134148203995172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366109) (lf 111057922768932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 1008918473160097827) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 9150503894947532996662) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1004418178912763974) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 7231970454783723536440) (lf 3326211) (lf 3326211))) (node (node (lf 6509830173) (lf 7379517363785671557136) (lf 6509830173) (lf 6509830173)) (node (lf 118210990497927) (lf 9150548940839411433544) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 7305739390291907379208) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 1098989367538319434) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 734172510832263184) (lf 13221666949) (lf 13221666949)) (node (lf 63225610018867) (lf 1134992876326354972) (lf 63225610018867) (lf 63225610018867)) (node (lf 15101190289) (lf 1044909887320743944) (lf 15101190289) (lf 15101190289)) (node (lf 8121147479) (lf 846770192460890148) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784712) (lf 100066497396790) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 900818886352961588) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357895706) (lf 93464864456746) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 828753598149492774) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 1117010368419266646) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198964) (lf 9150485882748046737466) (lf 138551150198964) (lf 138551150198964)) (node (lf 7315693637) (lf 111057922941002) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 945857082992246840) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 7527172381168909221904) (lf 1400995) (lf 1400995)) (node (lf 7047028805) (lf 8265105227498765598796) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 891787500258377736) (lf 7584194637) (lf 7584194637)) (lf 3539279))) (node (node (node (lf 1122313) (lf 783715955829489692) (lf 1122313) (lf 1122313)) (node (lf 8929061901273685835922) (lf 7896134290838605381660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069697294480) (lf 105013293318164) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 66528306077753) (lf 1098976173398310948) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 109955995140131) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 7896125296833490157620) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861196) (lf 882810542673657912) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2023663) (lf 846770194608521258) (lf 2023663) (lf 2023663))) (node (node (lf 6241624093) (lf 1135039060579942512) (lf 6241624093) (lf 6241624093)) (node (lf 11806492703664705568800) (lf 981896874993221696) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 127556167499880) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 909830484996472892) (lf 3359023) (lf 3359023))) (node (node (lf 1368201) (lf 8043708236831480463376) (lf 1368201) (lf 1368201)) (node (lf 50033081294923) (lf 8855401038958056620110) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 891794094777729044) (lf 16040911055) (lf 16040911055)) (lf 3408225)))) (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (node (lf 8633913991695749628042) (lf 810733699129049116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625469003) (lf 9298239996915272777818) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 8560136008302017871892) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 819750800632234030) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 7379508373079091216430) (lf 64325524299797) (lf 64325524299797)) (node (lf 14094467220) (lf 111057050353700) (lf 14094467220) (lf 14094467220)) (node (lf 8255266875) (lf 1044942872669356068) (lf 8255266875) (lf 8255266875))) (node (node (lf 1482901) (lf 963880282359513160) (lf 1482901) (lf 1482901)) (node (lf 9224227824150619963546) (lf 900819985864589366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 1044942878508122180) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 8560172053591711318066) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 6862999522521609830416) (lf 1269911) (lf 1269911)) (node (lf 8412634141899923931268) (lf 8043699260418551283784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 74774038741000) (lf 15638257865) (lf 15638257865)) (node (lf 3375425) (lf 107759388033092) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73733) (lf 3391869) (lf 73733) (lf 73733)) (node (lf 11745452199) (lf 837755296893321244) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 1004410478170505224) (lf 16040714439) (lf 16040714439)) (node (lf 16443662517) (lf 9003056024455457079316) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301739535) (lf 918833290969448500) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 8265069182209072152622) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510272585) (lf 1004406082137194534) (lf 6510272585) (lf 6510272585)) (node (lf 114852675792889672658419804) (lf 127550328897572) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416376981) (lf 1117004868713644108) (lf 12416376981) (lf 12416376981)) (node (lf 4362575901) (lf 9298122883533751631926) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 1044943972181205062) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 8560136028093227171896) (lf 3260681) (lf 3260681))) (node (node (lf 1319069) (lf 837748699823554576) (lf 1319069) (lf 1319069)) (node (lf 8486466157489772093634) (lf 9150566955237920948296) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 7231970428395444469768) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 1099005860212703324) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 89619861864464) (lf 4764803079) (lf 4764803079)) (node (lf 63225878470707) (lf 8043681221830785957916) (lf 63225878470707) (lf 63225878470707)) (node (lf 13758963857) (lf 1099000913752653832) (lf 13758963857) (lf 13758963857)) (node (lf 16712130791) (lf 93464662720548) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 1008913531129298998) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651826838) (lf 981883680853590068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 1098983323848310826) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007711) (lf 9002857875967457067046) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 1080983768276009050) (lf 10537361555) (lf 10537361555)) (node (lf 138551150149788) (lf 7896134307331279798330) (lf 138551150149788) (lf 138551150149788)) (node (lf 6778560549) (lf 122609640112210) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1098979471933538360) (lf 3359007) (lf 3359007))) (node (node (lf 10773348927598900822020) (lf 8265042144118633463824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512069) (lf 8265123241897275113548) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 909801898767892488) (lf 1957999) (lf 1957999)) (lf 3277139))) (node (node (node (lf 1188989885118226438) (lf 107212853215260) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 31339638579221) (lf 8265105201110486532124) (lf 31339638579221) (lf 31339638579221)) (node (lf 63227757748243) (lf 81371108990996) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643749955258445950943288) (lf 909828284765110308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931262867980292) (lf 112163272884288) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2039993) (lf 9150503893848021368884) (lf 2039993) (lf 2039993)) (node (lf 12839492372788972978204) (lf 105015709368376) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9445859000902036996286) (lf 882798992701292586) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 87971467575444) (lf 702640711002193936) (lf 87971467575444) (lf 87971467575444)) (node (lf 680003) (lf 1135019264605519936) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 134153237332076) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 1044938474623041596) (lf 3522863) (lf 3522863))) (node (node (lf 1515657) (lf 8265105194513416765456) (lf 1515657) (lf 1515657)) (node (lf 99740291233316286277107722) (lf 8855419053356566134862) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 1044916484390027284) (lf 1974385) (lf 1974385)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 892971) (lf 7896017197248293535772) (lf 892971) (lf 892971)) (node (lf 6241755205) (lf 9298276029010826690656) (lf 6241755205) (lf 6241755205)) (node (lf 16846315699) (lf 7453367392674450538516) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946296331) (lf 918829992434565166) (lf 1946296331) (lf 1946296331)) (node (lf 93091568025198314593222676) (lf 7379517380278345973806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 12818546724) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 945864778902454308) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 1117002666804314147) (lf 3691175955) (lf 3691175955)) (node (lf 4362575931) (lf 1135007169977516086) (lf 4362575931) (lf 4362575931)) (node (lf 843843) (lf 122608700719172) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 9002902918560800620594) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 7600869285471334072336) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 9298077857433082495048) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241481) (lf 765686710691774472) (lf 15638241481) (lf 15638241481)) (node (lf 3506497) (lf 1044943972181180486) (lf 3506497) (lf 3506497)))) (node (node (node (lf 172037) (lf 3359103) (lf 172037) (lf 172037)) (node (lf 1433745) (lf 9297996768450533867548) (lf 1433745) (lf 1433745)) (node (lf 13893214409) (lf 909832137216704520) (lf 13893214409) (lf 13893214409)) (node (lf 16712114405) (lf 828753594659684388) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956871) (lf 1008905283517022260) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 7379517383576880857140) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248956272712) (lf 1004418176765280294) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 139105067245757) (lf 1099005860212703268) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416360585) (lf 1008919577168183374) (lf 12416360585) (lf 12416360585)) (node (lf 8389107765) (lf 9298167919530025418806) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 1099000917913403462) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 7453367412465659838520) (lf 3457297) (lf 3457297))) (node (node (lf 1843361) (lf 900799095143661584) (lf 1843361) (lf 1843361)) (node (lf 8486466157489704943750) (lf 9298167929425630068808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 846751503984590856) (lf 15772246187) (lf 15772246187)) (lf 3244363))) (node (node (node (lf 11208302727) (lf 927831143100301328) (lf 11208302727) (lf 11208302727)) (node (lf 100617462112403) (lf 9298059818845317169180) (lf 100617462112403) (lf 100617462112403)) (node (lf 16175079625) (lf 747678908379611156) (lf 16175079625) (lf 16175079625)) (node (lf 16577880247) (lf 828760191729549348) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 918836589504331834) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 1135006070465888308) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 1004410480989077554) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 945847188461338662) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 1080987066810892384) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 927851479636181056) (lf 516143) (lf 516143)) (node (lf 134155989721284) (lf 122609640243282) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260709) (lf 7305793462074738245692) (lf 3260709) (lf 3260709))) (node (node (lf 10847144907794593103878) (lf 7600977371862391160848) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 8855446073854818779212) (lf 13490512009) (lf 13490512009)) (node (lf 7449960495) (lf 1044909887589253128) (lf 7449960495) (lf 7449960495)) (lf 3277145))) (node (node (node (lf 13490004103) (lf 927831143905607708) (lf 13490004103) (lf 13490004103)) (node (lf 64325524299827) (lf 8265123215508996046876) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470512453668770955282) (lf 122606686879780) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283577) (lf 101162317971492) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182836931262867980292) (lf 117660831105088) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550600218) (lf 9298086853637220974644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 882810542942093372) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 1044928579286925354) (lf 8658067553) (lf 8658067553))) (node (node (lf 103364831715476) (lf 7895909104260166680592) (lf 103364831715476) (lf 103364831715476)) (node (lf 1728707) (lf 1008923970718318656) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 7231790284410349322248) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 9003056046445689634876) (lf 3375413) (lf 3375413))) (node (node (lf 127555698213000) (lf 8855419019271705673744) (lf 127555698213000) (lf 127555698213000)) (node (lf 129207314784459) (lf 8265123247394833252438) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723048) (lf 765693307761541140) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 892989) (lf 9150395794262824747036) (lf 892989) (lf 892989)) (node (lf 13758972100) (lf 666607518017028104) (lf 13758972100) (lf 13758972100)) (node (lf 68727597867061) (lf 8560181044298291658772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 237585) (lf 1008901984982138926) (lf 237585) (lf 237585)) (node (lf 103915996995733) (lf 7527172397661583638574) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839052823) (lf 127558314950692) (lf 5839052823) (lf 5839052823)) (node (lf 16846250203) (lf 1098987168514752548) (lf 16846250203) (lf 16846250203))) (node (node (lf 1499287) (lf 1135017070347386952) (lf 1499287) (lf 1499287)) (node (lf 33539064504349) (lf 9150485880549023481910) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 909835982755938374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 1098976173398655026) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 8855247882485865283600) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 9150512912042392404040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016073) (lf 801715507710803976) (lf 16712016073) (lf 16712016073)) (node (lf 3195205) (lf 945866979670638666) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 16107552912) (lf 963856087936139292) (lf 16107552912) (lf 16107552912)) (node (lf 15101190345) (lf 1004418174752014344) (lf 15101190345) (lf 15101190345)) (node (lf 16980549813) (lf 91266713174052) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706439) (lf 1116999922052169780) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 837768491032854580) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 1099000915765919782) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975676) (lf 765703203366191142) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101165137297544) (lf 981902379597906006) (lf 101165137297544) (lf 101165137297544)) (node (lf 139100906021045) (lf 918836583665762362) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852597349) (lf 122609103241290) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 9002893914660080746552) (lf 3195157) (lf 3195157))) (node (node (lf 319523) (lf 981863889644290064) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 7896134317226884448332) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 882780299929878536) (lf 68727060930661) (lf 68727060930661)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 1080953530431176720) (lf 11208417415) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 8265060165114212745244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080987069697327304) (lf 1004411578487455764) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 9150697582724241866934) (lf 909824986230177828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 1008913531397734458) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 8043681235024925491252) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057741) (lf 105015306715186) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 6936777505910978658346) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 1135030262339436640) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 1080973869248479296) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 12818677852) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 882808888305942588) (lf 3211559) (lf 3211559))) (node (node (lf 12282290311) (lf 8855355968876922372112) (lf 12282290311) (lf 12282290311)) (node (lf 128106595131529) (lf 9298239989218691383372) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194343) (lf 801722100888141844) (lf 16175194343) (lf 16175194343)) (lf 3244381))) (node (node (node (lf 13490069641) (lf 1008895937198424092) (lf 13490069641) (lf 13490069641)) (node (lf 33538930286629) (lf 8855446047466539712540) (lf 33538930286629) (lf 33538930286629)) (node (lf 16309248211) (lf 105015306240036) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410315284664) (lf 909830483788398628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220755) (lf 123158389325888) (lf 1220755) (lf 1220755)) (node (lf 103916399583387) (lf 8265123228703135580212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 891820491177246788) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 828760194145517618) (lf 8658034753) (lf 8658034753))) (node (node (lf 221199) (lf 9297861653864642740240) (lf 221199) (lf 221199)) (node (lf 97926681079912863791333380) (lf 1135026961187029056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860044900) (lf 801715503818375176) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473719) (lf 8560181070686570725444) (lf 3473719) (lf 3473719))) (node (node (lf 102816082649227) (lf 9150593946049359642640) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478226456770) (lf 8855446079352376918102) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105585) (lf 7305712375291212873748) (lf 2105585) (lf 2105585)) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1053944579064422562) (lf 7379481341585722294300) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1679437) (lf 8855446081551400173658) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 828743702544842772) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 1134996726765027356) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 9298275991627431346204) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443400341) (lf 108864469516324) (lf 16443400341) (lf 16443400341)) (node (lf 8389615707) (lf 1098981670956531748) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286293) (lf 138549404860480) (lf 1286293) (lf 1286293)) (node (lf 7010609527555859234970) (lf 9150666023434607001652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321697) (lf 1004418178778546244) (lf 6510321697) (lf 6510321697)) (node (lf 17249050865) (lf 8560136024794692288562) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 8264925050528321617936) (lf 1319055) (lf 1319055)) (node (lf 13490495621) (lf 1135039055815114816) (lf 13490495621) (lf 13490495621)) (node (lf 136905372803303) (lf 945830694041714696) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473723) (lf 9002920942854914785348) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852390) (lf 7896026204447548293148) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339913230) (lf 860285394489851912) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028083) (lf 81371108966420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 837768497676632116) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 9150485876150976970798) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 1004396186532397094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 1044950569250865188) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 1008918477656555596) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 8265069186607118663734) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 108858027245638) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 7305757431078695960632) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 7527091316375616405520) (lf 4362346513) (lf 4362346513)) (node (lf 127007083520135) (lf 9298122893429356281928) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960523) (lf 828737104401334280) (lf 7449960523) (lf 7449960523)) (node (lf 3162439) (lf 1044950569519480914) (lf 3162439) (lf 3162439)))) (node (node (node (lf 107762072748165) (lf 783715955024183312) (lf 107762072748165) (lf 107762072748165)) (node (lf 32439150206995) (lf 7527172387765978988572) (lf 32439150206995) (lf 32439150206995)) (node (lf 16174932113) (lf 105012488142856) (lf 16174932113) (lf 16174932113)) (node (lf 8121147447) (lf 882798990016725028) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956873) (lf 927841589735833654) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 918833285130879028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868874) (lf 1044940128319766570) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056879) (lf 7305757421183091310630) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 1135024766928781398) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429913244) (lf 9298059835337991585850) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315693605) (lf 122609103372362) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 945857084065988664) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 7600959357463881646096) (lf 1466531) (lf 1466531)) (node (lf 4899512329) (lf 8855401037858544992332) (lf 4899512329) (lf 4899512329)) (node (lf 8389501029) (lf 9002902895471056437256) (lf 8389501029) (lf 8389501029)) (lf 3162451))) (node (node (node (lf 9740205138888510980100) (lf 810737553593761820) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 8265069172313467502620) (lf 1482805) (lf 1482805)) (node (lf 1080987069563076752) (lf 81370236551188) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 8121131065) (lf 846777889042399268) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161436819) (lf 109962102112320) (lf 14161436819) (lf 14161436819)) (node (lf 1515701) (lf 8043699249423435006004) (lf 1515701) (lf 1515701)) (node (lf 12839366271999406604316) (lf 1004410481391730744) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2023647) (lf 8560136020396645777450) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 1135043456478969976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 1008918473160097856) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 127550597431391) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 909830486070214716) (lf 3408175) (lf 3408175))) (node (node (lf 1908903) (lf 8265069165716397735952) (lf 1908903) (lf 1908903)) (node (lf 58829979639883) (lf 9150548944137946316878) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 909808493555646484) (lf 16040911023) (lf 16040911023)) (lf 3473761)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 352293) (lf 7379508363183486566428) (lf 352293) (lf 352293)) (node (lf 6241755211) (lf 9298276025712291807322) (lf 6241755211) (lf 6241755211)) (node (lf 16577880275) (lf 846758101054357524) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 837765199141748782) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 16376283284) (lf 122609103093796) (lf 16376283284) (lf 16376283284)) (node (lf 8255135803) (lf 107759387836452) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626117) (lf 963880284506996808) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227823600260169882) (lf 918834384642506806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 1044942872669577284) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 882803390747803698) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 810727102059282448) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 8265060189303468556360) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1098953083654012936) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 1044942872938086468) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 11745452175) (lf 7379535384781250838556) (lf 11745452175) (lf 11745452175)) (node (lf 13893165199) (lf 891817738707189768) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028069) (lf 1098959680724369428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239499) (lf 927840490224205876) (lf 3154239499) (lf 3154239499)) (node (lf 1098981675520925844) (lf 9150512897748741242926) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8120967255) (lf 1004410480183771174) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672658419772) (lf 7248511012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416376969) (lf 1135019267223158860) (lf 12416376969) (lf 12416376969)) (node (lf 8389140541) (lf 8265123229802647207990) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 108864469827654) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 846777892263657528) (lf 3293449) (lf 3293449))) (node (node (lf 10805813393) (lf 7379535378184181071888) (lf 10805813393) (lf 10805813393)) (node (lf 7896134315035445444742) (lf 9298140907827865796680) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 7305757404690416893960) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 134148204101724) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 107212047908880) (lf 2617368583) (lf 2617368583)) (node (lf 92487031301390908245950482) (lf 8265042150715703230492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16175079629) (lf 105013292859412) (lf 16175079629) (lf 16175079629)) (node (lf 16712130775) (lf 1044928579017981988) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1008905279020466228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 860288695843356722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 7453367402570055188518) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 1117012567442522202) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 8265069188806141919290) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1044950575089516626) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 1044936275868319800) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 8855337954478412857360) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 8855419052257054507084) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211051) (lf 1044909887320719368) (lf 7584211051) (lf 7584211051)) (lf 3293523))) (node (node (node (lf 1188989885118226436) (lf 900809546141335580) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 64325255864371) (lf 8855401011470265925660) (lf 64325255864371) (lf 64325255864371)) (node (lf 12470512453668972421186) (lf 122605479493652) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775554793) (lf 945857082320945188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243008891726479364) (lf 113260637044800) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1531963) (lf 9298077846437966217268) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441746460) (lf 101162318291000) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2105473) (lf 891806191956049962) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413228692) (lf 7379400270195359711248) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1614019) (lf 963883575726948416) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 134148204101727) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 103361341521980) (lf 3162419) (lf 3162419))) (node (node (lf 1908921) (lf 8855401004873196158992) (lf 1908921) (lf 1908921)) (node (lf 120410416455883) (lf 8855446074954330406990) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946281) (lf 81371108507668) (lf 62129856946281) (lf 62129856946281)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 1204357) (lf 1204357)) (node (lf 499749) (lf 8043591149838238384156) (lf 499749) (lf 499749)) (node (lf 7315497029) (lf 9298276037806919712880) (lf 7315497029) (lf 7315497029)) (node (lf 16309182643) (lf 8560172037099036901396) (lf 16309182643) (lf 16309182643))) (node (node (lf 139275) (lf 927837191689322542) (lf 139275) (lf 139275)) (node (lf 103916265447603) (lf 9150404811357684154414) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839151175) (lf 6376095780) (lf 5839151175) (lf 5839151175)) (node (lf 16980598971) (lf 108857825738788) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 1117002669690388552) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 7527172402059630149686) (lf 35738222026781) (lf 35738222026781)) (node (lf 843811) (lf 1098986074036666436) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 8560199075189475590194) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 7896017190651223769104) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 7896134315027861192776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803273) (lf 6789203534629336137736) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522881) (lf 1098987168514932806) (lf 3522881) (lf 3522881)))) (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (node (lf 1974447) (lf 900805692213428252) (lf 1974447) (lf 1974447)) (node (lf 15101190349) (lf 909801897895477256) (lf 15101190349) (lf 15101190349)) (node (lf 16712114357) (lf 846767993437601828) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745222795) (lf 1008913530995081268) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 8264961099116549947444) (lf 65424633159703) (lf 65424633159703)) (node (lf 189122443133000) (lf 122606687322150) (lf 189122443133000) (lf 189122443133000)) (node (lf 141304224719037) (lf 134148204101668) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 828750302433935496) (lf 1008919579315667022) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570810909) (lf 9150666024534118629430) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 945866978798223434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 882806688208945208) (lf 3490065) (lf 3490065))) (node (node (lf 15100813457) (lf 918813493921579024) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 1126030764498567338) (lf 9002857859474782650376) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3260747))) (node (node (node (lf 13355786375) (lf 963859940119330832) (lf 13355786375) (lf 13355786375)) (node (lf 133603213615283) (lf 7600977378459460927516) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101141137) (lf 801722103908155412) (lf 15101141137) (lf 15101141137)) (node (lf 16577781975) (lf 846774590507466788) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 7527172400960118521908) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 891817741525762098) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 91266713616422) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 1080987068958376032) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 963880277192015936) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1099000918718709842) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 7453367414664683094076) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912192639614982) (lf 7896125277042280857616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 9150593979034708475980) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927727) (lf 1098953083654602760) (lf 7449927727) (lf 7449927727)) (lf 3391835))) (node (node (node (lf 1122437) (lf 963877533110681628) (lf 1122437) (lf 1122437)) (node (lf 29140480991253) (lf 8855419025868775440412) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698602707) (lf 105014769303588) (lf 14698602707) (lf 14698602707)) (node (lf 136905641238713) (lf 1098979471933243428) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243022086335799300) (lf 119857706909760) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 103916399648939) (lf 8265105214304626065460) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 105015977672764) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 1098971775352274986) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 8043483056850111528976) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 1117010363385823296) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 666607518889443336) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 1098981670956924988) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 9150566924451595370512) (lf 1400875) (lf 1400875)) (node (lf 120410282221707) (lf 8855419057754612645974) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200706664) (lf 6789203541226405904404) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1351139265865924644) (lf 9297969746852769595420) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1695823) (lf 1004384089891045384) (lf 1695823) (lf 1695823)) (node (lf 66528306044981) (lf 9002902902068126203924) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5167620113) (lf 1008913530592428078) (lf 5167620113) (lf 5167620113)) (node (lf 134702859460787) (lf 7896107279136445759534) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164807) (lf 12818677796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 945866977925742628) (lf 16846250171) (lf 16846250171))) (node (node (lf 1761431) (lf 927853684363739212) (lf 1761431) (lf 1761431)) (node (lf 68723570860085) (lf 9298059833138968330294) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 1004413780866187334) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1044932977333436466) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 9150395787665754980368) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 8043744296414825070664) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063176) (lf 9002812823478508863496) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227973) (lf 1044946171204436042) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 89620667195420) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 981870486714056732) (lf 1466419) (lf 1466419)) (node (lf 16174932169) (lf 74773166784520) (lf 16174932169) (lf 16174932169)) (node (lf 16443547829) (lf 1098969576328445988) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892968591) (lf 1135006073083625524) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 7379535397975390371892) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978123) (lf 860285396771553322) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754468946108) (lf 6936777503711955402790) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 101165808402568) (lf 1008923975214694486) (lf 101165808402568) (lf 101165808402568)) (node (lf 139100906021021) (lf 1116994970222854202) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 1044946177043005514) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 891813887463702584) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 1008885487811166224) (lf 352291) (lf 352291)) (node (lf 7047028807) (lf 8043708269816829296716) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 8560172030501967134728) (lf 7584194661) (lf 7584194661)) (lf 3408207))) (node (node (node (lf 13355901063) (lf 1116982327450206224) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 8855355975473992138780) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008919579920498832) (lf 909808494965243924) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 97862709297188) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 1080966176089964602) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 8265042163909842763828) (lf 12416639157) (lf 12416639157)) (node (lf 53332555702301) (lf 122607492759602) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056439) (lf 801734198334734378) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 1117002666804314176) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 7248535644) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 9002893916859104002108) (lf 3309863) (lf 3309863))) (node (node (lf 15503646887) (lf 9150503874056812068880) (lf 15503646887) (lf 15503646887)) (node (lf 15638012041) (lf 9298276018015710412876) (lf 15638012041) (lf 15638012041)) (node (lf 16175194319) (lf 828743699055018004) (lf 16175194319) (lf 16175194319)) (lf 3277149))) (node (node (node (lf 1646729) (lf 1008913529384468508) (lf 1646729) (lf 1646729)) (node (lf 33538930286613) (lf 9150593952646429409308) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605361377491) (lf 105015708942372) (lf 133605361377491) (lf 133605361377491)) (node (lf 1121531563521933496) (lf 945859281344233508) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99516339626131) (lf 131952334995520) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001394393259) (lf 9150566944242804670516) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 891820484734795844) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 8560118010396182773810) (lf 8657969249) (lf 8657969249))) (node (node (lf 188431) (lf 783705504295010320) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 1080987063388209216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 828737101985251336) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178809) (lf 891820485607211076) (lf 3178809) (lf 3178809))) (node (node (lf 129205167055019) (lf 9298167898639304491024) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 9150593984532266614870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 8560090972305744085012) (lf 1990771) (lf 1990771)) (lf 3260777))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 1053937981793255562) (lf 7527055294175667142684) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551710789) (lf 9150593986731289870426) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 9002839851673342902292) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 1135014318951071772) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 6715425586424339398702) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443285653) (lf 122608834625572) (lf 16443285653) (lf 16443285653)) (node (lf 8389615675) (lf 891820483057057828) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147925125) (lf 138551552344128) (lf 12147925125) (lf 12147925125)) (node (lf 9224227824150620029098) (lf 9298239976024551850036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 107758515617860) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 846774593728774194) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564833) (lf 9150368766067990708240) (lf 1564833) (lf 1564833)) (node (lf 15369609413) (lf 1135043453861691456) (lf 15369609413) (lf 15369609413)) (node (lf 136904835915977) (lf 74772964999176) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 945863681135755332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 8264961085922410414108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893198023) (lf 860290892048072712) (lf 13893198023) (lf 13893198023)) (node (lf 16712114419) (lf 1098959680724238356) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973575) (lf 98966985769012) (lf 1140973575) (lf 1140973575)) (node (lf 846777897163571348) (lf 9298059828740921819182) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1108007568553853078) (lf 1004400584578973734) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329235005) (lf 115455969345572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 1008918473160097859) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977629) (lf 8043744286519220420662) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 122608834805830) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 7748479288848530505784) (lf 3178761) (lf 3178761))) (node (node (lf 6509830161) (lf 8264961079325340647440) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 8265123239698251857992) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 828737105475076104) (lf 8255266891) (lf 8255266891)) (node (lf 3211591) (lf 1098993765584830546) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 810737552788455440) (lf 1105927) (lf 1105927)) (node (lf 63225878454323) (lf 7600959364060951412764) (lf 63225878454323) (lf 63225878454323)) (node (lf 15101173961) (lf 74774039224328) (lf 15101173961) (lf 15101173961)) (node (lf 7986667575) (lf 891806189405683748) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 963877534855512118) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925158) (lf 927840484519837748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 105014769844266) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007735) (lf 846767995585265702) (lf 1007735) (lf 1007735))) (node (node (lf 6107127827) (lf 1008926174237950042) (lf 6107127827) (lf 6107127827)) (node (lf 138551150198940) (lf 8265060181606887161914) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 1099000918181838922) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 1044936275599786040) (lf 3490077) (lf 3490077))) (node (node (lf 3557072901) (lf 7896107262643771342864) (lf 3557072901) (lf 3557072901)) (node (lf 57729259970569) (lf 9150548943038434689100) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501005) (lf 909801897694150664) (lf 8389501005) (lf 8389501005)) (lf 3195219))) (node (node (node (lf 9740205138888510980100) (lf 837759151358033948) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538930286643) (lf 9150512887853136592924) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728595) (lf 122605479362580) (lf 1728595) (lf 1728595)) (node (lf 8658034793) (lf 882806686598234148) (lf 8658034793) (lf 8658034793))) (node (node (lf 7748434236364146507923) (lf 109964249595968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 8265060178308352278580) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861148) (lf 1004411580903374904) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023615) (lf 846770195682263082) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638229) (lf 6420169578360718196752) (lf 103914654638229) (lf 103914654638229)) (node (lf 581699) (lf 1080976068271767616) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 127558314983528) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 945859282015502396) (lf 3457327) (lf 3457327))) (node (node (lf 12416508041) (lf 9150512881256066826256) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 9298122896727891165262) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 945837291111481364) (lf 16040714415) (lf 16040714415)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315218469) (lf 7527082315773431414812) (lf 7315218469) (lf 7315218469)) (node (lf 7315497035) (lf 9150666047623862812768) (lf 7315497035) (lf 7315497035)) (node (lf 16577880243) (lf 9002857866071852417044) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 95668450885678) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337380) (lf 9150395804158429397038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154513055892) (lf 115461539381284) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599027) (lf 1098986069003108388) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147990677) (lf 1008916278633300040) (lf 12147990677) (lf 12147990677)) (node (lf 1548349) (lf 1008906378532094006) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 107764958199876) (lf 876647) (lf 876647)) (node (lf 1157563659344281824) (lf 9002893911361545863218) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1564827) (lf 7379508356586416799760) (lf 1564827) (lf 1564827)) (node (lf 47834058006599) (lf 8855355999663247949896) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 747672312182259720) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 1098986069003436100) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 7527109337371195686940) (lf 16040452267) (lf 16040452267)) (node (lf 113813078204559) (lf 891787499385962504) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 765703198936973348) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301985295) (lf 963877534721294388) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 8265105211006091182126) (lf 1499191) (lf 1499191)) (node (lf 8120885321) (lf 1004411579695415334) (lf 8120885321) (lf 8120885321)) (node (lf 114852675792889672658288700) (lf 134148203970596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805747849) (lf 1135019269370642508) (lf 10805747849) (lf 10805747849)) (node (lf 68723839311901) (lf 9150566945342316298294) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 108858899685446) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 9002857885863061717048) (lf 3326217) (lf 3326217))) (node (node (lf 15100813469) (lf 8043618164838932889616) (lf 15100813469) (lf 15100813469)) (node (lf 8486430125394151096454) (lf 8855446071655795523656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 846751502910849032) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 1099005860212736104) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 900809545336029200) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 8855337961075482624028) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101173905) (lf 81370236092436) (lf 15101173905) (lf 15101173905)) (node (lf 16712130743) (lf 93465736462372) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 1135014320695902262) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1080962874132135988) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 860290894866645042) (lf 53332555817037) (lf 53332555817037)) (node (lf 909407) (lf 882796793678037030) (lf 909407) (lf 909407))) (node (node (lf 12550643867) (lf 1135026963804553306) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 9298276008120105762874) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1044950569250971730) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 9003056044246666379320) (lf 3178789) (lf 3178789))) (node (node (lf 56628540203047) (lf 9150485859658302554128) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 9150566957436944203852) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211023) (lf 74774039199752) (lf 7584211023) (lf 7584211023)) (lf 3178841))) (node (node (node (lf 9731907719) (lf 900827138327379996) (lf 9731907719) (lf 9731907719)) (node (lf 33538661834789) (lf 9150548916650155622428) (lf 33538661834789) (lf 33538661834789)) (node (lf 12470404365078690807826) (lf 1099000914557960212) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554745) (lf 101161244229668) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1243022086335799314) (lf 113262784528448) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 94905178124558541550665770) (lf 8265069185507607035956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 1098983324787834936) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 93465736871978) (lf 8658067577) (lf 8658067577))) (node (node (lf 103364831715482) (lf 7526974222785304559632) (lf 103364831715482) (lf 103364831715482)) (node (lf 1630403) (lf 981897974504865856) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 666607514057605128) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 1098981670956793916) (lf 3309875) (lf 3309875))) (node (node (lf 1908873) (lf 9298122862643030704144) (lf 1908873) (lf 1908873)) (node (lf 129206509478091) (lf 9150593980134220103758) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792662171752) (lf 1098959680723779604) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195235)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 7315365925) (lf 8264952078723155656732) (lf 7315365925) (lf 7315365925)) (node (lf 7315628109) (lf 122608700391487) (lf 7315628109) (lf 7315628109)) (node (lf 9224480056519836713138) (lf 882786898073387028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946296325) (lf 963865988708352046) (lf 1946296325) (lf 1946296325)) (node (lf 101716973740181) (lf 900815587818078254) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667603) (lf 14966030372) (lf 7986667603) (lf 7986667603)) (node (lf 16846315739) (lf 1044943972181000228) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237139) (lf 1117002671837872200) (lf 1237139) (lf 1237139)) (node (lf 68723839311931) (lf 8265042165009354391606) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 1099000917779185732) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 1044932977064902706) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 8043591143241168617488) (lf 1826967) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 8043708267617806041160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081641) (lf 7305712368694143107080) (lf 16712081641) (lf 16712081641)) (node (lf 3547567) (lf 1044943972449714246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3408255) (lf 565253) (lf 565253)) (node (lf 16174669969) (lf 918820090991345692) (lf 16174669969) (lf 16174669969)) (node (lf 16174932173) (lf 1004413776705437704) (lf 16174932173) (lf 16174932173)) (node (lf 16980549861) (lf 909818389160312868) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 1080962877555081268) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 8855256909476329340980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189124053745736) (lf 105014501408806) (lf 189124053745736) (lf 189124053745736)) (node (lf 140754468946164) (lf 6789167522324991524902) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 87970997764232) (lf 1080977171206242382) (lf 87970997764232) (lf 87970997764232)) (node (lf 8389107741) (lf 9298276005921082507318) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 1004418179181199434) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 8560172056890246201400) (lf 3522833) (lf 3522833))) (node (node (lf 1335331) (lf 927820693310537744) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 9298239987019668127816) (lf 4899528773) (lf 4899528773)) (node (lf 7584194667) (lf 7305793433487435923464) (lf 7584194667) (lf 7584194667)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 981874338628845584) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 7896125283639350624284) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174882961) (lf 828743701672427540) (lf 16174882961) (lf 16174882961)) (node (lf 16577781943) (lf 882803388063301668) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 963877535123947578) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 7600959377255090946100) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398229021) (lf 1004411580500721714) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 1044926380263669798) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 1117015863829921888) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 981894675969933376) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 127556167467100) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 882808887232200764) (lf 3326245) (lf 3326245))) (node (node (lf 12282355879) (lf 8043699229632225706000) (lf 12282355879) (lf 12282355879)) (node (lf 15638012101) (lf 9298167931624653324364) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 747678904554389524) (lf 7449731119) (lf 7449731119)) (lf 3490139))) (node (node (node (lf 13490004101) (lf 981874339434151964) (lf 13490004101) (lf 13490004101)) (node (lf 64324987412517) (lf 9150566931048665137180) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 93464864047140) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410315284712) (lf 882808885621522468) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 119859854393408) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 9150548929844295155764) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 1044940129527726140) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 6936804531906789441586) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 8264843985735028801552) (lf 270351) (lf 270351)) (node (lf 11953940561512800755778) (lf 1008926169741606976) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642313) (lf 9002677715489687502856) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 7453376426261984362564) (lf 3359031) (lf 3359031))) (node (node (lf 3959808043) (lf 9298140877041540218896) (lf 3959808043) (lf 3959808043)) (node (lf 129207314800843) (lf 9150566962934502342742) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974511) (lf 6936777493816350752788) (lf 1974511) (lf 1974511)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 819740898383806492) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 105012487553032) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 8560199058696801173524) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 630801) (lf 1080959579020197934) (lf 630801) (lf 630801)) (node (lf 134702322573461) (lf 8043681231726390607918) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 14966161444) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 111056849027108) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 981896879892283468) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 7896125297933001785398) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 945864786217418822) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 9003056040948131495986) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 9297969740255699828752) (lf 2214830097) (lf 2214830097)) (node (lf 113812943986823) (lf 8265105225299742343240) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 6936804508817045258248) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 111057922916426) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 113260637044803) (lf 10000343173) (lf 10000343173)) (node (lf 32439284441139) (lf 1008892084880932892) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893181585) (lf 122604674056200) (lf 13893181585) (lf 13893181585)) (node (lf 9298276040563618513076) (lf 801734195516096548) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7600842263877932630150) (lf 1135014320561684532) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 9150422829054728552500) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 860288695306485802) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105000128700) (lf 801732000385220646) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 101165808386184) (lf 1008923977362178134) (lf 101165808386184) (lf 101165808386184)) (node (lf 139100905971869) (lf 1135009369000771642) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258149) (lf 1044946171204460618) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 8560181064089500958776) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 1116971880478670864) (lf 417827) (lf 417827)) (node (lf 4899528713) (lf 8265069198701746569292) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930637) (lf 882780301003620360) (lf 68727060930637) (lf 68727060930637)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 1134996725959720976) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 9150503880653881835548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080977173958426768) (lf 1004413777510744084) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8121147497) (lf 1044932977064558628) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161207443) (lf 1135009371618508858) (lf 14161207443) (lf 14161207443)) (node (lf 1515703) (lf 9150485879449511854132) (lf 1515703) (lf 1515703)) (node (lf 68725987057693) (lf 1098983324385181746) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 6936804527508742930474) (lf 2056431) (lf 2056431))) (node (node (lf 4093878293) (lf 1117024662070427760) (lf 4093878293) (lf 4093878293)) (node (lf 96718788228421268288241696) (lf 1135017065582231616) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 14966161500) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 891816086486958140) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 9298077826646756917264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 8043744299713359953998) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943823) (lf 846758097832935444) (lf 16040943823) (lf 16040943823)) (lf 3318163))) (node (node (node (lf 1138699) (lf 1080953531236483100) (lf 1138699) (lf 1138699)) (node (lf 64325524332597) (lf 9298167905236374257692) (lf 64325524332597) (lf 64325524332597)) (node (lf 8929206034056095482002) (lf 105015977410596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315186360) (lf 103360267517988) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12147925139) (lf 131954482479168) (lf 12147925139) (lf 12147925139)) (node (lf 102816351084699) (lf 8855446060660679245876) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1004411581708681284) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 828760195219259442) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 7379481334988652527632) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940561512599404548) (lf 1117015860944044096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196222757368004680) (lf 846751500763168776) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359035) (lf 7748542345840383574084) (lf 3359035) (lf 3359035))) (node (node (lf 129204361715851) (lf 9150666003643397701648) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634004080183119200394) (lf 9298167937122211463254) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 801722104780570644) (lf 7852679251) (lf 7852679251)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 1053944578863022218) (lf 6862999529118679597084) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167996997) (lf 9298167939321234718810) (lf 5167996997) (lf 5167996997)) (node (lf 16443662547) (lf 846758099980615700) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 810743601377476654) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299813) (lf 810743594733699118) (lf 64325524299813) (lf 64325524299813)) (node (lf 16376283332) (lf 111063492804644) (lf 16376283332) (lf 16376283332)) (node (lf 8255332411) (lf 909834881834975268) (lf 8255332411) (lf 8255332411))) (node (node (lf 1220741) (lf 918844286085726280) (lf 1220741) (lf 1220741)) (node (lf 9224227824150620029082) (lf 9298276004821570879540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 122608700588100) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018097) (lf 9002857882564526833714) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 6715425569931664982032) (lf 1826977) (lf 1826977)) (node (lf 13758931077) (lf 7896125307828606435400) (lf 13758931077) (lf 13758931077)) (node (lf 16712016103) (lf 1044909887320260616) (lf 16712016103) (lf 16712016103)) (node (lf 3350935) (lf 1044942872669552708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 9150404801462079504412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893197967) (lf 882810539452432392) (lf 13893197967) (lf 13893197967)) (node (lf 16980549875) (lf 1044916484659019796) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154255887) (lf 900818886352863267) (lf 3154255887) (lf 3154255887)) (node (lf 1098981675520925874) (lf 8265060175009817395246) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798001593970114710) (lf 1004403883113906214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 1098993765584617508) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10134659209) (lf 1080976071694614604) (lf 10134659209) (lf 10134659209)) (node (lf 68723839311925) (lf 9150548930943806783542) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 1044943978019749958) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 846777891189915704) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 9150404794865009737744) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 8855419050058031251528) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 9002839845076273135624) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 127550597431388) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 2617319431) (lf 2617319431)) (node (lf 32439284424723) (lf 7896107269240841109532) (lf 32439284424723) (lf 32439284424723)) (node (lf 16174915785) (lf 1098983321566609416) (lf 16174915785) (lf 16174915785)) (node (lf 16712130803) (lf 945849385739436068) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805715081) (lf 1008906383028650038) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 963869282075672628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 122606955888682) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007727) (lf 846767996659007526) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 1008926176385433690) (lf 6107389979) (lf 6107389979)) (node (lf 1135011022429913244) (lf 9150503897146556252218) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852564517) (lf 115455097012306) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 101162318266424) (lf 3522845) (lf 3522845))) (node (node (lf 6778429477) (lf 8043681215233716191248) (lf 6778429477) (lf 6778429477)) (node (lf 7047028745) (lf 9298122895628379537484) (lf 7047028745) (lf 7047028745)) (node (lf 110016824881924623630630988) (lf 8560199052099731406856) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3227987))) (node (node (node (lf 1188989884648439812) (lf 89620667170844) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339638579237) (lf 8043744272225569259548) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033618214931) (lf 1044916484390510612) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121032761) (lf 891813885987192868) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 112161125400640) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 8855355988668131672116) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726917660) (lf 1044940129259290680) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1958079) (lf 9002857878166480322602) (lf 1958079) (lf 1958079))) (node (node (lf 846764701413228692) (lf 6641530507245635469328) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 614467) (lf 1117004865827602496) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1099005865245966440) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 945859283089244220) (lf 3506479) (lf 3506479))) (node (node (lf 15637733513) (lf 8043744265628499492880) (lf 15637733513) (lf 15637733513)) (node (lf 99740291179273090748661770) (lf 8265123242996786741326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 81370034765844) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 499755) (lf 7600869292068403839004) (lf 499755) (lf 499755)) (node (lf 59929625468997) (lf 9298240000213807661152) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 7305793440084505690132) (lf 16846315731) (lf 16846315731))) (node (node (lf 909820593553129611) (lf 900815593925050414) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93091568025198314593337364) (lf 819750793988456494) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16376168596) (lf 122609640030244) (lf 16376168596) (lf 16376168596)) (node (lf 16980599019) (lf 909835981346619428) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 1080963973643763766) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 107759388057668) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 891810588928819250) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 7527082309176361648144) (lf 1826971) (lf 1826971)) (node (lf 56630687948871) (lf 9150503904843137646664) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016101) (lf 6936741458422261956616) (lf 16712016101) (lf 16712016101)) (node (lf 3473729) (lf 909835983628353606) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 9150422815860589019164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1004411577682149384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 801731996492808228) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956875) (lf 981883685752750132) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 9150593962542034059310) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967241) (lf 1004413778718703654) (lf 8120967241) (lf 8120967241)) (node (lf 114852675792889672121417788) (lf 127550597431332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416458901) (lf 981897979403911246) (lf 12416458901) (lf 12416458901)) (node (lf 4094074909) (lf 9150593966940080570422) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 1098987173548294214) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 7305793459875714990136) (lf 3375377) (lf 3375377))) (node (node (lf 1319057) (lf 8264979093723850162192) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 9150593976835685220424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 8560136001704948105224) (lf 16846250155) (lf 16846250155)) (lf 3162443))) (node (node (node (lf 9597689991) (lf 918823943845543952) (lf 9597689991) (lf 9597689991)) (node (lf 102816619602099) (lf 9150485866255372320796) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174915729) (lf 122605478903828) (lf 16174915729) (lf 16174915729)) (node (lf 16577880279) (lf 1098971775351734308) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 102265520652346) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 1116991671687970868) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 882810542271004722) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 909818391442309158) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 1135026965952036954) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 918844280247222336) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 115455969452114) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 1098979471933669432) (lf 3195173) (lf 3195173))) (node (node (lf 10846928735012479320070) (lf 9298059812248247402512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012103) (lf 9298140910026889052236) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 1098953083654471688) (lf 7584210991) (lf 7584210991)) (lf 3211609))) (node (node (node (lf 1122439) (lf 918823944650850332) (lf 1122439) (lf 1122439)) (node (lf 33538661834773) (lf 9298122869240100470812) (lf 33538661834773) (lf 33538661834773)) (node (lf 12470512451469747699730) (lf 105014500835364) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956283625) (lf 1044936275599491108) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243022085866012676) (lf 117658683621440) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 94905178124558541550665754) (lf 9150512901047276126260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1099000916973879352) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 1098971775352143914) (lf 8658067569) (lf 8658067569))) (node (node (lf 103364630364308) (lf 7600761199080276983824) (lf 103364630364308) (lf 103364630364308)) (node (lf 1663171) (lf 1008919572671742016) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 6567707497755597504520) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326259) (lf 1044938474891575356) (lf 3326259) (lf 3326259))) (node (node (lf 15637880969) (lf 8265123208911926280208) (lf 15637880969) (lf 15637880969)) (node (lf 113813212455051) (lf 9298167932724164952142) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723052) (lf 747678909252026388) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 892965) (lf 8855247889082935050268) (lf 892965) (lf 892965)) (node (lf 13758980293) (lf 134155384815679) (lf 13758980293) (lf 13758980293)) (node (lf 2007157) (lf 9002893894868871446548) (lf 2007157) (lf 2007157))) (node (node (lf 139269) (lf 981880387217866798) (lf 139269) (lf 139269)) (node (lf 134702591025331) (lf 1116988373153087534) (lf 134702591025331) (lf 134702591025331)) (node (lf 7986667591) (lf 127556167467044) (lf 7986667591) (lf 7986667591)) (node (lf 16846315707) (lf 108858899480612) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237127) (lf 1135017065582231587) (lf 1237127) (lf 1237127)) (node (lf 4094124085) (lf 8855337975369133785142) (lf 4094124085) (lf 4094124085)) (node (lf 942115) (lf 909835989198389318) (lf 942115) (lf 942115)) (node (lf 3227907) (lf 97863783383090) (lf 3227907) (lf 3227907))) (node (node (lf 1564815) (lf 8264952072126085890064) (lf 1564815) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 8265069196502723313736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145161) (lf 801715506637062152) (lf 16175145161) (lf 16175145161)) (node (lf 3178821) (lf 1098987168515063878) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 1974417) (lf 927827290380304412) (lf 1974417) (lf 1974417)) (node (lf 13893214353) (lf 945830694914506760) (lf 13893214353) (lf 13893214353)) (node (lf 139104664461493) (lf 1044926379994693668) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 1116991674574110772) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 9297978767246163886132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 122606687453222) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 6936741474914936373286) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101165808402580) (lf 1135020366734786638) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916399665309) (lf 900822184887844922) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315726437) (lf 111057050501194) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 882806689282687032) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 963849490866372624) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 9298276015816687157320) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 7453367386077380771848) (lf 68726792478797) (lf 68726792478797)) (lf 3342667))) (node (node (node (lf 13355835527) (lf 1008895936393117712) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 8043699236229295472668) (lf 133603213631667) (lf 133603213631667)) (node (lf 16175079569) (lf 891794096455729172) (lf 16175079569) (lf 16175079569)) (node (lf 16577650871) (lf 891810587452260388) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 1008908582051905594) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262908980) (lf 7896107282434980642868) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725718605853) (lf 1044940128856637490) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 1098969576329019430) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 1117015865977405536) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1008916274136809536) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 127550328922204) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 8560172059089269456956) (lf 3162407) (lf 3162407))) (node (node (lf 11745419399) (lf 8265060158517142978576) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 9150666036628746534988) (lf 13490495625) (lf 13490495625)) (node (lf 16175194347) (lf 765693303332306964) (lf 16175194347) (lf 16175194347)) (lf 3178845))) (node (node (node (lf 1187977) (lf 981891931620196380) (lf 1187977) (lf 1187977)) (node (lf 64324987412501) (lf 9298140883638609985564) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 122606955348004) (lf 14430134419) (lf 14430134419)) (node (lf 9445854497302812360888) (lf 891816085010481188) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12147925139) (lf 123156241842240) (lf 12147925139) (lf 12147925139)) (node (lf 138001394393267) (lf 9298122882434240004148) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 1098983325056270396) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 7231952437086679138354) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 9150287701274697891856) (lf 221207) (lf 221207)) (node (lf 11953832472922519257092) (lf 1117012562409111616) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751488355205487820872) (lf 765686706262540296) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424567) (lf 891820484533469252) (lf 3424567) (lf 3424567))) (node (node (lf 7181033515) (lf 8855446040869469945872) (lf 7181033515) (lf 7181033515)) (node (lf 120410416439435) (lf 9298140915524447191126) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974505) (lf 7231925398996240449556) (lf 1974505) (lf 1974505)) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 7379517370382741323804) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 1004393985495842824) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316468) (lf 909808495837659156) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 237573) (lf 1116988376039227438) (lf 237573) (lf 237573)) (node (lf 103916265447573) (lf 8265042160611307880494) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951430) (lf 134153237332004) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 1044946171204288548) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 981896882039767116) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 8265060179407863906358) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 945864779774967878) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 1098976173398786098) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 819734301314039824) (lf 4362346525) (lf 4362346525)) (node (lf 127008023060679) (lf 8855401035659521736776) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 7231952413996934955016) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 1044946171472969802) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 123156241842243) (lf 13221568645) (lf 13221568645)) (node (lf 30240126951443) (lf 1116978477548437532) (lf 30240126951443) (lf 30240126951443)) (node (lf 16175079631) (lf 1044940126038065160) (lf 16175079631) (lf 16175079631)) (node (lf 2023543) (lf 828755793682972708) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 837769597188259894) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 9297996781644673400884) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 891817740988891178) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468896956) (lf 6936804525309719674918) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1269787) (lf 1117010366271782998) (lf 1269787) (lf 1269787)) (node (lf 103916332548252) (lf 7527172404258653405242) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852630117) (lf 111063493083210) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 909828287046959160) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 1134986279256588304) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 8043744298613848326220) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389533805) (lf 8560181037701221892104) (lf 8389533805) (lf 8389533805)) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 1135014318145765392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061900174174208146) (lf 9298077833243826683932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1080987069697327248) (lf 945837291984273428) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8121131113) (lf 97863783039012) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013756563) (lf 1135014320964337722) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 9298059832039456702516) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 1099000916571226162) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056383) (lf 828755797172748330) (lf 2056383) (lf 2056383))) (node (node (lf 6241361941) (lf 1135039058432458864) (lf 6241361941) (lf 6241361941)) (node (lf 11806492703664705601568) (lf 963882476215304256) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 134155384815708) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 8560181066288524214332) (lf 3391789) (lf 3391789))) (node (node (lf 1515687) (lf 7896134284241535614992) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 8265105228598277226574) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 882786895388770324) (lf 16040943791) (lf 16040943791)) (lf 3375457))) (node (node (node (lf 352267) (lf 1116982328255512604) (lf 352267) (lf 352267)) (node (lf 31339638464533) (lf 9150666010240467468316) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443400389) (lf 107764957872164) (lf 16443400389) (lf 16443400389)) (node (lf 1153058410180968632) (lf 1044938474622779428) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537312389) (lf 136350381572160) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 9150593965840568942644) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 1004413780731969604) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 9002839868166017318962) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 7527055287578597376016) (lf 1319067) (lf 1319067)) (node (lf 13758963909) (lf 1135030259721961536) (lf 13758963909) (lf 13758963909)) (node (lf 13282196226605860044872) (lf 882780298319003656) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391803) (lf 909834883042984004) (lf 3391803) (lf 3391803))) (node (node (lf 129205167022219) (lf 9298275985030361579536) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058123378647646346) (lf 9150666042126304673878) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 9002812830075578630164) (lf 7852679219) (lf 7852679219)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p27452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef640587bc8ecb202c3b24773903e1dca40ac82b10511f4e41587d28eff20ac3bf475f90561d7a3f8c8330fe11c8641987208f7320cc3dc477d90661df23bac8330ee9200e40188148fb7200c3ed47d190061f423ecc81b0fb11ec640d87b08f9f20943e747eb90461faa387c8230e1d1f0e41187c28d9f20e436747f5906a1b3a3f9c8370d9d1fc641886ce8a331fc428c47ef8fde14623f6c7ed0a311fae3f585188e971fd428c47498fe614620bec74b02f91c863a4817c801b1c84006471d8e3a003238cc71900191c5e38b800c8e271c4c006470f8e1e0032846c42508010bbe1a682ee85e30d3417844bf89e212fa211c4f508450f961b383e487d30d9c1f4447186d211c2840c1c1210117661a985d89fa313e47e8506789ee419a820c4fb208141a60e09068a0c30d4c830508b834a40a2800c6ff2001405e1b79016a03b184c80e5089835a3fe27ffc34d1ffd3fc61b28ff09feb0dac7fa500589f24012117c357045d10be27e842e84030704100420583820812101c1c104050e261b58388898713e4261440186de10021fdc36f07f50fe61b783f89f7b070c7de42c586aa0b12164c35505910b2e1aa82ca86170d4c185430586a60c12181c353060507760df81dc840f070410342598386096212ec1c304b911f61b8847c875f0db41d744a789f6129a252c4fb0949128e27d84a285870d5416142c786aa0b1a130c1c304c1096e0e1825a84bf070c12f4209838208221d8c36d07610eb61b683ac87530db41d443ab86da0eaa1fec36f07f90ffe1b783fe893f13ec24f44a189f61282265c4f90995131e27c84c6898b13e426244c989f2132283fc36d20fd41ee170907aa0a707048294fd989f63f620b8c1c302e13f7e1aa8fdea10f152c31e5085820604d2841c5270c791dde40f8776a10308ac0428204a0ff01742b683b0a0fb02dc059802486f70d8c1bd507b86aa193408c82c6a0db046c836507982ae02bc0cc507783421fa40b187478f2a1d1a83ac1af0265176634983048baf17642eb8532a0e70d5408c82c2903b207c40e50718da61b6c35a506f86c600e4077903306f541b627d8653073e1292835c3dd084a0ec2834c36f0b6214ca283c4f703621c14283430786a60c1a833c1b10a0d419683181a9031205aa2b5c261004a07e40aa83088acf15ac2b386e8849706f41255063835204ca830c693060d3fee3818ffaa0bf155c024905d8afa416e03387fd8ffa1cae3ee872a8f5f06bc09d47618f5e1d8282cc0a7044d0c261a98308a0af0d4c3498308a0ab05340b650538b62023410350518dda1864356504f8a7615f22f1c5e30bbe14ca214c3dd08520ec2826c9c10132290a825c9f9013229ea824ca75013227ca823c3c50a760dea822c6db0da219f2821c6ef0d59410608d84a29f13102c2038f88a07f00d41be503d82fe062409a503b86a618143048304a073181c244437d8a820df23cfc7dd0f3d40de0bf8189027540d67ea80ee8e7b1f7439e50338f421cfe3c3873ea063173c1a880a7044940be37786830b7a134c35785ef105220ac403502d8b9e16fc2f7502b8de60d72814c4ef0df61412813c76b0e6d409680587010dd1408e1b684fd09f60ec2810c22f010e02ec1fe48118bfe0334310881104991dae411876aa03f16fc2e08bd4827b04f42a385431f1904f6745853f1d1904e609c818102794076071847c856b0d3c15a501b8e4e1e62800c34b200140660178378a02f053c0a583faa02b1e24809c8330ec11d0e4158742a023046c09d500f8df613bc2e684230be240363d787b8a0171a3c3468532a0131a4435d500782861302802c69508f2131a801c4ef034e400428287910fcb1f9c3f25001834e0d827ffc68b028e0bba7fec3530d363fee2eb86e89ff313dc2834ff789f20d4c34e86e89feb01041c441718c26038c12e416f82de05fc0b84ff38a7a07227f8c55b009a0e5a7f7c0651fdb1d3c393c8250e4d3fae3cb837a8cff1a4c374467b8cfe1b4c33d4fe98e061ad27f3c7110f2d0dd61b183749fcb1a843104fe386c60df27f0c1a9067d3f7e32b8125058d3f76096812703313f6e06780f09fb3195c09284a29faf0da42fe80cf08e13f563a8873b90061cea7e9c66b0cde1ba27e8c691098d03561b780d49f9f04bc7e6c129033103562d8808d07f9034e06a80d3033120463b5882310213eee2ac80050afa1d5e7e687568d7f13f42f2842e8d7b1af436886be8ebb070c14e8fba8e471c8c3ae47ab8fba1eaa3d7c83310091e8e41187ae8e231c443d14005800a00042ac81d09f9b208c3fb47c98236066238dc71b0f911fe62ab83948e2b1c543fc4fcb8afa143c30e47a58e2a1e923dac7b110361f1a3acc8250eb11c7e38f87b49f93208c3ab477b8eae208c3bd4fc78ab215f2398c80b0e613f1608f812300493f0e08b811500493f06348814f098d3efe05380c086bf0d2c1af4fbd852a035c12e4fbb81ae182412e4fb9830206240b64fb78352046409d4f319f6e3cfc2098f309f6f10342038f369f6b060c0c5816c9f673d241438e6c9dff104c2088f6a80b33bfc02c8fb31d06099c7834eff9dfe09f413282791cc13ece13582811ca5016602c8eff9dfe09c41438e509dff39cc1368efe80b3398c77a82751e59015602a805903313ec616e811902710dde1b183769f5f00a401880331ad9) (ReplayFast.packedGroup 6 0x16bc10351198d061aba3c2c78502c544168828a7b09be2f4a882c4dd09b2297280cc611098d20d6053901910691ef63de87e29fff08f47ff50ff847a0bba87ec0d704b143ae09284a4a1d3046c2524aab8152029c55550e7870e010a83cc6f120f141ae8358396a05b40b423990d38db6131a860c37106de1312858c1f5206142b60c490bea08f191415a502d88e6131425183f31f8940261f9900382ae1322583cb07027604e40838fc2960f01bc0398fc320592c0e2e6872f0e661ee4406912895ff018406047858e8a1e1257dc5bf21612bd6023855920412bbe08d900295d31c543f64add88e63f6238bc7b10e2d2b3e2be8abd8e2a1e62546c569075d286634890c09337046409b48b7890a1af2407c205040216c486947d38fa61f82210d0af200108d686f837a82db266c0b6845715fe08d456781a7084118363068658884322dc4cd816d08ae2bfc2278ae908422864407832b160e0c4455e814d20ae07cc38186ff08862bbc54685d5015a08943b39009208d203e4cd816d08aa2b742278ae908ae2bfc82c90ad2231108626d90fc82db266c581816d088211345778ae90b9a2b3c37e880f08421ee440290a2901f266c5818acf0dfa05b42208aef0b9a113457481b3116e17042f7880f0f2642cc1948311223a2862210cacf033e28640ba8b03133605b42208aef0b9a113457490eb0846108457a838b07be0f8408d8afb094a053c36d84c882db2bfc88290e715d22c0c57f86fb133643fc50c81ab02da0e5c3f188090b8243a42f7512b8292052c012416d916e13340b650e795fe439c882c1a7159d439e57f899b086e2bbc88280ad21cd44164cd843715de112456e8b03116e44ac89681ab159e4414854512d9606266c2248add086e2bbc8958a19159e0ca4854512b8b9a1bec3c8878f0f7e2024894c423077617c23ddc7d30f75402645b84d9099a2c1c8048afaa24f06a40818136933722dc4cd9125820605ba891c485083144861c58422a21b173c3ef87e3202620248869030a23f1b4c36d86baa23b415455e511b8e5e17341f087b90841446626c8b06a22f193c374511587c2444e2ea8420a2231834374510f8baa0892886c2110bdd442e2be91098e2a1d3a883c5ff0fd5441682a83111579440e34d8308a05711cc26386db094505b6815816ca2031a4c35d50cb865a432a87fc4db159e43f619490589337266c50c50fb8dc208ba87cc6f1072d43de19690da8f9313ec3e450f58de643ce1af86af21e320543c540ff8d22432207ac0ff01ea0092877c1f505e143b63828ff8a1d7114c2208add213e2bba874c5cf21cf08c454650e5829e42fa871c1e103be42d6081813891731a440a790c0916f42d445c88b7020642fc0a4814b207a01cc0378024a1c3069c82c50d588e6410285ac349216a141c57f50b5943242d45818237133702644cd50b5943206841a4830d216a2ba4870899b04620cfc5468acf0d26173c85b90590f2213443df8afb21aa056457784c9015a0f7c21050e18132286286fc7550f41130634583e1098143760568422a1b7067c26e905889971a7426542c782320b1a853c5cd214d43660548423077e17c286bd09d0bdd43561f590d382b213223a3c747105d43460a3868b05e1433e0c181910269433608c82c8a0f341e41cb50cb8de60d7a864c14f0991431e23984c2a18b173421050c38ada0eba860c3eb099142fe0d4810302d142c637790b12115426e34288350b9e07d440290130efa426c11250bd87d642ee0ac869d099117ce37084a48bdb17cc36185eca17306841cb50b7833e42ca85ac30d0342136c82c8acea1631f843f18815101242c2859c6fd06bd42c635786c70bdd42be3998790a15b069c82c84a9099a2bd457d90ab89f611cc7e050a98dfe0d7a82cc6ff20b1429e0548420a14b20242f850a38b8217ba850c6910991427e2e6838d084542763c9880ea13705e41785099872e425e3f2880ca033406406050958baa089a849c71b0f39424634184bea11f064409d50798d5e41ae40a87e0a0b341641af505f86ba41663c890478fca0e5a81fc79f0e9140b601280f9026d40ae0a78afaa0431c743a447f382fa1fca80cc735101d401e0d49084a0070e6c25247e78d061f9a7fdc0a901813fce071861304bd15ae0e1856a9fd715147f54fe586de41aa7e5c5391f953e261df905e902306f4408483986de408241bc02b01dd20d6377902c906714fc7f248318696400a415c4f920f120a62068f88904b104c81f4823805e411a40fc68f1ff5206e1a8905890170d2c815437d86c60df23fcc36320311f9e27890068fbb0d943fc47d5836e3fca1b0c34b06c108961a882248a0b068c7df439789de14121c8c36507210d3e1b28396856f0d3c15b41d38372074a0e8c1b903a1073e0dc81ce844f0d44113422186a208821f3c36707cd0bb61a682ec84470d4411141c9836e0722126c1bd04990d761a5835c86b70d2c1ad435986960d621bcc36306f11e5601c837688df0da4237439386ca0e4a1cac36507290e661b2839888d70da4235446d86d211b2260c4f10981108627a84208f271e543c947698f2a1da239ac7950e6905f63f3817c8e8b1f9c3a247bf8fce1efa3c3c7e70fa91cce3f38732801b1e1c00647558f0e1d52396c7870e591dbe3c3876e8e3b1f7438e47cb8fba1f2a404c80b1011)) (q (ReplayFast.packedGroup 6 0x1461068051192e358401d81c90ea61e7c6aa837c80a30d8c8d280511906334c69581b70076465468e85fd03921d343a987510f3e200c411837d0c42472c2db87ea80a30edc61180511936085601d821480a346541db855706c60d4c1aa8357046a32342fe805103ba14942938261003a035c1048c4b18e600e40dd85a1207e0dea028c3b706c60d4c1aa8357008a005c00c805104c23074295882304121e5c63981bb0a6908d601d83b7042b08d40e4420da34a0d4c1aa8c2119ce349c10682631846085400c805104c218246898d2f188e327c0178d4b039108561068263184632ec10a4cd98092019a65dc35306aa0d5c0ee852704c2035c0658263197641bc6254cbb807608d43ea4c23a34a333c6698c790076308c3ea420d86a60d5c6788c7919b232ec292820d2359308e6a581e1184532ee1a9835506ae077400b820d197533c61a9835506ae096c12c85270032077210ac35306aa344c63f8d0d199e0854304825b053633c2693d1a51a4e33e41df91c69a4f46941db83c52391339e1a98355192e359c6b08cd70c12096c14d821519e930866108d091987325c6b081e1187e469469383b90076330c69d84050ff21e843aa81df0392099c6734cc399ba08346614d55881e3552610d1ab184247128e3c1e1184d308661081e1188530868e68c21186307846184c2199ba07841068c20997b00ec1b191cb037a0d4c3a587550faa099c10691c720a632f40f28c20a39b0f7c8e351cba34a0d541ab85530aae07740288c2aa38f1b7c1a986e706aa0d5c8e385250b66077400b8200a393078461551c786a60d5c106820303c230828e2d1ab03c230728d5d1a52356320c10b8d2aa37b469466e820d197d46ae8d58c7f237a326a8e1c02f077e012420291c0a37b00bc1df8049237a47067f68378a37b103c64851b9805e0efc3cf837a9a9700bc6a551aba2ee465e10b8d0ca2ef00b41df804906ca208c7f6c7a10e5a019a6a5c3bf00923fb269fc0490e4a019a66ec35306ae33262d8808d041109268d5838104911f7601682750fa914d62ab83650fb9092663791ab0a6a15342a7835706aa146c0ee805106a6147400b851f0032098402282488fbb1c443f587dd0b4e168420d83fd1a7d09261a98357041246941248c47188630ac61f8c1d1842308c2d083650aae0eec32f81b70bfe2ba6574857c849346948de86e5032612948bb91b904912446884857a84930ef436c86e50cea0d4c0c9818506aa2e844888b411632124c1248d4b18c3120409a4249877a0d941a983570412155c2be87f70e221f7420d83fd18c233746b48cc9049216843f54c61877a155c2be87fb100647046468c87193631e42408409232e31828e0c02d1f1145de6938c8319a634bc01685ff04ea197c30f91770fa946f636c86e50cea064c25291c1237a349c69783c70cbe2e3a8dec6d9030a0ef45c38b8f095646f28e0c6d90dca19d46238c2b187e197c1dd8b8ea37f078c63751bd9ff22e2a8ddc52507f9465e29c8277232d46e60ef8ceca36f0d3c23791b58e361ea2885c53d22161f528d9c54704ea07228d5cc6f23560e241eb8193030a077c09d4fed9fda019a8d8c5390cbe3e228d7c4f5015a05f265dc201197546b61018cba9fab03341398fd4a357010401f91a8a32f17fc8cb51a98326061409a51a78a8e359a8d2c35506ae468e2b6805d03b933b667686670cc6359a676cce70cbe33b28d0c525002e07728cfc54d07aa3fd28cec7550391466e21280d48723155c1c8519980a60eba041c0830b4e0fa28cbc65f0c3d46561a983552327038c309826087b30f648c8c03f071132d62fb823898df32d4637518f87860dea8c6c03b0faa1d4c3cf83c106f5462e5048a07062a286a8c4c57502d93f560778fd50fa9461e1df855700920d3a81ac037206946167ea81c8a09f0edc2ab904ea30700ec8a951818ac20eba8bfc60101a211ba8bec6d90dca19f28bdc6d90dca19e281ad035039145e630f917790061d4265ac217196945d62e785eea2230d3434287f090170c540898645047a0b3c15a880b0eea1e22308c61122211abe34286aea2e7189c31a85e2a2e306c408d8ff922df1b4c252516d8ae22bfc1ee5113815a444a835c11b02691aa683586a8a2d70f048275169805a151c140916780ce3fb40e45165808e00bc033901b06ed458e0ac869d098d4586380862d0cf1457e05780b1004945763849088a15f42bc1b0515b82821a1417751598de2133c1cb51578e123fe28aac64502260ada8a9c54906f545462e685eea29f407c60785c517a130066008f4b0cc63eb2600c65f0cce3d3a5d1cc01174612ac5d484cf176d2e8e52384dd1745300625784a917ea133c6004f9d824a129a7bfc68320f105260a4816681c320a47bf84131f39037607080dd033129de26c84db099a29da8a6c473093d452e0a6833702cd45261a9814d033142b60a68308a10b06a48569084a28f1bec2df8683099e1aba8a2c1d5045d42a60d387892151411e0899046a2870c448a0c1f521a144fe2cd81f0a27b098c87e8058a26f0bc489b835ea277069c0fa83110d16051c854913985e244de3bf878a959f2b3c1bc5135a02a0892899c1a7215144c60a69060934f0b3c4d35055835a4152897c0f9020e0092896c4730945406680c815304b144a602381d2a03305c480c825aa23b) (ReplayFast.packedGroup 6 0xecc1dd8d0719fa149c1d444ed9956065427d86e309f2252c243901d19a20b2c0988b2d055e338a20fc5590372197c29c83670972340c6838a650bf62ba220ecd150cbe305427d84fd20fe33f41dd807b09ee13ec27684f909fa10721f1cc991a2a197c0408367182a1b8c36b867509ee13ec27684f909fa30a401483c707c632ac83f8cfd07ba10765cc8baf17522e8420f841d0a06140425e84bb0932125c3f943e3878e345432f853909f613e40dc8559008e15f43fb87fb1f921c3c4018d0d090e0dc480e8d0719a217ec11f861e872b1b8c62786d70cea30f464c83950cbe143c635439599320e542ac85571a490e5664c83c1006a14ec8e287970f46351466d87990e2a1e84396871106c61b8c36b867509f613e463586650cba199c67784871a0e149c2d18371203a337c0de87eb072a32e40f28cd918910e561c584f709f23fc41ca84ab07c62e9409883dc8b47305c7e48c9909f613b427e8d251a6206e43f585a70b46169436787690752408c1e88045189215ec032903103a1143e29d850f0ab2155c6928487006a13ec27c84fd06e240748e2879d1006187c69c907f19aa09d46424d39994a09d46384d2589f613f465c907f1a6131ae20880350a760d8c27d818f09f231ac6a283c1238a1e5c3d18cdb090e0dc480e8cdf037a1fac5328ba9179a112485f904894cb13dc27e83e317da13440818a649a0f13ec27c91a499b713ec27c85150bf632ec8d28d5298d700d429d91c50f3a200c63584869917035c12f4c6b8a7613ec27c8371203a036423e85fb0c3a187c3508c9d04ea336a61ecc4f193234e46af853918d6322c61e8d07080e3f8c3cc87150cbe45aa61ecc991abe14e436b86e30902352433a865f1a860f1c1dd8c3d23b234926a1cc6b09f613f468884931a4a41fc8ec8cb3187a011c82e4d1189f613e427e8bf517422f8c1bf83e11789322e6358001000600d40148d07187a12048ec8d491a4a17f424983bb236d31ae27d84fd0ab2155c659907f1a49313e6458c4f18d5325625c8820989f085c6274c8f8c12035c14e825e9917120c24286d709ee13ec37184f9083234446458d0319fe341c25c88290b3e2efc5e48cbb09561ecc5e6871b0cfa0b84410875d19a1322e64582171929322e1b188250f2e1e8c64782171915323e2cf8cbb042e323a688c41919321b5c27b84fb0dc613e46a18d5d1aa2344420384b90a7600d45df8bc91fc612ac3cb8bcd0f8619f417088210eba336a1cac04d0ab60e5238cc71b0e31476e0299022a3b313ec27e91d895c72b9450684d115c5476602983cd0755475e2038fe2a3ab0f5c8c851d386fe12b45d251d18a5611f28e7c4f909fa473604685b10801472e304825ea30b0bcc1a040e9a30a03a28e4c4fb09f246828e3c2f3067d47162088fe2a38704340b5510f815a443a8dfc40b02be29528dec6390d691f3e3e78798a26b02b42ea9134a37306540c381349acb1bf42e681a3214a0d8264ccd65042e32628d6c6fd06b54296852878ea35743c435651a581b211f28d0c3712039467614581c8a2ef014c1d551098e0a4222879c69d02b20c22861c6f30d0643ca837c05d2185413e383867c8cff1c0c33f503f85ba0b22813cabd0af53e761e0853b188d364602681d0997702042058cba9acf082c6c84d559aaa09d413b8d6c9aab35bc1458d789a9714542384d3f8ac20eb269dc52b040d1f2e17990528edb1f2c3b6446f88de00241a74d2fa36a11aa695c2f3040d349e34884c29a3b16c41ff4d178ab2011c0e843e78102167c1f34d138aae0efc02483949a1b156489447138eb21c4a1f3c40d07cd3426209837899f3195c7ce4cf18a3a146c21283ad19cf005c1fe4ce1826a07bc09b4cd78dfe0e5a669c54900760722410c0d10c0211c23b7c79310410936126876f0e95333e37c83609997409c1254cc59f920742661c561197d20668ce8818997f17dc2cd4cbd808e019a65dc4b907d131be1df8cd890470d5c11c405180a231bc411820b042e3312641c0650ffa15ea623c6670af9308604083e680a331bc0f08051005230722d0c5570af5014664d8051184231fc8df8c9718de46946418c4718e6168420b818d0dbe132403f81bb0a6e155c0f08c1d00920efc69f83650e221fac387834f0bf611a4065849108fa3232623c82318dd30868df8c970a7601442018c6f234a078461083790f321c540ef8c8318f6199c8274c318392437c1bc405198de078c02842098a560822615c0cd019e31e48ca8c8c984f0a040e44c23805e0dec80d806498430edc1e28c2a90470d4c1aa83570406468410042498e563362028c24900a21f763ee853d0a7631fa3eecd090a92325a028c24900a231ba2dbc0d10e1d14d6330816c86fb00dc8b3420d8a5618f2028c20d00a2098c678853506fa325c13a8cd686fb098c67891a50b6e320c64d8c790bfe0df22dbc26319e209d414081df199514d663f8275199d014610691a500a233e46848c7f0aae078461383bf005a07243a787150afa19840ef8ce0846b44242bc4051841a469402885ff198608d46418d2b0a6a0f148de87dd1a2e1d4c202879f0ff114d68d28d2b239a32f461885a119ba32fa11accc3046a326c01d91771886079467481c90cc21d3c38a904e846b330c2ff823506fb078460e8557037a0d8c8e18c8719ba31cc2d091b90e91))) (q (q (ReplayFast.packedGroup 6 0xb2274ccef11dd20edc7754e879ba23e2c1dc8f949b23156c6c84e579f3e101c7c54d3981be34e2714cd7304e6366270dcdf91b820ed46de4df987860ef47bd4d559aaa35d41398d9a9abf0bcc1544d5d88e6458a6a9c2f30689267e4cf82d11315354674c8de104ee395a6a5ce8b080e3a826a4c5bf0b822e425ebcbd709562f0a6a2c1590615350e80d806a9a7f35546c54d3985ea097a69ac473090d34c67578e97076e3a2a3d5c75b0f563fc2692cd251afe0ed46c04d25877a0f0c7424d21805635fa419c8331d51346e17c82069a2b035c12e4d11877e0f147bd40658ffa0192686c1090555341e0ea82c89a07075465443d387a6014c69f4cff829a0c1a3cfc79f0a2933f6209840d1d0d33be7c684071f41339606d825c99c700bc1e280471a2e2e840324cdf80a60eb266dd02706f13356044820486c70d8c7f5424d86d209321f1c1bd07c5299629d8a6498b3068c62c4abd8a7e2af2668c4cf1efd331e01b8fd486fb09fc1be4cb9863e426a408c277102120e61ab8838869f00dc1a74cb7806a475a33fc3530cfd32ce2ac8f9c99630d448d74caf815a4452260c147098132b60d2905899570ca485b4ca9823240fa653c32122b532960cf90ca994706c4808482586c6209227cc4f91f81327664e8ca311ba0c4c4414ca3862a0cb44324c9d919e240c1908866992b053418545158a761452642c545231d31de32b90ea8abf15742af86e887b315341ec4c718c860ad23dec3970f7a108a636c14f098d31ae02d83aa98cb06240c0816898bb015c0cc4c5986b2405440d4c4f8ab2074261ecc3d04ea09cc70d4c3d9bf20a2c7884c2998523c741458dfa985309d41398e28983f184412f4c1b837e0db42b6900a982f1f643e34405982e103c2028f60982f3d542048f52851f08f41474c158b9a02a43c8878f0e661efc40490d9018130262ee853290631bfc4184bfb8b7e1bbc2f74ae9815217342114a818daa1b7435a47c58e0219d23d2c6330cf51b8e0d081628daf2a04031451389a22efa288c49322fd001e2b88007072913f614b825c89ef181c23e4007800e078407391b8883b182431e40e9806e03a21a7c27f0391063e14d863c80ff12e46a58cba800f15c4003818f0729001e20e83bb09f613e42b884fd195614ec0038371203a329403f837b0f421cfc1ca8cb3019a0d3a20fc4d714d10d3e0af80ea80ff00ec638400789fa32ac29d841d077601fc6588493000e1f1438d87a50f3a0d3c000837a800f32c427e8cab09ee32bc0038405196d001e20e84fd092632ac29d84f7195e0eec03f83750f2e1c443d1834f083e001c1f484b9196513f627b8caf083a0eec36b86e30ae20f5c8dc8481090a32c433a84fd0926344227bd1cf1946082c638418f883a0eec07386d709ee13ec0c3818f0dc613e42b88cb302d2057c5238a4b149212ac26784ed14a218b433a44fd8cbe32e2237c1e9026d10762b8839501ce46e460d83d115d1079601b919c80ff15c42a985590aae01fc60a91db072a15642ab807f182a1074656846f04fe07945fd407f8ab2155c03f8c29083a15c42378273072901fe0308195030e04ec20e85570ab2313c03f8c3d1a4901fe627841d0c1201fc142846e80ff15642ab91c9183e313c067802b083a098c28885130aa613ec27e8c0920fe408c60b8ca9008a0064392870f04be01fc1798ca2989f15c41ca4c2989f613f46144c3d851611ba61ac62d0691107620e8c35187a11ba39cc7270e7130f62ac8557182a0f1c2848571005a07243a9873d0e56019c0048c4e986b30d42ab85591879313e1ca8c49806e03ba61ed1d903ca32b220ec41d0a1246342374c3980f604ea61ac571072a06540c38c2f81ce04da614ccd520fe329260fc4fb09fa32c483f8d20983707846564c1789f613f41d49023076601140334c1589f613f4617907f183d30260ef8cac97f713ec27e8ce520fe329a5d0cfc90e492cb6023857d0eae0742237c4fb09fa11ba574c4fb09fa45da540c72d0f59199602391668b4f097418545a38b4e2a02126c0d10c0209321cac6650b460e548e7821118ed2af6350861c94cb0f0456747f3957a0de238cc0291f1119962d18c9c8c3f17f430f45a3872a473c2d145a79812134460745a58472077c11745a3842e082c6634515878a1fe2287c28102d9140614f834888df15642ab8c7120fe32121cac187031e313c1ca8c6518ba05a4247840b18da326436b84f70dc619d432f846f0a0213b41bf850d94ba13445e94501878e0eec60d91d918b113b652784d1175d11be27b84fb09f230145fa8bcd09520dfc5d44395989e30f41ca846f0a02102c64c86d70dc619d424084f70a1a12e428784ed06fe2f4c08184d114b9143e1e383bb18724764690450d89ee13ec27c8c05179a2fd41bf84a909d9140661e8c4f072a11bc20584811932197c27b84fb09f2354c25c850117e2474c5e4450189f613e425584af17360dfc5df446f99323514280865f08dd140636b86e30ce911be64c84811a6a11bc27683c7077630d48ec8d1a89db13dc27c8ba9175e13440818a4e88df13dc27d84f90792346c2498bf517f60dfc2668bc4883f1454286846e883b13ec27e85590aae32ac83f8cfc87c70d9c64a80d10e310e5661e8c4f19321b5c27d86e309fa19d41ca8cff1a2a197c1f1841d195613b425c841f1a06) (ReplayFast.packedGroup 6 0x183c25352658c0a180c37452638d260c2a930c1a324bf0cac1af525d83460c441af5095815a4252323c6490c8e14ca92dc6c70d5516360d1858ca4b30b8486650af8c9619d22c6d0af018108fe11f82b48b0b16142c652578db626b21fbc3f7085d16362c6900a80d71c0435a40698c961292000c06b000201a2856c337215949561d491c924a715a437452518abe166a927d03d02d149360df822ea497414c11749f183be27c2924c1a32451417e037905ea1f743ec165446f835a040c23744f7891e13dc244524780ae0eaa7dbc2dd1f6d11be0b48c6508de40f2922c1a306bd490e0d186fd182a0d7a920c5cf044e1d8490ac6f5242944fe0df85290a4644fa8d2c529234948fe91f8ac106562b7a91fc32306622d7289bc5cd2451435e2e680f29ddb31ac09a4c998c5a1af20bac69102ea26e24f9cfdf1fe63f624f8c1e10265278631c86bc935b18b43e249818b16160c80541758d222604349868f0406326434886810d2626b40b989f10bee27820b9c31103ea1bf42e78173044a05d40bc913682e71d8c809877f0f120bc40b990b293c31ac43488693135a0c440fa90d713aa27cc4f0923d0816103477649f38d221b6c21d843f138e27bc25787c513e548f688791131dcb1efc3b34c998d1e1a4c1018691130226b418881f51dca08e486b8c991dc1435e225843513de278489a9132993310544ea4007800e3262079c6fd21ae0d6a076c0f3000603b291cc36d24712e0e37d86f1170548ee51e8b7f09ae2dd2607cc03181e135c53c52238a92488a8b3c64f22cd2dee37a8b7aa1bb175486e4c85805e321284dc6952135094e34b8252a093193c8244ea18cae3a82898c33b226140b6860902c88532d342144ba7975a2e9c2688a4ca47315942994e3f842e38fa286c50d1799486691592189c87085c1088e42a46f16a41fc4ef19de23aba915c217245548d61cd8c76a4670624263479b8fb21e6a618c549007630c2918c20f1c59426637d90990bdd489e9138778a45f14f41df80491fdd48b608481389dbf39c41058edea457084410c8e409aef084410b8d76a45342cc913d09d241d489629e8faca447150429d8eaea44314f42a185491f15487e2fe86209de3082c7784d679ace36227f7c02d1fde07226a1cfc302751fe63fc802f1a8535c601b8d70a43b150c0e450a58a8204f231bc6370aa12ece37e90a5216d2c5e5d982d3162d1e0e7a582171cdd1d968a181f50f061d94887521b842e39fa90ccee504163a0259cc31d1671485e0fa910ea42b15d42f8521382861344371509790fa13444a447798dfa0d8215bd0970bd9088e15b87790445442e2ac910aa4234274859520f8dfa17ba5a6c36d06d60f72517cb4d062a0cb45174b4d95060c4c5a6520d8f26463286cd04921b13e0626c839698e306240c8808f1f8505de638817705dd20a626f89d681c30384414841508223e02905c9bf0666262a3fac23d0fea1dfc6535209809a074a903c10d02dd0c6618c831b1481481639f87fe955302a40538aa88ef31d943bc474786661d1a588cad105a22c427bfc4cf14752a4e7008ef504e6398a542c6ff1efd269e16a82d31509267e1678a92930f261c4cf89bc930f269c16a82d3130d269e4d3816ca40704048314399809a0e62900d201064e0cb44b3520192f20c944ce51ff81b2121a8fecff3191e12228fdc319166d38867108ea904e63c528fcccb10f210d7637c835ca3ef13445b04e15880e38528facdeb04ee397a8f9c60904b92dee37b86f916f52dde2688b76a3e309d46fe51ef8162017a8f6c4db099a29ca8f5cadf15b6133c56c51e9a3d20f041e38da8a3d33d5c1e18daea3cf152c2ae51c98aca0ea25bcca4109a22de248ac30f064a0c9c518490f8c124722485c915121e479c255890a922b24544ab51e7895e243a58cc2d5163110a6214856507b92a6e25784ab153547962548a6c922b25042548914921f24f4256890ea3c712bc2558b52a3c312a45b951df89be135c5e451dd81be0bd412c51db8b5608128ecc23d208d2ffe0448198973f2e7c5ff84a917652e7e25784ab173d475e03d919ca3a7122424786070c79473e1b8836b090d4726309848ca38b004410251b98382070c4798d45119d46de00b83ac8e8f1a0c26b81430e8d46be2d5820299ff16fc2e08aea84a70cdc1298cfea34b006c1d6519d82120b8c09c518f80ee046416e87aea31b067c192835ca0a3149c29585e68e8f058c3a39050a2d70c1466a8306a22b4454165516788ea128a8adc1891fa144560c4830aa1d7053419b824f060d1e16653832102821e122aec55d0b3530262f08c08a1b3416429950cb9ec6101c7ac509b88f231b283bd0e919be328a82fc1d700bd048e251849f02460eb282cc37106da127a309c1c306e2184c299504988ea410281fc14f02d140c60d089689eff069c1928f7ea04f021410244c189821eee3dd8caea0471a0c0a186ad0e8e058a80ec68505d93fae06780e89fab18d45404d9185e6080a6aac1250595354683b8396985330a46a88d911d611b5e02486d7230d34fe6aa8d3e9b2309dc1458e5c8f571eac6c84fc182fe131a7cec18905953dfe26d905e9ea71bfc82f4d51985237a261ecc3d1aa13c7601d8fe280cb012403285a09e2318ec1c285508d471a9c3518f489b8f37442068dc68733156c1cc4ea1824a)) (q (ReplayFast.packedGroup 6 0x24f40d0837106d6122408488ad01ce121c2978521128218f437b92e91272050c268832f1aa125761b8836b09120424243852f0a4225727c7c36b06e2040c2444f858352059c47cc189026d1f3e03d88f886ef1f3c1bb4f7d8b3219ea7bac2e9243d12361b583710919226e19688e890970d2c1a8884b113524ce37e85f08fcf17342e7893325ce226a1b6c7e7082610341b647e79efa101c7ba436d86d60db41b783710fcd3df61b5836d06e23e142498f7a9eeb0db41b783711f32124c7c7448d8c6612323f3cf7d09263dd21f0c3e10fcd058e0cf814302c5428e34186f30d5937fe3318f309beb1bfc96b4cb785460d22162c64d0589308e3d18797196d1236084848c96070534181495d8a0e49d431e494f849e0b1416186db18452416326925a91cb02fc11c48858db61b4433c44c18ab6482225fc4cd0981125624a84be90d321a44728884909708c442548e986d60dbc20c80e111d124066fa8dfe91fb069484c46af8b7e1aba47acead04e63c62478c8f112ae1bec4ae48f18dea1bdc4a948e591ca256a476c6d109852396268894e90ef3ab472d826b1cd921a643484d709ba251a434c87b099e21da425c23325ce239422e88f111ca23a497388ed11fa1734425886911ea203485148f581521efc862809b07c24b92434c0a90dea1bbc48089050b3244245a6886900c2067497480c1223623d2478c8e525ce117a472d2e710962394581846100c223c447cc599169923c647c8901213e12ac478509f86da0dc482cc11b09412c0e237809910d1239647e884b11ca1bec82c88f891cb212c47e92ef25ce23b4054836d160623e497680c10e5e1ee422288e522e2427c4784b03815206940608b0300f62392977d2e711da1734054836b06da416447c81a501821ccc40685f1160615c41ee88e4a0b34b9c47685cd01524bb406084450e5e1ccc47287b9101a427c90a88f11202192c82c52ed833a11bc43452eb8c5a473a974c36f06e2349a973c5e525cd4b9647a92e510d14b9e1b6836f017610ba972c14f21814b8e7c38db9077e3dda35fc0bb0d7d4a3611982048b27164c946499b85c2266a6afcd5f0555352e0d4914899fb33f46a5503f835240fa970ce0b1d020a2c7b952dfa5be0a1c6ff52dfa5be37b41388dd8a5bf09bc1448e60a5bb10fc66f52db85924b662b4865723314b5e0d084d11aa14b5626e81a120f1385e2b4864b233133c620b8cf09bef37dc70b52d38c9a4582968c7010cf9083628e820ca59f038c7ec421584fe0852911c11f2585488691092231d1614dc744462b8c4618ac29952cd8da6128a965cb6309562d7a66dc53b0ab2336a964ce6f0cbe39ca963c15f1bd108562a48214a58b046c961c64b09451f4e0a187d2a30f068426883969aab195c6aa4e179c2e3a32623c559188d11a602483690e221c3c23491869a5f34bc8c352c18ada077c7ef81dca57f1094635445b88b608dc22c5293884a49c293fc08d0b62081292cd27f0f5146ee043842707f5462e293851f0b3533c667884250712003c00891bb0759445e39e80ec9e0f01241de8493252611b26fac275050e0a2c6fa4dff9bfe09cc1428f069bff38341368dfe987306c408c82dd187140e632692588fa7068426890290fa612fa48ad0390c790c668c58915063228a227dc4fb222d4af626c9078a273184413050b7893a0ec206cc03d01b1308e0c483068d8b0c4c85b814122710bbe36282ee863714ec1e28c22856f0adc8454177863605da5ffc201010a2ffa95dc62f0cf5239e47488e700493c360f08ea084970344125458f8b0e163c2994e179bee3c341398e16a57317042e28c12a56f146c1d752b58a4a14742cd524d8382493292dc5950e0e0b7c33e425184a20b0a90fc07b02713ba67218ee904163a2a8cbc71303a13f260c98185027531fe8cb8c7e87a710941e948199f92073a14ac35306aa0a5412c4771882e0f62376c493230d11c62a38819243d03ce37985bf24b603ca146c5fd08e105de30c86850dda08f41688177104e1aac3b8821705191dd639b80ea82ef1dd43be8176a567192c24f52b18c62189429952af85460a8409b52ad8ac20ea2303c6072081054e0ab8152a557046c0d48134905f20bc35552a98f36138a953c09913c54a9634a853307ea1322951c4f308662952950c6050c0e31b294fc1590d3a0c1a417c82f0f260d7a94ec76f0cd11ed63da927c82a7054c012529b85ce04e294cc69508f64a5c299447b88f6193c091529787e2130a265c15909951a5634a86990a654a562398bc8a52746d41c9528b8a8a4a2a948d27d02be1ecc3ed84e2a51f11cc5dd528d8e0e42ba1b1c3910e220d8a93ec4f509e249f2945c37b21264a262fe84f109e611aa943c4f109de4a1635084e0896713cc27784b324f21f0c3e65283a36a49e2940c7d10f510e4627a84f3072149fe3e884b2a4fb02041f24c1782be49e460b84e2a4f7057c271527989e213cc067846ca4ef0f943d187d681b30364012460180920e4a125c601049501b603687ae87d3167c1f452758e12419a7a9c1a71ea549ce311862b181134760468d1ca4e30174938526b867a1af22c1c58b0b0614ca02ac05503b937de935828b04ea37da938c56d075949be61483bb187949b632984a4a23b0bec88e526b9bbe09dc72a52698c22096a307c60f0c161ba2933c64f0dd2) (ReplayFast.packedGroup 6 0x85c10891331c5a1e443c787330f7e20247fd8ae90be21eac2558f8888ab113c0e181bf038248a4913830d0622226422a820f0426222c7da8fb91c7a43ec15788be8e6b051c227884308de08cc22f84611092070c0df807b112223fc39a8805059a41cc4604891837e22ca402c07b0e6a0b448ce88a48e6b113c03d884311d602a41d981bf03821cd40f885710956403c3d58e3104163ad239ac44f00f6069442188eb0df6100c1d981bf038207ac1bf83dd07162ba43e087b90e6a20147fd9151042e084472191651c59051e227823310b2113c472823308de070c47d81470f0a222c4a4830d21c22244267913112bd051e47d86ff0696069405488db24ba1e4404c873310fa3fec0a38939a1ca25220a3c06109de051c0be891f821e401a478c7851116215418690e109a2133c420913110b9239642182331269237e931833e91b31bcc93048cd81521632464c10d02d122860e181c11929224684b895088df11bc448474183461bf43a0489f8486465a44ec57517652266186888b112e219c18e88ce912f0c441948864912b068c3bc48919122113a449c6dd0d7522460e181bf0382419c28386d10daa08bc0c5830b068a327490c488f92060c7c467488d8622234a445c1c303820c0c182818b0dba4932444c1a3226d221e368906690f7026443748438176179492644578da6419a227c44f08ae08e44218899112214b4291801f002a110422983fd10c30e240704843911a113c44888f111be070c0df88ad226621843c690e10eee136426688a1112e0cf489890ab110e222c44a88cd095647644644457889e224422b809d1085115e43d8457113121ee227889111be223400f852d21c2136c26c84cd10c2228444b844307fa03fa227c88f10f621842278888911f227c447887b10c222340e0889d0dfa32ac3c7880911ca236442188930b9a483c2f883c7019235da46cc8e5086e210a44fc87b10c21124444c099108521ee43d891f11e2237c446833d110e23341ac87890efa11bc44c893911b2070c898888b11e20cf444388df037e12bc254889f112a40e485588891ffe225a49cc46f113221ec49c888f095212bc44a889f02064aac380862d215e192c0f791609273112411c487b90f6225c872893890f724e445085230a52070443d84cf1132112c8ae8445113a227c447859b0b7e15d4778487b9142223446f891f218616fc44e844b10f524e643088a111e20d143c28897111a237c26b80991086247c86185bf046e2272496c4350471247e44681a7033e226423788609233112c11c490b8b9a069c91448f191be23a60e0921891bf2234188832b0646222c4508881110d2366223888e91ab3db473e82751e01058e26b8162919b22340df82d5059e232644f90391111231608682a4917b135c85148b385d216640f848ad89b6438244dc6ef0b7e1aaa177c23d05de0ad2357c6ef0d5d1e160ac87849103070c0e083390bb121ee87088988bbf177c11748738df216323e2c1ad02d1092626082490eb51616011862d0db616143e2486d9762292c26b8ba490d341bc42fd2d92199212e2ac853d0af920b656d88311581209e37991ab06b51fd61938a5e8fcf1374418458380461a5c34d85828f9f06840cf819d13751e160e181c10d3a0c2a3c0c473258903660118191016a02e409d80d9026d1d0660a87788dc715141bd46ad88321172322c7070b2a19da320c1ed0f4914be6bb8d668a431c1c11c44958c9a0b22246c02f2381018e024806288cf33bc209840d1f05101620290ca88ab084c9184371871e119c810436f8f8645fa1b6c33b0e0644021b5cedb04ea3bba1aec1dd03e10a3e0a290908047427c1b583711f1e0db41ae927510f6121c244848d25d6185c07388b312b60ccc0118869128e0a3c3a2882d214623a2147c16311d1008e1b6835d24ea11544a992eb12b63e3c43d848d11660ccc1b8836b0912039c24386170a5e008c1b784cb0986236412f907b119208f465387810ee60a3c1668595208911561b6835d24ea4bac4ad848d1166212c7c7887b0f0a13cc297802306de0dc43f386ef08aa132c26188d904be1a0483d88c90c8a1fd222ac36d06ba49d4975895b0dde1f9c7c7887b091a22cc199837106d6121c30b884b0f0a13cc434894702861a0c821882d104e1e1c24a87f086bb0d741b58371021212221aec36d06ba2574459435d8f0a1154320836d1f1e0dac1b8848712ba185c43d890b00f62d342b8859711e223a40cf832505aa4a741ae445586da25744ab436d8f0a3e3c297852106d60dc4255836d1102121c24480e7021205b431e92e912960cbc0a18df511d10db63c284a91f1e0db43e7886c86db0db444d88e9064a4bac24688bc86db1e14254836b06e20db497584870912185c07386ad12320db41b8836b090e185c24480e70d5a13440a186e30e861f8497581a12052258422a885f088e026c49646ad89a20684378902286db473c1b686ff11d10db6246862d0f0a12a41b5837109120db435684dd0f9e24621b6c78506d60dbc20c836d123d1ab6073861706de0dc426590c10986323c09f868120f61b8c3a087450efa20b435688bd11be43fc46647859f1e0dac1b7837110e6121c244861701ce0424456895d127a06844a0862d128613743788333204624e426588d5191e1e1483d823d118925067c7887312ba)))) (q (q (q (ReplayFast.packedGroup 6 0x28c10e801b0a4614a40e0801504721d942288389075a038448388d11d32082c698491d8146087429181c1002a249c11c876508a217dc1c48ef11dd2104c468c0a30042006c00f801511ce246c427892b11b21e24430d0130422443a3b2c52d003e0ff405580a30042006c00a833b01fe2184473891b11a21d9448e4861802a148c2288860924f028c10e8918922732e4423490f8eb204d2484c05b18b923c637d90b891d318b4380830291cb22440b448dd84be01622b3c5cd0b8248a2003c1cb0ace158c00348cb9d0609dc72948c581720092461c32921c122fe239915b2259193e24f8c770c9e097245ec05f004916067fc8181225915fe2c085090afd22ce01580668acb1594929462b83c608ba011c0230c55163e011858e913f008c958489980464a6244bc02325491a56011869482a7008c0a94891804644aa447c0231301191e0118646911b008c939488b8046350a441c02318e1210e0118c08907f008c8b9483b8046457a07ac02301e9206e011912e8bc7008c2f147ed80462c1a2ebc0230bad15ae011856a8f57008c812479b8046402a3acc0231f851cd60118fc4804b008c0124533804614ca38ec0231fa616bc9584713881a104c76546d79fa20d0a357c6af1226243425589088d5f1abc25784a9127d1abe4aa84ad12751a1e10b86868d1308447164687837e0704342c20b1d7113a6325904e88f718cc154424d8a3e0932237c32d1179115618f86ae87c3134c1f0444f8b9e24ca221c30d25bd0e3e02e92c0860b149c23d43038d221ad211fc53d184d0446088823e816f02dc82f42f18ad242da128c53d069d01b608b806c823b047412842ef8dfe2e0a16cc3c919e10a5606b8294854f008c10e80a320f90936293890e839b0efc36b40aba24a02ac28381cc848f44cc80a8226815702ac47481c3038207342ec80a303ea219419488ce83ef028c0b9c21d047102ae0e181c1039a176405582d9119d02ae05581c1063a4862055c24d10f202ac188886681570a9c0e080a303ee21f40df8eb70b9e20ec0f488671b1e44cc0b980470f121a243438247202602ac11242a7838239040e18ed9039a3b7413388630c720a9a123c1c11c82070c76c81bf1d6e06d40f581e91dc6363c2ac853d005a1d243f6871d0eb2091c89441f7838607040e685d90146219c44b91330f12404c88781f6849b093416cc1c3038207342ec88972431093643380991091087e11b892683ef110c43841cd91d207340e181c106560cd44478b0310cd07360e181c112060734188832911ba2c0c44141cd839a0b8c05185310386148c0e088bb03ee23740fa8ed91c8208f413a88cb1dce0b1431e41f7839a0b3448180a303860704181814d1106067c1ac87890f0a253427882ef11960c1434082d910ba0d4417489630df2190c3f885cf046e257a0e6c0a31206070c0e082f103ea23743c2830305de05344a6813f1196220c278819f039a22ec167821f0f220d620e6c1c301460bc40fa81f7054e18cc0e182a7054a2374241826305de232c48180a3036a06fc4b182d3090a3bd47318ebf1e4a3c840e6854904990bc60e181bf03823adc76c8edd055e41cc46542d98146240c0e180a7071e237418881f5089e232c16289630df249743c490130efa089436382f10282220c22a82d91189115605181c112060e3c46e831103ea113c46582c51c82070c76c85310a4618f445d82751dcd113e05181c112060e3c46e831103ea070c76c81bf1d6e0abc11e8edd05c622ea1c7c1c303820c0c0a6809911050ac634086830d0a46e210fc0a306a2070c0df81c1059e3bd475f8edd0562087c0be42b38f12404c3c88351014e068c40d82b302f90b160e181bf05be0b12177c1c3037e070418283030db63e72051c46f014623dc2278233089e08c423780a312a21bf4227884312621734177883f038606d40df81c110ae068c9149243248a025c04c8093042e08442df922b0f2221e47168e3d12b21ccc3df9131067a3fec57488d71162011c3d5838f113d0bbe051846f089e0c3444588d7062223da051c44f0462028a034c11b00d1073e316867a82f737ac1348e5e82f3125c429414786fe1062051c735034e0d2c0a386fb089e210c237823308c20ecc22f81c1014621442e68179108e0c44870913324521e243c785bf0b76202442e85f102f621540e7922b23ae0cfa0e7c4030382056c07f84171c8613a43cd837482f715c4277868b0fe218fc32e89ad10b505e622781c311e1028e22788430386115444690e1112216fc49b80a30f0a44c449784d110e1028e22788430b7e24dc44691330f1e20243c4877d0f221ccc3c68777034e1bec46981cf014605e40bd924d0b921b5436e8a810be21aec2b8807b089e210c46981bf03e20b3415088ab067e3edc17788c2839f113c421883d038606d40df81c10182026404980972456085c10888711c5a38f419e8047115608f41218713039d22462278455111a44cc3c788090f1620543c4877d0f221ccc42181a7003606fc29481c12452172404c822f10e217b4051818b03063ed42b880c102d201840f8829f115622444698341113224bc07f84f9082e11cc7f2489980c23ffc7db88c29123070c0e0878524c624bc8a38936911b210c186888b111911561d98454900b18e493544558b9a069c37d81bf0382025c22a85bb0432) (ReplayFast.packedGroup 6 0x452206ec18701b9207e0c3881e8f57061c3d54845830e3f4a420c1871ff920f60c38fce8f77061c7e640d3830e034a374c1870dd106660c381988f0b06a463281368e3b061c2d5871c85db29dc176477fa4fe42ea1bdc53b06f51da656d84ab15ad1d9e2ad87ea8ecb0024074466582864b5a327c02d0cc9174e0169153203614160168cbc872b007410341958776193a0c3c505032a061c61785d307291d8e12887218ea61cf40af80ec8d9f033413480ee8d17072c0f8407f8f461f0c03f401b803613742678a128c9f124c14691b522fd174e2828195030e07b409d45238a9209fc29145d18a92099c291452989da2ea2146c4931fe1002e1f4800b051914160f585048a473c7486f8cd28a0b0e540738195030e07a409a44bda22e1d4a24cc97912e6133c4ba449799a6152486f8f1c88f7173437d90a7201a17ba123c5d5048d0f868fb8a34871b277426789d486eb08cc5024351890a1ad2176c2cb14be133c52b42cb89a213745e742c580362c02158c62d20e1092616482cb05b6097a122d1f5051647c20fbc20b1de507d6084929a817302d405c881a837f098412e829321e505ce327811f094104fe32f83c106ea1e743cc88030e2a3f2a07fc1590d3a43cc183927f02e2132a00dca1509ae2be2006c0ff02e6211400d885d01560cf442080a3001a0874050892d109d03fe00d8173001a03fc45d88a5027e1bf437f88b5087e22c209fc0ab061a49143c4877d027e0264431413f814602ac19d88a3228622bc45c809d115103fe05180a7001a02ac18680ff11020cf43b2809910ca07d40df92450f12404c3be822522861b1c43a90ef027e286404e886e837f02ac19e86fd0df221f443f82e50b2a4aea0bcc70b20cd03fe00d800d03ee10d404e892a80430b943d2401b801a006c21d81f680370034010801b003e005412280ff03ee10fc2fb81bf11ce241c4918179095e24a20dfc0ab061a06fc47b82b10b8a069495e41bf81560c3412481be81ff02ac18680a3109e03fc42c85cf205e21543c2891281ff213c00680ab061a10fc42b84d901fd0ace2ca867a84931364870424583ee10d40064243851637ca110c64b0cf106d61088eb282e707dc0068173087e06d442b885b095e10ec42641b58156003413181f702e610fc18680a3014e06d40d2822121c244cc3c8873301820184055843508761abc08d9007067e1e1404c8875099a21ba110c00d11fe10ec25788e2836b10fc21a81be82e707dc0068595087e10d421d8173036a06fe04e8922836b0054010801b003e05e404e88e682f3069405180a701560c340df91330f221ccc060806105d207c20b9c0150a460e24055830d038221244268857109e4384774840f07823bc20a2c1a9217e040c47c4093833a1d1a041c47309410036051800d0bd205ca006c0a30106029c006852907c202ac1868093034a02644388867013a44cc43787910e661efc06090dd088e0ef44354083810600341f0884110ae211c3c2885509a202ac18680ffa1c22122041c083001a0f84055830d014621044288857034205040fa923d221e0f7c3b387630f7e32c43bf90dd21de1a0434588550932130c2398852810700341f080830127026443c4083801a020c04c8870810702ac18680a303ea443c04c90132152219a006c52907c202ac18680a3001a214442b884909ea175437f913321c21e443c487bf222643741ef808310ba133c42a814f0f0a1314423847302f24442041c0ab01460cec07f884722762152006c0ab01460924159800d12b224c419d88d703ea48f488783df0ec603fc3bf91431289003605180a701560c340da91330f221e2439990130efa1414014800d107a24dc19e833b1156234c89d809d03ea024c497891b044a088407f86c70ba6174402382ed082e17dc121824524424082006c0a301560c3489987910e661414014878920261efc87085d52226437488790950816020400684bb0ed100361de804906ce0184055830d22661e4c3c486ff034a13bc05180a706a206d436784971fe21eb43d3800d0f62020c0a2891f0e410ace055830d014623ac481833b119e07d491e910f07be1d8c07f877f228223ca124c2b304920e3416288c0871b02ac186913321c21e443c484d9099e1efc80987bb0146444c86e910f212a020c3db872309810926055830d014623dc49886f3248a1e443c487330f7e404c28290dd212a00a40df81c3118e355449d838d04910ace055830d01460d4423d88f712621bcc27a85d5248a1e443c4878b0f7e404c40a9113221e218446b88a10f0a1a044a282110fe2446425e82b290c307d4051447b814602ac186847b226643843c8878909b2133c39987bf2026141401487690f7743944974769a226437488783bd01061edc3968cd888f70694055830d014623ac23d88cf0f0a23cc8ac8cd110c21f7a23dc76908f623fa3b4c0a30baa0ac437884ef06a2190c3678769242d11ee175869f0156070c1a0810d05ca11ea162c1c3037e355416288ef095623fa294c3e10a5221f447d8951126a1eec4af80ab061a438426789388f7702ac18680a3067623ec46d913303ea44d2294c09910b10f860fb85070a521eec05583450f0a112c1f047bb8a52112c04e887a8ecb026443343e18146213c420885110ba21543dd83e08a53028c10e8919123a14b400f83fd0ae2)) (q (ReplayFast.packedGroup 6 0x168a460c3c11181092608c824881b3060c06c48db88a24b72032c3bf00c922c61918a068d33064c5c142cb89b60b2a315c5e50c550936295824c8a2f1a6445844fd8c1213f2178c15711b502de08b80b680b7016c17840078396001a234c51708d103ce19580f29c3f06a49274e05850a0a1c7024e15a1e64682617c237001a30ba700d2cb16cd2c66042808910912b2614382711cb52b1616182c90386195225fca8715722b2456584bf158904ce09982cf16312c2e16a82d116151eae1de8f2e80471eac011917a9beb037c0cc4d598822104c6ac45a7803a05542d34b3f95a62e3c59f8b9102ee2c4a6d7cdaf149d37ce39a84a2985f175c6174daf945629440bb8a1e9b4b104c2038dc881bb122406e84f695bf282c560832d15bd1aa637886a891cf192c96840c7818e239a27dc4fb0dd1363e38186ba9aef0aa419c826087f7022c1fd41ab869206ac1a048b585ce22d2082c6f906b503f608280fc9acf36bc1dd8daa9aab097446fc8df0691001e0288006904f1a0c4134d538aca2bca467c1030a0121b643688cf14a213445d54903831a240a107c20f1c9135466428a090656286a18ec31d141128b618883291459281e1888329140d1fce770820b1cf915de29d87f30aed352e11a87d4983f0d241a282c7849e0b1a323cb870c8e2e3a42ac85524da14ca5c5c6530add047e08f8c1e8c8f12ac5c545198c8e14626a4c35303313516316806a9a87016c08d83b08d0b1a1471c4d318a4a0ec2032c53d005a019268dc29b0839344690c820f04263932678c217043239da518ca312431329e3ac802501a604da520c5af040528c66538a3114520c7c5204c738422085c6394cef9af6085c6d24cd3842e3cda666c1c10252034c020819900be02240124cc58422392a65ecedf042238fa5ffc203040214745ff4c5d8a56147c62e4cb997162e4452184dd19572e2c8708b4e8633329c18c4a3186220cac5184ca786520cd418e8b3c993b080c1008525236d2d0e5a18b5d063e2cda64ac7030d6d2d0e1958311168513062d0875709813216191832f06622902641c49b091131c60448d1a98bb47141c44c35803a0802617c5b30a65307e23b84a08a9315142a490a51d6530562a586b110a1302618586970d35289e16a82cf144d287651f8a0905a22872548c2d315212ffe008838894e7093c1a245a38b4613742678a72979f1b8436a8678958f4b3c7ef484186a61ba44208ac681fb03f4012476d8eda45fa5c6c6db1719256e4ad8858976b0a8431e4ba189ba3dfa584c5af16112e362d986549707036c4644b4d8d3a3512586c18707612c2617d8202960f2d74560861916b52c0e04c8a1695e7061c1d749618caa1ba213bce731ca209dc6ed42db9ce2258470142c785b60b1a0b9c17102e52b5e17180f6958f1a5c29944fb89f6194c2994a8d89ba283248dc91b16f929de53b8e8507763a2253bc3c1076a3a5252bcba100cd1a6e34d85329433385470f49ad8aca0eb232ac6550ca214ca4d0c21d01460d5c0fc82f90eb206620a9c1530991260629582608b5b16b4374496385420d224b0c2731df9257e33686710dd118463088fbc92bb0be419f495b85f20662099cb0905a22d6a07bc183032203dc099449d80b612724a8c9510cce198c7b841678352059a4acc9591eae0eec7a84959876a0f047af49579d0e34446de83b71b812556050809d12d5254e04c8a3292a33cb432f8f28929b09f40b6494b8e021ada4a4c18b030605aa49dc949127628ca4a4c32b06522942284c7250a1233124a3c27f206925162ac8ec292873cb41458e00928318a415548c1990a197c46087988f57191c3d5493f885e117a49ec8b31bd524ee19a8b5c927339fc1e28d7c926f011c2ac8c82926b0a0c741493391220662497c0d7004924ae3cd86b492532bb450a8afd0b9a2eca493c63318691c7638e889e923f26844e682d31361247623f84a092370b44586491985a605b2489c3491aa60aa2484c153098d241e34a84c292071b7c26441e58a8e0792480cb5705a62c5247fc735094123ee2fe917891ef4a0425848f38fa212c2091c64b024523be3b4816c91af022c04388489193184412e47ef868223241a2458391ae085c1058eea880316b4200451986a6160c37440f1819e057c018807f0e6e03c2005c53f0b3e0d9c25c85fd0fde14643d8871b00151da63b484af095a2bca475c15307e6023a473c0c30331238e736815f1bb5236e1f984c491af3a5c1088e4491a739241088eaa91a3105c44148cf89ba133c52448cb82aa054401248c789522b1a460c7150afd127624e8a8c91770d5408c8198908f0b8496941ab8356211a07bc0f7020a0a9a45cc9011196377245ac1090c660aaa458c473252d22be1798ff2915744b4454c6d31ff122960d888a3823604da450c5491e392206153822e90ff08a493f487d884a41fa43dc049077e22ca43cc5391f8d21d667b8275199921c604481988b2b18cc2ca82e50cf521ae6a48b8d0b8a2ed2433c2e9027121961fe83fb0b5a131a431c64b0cf921861e884a4830f061c4844565830e159242ec18724d1216e0c38d4a90b3061c5ff4857830e44e242ac18724cd214e0c38c1e90a3061c928460f830e183a427c18724c921360c3925480ab061c02a4849830e3f722afc1870abd19fe0c3867e8c23061c3084847830e) (ReplayFast.packedGroup 6 0x146260ac6b31829302e771839494eb302c53d8a83099e29d2702c2891a2a0162107ce05041e1fca514c099142922c619788b1062e28a284ecd070322451284bc1d5110142460ef8f0304713d5e77186e8967b0c8c18b83311679302e7ab84dd09a2302a765c25d1d96096a847c32f064628f282bc0a1013a25d209fc539027d0e561ca86e88d731c1435c4b0da07a0f748358b0c81bf097412d80df20ad420e0ea8238863b22c418e8ab89c1b02744b3485b9916345408c885a9c0b084c3f9494383aa3a8249ace7d05023db2144c2891c1a250c49a8ddc928709f413d8dec8513250c7028e730512376a83ec07500e200927eec6d31fb9419603d90b4a0c729ec26a8c04a0bf117c1e7842ea05f322c8175031834a40c27d9cfb31e4d416e26d904d899a29d2706c27f04f20a04706504382e2122a81acf490cbe3d12817c059063225440b64d439a8604ea814c0db04b1402e8ef900a8037006c57b4e259c4a2b8a812cae509562b82712c4cd09b6284a47ac8f51c4924fe49f84629d3700341e48e9b08bd408e05c842e927f0f2449f501b857a0bdc374500d86a60962306c5690c193c2670982731e112f5e2438bd708f9402e5ea84d5180d3ffe042805780ae02f25ebd1ff091d2ac65eb8bd08e732ac401240678e72019a7b8c9f91ee2265a7abcf5718213dc64fd89a502ee26ba6b6c65f1b152b0e01780391ad912fe25f8ac295772aec560831314153d6e8378fd9234536ce6d98f7106363d6a7fec42b07b93fc61a983189fcb39fc7efc65f1d053c663ae817109113a6e21788c5816a2312187c30f14552e2e1d28b8a987f31fc1e183c1187d3a3e7ee84a290eb21d463e4cf58cbe33d272cce590ef135e608d84a309f71b4c36d86e109f52b267de825d022a04d246acac911a909c66c582711af1396684e85ec9c6b38d472c8e9f1d1e065474d4ac995923ab41368f189fbb1b6c37086e509f535266a4825c9d6b39f40af8ddc99733ad465c4fd38206418a42bc411082a36f21cac5af05fe0e5442b4fcf805e011c8e0490192022eba588cb1117093f3608190649f9712bc87091e0969f3f2c56d4b39969e2e3c16a8ad2945b28b459c8a349f972ebc16a8b568af7011c2ac857a9f07287c1698a4e92af3e0c4ab4fc793ae026452c4f7f9efe276a5bfcfc716fe0cd451e4fc786560ca453e4fc5a1c23a1a7e1c2cf16413e667cc8b209567246c0b68acb05a62aca7dbcbd3095a2f02593cb27059e2dca597c18703320214012491b92360b3c16a8b2e96272c4c5a782d3171d2ac63ac805e8cab1954866413382662ac27cecb6716162b0a438c08510e12ac6558816c81ef03dc1174f99859e2d9a558cab105a62b027c7c0d710a525564aa904c9f07105420992e299cf0ea41d5852519cd3dfe04c8a5c9edf18e47f4495392a626c233bc2b10ced25162ab89448d4b08cc93f46a38d463d3c3528f46905f1bcc4174db9882636e256fd201241625a2193c32715bd3a36746841108263d1a77fceff1eb210547aa4f5789ae301279bc5f703e135de6bb82aa8af7416c2bd4f338c4e18d4299440f881e39b2746cf37082a3cca6d0ce5504d63a326cfcd9f050209ac6bc4d9f9b36099c6c54a2f9dee399413a8f388f5736843d58d9e917b023c44188bc864328bc1904f4d8cc6143a1a3c1b10a0e0d1a635d27118d5181e06d825c8be7046c27d85f30dc2181c91c442988523d326dac3c71b693d3625a83dc868f042408389a1068d350e6a183dc9e7b0104445449d893a10ba1b5c20b06d53cd62b0842e9e5f0d241834f298306423a78ec56115e53c4e28d83889d4b0a648e34e479c8e084475241fd83fa08ba671c5e50d7e02ec9254c6b9d420ea4635856905911e7e68b8ce30eb602743cf4f038bca02ec1174e87939202645254e4f83f63a1a25ac6e90aca19621bbc377096906d60da8e4e9ddf3bbc59d82131ce13bee06d826091e71e7432f88f29ddf086459d47398e7203b2775d151201a2ba2773cf4f1ce20a2c13a8e031a2a3bf2771c22d23b53b863c788091db13b7e26b89ee9dbb17dc8274edba00243c40794da187860ed46d0489b8662226c5fd4ed98b7e17b244dc6c711353b2e06f83089287250c7314e5b81b6097a59dce63042e3caa199d16302e24a7a190ce5b16760c845c24327864e2d741998a329d873eec88545ada2c616b275fd21b1edd3ade74482171f153ad65c88b4f065a290a193c327064a294274ccb5d16ae133c5aa4e979bde09cc75e4e87854e177a742c5471f5934469158d109cbf0bec1a047f58fea2b0c506832d15d522e610b8fac8ad7036c2b54443888622e23fac7f516d20ccc51a47f5864a1fd272dca2f147d393636a822e971b1b845c64df58a36420a06dc0db1be938467a682751df5286667e827f143210342098e109c9316a41fc4e45a3e618246a4c0df01b6352412d45ad98da0d0a2d4c5a90b59215619a832915a117ce2f988549c87390c79a83b51e79390e1dd83c11e5d390626d8a509c7f1b1c87a4e3d830610ba4b0c35512c1082617e820904c129ce1558a73055118be31786bc8ceb1b6c36886749c1338246644e2d88b210bc68e929f1991387637086dd0c2a210a704d29f239911e623c89069bf72f6c5b3832d14b92e0e5c1828504da37ea5c1cf0304e63822503ce9f1e2609cc70e45a389fe))) (q (q (ReplayFast.packedGroup 6 0x12c11b892504620d248768a3b0a36147c1d7860711be49fc22c8a81085d28ee1a4833f0d2606bc09a8115219e40f445d906b00960e24008848b02e2237c102880f23a124960648867035e04d408b810f219e40f445d906b059a012c11b844d06920cfc0f582310d26122c0b8830b24fe42ec7d78437075623bc8548c2924de027c5d389210a51018e69f80631879209e1a4833f0d2601aa104c19901b6082228cc607204e3b2a178c51907c1044608d86af06420bc43ac404b890a012c06481388097121408882e90095107e6b383c7077a3d7a025c2e3009612142a7841d0c7a08343028077207a08c41a48307040628c2190c86d14ea2e8c2568bfd083e2fc2025c4850096044603b8e1e80970c840d790ed0c4e18e4316804b059a121411b8111231e01dc83581351592043c0f58231104e23bc1f08e21211e050c21b88f10b8232ac2ba8bd2904f01dc11881af026a043c835823711de0f848478519028610dc2e78575104d173e5d2864709aa292a0a1c92116fa301453d8aaf17da46b40a185ce92432dec2ba8ba514962a7c5ab8b97028646342e7c19f23f1146628c85cf095a2df453d84ed155d173e5258a9f09da2d5a28ccb7114d22ab4276c5cf17650f865d68bf9095a3032190c04b08fe12142a786911fa2130c81e8417232104460d790ed0c5a012c2428110813f027c190411180ee0b3408881af20d620c48f191e116b504460d7906b02220c8619084ed09a24792190cba909522fd215acb77147d04460d7906b013f12ac2578a4709a22e6a03cc5130956240a025c48500f240f485f804b090a06bc03c903d070611fc04f900522c6131408882a10156243c0468a308223153c724409f88a6012c190837f046e0b2c04f82a1229e2dfc7b5409f80960dfc190848508a60b2c03c90cf035e40f445d8135022a13f411b851914762b92025c321090a01e40d7903d07060dfc23f862d0c723f4487690bf00f2433c0d7903d117604d408a84fd021e41ac1668617046e0f8451d8ae517a22d8c5e98b1f124629645e0892512422f24478834b0df2067c8c685bb0b6a190c48784f302861e343c8807d0eee20740be809f0222012c15a4a3b9476028450a4a3b848217044784241814229e2025d1550cd209042ac804b204123c67558e2304e63c5a1f0c23707c22dec413d06317a50f860d78079026a043c867903d117641ac1f08ae516c62c7c52c8bc11792067c8c681430f1a1e443bb91d9168a418493189a1087a2a9c6588bbc87c308dc2b3908f07c2028451d43e187c228f42e090d7087a298a1f0c43d07c1159e80584d515f10f8626a8b7517ce067c2b34321890a01e481e90bf07c223c4242837f08fe209c8b182e909fe01e486781af207a04d46088a8505420c84558cf6b042e39f2413c3e111e212141bf82e909fe0b2c03c90cf035e40f409a906b059a185c54282a115622d9c5e68bdb1bf6209a558c4ff05962ac427f82cb046e4ae4711815d1ed52a160d788bb022a13f40b68519990a0d2428c43e1890a01e481e90bf07c1240e27f890287c323c431c862d02da121403c903d08fe3f440d7906b06fe0b341f08a8516ce29741928f52950b20c427f80a11ec90f8627f850d07c22a148264e4985d218f2481d05b0a1923c61718e4906fe13fc2428079207a196c2a7863d200a06bc85f84ab20d60b3447889029c93196c27f848500f206bc81e906b06fe0b3423f86391fa2240c25590bf11e323c46f980a1142123c6255851309561bdc32d8e4911e202843f4920d16bd392627f8ab190623d92289c58b0a2629522c5c4db099a299a1f0d0bf09fe0f8426d858a9207196c27f81af207a41ac11b8ab1095642fc0508a6a8fe7123c08187f30e060b8c420c6bd067e1a4c35a47f38fe6233c24747f3891e0b8c228843b088e040c07c8841052a17e42fa8f8f1192409415e82cb1c921ba407082ff0fea1fca420c48f026203e409781290206111c22882e30bd20034243859707ba17e42fa82330aa2240c239906d09360b2c42083191ea9240e2f4890308fa0b2c3078ff11ea9240e94f890320a628c2481c903215f21646884f559eaa3db46d688c11ed142ae11589a0a04b3fdc15e929e9be740940b64ba194de133c5334b7997422de21f8c3f10a6536de6de840d1b6d354600e84771be505ce63b817290ab21546a8500d865643d2464d00d1191219643284c49ecb28fc51e84ab14713ce604c8a829def40dc794808e9b9f3ce413a8ef69b2f3d940b64d859b0a373c13a8d96a15334fc6148c3d236223d25efc4ef09e613d45ef4c11a20a30445ed50a580e2243a851c4dd09b627724bcc97512da13644bc509f800e0772805ce2514293ece072817f026d29963338a649c0f15b41ee42ed99e60b2e16582ed14b229f42698a70871b0e344f78fb313ad0e36703838c9f67134c4fd4c11a20a2a0c26d8c109ecb265c25589929e03136426f8a14832b3c047b28f5d1ed206547624e0789b213344fa4b199632206a49ace7d1e02099c793427d9f6624d413e82791d5928ee8f68a788b1728f42668a3a8a33381c73e82731e0110262c58518801710240054ee39fba43625c5d13d05110b2e165900a8413022410445e18bc22e2a0fec6f324bd02ce05981fc8c5702ec315492f838624ba10fc21f00190dc61b48370999b04c466645198e0e) (ReplayFast.packedGroup 6 0x405f833f06a61eec357815081bb03747c584111f4d037620a84131f0d010e171835d035e04d408c8115235241ac000823103d60dac021843d161a149410180ff09ed010e1b581af026a07ac0ef823105d20d740218119022a40f486791a920d6000411b80dd21da14662e791e910d613f67408f591b62174c76340dd81ba13dc38680ff205229048d784fc81bb49fc06e44fd9aa638b206ed0a101b90dae688835d85c606bc09a8119207a433c8d4906b00020d2419f84890d2605c446f823124fe132406e404385c600040d78043207a04d408a811906ba02ac487836b011a10621b5c90f026a045c08a90cf20d623ac27b435d891e13f420c88df046249fa18dc41919ba03140cc4151831a062c19f895b02a2055403b8045004901de77484eb063614ba025c8b1063900060d78001009603240818c650275012e064804a80ab45dc66f86532081012e00081af027601dc09c84810212012c1ea837f0792114c02a4065a2c61b5a02ac67b0272046408d81930312043c0d7823103e201542938d1500ca1af4702816d10aa2542032c67b046e0cfc46f916303e601940b68567206a199c46340658cf6019448d8d9f00f221dc1b5874f038a14f4111c6671f1101960f881cb0cf63b9c1ae80651c2239ba032c07900ca17042f58bd3154e2c7c32e822286bb40d47a28d8506d6073438c4077800201dc28c8ff500da1ebc28d854d023208c41ae4519800204e21dfc4eb0a5e0efc2c143878a4e147c2cd835c84fb3c74120d06f03e101de000804b035e08dc21b844d082e01b43d78139206e40441d581190212120411884c500ee221433d806b0ae20d242e7807d80fa090428c90e123d612a400d407d84fa21b403e811116f212a41678b2509a2288a088c111059e48ea088cb31144a135c595407d9b3a0ef47914077a022105c81b8139090213140848119021e0eac7948fc9070e1abc4778ca70e4e01f403b827d0d7a044203bc8ef061a0d247528b0920e2185441581331dce234c5cf809f0b6a01da469cbad02860bc2415c8d305e2027c7e545bb86560ca4541437185e626046c840779062368c79d8f471e923be47a08b5511c22d445ac8b53005201242dd85ff06e1000603b908500010c8629c8a8485f30734757853f1d61073629e85390a6e3aca0cacd991b1209d46e940639436136c580400180c6041c07c8001015620ec08481af032a0a543dd8321079204c4094918f03be43f48f78155125d0656000806306420dfc084848101f2041c0258453026204a41ea83c905f202ac0d781df23de00940e68567032a1af442a42f9826204a446a80ab035e077c8f78025039a1af416541cd90561b7c484400180c60c84229837f07660424240804b035e02fc19f9163018a0f541e480010ace0cfc1a987bb05f204c4463852f00520732000c109018a0cfc1a981af0f760be409880bf09d614bc2c180010e4a1c443768e47168a07148d845679c4a159c57142f586a6070c17a883b1079044e58a81131739234e1dd83c70c42365413a8dc2918f3aa410b8fa68e9f3aa47d482751e2914664638ac086d73c3c74982751f250c860318107021204a40d7918f04620dac190844d1ff20e2436886d90a3a147c28c916b215d0c86031810905d208c4025810706d61af42e781df03d6463c0628481026204a40d78321208241648b386db05b22b2426185291ed23db46d68ec51cfa3dac46a853f078e193a2e7cc8510a914a64368a751d7e0f1c32f84431ba50c8635e8529031a1b7c7f88cf3098e0c82294c6bd046e1c340d787bb0a5210dc1c4851d19aa3442294c1291a222164180884d19990dae11881eb05d2018c8c780c5021212040988129059a012c0d782370a020cfc876907106a6458c82087bb12b64774294843711de13ac297836b078e027c2e7452989d614bc1e388ef06d6027c2948ba7162a2e74089892086d70dac469424195162b2c57e84ed142907264948aca80cb09045e8406380c606bc064906b009602fc171886703d601941d983c908a607243a788d186460cbc7b2474f9f5e4b8490d821719e235f48d88e828887085c7ef41c99f5e05b43a784430392086475744438432084c51d4065835e032409a823103d6219c17190cf00c640f445d906b009608dc221844d0d7a10dc477870d00c9110e867903d117634445ff844318ba2b22221c44320c205b442a874f9d7e197c7ef8729842e3dca032c0650885018e17180628e4f0e1c46844eb9de213ac6624621878e0eec6c044eb842e3bc20e6c583245e160c8d881b4839307243a9872b0002085c6e840659592414434c4063924a0dfc1d981af019204d408a906b009602fc7ba81eb04620d2419f869f21da0bac55691c724fe3ebc1e4806300ca073400087270e9e07247588eaf1bd2397429f8810839b371c6f941c9839248747424065891605b47d790bb08fa17ec0328d6d1476000429b87291006188475684151be5019629e87d50ea61d443958803000218846cd8cc71ae9018e7d78d3f185230f403191b1039a1ca439684930fb62d1485d88f508fa01e42fd80651bda3acc20a815f09d501962ab8365036e071c032874b0b6a3c7c6638e2a968b3e9410b8ea6955b032486781af207a22ec025904311bd2a1632f861c9477197c7594925835e032409a8117219e40f445d906b2352)) (q (ReplayFast.packedGroup 6 0x458c80c4549846e1fca29acff90e161172296c05520b114a60f681388a331204289c59707b914060f18f3689ef31ac63b425b84b2096c00e8d3a89db334c73244d3a23a3d5a227d211089d12fe31c8302894f1b544494241a302090222cc13903623cf2229c4730b023fe436d8fc0889b1ba415e885c88932734221c099149d02f602780bc88530e9425243f987860fe2200ca5106d6290a033c02b00cd0fe61da8dbe85e318841788d8687c3101c76643a783e634421aec04106b90e1e2d7820486d7137c2698a4886bb15341c44325a56e0e2218ec5bb170a0cd451f42b98572352218dc4eb078e14ba15dc2bb01120662187c16f0b9d0c065de910f154d0bf63bf8b4c85eb0ef47ca42f1877a3a52176cbed221e2aba148c90320c509f620c830308021ad2138c49b0ad2182c32c40f581ea04da122c6930d7108262b283ae83bb0f0c1e08d8680f32aec03c8325061d07266d28db6835f02041f44151976e2d741698b1a827b091478f8eb304e638aa089c549027903fe35e85ce818708646be40b18a5e3ba41e284ea8113022417e8d3b1cb502be7ee84a680030324842800080fb0e9c63b4079a3f628ca036c27104da0a1c6cd406386460cbc519405980b23c04031405995d62a345724043859e0b54599402392322ad2000c043004602ac0008191015e02c440d80c320e9000606480430272042401181af206e22ec7e49011000208dc118805909061d74036843d08a6112417685710b12166403c820d210e1c342f3884e80f33f44830807900fa12fc18e90e1039101f6025893480f301e45598eee80db010c09c81af206e22ec02c875d0462008c03681091f924044000823704fa01f40a886250c6249d4055811301fe10620a8c3871bea077203ec1af008604e402c8fc9206e404413e88bb0eba08c401180ab046e43b431a862700fa044e22c8843041101f601181131a2101660218231004604e408481af0276045481b88bb1f924044000823700fa10f422984491efa1af4386815100b205b46f982f101ff49fc688407d808608c409c8109004606bc81b88bb00da08dc07f829124ea010c09c810901fe08dc0d78001004601b48089037117602ac1188291110a252c18c90fd0cf63f2478e8571179e206c03e82099c5a344203ec20900f90a4635e8387205e4ad41018d1081ff010c0118139021206bc81b88bb000203fc4428307041f05c424340ff808604e40848231035e40dc45d802301fe01b411b820f060e1a5c14842f19bfe119a148c043035e40440008bd6841f0e1c68a420987e610620eec1dd210e07c20a8c60720a22322062c583076a3ba203bca730691008e06480430046141c916834880474674011405f850614d2011c20901f2041c19f8353069208c402f830d008600040d78237018a066445d87c9022e083c0a8843d0522070406a888b03fe0bb42b885910b123ccc2f38533200a008c03b8f3108ce3d3467e407780ee0bc47ce8df305aa3f0a178ce011ea6144c255850c85db350c70381f0852322ec19f83530332237c0e18607110614ac80283f882a30cfc1a98199022e1f2445d834904fa11640a88927179e1c041818699085e347446f41518d2644fc1c3888b0b4e49fc0a8420f869208c411b8449017e10641c3927f1aa90826021813882a310bc7ea884280bf032402f40bf8562458202fd037008703240d7804300be43b42268001021208dc0ef81eb0a02114c28c407794b22f445b184ed154d017e0f580430252042402f9167035e463c174823103be3ef403b80bf0906410436d86e5223e08348b58859146102fe021810701f204a4000810900be08c40ef8077015620ec0d78151017e1eec37286d906a61b7c89686b706320c6c17640bf82a2010c16681290002042408380f900be0ba411881df231e01dc05581af017e06340448859004a03fc02291ef07421af42e7852923d213f46d9921b08862c1c4188bae82a3010c094805f0462077c6888077821206bc1a4833f06a603143e4820f00ee4164874848320e101de0848107000206bc05f833f02aa0564910815100ee3ba4275852f0a5a0f0402387f9211a1a1c3898e38828735fc1e38e8880bf07ac0a181c100be010c00080c507ba112421e83b301f2041c09482cd035e08dc8c782e904620a441a98209165e1c340448301040a476c29584b48523080410180171a6108260d78109041e000406a907f01ce0d4c349820922d614ac2d584b50dd61af430b80e11c0237cc178835b09fa1e343b9821705210bc670083231be5083e19f835312b5050e021918f05d208c40a185011a21050e688805f0086000407c81070252042405f833f06a60bd434981430c4e1acc214804500ed050e084833f0002498c08381af017e050c298815082870cfc5a68bd68227000421b8e090831017e021810701f20ba40f581df0462463c1b58129021200040d7823706ba0314055805f004a044c22c8d1124fe022421786e70f75044e16681af017e100c21b811301121eec1a98c7f187e1f7402587f91849044e055823711d623bc107809f211e0bc41f091e90226050a202d06f045e3c0c8e4436b80860424000823705d207ac1ae836b08b2109420288d111dd10168f484050c8d0dae1ae8231086e0eac1d480170a4a0814688435d835e010c09481eb04620ba406281070212) (ReplayFast.packedGroup 6 0x134e02884d2889b0144226420980a2082215dc0510575022602880889253014480d492580a22c62490c05118150e560288394923701446bc45f380a217ca25ac051096924660288f1c81b7014406d45a980a216a2063c051018d23d6028895a91df014465348eb80a23052472c05115e5235602889ac91a701444af418780a2061a2b2c0510ac9214e028885290a30144428460f80a2183a427c051109d2136028884c8f9301443e4484980a221222afc0510abd207e028881e908b0144422483d80a220f2069c05101a51ba602886e8833301440cc484787d61afa411d12d08e648ca34dc2d3143d193614086a28c8b026451545d9813229322b1c97d0132280a06fc0df0bb10b8681c907b05c2158c3228c8f0c9a079c09c45638c8a41ec12b882320720b84000800d0c6219342b1869b0a6616ac88181e7206d193681c82e10c9a000482790828d3701442b1869b1089208e170864d104604ac8b08c1e9047208c4238340916b04ac1a04823916a41ec14d86458c9a40e417080010c8a420a309c1fb0c251fb60ce819f0e5300044d946df80a221c465346d980a206a449946b580a204e40398ca6878b06c43f64357884a339a1aac1b1026d0d4e8d18fd920fd0bfe17f83bd076a36a217fcf51078636aa14acddd042e382a13dd2a714c5099604c8a44845f0bfc52041ab80022552031c06315820ca45054197886e24b20c9c1930e523a0a0c9c21304323aca0c2c27904ca09ec6ec413580de01cc4654051826a014446983c503260d4c0c28355026e1214084810319da05b419f8b8a826b0144469917c80a301441e2848503d246a2028c13500a2085c6b44051826a234c47281e9026a23d409a802d00a2011c2ac822f078e197c82e413583d2327c4698c970a7201442ac83c50372064c36f81970db230740148c9b0d6a324420a86a1052a17a409a8417190e0d9c2cf8081001632348ca8c790bfe2bd446a8c2b104623bc0d54135826a0f1c5c84295882a0d4c1ab8295190e332463942958b3e0d9c4698c970a7201442ac81b900161a8464685c7232a20048838c78845f234c29e91a6826b000441183c507ae3f240c28193026a0a5417482e307aa1b7c1a98485045e3fa41a0422f8dbe0d4c64a822e916701bc0398024878b0f1446988ea878b22cc0f483c5183a23d610b8c42916722cc63d821719d122ce63f803500a215646ac8a648fbb14ec56743c5800231fc46987dd11d6208c02883c5005e17a4459809d126d23be14f8c4a91d7325c472c2171ac12386000898691ab086410b8c7c91a707b40f58fc88cfb157c33e48d19b9a0f1c7d348c788be0dfc23048b19162382c0b08e2288cf466c23348b3878a336a458c15d02be3daa449c4190862473243bcd1d253e414a3b3c3650ecd030e0618d8890eb155c1dd857c8d771e6c35d486b882a184416c8f9087fb021c46283fc90bb21fc275485b8536472a308c40d0c21203e9118fd904b9184620a8f9a86d317d423140b3852a184200fc01f016506f61b481bc831b062c0c6460b8176182a080c10110b511e629384788ca70e1c40743038e0a0c0a280c1ed0a011276370849c8853194c21443f7816a0fda42cc1a7000240c22b5c3570ad50d1e081834688f3147c23c48558206228a41dc2e90cf51ff63fe88b2905709e461843ad894612842b483ac8ff306a447247f38fe61bdc37c8b568fe72ebc37f8b5a8ddf1bbc37e86f317b11bbe5b286ef16d11ebe4c6809914151c761548d5f23251a8e6f682171c551a66133868c8ce719cc26f84d9149519ce7208bb08b6f0e9495945b3a58e3aa2202d06f1e06491c20245a38b46303a2cdc4dd1dbd157670e842e837b06f42db45218aba3cd42cd412182420b0a204cd510db61b842d98fdc845f10240b6822f19ea33da204c353167a21d218fc6a31e5a3c9c3508f2a80eb05b455b82d315a101c60d48001001a01d403888e4829306a4000800d02ce052483e903c86232cf4117c22f15a20c4455f422f863e0cac55c412b8352040c3d78ce10206219c38e87af0206064433981a913360534000812b03ce22145e78409061608bc2908698881301cc081867302561fcc5e787af032206a4000800d0eb226840ff840904711fce0958f848e3b19cc081833705ce0aaa339c1030352452c3d78103035219cc09b899b032239143d7814d000200342c3854b06a61c7460447af82060ba409c80730352040c1748137133619ec82281910f5e1fcc8278649000200343ac81ff113d1fce08182e9027201cc08181a905d204dc4cd867b208a06443d78f850002268411c47af829a42b43d747bb80023ca404280bc8f5f3914185418d831206344ad477f9b4e09d46c94773842e084c7634727851205b238ccb7924751b9e35b81f9049e1b8436e9114816714cc2f180b28dcb121c7fa848a89f713ec24f46d78306064409b46b9939a271425589c88d6f007400881f911011abe1c7906e8d2f151c0168c268d1b398410b8f1e8d0f199c0b6467783be078409c465d8906128a311c6230b1d185637c86688c17101435f460789e613c45df41d783ae08e22f5c6b50cee1a3c346858e8bcf178c11c45d39a3a10cc8e6449d832212722ddcec91c6609d475d45b5807a04da286d2c90cce198c7584291852214322d7c1a51f7d169e67182388a0307ac280458182e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c40c7430381a2319427a84f109e606b40b4814f06060f2421c908922de2f72181c1ef09e213cc5cd847f259a4222111c0d118ca07bc27884f3082e0b6411181ad02d2405c0a78439123a2e6a111c2d901a2319427884f309de088c5d280831739088e16c841718ca07bc48e818f82de0c3436684f309de2f045ef8415087610f45fc89e924922dc20b9cc93042e356a068c173082e088c18184170806318c6348c5b24fa1ecc38d87d10fb6139c14a81ef0a9e13c427984ef08fe138462f869f01a211ac2588c530bf6196c0c74303882e100c0f7854f09e213cc27783031832318c62d83d708fe49f42a28c5f0f66058438d87d10fb60a54410846b0962138462985fb0cb61a7c0c74303882e088e20181ef08fe0dfc2a2815f1a8e34dc3da927882e707bc2a791d50c020f241ea817308fe088c60c8c2d186e4a0c1c8422384460e4c2598d1e844700a40f7854f09e213cc2778c5718ce318c62f83031a5e03443d4850b0bf6314c3e887db044612c42728c550cb61a7c14b863c82e718040f7854f23aa0f240f784f509e213cc277847f0dc630646318c5f18ae05840688f07052a314c065829b10b605cc8b18bf108722f72300c1ef0a9e475427884f3071211fc00980150c021b8c60c8c6318be058414a80d118a60a6c304885b04ba458c7ec8b9a81a313d427880d110423c1c3e38c570f620b6462d840b24f91b8e0af84b31a8d18060f7854f09ea13c427984ef148a292c5238a4913d60e9416c89068a8b13d42778a450866292a273c4f109de058435384e687cb0f9429fc9c51a1d0f9624281ee87230e441818c4086f70f041bd430389ea13cc30041ef860626cc0f780350a7e104c7f1879d0fb61e9c1f244a184223302181c1ef0a8a21d418184170dc50c0e0f7854509421b8c1f281ef136613cc3508415042e084463a8d1d11e60c0c3b846e3842e3222250c54503de26cc2508d3325121f1c3ec87a71a6d128643a81ef09e613bc20b82d911ee274c2508bc1082a348c4d9848b233e1b8a250c4a1093e062486949d385b2274c4f5d14d0da6114a4e9c303082e0b640f789b309ea13cc4e98bb917ca10542de8be11a4617dc371c6e31aad274e20b84f3087e11045128a3b13a627b42de89ea947713cc51d8bc70d420f9251dc09b14de16f45354a25835a31b43688ff891ef105c27a84f109e613bc47b860717e22f7421f85c117e523de16c905891e711cc5e34875938a07ba2a2c9b30a8a07ba3b8c4f109e613bc94a8bc08a8b103427a83e70f661f6c94383e5842e324a1ccc4f509e60e621b1c08109ea13c4205927714c907be0f78d0f13660f946968545188a1b8c6b187710a9a0d8c6a046e389e613bc1dd8a728a8b0f94696839389ea13cc27783bd009249641c943e583de343c16c83e51a810d8e04081ef1a1e26cc27a84f123aa100c1b143e5810207bc68789b309ea13c42a2836387ca1ecc38d87db2512353c240836318d115162058d5a86c729946ad41ef86c626cc2a2803511e628ec6b18d4103de34b41e987cd188a353c1e1928a83df26cc4798d6309e613bc1da86e30f2e1e7438887d1077212c4622866303de33aa3e6c4f509e20f4c2b08425188a0ea41e1847317291e9e20a928686c70d8c1d989b30f4e343c1e483d51a5a358c1c885390cbe1c443fb88748f4f0d8c1d989b309ea13cc3e688f7138a0f541eb8d29188201241c987a90f4e1c6c3d883e71a7a105c1ea92891a9a289420a8d56938b085c64048f787920f3c68547cd91ee0f244d983630cbe0ecc27984ef138a12c43e687c32512340451284151a0923de4d983630cbe0ecc27a84f309de23dc67d84b10f9a1e8c3e183e72512346468f8417144a105469148f78cbe0ecc27984ef11ed0d8e1b18a8a8a8328ac2a04363951a0ecc4d98035155a0d8c6964aad806a104c2a087970f3a1c443ed8391250e348a545ca8d151600d41b983b313661b8c3cb8711138a28942098d631a5a0f6c1dc8c44938b13d427884ef088a10c44e28be6944b13cc2778aa7087a10e4512847317812a9e27a84f109e64a3c5dc4a8d876626cc01a83cf0dc62a343ce8d630fb6104c9438d56951b26cc01a88f295170ecc4d980352516353c2a087970e222a2c68f83cf11e63532545c3b307220ee46a683db186d2a162398bde94e7197c47bc8f7072123ce27984ef11e5299627884ef081649ea526c4f109de30cc61d840b252128ee2038c2324f928c61da8d2286c70edc1b14a2b9fce0e42479c3c111e61b8a4d9c9b31ad5289627884ef179202744f749c59a6a2f7a4d9c217194126b63eb84e28a83150468443b989ea13cc02483b9072526062788b6109e62d7c2778b63115706c408d88aa847f33fc57385c5160908d63338cbc82cf198411a823e8297003c00b90a48293059c0a5814881eb383c1dd8e12816b06a4000800d0322013c05a80f48db30004006807300de1b624afd08512b707a40a243f992b60f041fc495b92b60ef41dd8dba92b736d47bc494b9dc22362446c88d0dd116d608d81a90db216d480849378c2e41c235dc5bf21311136179844c8adf447c2b786ba926b003411c85e30b4924ce10882171bad09de71382171bd1090e13b82430d4624be139868c848709d4121467d83c232a2028c0510cf924b60288efa91af014446b487180a221c227dc05109f5) (ReplayFast.packedGroup 6 0x2bc0c788ab01fa02bc0c7816901a2112c21981b3002a1b3427a84f314c22e4c5b5815d17c1063e05780d1089610cc0d9818f00ca005436684f509e2174c5ca8b6d17d2088c0aec15d06c5088e00a88250f3a1f6c20984f109de138c25040d1802a06cc0c78413015e079c21f844101a1079e07e801506e62a9c24440d1836602bc032845d084a45c400a81b3031e104c057898101fa13cc3038bc302d2034452a41b3815e13d42798439088a06cc553841f1771063e0c78015006a13c427781b31ab6358c11192a906f5063e032801509e213bc0d98d5b0446138c3eb87db0f861e7493c87951a9e0ed43e68d2c82ef0ee41cc8c1903ce31420b9c0150a7600d41db8a2b06f101960b9817724fa1e8c3cb80fd002a22840328c4c82ef05cc07e801509e213bc69b8c5b02be138c3ed879d11423222057c4f109de02bc0bb8a7109ea2f9c0c78437013227ba0c7c4f109de02bc1898ba5002a2f24208827b031d0c4e27884ef02ee02bc53884f517ce10c421e84b1179109ee27884ef09ea02bc5f38425146200520c7c4f109de063c057c17709de02bc13d8313013206cc52c4313846e13bc0d989d684f702bc11b817709ea13bc21a827a815f00541b980af062605dc27a84ef14c62fac1118211150a0c545b740af89ea13bc0d98bbd09de06cc5e8817714b202bc3b88d27203e088a057c4ef036605dc52c83f5084a088c8a784f309de2f0449181ef0ee218d47e88189015d0c5627a84ef02ee298c36491630d8a2d2a189c3eb08310346366815f02ba348c0688bb2844703f4634815f1ab505de0bb8313086e0034218840301fa00541b981ef09e213bc6328419084e10941f5822307da2e942528fdd0a961b641fc431381fa13c427781b3207e2f22181c5f90dd105de27884ef09ea2f9c5ef80fd002a0dcc239848881fb0c0c0bb80fd03de13cc277848302e6130c26286db031244b48918bc0860705dc07e81ef09e213bc0b991231791063e0b98bc882ef07bc27a84f109e605dc0c78483083e2f720c7c0fd03de120c476906682ef03f400a81ef087e10e4219818f090605cc0bb418f8866257c0d8800103de120c0c788a9208105de27990bb098622ac3688b87062a2f0a0b9c015080e104469b40fd836607bc241817306260c0c0d981ef090605cc189841f1fb213d427884ef177a2c8c5f3893122c6145c5a5817701fa13ea0bbc1ef0a960f9207ec4ef09ea06cc0f7848302e60c4c20f84f117ce458c5a58bbd07e6145c4988fd91646128c1d0839f01fa227c7998176894706cc0f7848302e60c4c20f845380021182189c0150d9a13d4279822306262ee45e1860716be10e48b18b87062a1b443848c6d178a4a8c516889c862b13cc5af84f517721b3484492a3145a0d8a189c0150d9a13d427884f3088a10cc5ee8be117262dac8b18b49062a4224530831306c70f045d9431589e613d42788bdd22c62d2436686d10e0a1c246368be517c6298418a889c844713c427984ef17be2f041f58bf082e706cc27984ef06c6088c0b98bdf07d62f020b9c44b0e1605ca1b1c1b309ea13c41b1844b087e1c2c2298bba86c708dc00681ef090613d427884ef06c6111c21a8be70a2e128c2a588990ac213ea251c4ef09ea0d8c21a81ef090613c45f391631696145c7ec8b23046e003448d83e583de13d42778f110c6218d40bbcaed17da05dc5f7436383de120c0d984f509de2ef4181c42520b105ce11b84f509e610fc8448172844713d427884f309de2fc421f8bdc8367005420984111ab5034600a8035076e150200ac53f002a100c0f78485082e11fc0d98223042e03420d9c4f109de34dc62d8c171a65034693e87b30e3631341b192791a8d01966498363191100560f7853f0a9e03441d98485232204e4068853f060601940f7854f07660e24008919108fe121400a83e5221242240b4816f18ca1b4c15084a3041a06cc30383ff0c22358a1f2c3b303de153c8c8847f090a0f9420fc45720810f961d984f3036631046ab8c67077a46fc69483571a7906ce1d983c70776306461683571499005603281ef0a7e153c23f848509e213cc277801517e22f040d98a69013600044f441b3a13613e45da816e802b14fc0f7854f01a20ecc1c48015001e464423f848503661b6c7ee841f25560f9220fc4c7098606241fa83ac87cb13c42778bc914e2026c1c9c00113dd06ce29f81ef08fe4102032c53f03de153c06883b307120054008847f0606121427884ef036608dc1f2866d00ca107c961839318ca2f2453884b1813627ba20fc23709e613bc4f4809d17810f960f783a58a9e46442428138836707bc29f854f01a20ecc8c88485027214fc0f7854f01a20ecc31686250c660e2400a8011232211fc181848509e213bc336806503664b0c6328393101e301c5e48c0315f20b2c2de88f087274b0c0c488230d2a16dc43241b389e613bc5e08bfd17f216f46b183c7188901960f7854f076618b4319919108fe455c8ae81b302fe0604251818f098a458c03282d907230c6420f43038a7e07bc0f6848503d604e2111cd5b18d20d8c6a0418f89e213cc53386070136279a0b9ca611772026c4ef4169829e1f12068c53f07ca07bc27a84f109e613bc2a780d102e6088c181818f174a2e5c5ce890d2542053c44b884302d20e9471e418f98ca07bc1e4891d17be)) (q (ReplayFast.packedGroup 6 0x29741708a3507da0dd400084ff08c628842038a5d06ea296c0348a430b32073c1dc437586ea294c51a83e507e601a61f68a5d095201a452a43e586ea294c2ed8a3507da2974166843b148612a41f28a5487e710ec5214375946a29741f98375120a2884203d1d7059e28321bac3ed148612a41ba8a5487e708dc4b683ed146a1bfc466806114ba24145108a3507da40043c687770bee1c1c1f8886314aa1a2c8aa43f185d229721f6ca5d24ea29621c0c38106560f4e363922887370b4c61c8a20870316fc8064375859a091c521806914ba0884163c4af14b101a63258edd00d1091e03d8a35048e297496280690b26120c1c04247946a00044b6811b044229641ba82cd05a60b545108a0d1d42195c6839235058e072c5028a53145a029c12343758df2196c000896d03460d843c887bf07a60e2c1cd837514a62ba452d43d38df200044b681a306c21e443f2878d103a088452c811b20b243a404183d314b6422c16583ed0ae20f7423f907087db18fc49b866887a7416428c838188a2296409c903d059a28d44188a35059a1144836811b10de40ac16583810c5a0dd482c847f0a250dd652e86f9000225b40d183610f221efc1c5839b14a643741ba43818e0615241c0892a844300040d88221087e114429a4221844222941e982d5021228321e9c221194601844528a5b0df200044b6889507a61e343c78a53103a202421c8a43242a15d436586690a0e042452f86191419088652d86f9000225b416688950f1a1e3c40e8809044210e452192150aea1b2c334850714be18641718a0c844300044b68a5b059a22543c887bf0e6606c40d1811b14a602a457483d31aca1d041c58061148645b4630905880d3296c93a82e914b20fc43f48793000225b4034838b07da294c437864b0dfa491451683f30e021a4c446822087e7068c0fe8a5e87e300044b68a590c96422c86a916105950fb60d186fd015217345748eeb201e1ef43e085710f26225492282cd0d4e239c52f43e58c9621bc21f870714b21ba441890d50596223c92b43d3834602a44668ffb10e61b0c3978a5d0f72448403443b994be00044b688950f1e20241dc85711db10ee6000896d112a1e2c40a8a5f10760eae30b80f280d718b42c2806a874f0e9c88743a182fe23e21cfc1731cbe234a1ccc417085d0dee8378f3686c705cc48a433d8bea1ba20eec1dd07860f046e841dd9f160f1c6de414383ba050a027c04f085d0c563238fb7095212bc5e2431396c62c7c1698bd2860b04b436f42c1852622ba15ec02d1ae1097601b825c84f712642cd89f509a227ea12ec1e50ea61cf43a687c3051611c47eb84d71fb509564bc90a3105227ea0f3c27f0c99070e0d888ba81b7063c429801d0402036a063c62b20a61afa062c16d142a12ac50840078002031414d86350d6618240e180071e3247f40f38928818b031414d80c71e3247f4179800104aa05cc37082bf1e6e08e47949144818b01ec3588d450536031478c80c78002001a062c63504aa05cc15f82c1057a182414d8d39018a031c00340c584aa182414d8173057e0b0415e8d39018a031e11b88eb018e07c2062c25502e60a6c8fe82f306761acc35882bf05820af412e81f125b6031465e84eb0cce112212ac635000218240e1825484bb140442841e7907e079a12ac5e303cd08f65b891e316e5047e20584151b91001e14d800702020cfa003c54f0d661ac4179823d0026006406b80e3000e17a408f825d071207ac21a88d503d23ebc275852f0b060efc12a425d8bd2038c06b83b30b2e0f241eb8faf09d614bc2c1825598de1c9439687110ffe1bb42d0853d1c8d047e14d823d04aa001c2a782f30d661ac431680190bee047c1eb91d5086a235465e84eb0b060eec099411f83e208cc84f400784ba05cc304823d04aa035c179854f0d661ac40e1862d0026001c2838417028e231c204860b032d001e00991d507120f241ea811f0cb2001c0f890cf0b490976304854f0386179a11ec54f0c12070c11e85e7047a182414d825d05e6153c69c86b30d62070c0b9896108fe0afc5c68fd1082e46ec2ef8238847b182414d825d05e6153c35981c30bae05cc4948485171a105c8ea8138840308ac10041018202182419e833b04be004c00c8c8f03861fe2111c6d924050406304816f1f6a04020f7c0010471079e2eb82388367087405185e2831f08b48d7417d92921b6200ac01502f905de00a87f082e71acc35886e882d3478c5ab415d8e0217aa091c0471fd903f611b8e87046e03f426e8099139d03f642c886d0ce608dc528896b1466290c0fe87910e6603f40608061024607d4006844909560424523903d21ce40b2091c93b10da28cc528885903fa1e243be82370692282c09182e1141608dc4b58581143e4a7c322823d203a0844782412390da11242558a4715ba35746d740fd846e25ac0548435148903461d683aa815f152c427853280cb158409192ac802b019407e801501a202bc1e083b50786319c62b83d3183102be0ae801501fa03446318411036602bc27a84f1171210cc5ca415d81fa034400a815d18ce31a441287970e2205a40bb8c5682d307bc07e80d102ba319c2a5801518c610440d98065084a4694956856103ce0c141f8415d802a03f40688c63082206cc03280af09ea13cc1e0817318ae22ac2128b9281a3) (ReplayFast.packedGroup 6 0x632044c18b011111e629884788a273a6c2314511924e209a04fc4ff013d143e2038dce8587098c702408982fe02220e0c1c11249093e12782c284d709ac1418dd88a1b1a8c34682690485139e4888250893f39d42bb8e7e86f746641bd446d813227642df89dc886f02644c743ad8142135219ac09d014225da189ce3f24510c263788f8083430cd40d084dd0b7e1aec36392d4843f05e4184821f20ca06a408188a30629087e2fc80690bee08dc184821f243e475c21b848509f61af43fa8950843f01a4119830908da49fc0bc83130bd2087c2fa83ad08b511b62fb8237086e08d611a84ea881313ac1dd8582874b07c40308ffa862708cc18981e102720f242408f5a862717dc11b83a5081207c4184803f00a60f34084832511463a840d48069004a2c4c189844f895e10de04c89da881317dc2f4821f03e200fc02983cd07120c9428d854f19be139c2da84e50e0621021d2cf37007e0f3478988da861310dc1d2867b090a0c221d2c437074a19ea061c0c3042e084c6d8415d8c5a0ba40ae43f385060a046f54043a0e6194464540238046010a168c2d1134e267c0b642d1951e2a1c1688a9680872c3c56682d11701008e021802287b30d7c859844e87af067c0d18966875b139c217406587960192162c035006600a46bf41ff83d21902013c1ed0cf5000e01a81d11f5e0f5c0188033093e00cc20483ad0a6e00d40e88faf07e619ec6f3839b004e153c1c4847f07b218b43d290450006105c2618de30b3e12e403f8cbb0fee1ecc38d846d019207842488493001a37540ff82c5188d10260f68fae858b385c8bb84090cfa12a4219811182220b1227dc841069113962e7834900090e6600684610732118a24fc0311bd50fce0f48fae87b300c46f243ad806237a20ffc0311bc1074601980311bbd05568c59086800b07a40024009882a01a2002c0c9001249d400281ed001219ec23f90450a9e475420b84c3090a0f5c0b78025052a18b43d28461209e385c75f8ab110da057c1dd84e504fe39da004c009009f02ac03789251a21002600281ed00120f34288847f00a9002602786d70011013e0f6803f07ae0e242a78510801305bc01f800503da14442a7847f06fe002406483a1004a105c2628ebf009e199c152815503a218f2004c0ab11fe005c004404f8cce01bc1bf80c903da14440aa816f08fe00fc1d08417098a013c225906706aa06c436881190ad608e20e8c507009d05564a0860909ea05b2027c4492096027c2864009815633e41d6849f09f6060436d911f041a07fc152400587ae00fc0558519000a0f648c8851d0a3e153c00480f90172212408481310cf625440b683f302aa056446583ff009d002600291910a9e144a002c00503da3afa002c4170a32013c2b881e103d200147408f2b0a7a199c004867b1ee634342874009890a11fc14a88b11ece09fc7f54005882e106c0cb82171cf20f9c3db873f0e4638cc2ac80ab043a3c0c0e88005124a002414a8eb501d514662f285db019208e2289c1ed03d2144615589510cf61c9a286c3bb1eb9140647d81e489f30c7449d84af16fd13d614a8a9304fe09a472944f39d7e13c610c82131d5d013e029804e89df118423183ef085d0e66462839889cf02e436b44e5942a13947ba92c5141612a450844e58c7a412406244e38cf62532270c3b50a22424c8c1425f803a1adc12f44d59c1a01a2259c8590f9e28f2258c417086d12961d991810f55128e230884708c512863bf8d7a893300ec5614039807200dc6904477836241aa23ac5250a3a32fa238c1a9020641aa22bc11b2055113e37c86f3182511064998deb041637c221ec00108c510de0f583d50a9a46447fa813881a310ac06844018c223e9a1b5c36b0802135c26a8b9086d72e241b58baa883f464428d9198881300fc02987f8880f0a0434c43f384c623721f8c55f0aca0f721f6c4cb09363fda1f2c07b206d0ee611c81e30bbd0d4e83f849b06a509763b6824a8307085c34240258736097423f83b9004a07b410b828b00623d2c7a387210fa9009673883e504ba11fc1dc8e6d0d420864731841711c639b40f68e6f07ae097423f80c903c2003401f867b0a1a05141d08a4f150642841dd850720e2399c53d90cd00a6027c23a8477114600946bb8183011e05b4457824287cb0f94471814500d10f9673884151cd909761cd825d09160f9410b88e287cb153c8ea841707ca085c73443e5842e00c47358e6d019e0f9212ec39b1e860fb412e83b887db0e6c7a180cf0062153c8ea8f47082e057c79f83e580fe1dd212ecf4704ba39c21dcce73042e3d3a1dbc3b719b50e6e6ed82171c050c261eb813885a722d41a442c78cd616a405741ff8a5606240c88735125a07fc1844247846e0034314863b0bad0766838867882bb00340ae412183b20482110d01511b101a6034822114aa091c2558a58848f01a41108a55048e11442568a42848f091c51a80690df200044b681a306c21e3c404878b102a088452a8a5b095a290c28391d714be283430c889a848f28d4166806905a60b545108a0d048e29641cd8a43058e296c123817914b10b1e1238a59000225b408c8069058e281422b8d06858f15d40d180a72482113c0e5830d129e28b2123c22114aa12ac034422180d2091c52182c7146a088403443759c720864719406987e2))) (q (q (ReplayFast.packedGroup 6 0x416a897d1512076c922878f0606199c4048fd909ee01f412c859708ca11cc50187d31539076e1869207152a0ca4501416983b605a4177823306072a6c55142ef82d205e41198a9e82d30bbc0bc87f303b60b340b481a301320d540308fbf0e621e3c1af830d0a8a0c0a1aac2ef02f20b340ed8133023202647e98303949e291c2558a4a82d305a45ad42ef82f2076c11b86b884df175413241db82660b3475081db0cae09bc21f907684df09bc1668133046e049432b8ea10bee3ec463b8fd909ee109421a84810606038465c8b390c6e306a137c2cd1e1a04ca092cea1024a040c0d489f084bb04241aa4151a0de0ebc2b490cc826705442308133071e20147c141518002247c23081a30266054412e82ef1f0632943c8873304de029c57f919c84df2a44551425d85de11841198b170002247c231890104de0974527809b1626131c2198b98898f1bcc0d1835f0f221efc39985cd11123fec5748bb3012a16e47c4426f800209bc48f446388c243dc34d825d21b6293a230c95f14660e3e0008099123d0bbe166814484df254c04c869a833b06740d18a3284b302d42da419b8a7a352a0c2c38f20fd05fe581899882c326744cb84cf1329044627a818507360a141378e508037009c0d4817f033649d400080e7008204bc23084850cf62f3c44285710212120407c8155258a131c1cc906f2072006c0888161013226ec4cb89fb134a27dc16785bf1e8d05864ba8a7d147a252c53c411185de0e5c3f087e90e861e4c088816104b212a45358a391422288c167877884b30c9c9228a3282c325ac25489708223026456f9213138e12a44f3401b84f609642d1871902c20444254801b17420b3c26e8b2882c31c6437e846309522e843f381610cca2fda231c09914fa144418f4461890a009c0978f7c85cf0f1c2c6402785d2009c7ba8529004f0b9c93a800108c6118420b8027090a0004006867b0a9a120405c92c50aae1572013c1390f0a009c316863309c90b9e17482e701ae010493a8001090a120433d8bcf258a152c1cc85578ac210422a5c2e905ce14a62428f7c8a03151c28042e78a52266c2a5802705ce410a013c0270271152e4cd86331c8914a617486d689c7151c2714141870a3b8a00ac141002913865e390a1177d134e0fc84d288d348442f643718552357c61a8370889310346e243e98bfa2af21b2c6111cad060e34281830d110a3e2cf855706ca14dc3f5804906ca1e8c3878469051e0fa215dc54d197d0966165837f10d9059606b8ea505e6059410082bb04b10f96777866709e50f6e2fc870c86333a742068eaa860f0d0c18c895882f705ec73842c784fe099c6fe4239800211220ecc06f024e04b401e81310002078411c819721da11820cbc001001a02ec36f8f02831f04b401e81310002003446b842711dd055638081d8818f16c42ef40af8bee07ac2a580c7015e158465f81ed027219ac3378001001a419c2db8462818f07ac29480af03d605542fb80c70dc245848f340c7815e05540f18001001a07ac2a5818f0caa1d74063418f88ea1a3c42240c782aa07b42fb81eb206e02bc000800d0c4623ac28380c682ab07b40f59037020602bc2fb81e302aa40e40cb86dd0eba32dc183818f1a21065e0f581ed027217dc0aa85870cde12147948001001a0b1c21786ac818f41842318461018e065a0aac10902a902be2d08485000200342a584e10b1207ac0f68f290bee0f6c2d08483015e141c3138f33094e3f441dc90691126417a1edc1eb07b640da057c1eb07ca00042d081030546138435986b10abe02bc2cc854b0a32237a057c00d196a0cfc11681fb015d13f6321859a89c316840818cb70b4216642a5810303d60f942eb83b303c607b408485d309fa120c83985f7079e138401185bf00e9175e14e841c8ba718f418c8605060d13867928ef51e423c8c2708e628b6f227c2d491228b4307ac1ed813881cb40f4000800d0e721d64072459b8c2a1dbc66740398072377a0a4c1030291165e36086c70be1164e2ac87dc8b0b28cc52890c3149115de02586930b9d0f2e2a683cb198515ae67184608a8b040c7c2450d8c5a17dc33a8fe8810b0214046842e8823466481b88e48607118c1b4830285af05c47f98ea11c29074e13482af03a61dec16b432d833e134466b425d96b60cb452740d1819e12e403f89ac819300ec044c217036900fe157825c807707b47d681e91e9e3acc7d5803b0d46079c3b1403b807607b47d6808907763e5c03d8127007e014c24080d0807f00ec0f68fad011203241dd8f9703d2049c096800d00a63acc01f86df03ed0226759803303da3eb40f48f4f1802078476b910b0326082c13181e7080e3bcc17980890402212201dc1ed1f1a3eb401d84111f5500ee7c683c11d6600ec08983790f321c540f08ed7196607a47a744e38a86489226ac6170cc6138a21bc1a910a90a06081914a84d713541d684368487090c286828104d5070e81b8f29038515060f488a28a7f040c7ba453b825600040ae83408593215c16445338ab23eec3ee42c99b723732076d20501d9052e000800d0295010e02182c880eb01d458882cf05aa2cd2298c425083114ae10c921a84470b8c11140b5816a3ca2028c64900a1107e0dc876683a300d40e843cd879a107a100c085040114660038d1a857b00ec15e418d82fe) (ReplayFast.packedGroup 6 0x38dc2ad804d09d61c1c32d804f011a37a40e9808f00aa19ea018c0770061023e72e805f842e3c6a018c06f000617dc27581c10bee000c02784eb04662c24046816902f2017c2578ab3006e0bbc0188eae80bf17dc00184eb03c208cc93f804f16120234039806f02f208dc02f81a9011e3abc71b8de9019218447bf40c989d608dc00684350bf22354152804d0ab6074c75481531cba29d48de80da811f000c2fb808d006e059c13f816c80bf1b5c02780030bee13ac119818d00de08dc00686b50f9202340b4804f000617dc2758233031a2c240bc90bf046e0cd482583150952402411e8a6d013e230a001c05f01e2000c027808d00de08cc03b81c105de17e406d82430d0d017e078808d0bee0784064866102d214e400185e9030610242ac82d50af21ffc3fd85f905b21d54401805f020604240c7405f8cc214e411b800d0dae0e84220808f00be0a0c0f2861f11660aa40718e468193000c06440f180060aca05ec871004242044d08206804321c405e88f4800701bc00181c10041015614d80da804317dc010804f0f4a08dc493815d1169008602782330006063493f81f300de01dc186808d02f208dc006806102d20084559898705a2069405385af0e5e1cc480987e30f1e089489986c3072e199c0c882b521420d22001c1e1009e060c2fb808d0bd2199c02a81690afe02d43fb87ff0b061c443aa828d0006040c4934003811a1104001825101e211fc72340558bee102416a854f08fe464421a805481e307842fb8051016a100c1814021809e08cc58482a3004200de0278037054603c201bc03700ee0424088844082cf085c713403780ee17dc073803709d603c4088c23305dd00de0f08217041600dc073807704c602342f4853d022200ec33081670a021564768871d1d71044607380f1809e0a6c13181e10bee023407785e9042e00cc6f780f11c4d03be01b82170222331c0668ed5128e03bc157850b199504462f48ebd1e3603c62ac8667033500c62fb804f0536098c0f0808d004239746f48e37019a0abc01880ef0e6e1cec3b5879d04962094751847f1d110086123808d0bee00840b485f90dd218ec027829b04c60784037823301e22354104849b086a1094185919119f903c61dd840914ee378493f847f1c6a3a440788e9280ef013c0f08119219a41cc36986db03a2093c14c829b0222080411191bd00ed0a9674a82171f2904460f09073009e074414d885f055a17dc2f484eb0306160c08881cd098107460f090cd0da641cc08c8495009e023406d8169022317dc0f0885f0811036e1798fe105e6036a027c1e10bee02340278119092a217c0b4835506f5013e027808d06aa07440b48d11046649fc2fc85f50bee05e41bd83e5054a2acc0b684a9022228645938171060e10d429642a5854a0e54641860c83a315140e885f7244213cc0f0808d0bd2196c02880b508060dec1c7893b0c5e018a1c7c295128a139c24f437b89e60f041dd8cf11ef50d5600285f702f20d5408184850cf61af427c43558bf217d400281e10bee05e411b800d06aa10d40b7837b0a9e11fc02a856f09ca1e9427c437b8556063a1aac0050bee02348c8854f03260aac26a434f897a0d3a0c8c4a90dae16d411e4137895e05b2046ccbd0466023421a8eef031a49fc3dd8849071d02d670b904e811b02d40bc823706aa02340968137076e009465e919b1e6201a42278fc6826f023409680b5046e00940f68e4312a902360bc845b0bb608dc006808d06d201cc65e80850eb204da046c369011a00447778cbd223a228c02985f9041102361aa8179046e003465e88a3079a0dec29283c5031206443ac83f5011a3cc21e2c871251902d608181a9078a02d421588a3079910ae0398cbd078a02d4029835502f2116c0d48237001a2244119927f1e6210ac1fac7c906290f1665e81031dde0fd401283c487eb31c485f43c5997a16c420c40b582f2116c2ed80b5085e32f48728d1c876f0da465e814506e21a941c7c02508310dc611b895486d301bc0e08cbc86070c0c27543558bee0142185c21f09110c1e1f28f991ddd0c1601e8304831f2104272405180a247542a7867a80a305e411b836908b600348278e1700a201bc0c7902280a3413c70b8179046e1c1c1b4845b0dae10bc1d08145208a014433d800d046649fc244830707ea227a183d04f1c2e4114274823723420c2c2ca81cf060e2552181c5e91dd2160c1db818285df0dc415542d59dd20f0427542598a0e0d22118c29b2309076e1e3857a83ab153c28c411d8002272a07bc0011361028e05181ed014611d409982cd01ee075408c8d0315ae093c3708207228903de09981d5059a028c1188943043a05a400b86e701ee46042b540a38266075416681f1043a028c0ed80f7859a04cc051807d02a2075408e81191a0606c437080f7002221c484b40f79a061b840ea8119049e0474459825901ed054609981d5059a340c83986e10ca2097c1e28b4e80fb028c09982cd09fe01f44a1815105de08e48f182d50ed10bbe09982cd0232449a0a8c13303aa0b3427f81191a06093c37081db01ee054412cc20708ea07c20a8c1331a061b8416684ff03b62b5c0b482311286005c0a884ee83b70b3409981d5023a05a468186e10462250c039886911660a9c277407d89fe1fcc051816902660b345508a951546)) (q (ReplayFast.packedGroup 6 0x14ac76481db01e10cce2898eef0a260c840ce833103a21bcc1ad878b102a0ba40e88617033a1464104846f07260b7419984e48a53002473a45198352040c0b5814d05ba1392289c5010a1b0d24285c1e9210914061a484f9806e42d227ac23305a1023693f808c89331c740b843fd8466468a15ec3fd107905860d182088073126415e80388003000482b40eb800203aa026c001009905060008160801b00340a04151801a05420bfc00102fd015e000805689df0034459406b801a01aa0aec00102b913a600087ae89cf003439c43d780020f5a272c0011ee10cd60008334875b00041d6446d800211b21ccc001073112ce00084b284d7000413543b980020ee2251c001094513760008cb484f7000413d44d58002231a263c001126913060008ffe826b003409a43fd801a0ff225ec00d119512ee0009082893f000429a449580021ae20ebc00103ad124e00085a688b3003422c446580021692231c001212111860008d9684ab000412a438d80020e320a9c00d02a5117e006890888bb000449f444f8002144a217c00d118910ae0068e8e884300347ee43f580023f1a1f4c00112a50f9e0068f3287b300342f943cd8002412a1e2c00d117902e600680b8876f003448743b580021f3a06cc00d01b10e96006858e82eb00040ba43a1801a222a1cac00d11050e3e006881a86f700343cd4371800226221aac00113390d36000898a869700044c6433b8002264a190c001132d0c2e00089ae860f00044d44305800226aa181c00112c90bbe000897e85b700044bd42d18002260a163c00113c90ad600089e2856700044da42af800227e2156c001139d0a9600089c6852f00044e0428d80022722141c00113a109be00089a284cb00044eb42518002276a127c0011321092e0008998848f00044b9423d8002273211bc0011309089e000898e844700044b3421b800227fa106c00112d1082e0008976841300044ba4201800225aa0fbc00113f9074e00089b683a300044dd41cf800226f20e6c00112e106ee000896e836b000422e419f8002117a0cec00113f5066e00089be832300044ee418f800226520bdc001137105de00089d4801b000400641698b9e03c20afc19f07b104b6150820c823b0a2c2804015869a0052088c2970839040616d82c702f503d607a83b50782386207ec5bf005503c60788d7c8057014401540f1842e36c2077c09900d1033e7a782751df902260da808903ed02d6255858a814f06b40a791c280c71a7487540518466257c11b80a700c60c341b8844b1f8a08dc053805102d2018c18680cf0f221f9405a837108960cfc1a485f909f6001c17e80eb0bea19fc31f87f3086a1e241a580ef0ac602641378a49097605da075c96b01d62722077c063014e0dc40288169046e0c3406784350f221efc2b1911304ca270a075c32d138d036e29e85371d01033e082835903462732031cd11016a17dc93f80cf00c63afc07580db01dd03ae05a806300a205a459d40cf816a01440b480eb1482363c91f8b3b01d6080c2fb927f016a014491f820d1d7e073406780ef8bee3afc2f480ee81d749fc05a805102d217dc2f4836d247e3afc59d80eb01df002467e81e903be0b1473a8cdb1c6503ae2fb923f1d7e036e29e80cf8066085c2fb8ebf0bd207a40ef8db10af63b1a064c099013a257c03440bd8132294205ac2e300064672055c95f0339029e11b895f12a5014617482370156029c028810312a902ae11b844b22ba2552028c5f7014e014443340a78bee19ec053850d0bee10d405582370c6648fc48280b521c2051405e40b593922e5c56d8b1503460b3c05a40bd8bee073c07e40a78a1a2d5c05e8a33014e439474c40a7846e26c40d280ab0bee10d45a885d5014e2d7487c87df0fc6404c39882271ff6072c03080c905ca07c2064c2371362069421a8b5116ba43e405587df0f72444c1ef9013221e02f4519923f0422334483c8b550d02432205ec237013226c205ac5d506b231643c881cb0e660e92055c233016a08dc119897d0156027454c40ab8bd208cc54a832b0156112c54f40aba1c200ac11980ab153a133c05ac50d154902ae0158237046625f404c90e5140501fe0db81bb04350196898833b02021af2015c11d12be1762005c0af03e1002674080051afa032473d8009077a0f1c73b8ebf07960b6432d80651cf239f420d83e70f6602bc40183e91d0500260648e7b0016121414a80cf000a35f40158e7d1d6a002407584170e6e01fc73c400b819239ec05e80ab1d0639f435e86a1122e02d42a684b11cf2002c25c8553120e2eaa05ace831cfa1a8406480bd0d7a39ec2fe8ebf1fca0c845db88130cf61c5443c80b4819303242408294819302f40028d7d01ce11fc7418e7d01920f1c09c81eb1d7d0326350815f0d7a05bc52840bd9cfa10541ea83c91cee0dfc004848509023a0c7f286bd1cf61a842498bdb25662f1a05ac1df1c65002673e816f1d6a0022046d0bb0ca629048014077834611a202ac081019e1c5c65d404f855a2062026c00d024e0c1201bc10300de08dc00680730ff100c60d284211ff5008603d8003809e000c2fb84eb00621c1c010804d006e036c046816704fe078407740218bee000c275803100a210d40278237020600f4093812d0cf64abc05e802103f60cfa026c5f7006202d400182a503c2) (ReplayFast.packedGroup 6 0x77c11985f90bea38dc30781b90e1e032c23e82f1093603cc19e40498092011c74a92711c6d02862fb80a103be38da050c5f7000200542428de91d5e105c74f859f06ce3aa401481b900aa11fc751408783d2361a02ec143042e077200ac001083208cc09240018002142c02e4001802a10ec02e82cd0bee11440008069022e07cc11984f102c212cc1ac878920260264043400181a60054228805d059a17dc3088f9f0816027400080a110620832069c0150876035408b40158bee005411980d30c22049693f8116823f32642e740d392be17a4015805d059a17dc259806902f20b8c174832909663afc19f831507ea3d4c2578d5d120502ce10b8d86810f0bbc8878282802b01740f485e9005617dc6e883bd1f2a021c21f8015036211dc77640878bee021c6e885e90056017408f85f50bf2034c7cf8dd11d5e00b40ef8ed5008e02040928e2709023e8c46883e31e360b74059412589660b34171850b05d20b740b0826b06160a2c27e84a504dd047e2fb85e903ba00aa043c5f71ba217a4015808703ba17a401585f701a70ef416c8f94810f17dc069405d8bd2021c01580211e6e01742fb811f1ba20ef47ca929301a5047e02e84150bee008404385e90056047c43583bd1b95047e2fb805d0c22021c0108f37252617a401585f712ad021e0108f37010e01742fb84f9243e121441d830b1802217430841178bee13aa043c05d0bee037202ec021010e0ecc79b821f0bee017421f927107f1017604383b300ba116a079c4f3161213aa02ec08700ba039e2fb821f07f1017621f808707663cdc1fe805d0ada0ebc09282e10232195c19e912d0272467407385770665021e79b821f0bee08cc3c180870bea17e42fb8f8b1d5e20ac6188ebf04c6099c13f84eb02ce2c2478d80d7067a0afc464408784663cdc10f85f700a210ec2f482170422392c2798b09067a0d4c1ee83f90055021632f80f280af021c02b4079804a13b2022c1b502f2116a01ec28b0735009667783690049008e20681ae802b00f4011801500f20214022835d01a60f1c087c11f08922342069c6110802102c7cf404583d60112042c023110e257c2838079002a00f40428ff509020424020835d05b203e428e82bd01160ffc0ac85ad072102160d8849f059210941e183bd1bf210547bb40798a0e008c46780230212005401e81b112be02147fa8481090a010428380f90a3e419c24f8079085e1b4441e80d305b2022c27382b910ee3442069c4c306d63dac2068f60810b0054084895f1dfe141c193407980f2091419340158212008c01e81b1010a03e408390671156127c36a801501720fdc0ef84e6810b141c04280d302f2257c01182cd01ce043c03484b30fda1bbc3fa83610f221d14093811717961d1c5ec4127979a058c5ed41178aea1fb425984091cb1043e4af80690132089a042c02301a604a40738ad312be01a40d8850720ce127c04286d1021e056416e8b3e821f066421384c881a70ba4011409383d60fe2011c1790a0e257c0118069036200f409d8117038640dc0da81091946039c1c7927520ce1b4436a84b30fda1fd40af878d0eee024c09380d3010a043c1fb412780d21fb42598bc516422f6c40582cf168e411c11d8f2e81a712cc58584ad178e2f0c58e86190aea13f2049cad315c212b40b6408597220a5c5c780931711008e93a81b1007a04ec08b8109036a328c4af802300820c9422c850720ce1b541a480851a21008e28381b1007a04ec08b81c30212328c069802302663a32069d0670da206c401e8f2901a6042481b813b1946104495f851b0a4e37d4264847d0dc901161b683648047119c70d80230b7a01d201ec13100de05e40da8127007a06c40f0819703dd005600a843920ce1b44022814b06ae13240a980732079052e02290670da2043e083835702a5011683790670e121b44369895f036243b400780170032014c0c383a1076e056451683570986120408484790686092459f81eb23d100560d8849f20ce1c2c4af8069036243b41d983d1079e0f2400a80450296061c0ac8a2d02120d0c0789221091a10247ac4015a0fe419c38486d50da21bac1d884f50a4a0f3c4af80690fda06c487684b301f20e3c083810902ae054c3fa8df52336021c15e835f1072066445d8791021e13941a4895104a22d1c555801489eb146c1e490670e1206c487691d723a513962c08b4d217610e406a44b38e5203be4af80ee869b257c1a64145a23e2bba038c14500e242121a6ca0901320d32252c09d01dd128604e83f488df114c21e84170d7d045608a8fb288db24e4294403b8076374a233c4a507f10e7e336839e877317dc1dc444d8806119a038c13100e11026050846c876b367c25043ad85261132182c64506090e4e20183ac867b17e419e42bb80360aea06fd03b01bd0db61e381c886b7292c04c828c82c30ed442c816109650cd677b838e86670c2c03483f501321bdc332817686170cd4034809904a1076e5c7809d0479071619081c503a20c8c0ed836d061643941c9815d055e04143c4877d228613d20edc1d106420c8c10483b506b20284132878920261e443df85f7046610d41688447056a0a3488790dd03e60e2c20441c5838a143428081c5866606740e282af05d20c7a0e2c3330642067419885e90c323dcc79685c31d0607140f581df03d2)))) (q (q (q (ReplayFast.packedGroup 6 0x28a419040a18d42028410b8ea3078e360a007c00f002e01bc1d040bd855a257c05e4177843a039a0bac5310159000600082ba82d30004237401b8002006a0b1c00102fd009e000802682bf00040ec415780020e620a9c0010945052e00084d48287000411f41338002131a098c001097504b60008520824f00040eb41258002124a08fc00108c9045e0008462821f00048c540f380021172077c001089d039e00081ee81c7000422940e18002285a06ac0010495034e0008afc819300040fb40c1800229fa05ac001033d02b6000843c814b000468e8463246e1192050c5fd0b3e12e465d87b310061c6c3ed861d08d612ac942408d9e72086a043c3c70ab2011c3fe857c810709b4346408193420d12036c1e707e63aca034c71307c23b3a028c95d107900de186811e804301b40784003814a0302000c001088e032401b400180420004028800300d21882010c0830bee0084028831b016a08cc2608083004249c479b8051010217e4000805b1612063419e884d11aa126c3258017040a20f4096848a80b70f1c06140218106020405080b5046611441e4808724fe02b479b80d301c2016c16681f3088e0084418808d200e0b2a069c083046602d404380ad1e6e0b340f983c908a2111c0408037014217d42fc833d16120e1c52080171fee02740108831059615247dc816f0cba02d41d882e905c637d2056c353030a08bc19e408781060f2416283b3016a08cc00085e91a2214bc77488c10112021c1668f3706a6468c83f8185067a2b1c17b885a810f00dc65e81df013a02b2041c3d10005020605a85f701020f2402892711e6e0b3418d8037079201440ae80a1034602d411985f50bf200040f98c9d0cfe1a4c46a800f002e081428e83890896447c18683590f12404c04184af15560352041caa905da0f1c43940818bee020402e8050810308cc05a8083010e0d4c16283b3015a020488f40ad800217a47748cdb0305021e34f82330bea000440f867f040634447748173027e0222041c09d006d01a61e383bb042e370201bc179006e01a416682e3038901a601b80b5056a08cc168895f014201a484a81cb1e6e01ec001406984120ca40b090130f1232941af8359033a1be416680bf055d00de05080b5046601a43ef87e920261e4c8999001061a0ca4041803701a5020e0dd83a7060501a605086ff034e13fc05a823300020e5c4af80e308b60954056806b01ce199c25590010f221efc04381bb00d2073486e84cd02360e2c0418246810f02840d386ff072e257c07184ff016a116c12a82330bf2136c196817702ea12fc0438d8e81cf094426d820a81c702842238051095e00041e3800312be069c37f839709fe02d411985f70a5e030c584808d061a0cf413d913305621e2411b810f058d02b617784db060502862fb80a1088e014400180ef0466039c16d80ad00020eec07181f30635039e050844b01ce026407940e78466039c4af80991401039e07780a1088e01440738000821f404c3dc910f21ba07cc1c583be81df02d4077895f146d03be04c82b2814302d405082b3013a12ca050c4b30142027407740f392be28f2071c5d501c64372077c17903a1038e7728224814312cc05a84ff08b602740718161006e14fc23880a1039d038e03d80e30fbe0c240cd80ef0dee01ac0e740ef872e136c4af820c81c708cc16d80ad0baa17d42fc90130f72485c1129095195e444c18381f3039605ec1ef84cb169a3cdc30780e305ba06fa073c1a501ce0f1c7fd40e78e5e1ee41dd90dc81ab1bfc17340d3859a3f3205ac0b5087601442fb82330002000c1e3831b24fe043a05ac435087e257c1fa84350876014405a80d50322034c17484af04a1035621a80ee81a7257c119843b0bee10d402880d30bea3cdc10f80e720de0ff42b686af0cae0cf41bd867f0aa228b400391e8816b02d421a84b3087e257c03490f707e9034e21d8002816b10ec0288001078e027421d80030d3e10d421f8233016a0e34046852e816b17dc21d80510006171446840a18956074a043c349067e1a4c7f487030466001c17e85f5109e111c21d807b0c6a021c93183fb207a30bc24283f0810f17dc04083dd04662c2419e82b104662c247b7870304662c2419e818d0d3e0204223843b01aa11440b0830d238e0d4490f82cd20e211fc2649059010e01a425983590f221f941fa8831065a240c25584e0810f111c228826b010e0a4405a84a10389021e18c821711e102061e483d1087608cc584818d09820cf41a9805b1e6e066409782e905ba09c424440558076085c6c5402197aa09941108300802b0d240b4400383d2000a000c001088e000421a80150042000c79b4021a4e207842f4802b004217dc1784021802a00842fb82171ba2005479b80010bd210d4223802b24e20bd2024c1031d49005600a80010bee17a40248087086a111c01582171f4e045c27981df03d208cc2fc85f51daa374407986e9008e0eb404780550b3a081400b88d505e901560408367006606dc02a84e31f5a46cc2ff874d0eaa1d2c20f81bd0aa63e547d1849b075101561b384851c4e11fc02a8fa2810f01242fb8117042e1a947cf4049809217dc04340498052018400a8001080617dc2f48eaf1d52111c21a841700563a7c1b380810b3e012405082f91d621a842e388010f46008c65d84b71d46) (ReplayFast.packedGroup 6 0x3afc07880fd1d023b1c42587571a2d016604a80af03d6055407e80bd00b20c7c49d80f11ee63a047638071808e45a202cc30d01fa02540b083450692098c02c886d0b0a3aac6e68ed31f56011c2a380991fdd016604890ba804b08e4012908480633c0c0714025804a08f45d7802b012a018402c85c1171e08e403281e901ce2d6c10e807d00f200c41b98b990a62049202cc025175e08f4221806100561bec11e809500ca2d0402c806b03d22d6c03e80771d8201e404e80970b250096015823d175e069405e80fd00e2018441a8aa3013a2e3c0f48b5b016201f4195890b099e00945cc8ba90a62054a043c94b16b501c611c80bd01fa2ebc11e81a500e20c3466890e5175101c604a80fd047202f411e802b00e204345ad832b12963b1c078829501b6021a038c239017a03f45d7823d034a003c1988cd1015a2ea40488070816308f401586fb211644345ad807d106102a651981a116ad025633b80a903c2049c0ef8095066902a611480e681370aa4121800e812b078404d887f03c613ac04a84171dd2100c05882c5015221f4248866706ed02a677484eb0a5e14543d0872d058a31bc2c1409b813602a487180c50cee0a8c12c80b4818b026c0f0887f083603142128582818b02bc18d852f09d6344c3d6872d10f6110424282c519b102a643f8d10813721fc0448095059a026c0f184eb0cc2078418d810303563df4185409b83c221fc04a82cd027102560ef8cbc8123038c1f580ac80af10b402b407585120aac007406b861a0c5c4f0800e80b345d43b090b08047481c007c34d00b2003c4af844504d5003e02c800f24ea05b2007c06b018a068c02c85070192003c03a88a715aa1734054895f14160c9c652809b176622243c8809501221ccc3c387bf1ff643142118cd90e4a1e8c14784d7004501d6062800f00d615d44a5400f8192196c03580c500b2141c05e8af10e8212b403a800f15ed032606280d301aa15d402c806b018a068c23485070192050a06ac06b00b2257c505809b08662b4a069c0590a0e257c2e740c988660162007c2dd03623f6465184f713e6003c06c8073097a22ea062c95f02c501ae035927500b101ae02c850706aa05b4035895f0446135c26f818f044e22ac222833b095a0d2a035c0d500b2141c1aa834d0b7e0cac0c6831280b30164070816280b30164070812b01a601ac0628c9902da0324255809909d2284408d906d0d7a189c0a384a7223e18d4430904120d2120c09c90cf023d0166069806b018a326402c85c115a602d40a28df2825701ac0959125044504ae02c85c1044e034c1a5806b018a3264064846120da1af41f38517031e0d3426888c281a701ac0628c9902da12bc06440c582820d5402c816f19fd0166035812b018a449402c40c5829217b440687e500d632640b6911f01a603242559125018a1bec87488bf026e0e2c0ac8eeb044505260358c9902da04ac88f80d30192199c281834d244e40042e687910fca4494064806b193205b42558137018b0cec04c80c4826f1bec57788bf02b2283a069c12b00d603240698c990d7a447c09b816d01921da4820811b08e6120c56c84d1141605f40bc4137993204da069c12b01c201660a0835501a60162095c141019201ac0a4814d056e053c0b581971932034c1a68cad02560c420cbc14f0192053437d908b221a05b4257807d105905ae5758ad3193246220a7c0c9029a23f42e68149028201ac0a7816d19322bc42188aea829f03240a6908b0fd21e4c15b866720020d320a6c06b0192449411188c3069905260a0806b019202741aa8c9902da12bc1a5814907250506064814d02821a7c035834d06562bec8928058829b05042df80c9044e13641a681a7070105060a080c903421a7c0b78223069606a408184a90676150484241418862050434f816e828303240d0869f00d6093c11185cd0352040c5fd816b100e05340a7881506e2050422a416f81a60386035912480e3053c038816e81a7032404c8a1b0b7e034c507847b07be051c07140d3819202640698431141612bc254816d0f022842069c099143616fc06481a51426173c6684071898a120420c406b861a03241a686ff22661e443f287bf00e20d2419f90e100d603842b3816302b2088c50780d324860f7c0a384e882b3461c04c818e81c303241a691330f221efc0ac90bb07be034c474816d0956026422b833a81a7088c07090a7141d01ae18680c9069a01c487091330f221f941a4833f01a6056485e80ad00d6065c45684570189065e22b8df281a703241a686ff0ace034c8c3851102da12bc2188ad881a7159c064851102da12bc2188a0a80e3034c0f4807105d205b2038c07102f311c43b440d38a7605b483284370ed103260bc82cd01a62c040cb80c902ba2aca064c1310191065e0698b0102f2039c64c8ab3223e340a069c17906420d340d180d30dfa252c19585bf03fa15c4914878b0d8e205435586170cc220ec0b6417982f20c842858a2882f3065c09c810302f1065e0cb807b02da0c843b4811b224e28a20cbc34d02ba065c19080d3069a22543c5881516020eac33d41978642034c2b8815d12962c020c8c07b19dd06364af83d6830f345c0238a56819341cc866800720e10306060809901910616032905282ff12241f3849b0b5605ca0bdc1eb216903f607e80bc82f3)) (q (ReplayFast.packedGroup 6 0x2540718f0301321bd43c788090bde17243c4877d12be0b7425a80710855000e68b8003189d021e01580050cb6013c03e88950f1e2024006865f0bd90216006802b000a196c027808480fb0034002865b009e00ac07b807d051a141c05e8085865604143c788090f16205404285ec80fb03dc002865b009e069c006802b1cb2197c76d80bd12be01f2035c06b166d01f6283865b051a03dc100883109a2125403e82a4801b03f428380050cb6013c10c895f07d204143c887e5001a0264075849500fb1a4404890c6801b001432d804f01fa141c07180ad12be0fa41ad8219020a1e243be84ab017602547818a47023610a4038800d00e610640af80f9020e10941f784e680e307cc0fd8517060a4344524406f92be0fa2033c2e3001d013e10e807d01460542011c09501863ebc0c3877306e9001601182e9000a013c05f82d2809f008c0ff81f4806f3c2c10b8e5480630f04047878304ee3f8c81986ce804b28bc2878da0800b00c40f684f30046326401283c1000a07a433d80450f4a12141874031804a00c401b80c30786011610982191d1500de011802500b600dc279403180460094018805b1d7e00de05781eb003601d2018c0f100e20092011c02501ce008c01b804f0a0e019c018806f008a0bfa018c04f0a0e039c04a80310046019c09c807901ce013c283802500de42d404a8ea501c6011467187ab1a4a0ce4203800e808b019c01180e7009e141c037804480f30254005406781ce0094011804f0a0e07ac033822d05c6003c01b850b05ba013419f82f30456257441e80790d66213c0fd869300ee024c2b2817f096901de359884f0a0e05a403b84b480f334fc1e38c2880ef1acc2a783d880e700341f3848e80cf0254018404d809a03c2027c0370046009402781eb0a160b8c00a83490099013e07380230272019c09d81b1004a01bc0278037021200541a48071878600f2037c09503e20f2c0b44067809e00dc0118025012a06240c08119023604e4084800f0692019c24281f1021e0b0a033c2ff123247a2027c023216900de027850b05c600da027c30d00463f3402781cf013228fa027c30d00460c8c00789e10646003c171830d1f9a0c72026c3c71d7d00de01b800e808f02cc6e8404582ea038a00bc0951d42101412080171a560482011c1ed004a011416a806f03d2039c115804d008a256c01181ed03d2009404a804f008e0bcc8398066808f256c011834520a6141c023406781ce08ac116807303d20bcc17d81f9134213bc0d880cb022a019c0b9833904e2003c7218a7704fe03d2033c0e7045a48841a483db04c61ba41388a7701ea030404683cd034203a2027c04512b6008c0f489130136141c3e58047883202b2022c95b004607a40738095008a0d1419f850702d2038c42f8f030c72057c0f4809b0932122a022c07303d2039c04a80471e06038c0228507082e0d241ca825c808f04d40f4822b05e607e4424809b09de11fc08a402780f20f043c140238046011c0134005800a00f2013c00f13c20c740028eff007a125c0138e808047008c023c1e90a8a07b42798025006e00141e0803d8a52085c7ac403786460cbc51f4027818216fc0464025804a009c219895f0355009e0228037004e07b4073821d004a141c07e8403007a24ec82a8b42807b02547408ebf1d8e001429e85331eb100de012830d24ea009428380fd005608f401b8b5a804f009428380bd005600f42b88027008e021c11e40478a0e46741694027807a02bc01380250a0e03f404a8075008e3a0479580f11d8e01c47b9404781ce009428380bd012a24ec1958b43247e2d6c129810b01f6393c1d2403d812a07c4013c0250a0e03f404a81eb004e07a46e88d8d1b1214f4073821d1d86098c4af8014804f009c11e80250a0e02f407e802b16b60cac01bc889173210cc0ed4027804a0b94283806101ce087491f807722ba0d22012c095004a057407e80e7043a009c0f581e9006e362471c8eaf008e016468b82f924421d6c242872b127900de012815d004e0b940f481eb01ce087491f80770682003c07e81c7006e185c13a803d0a5e46140ca403d812a00ec8c2808f00b23af201bc1e901ce025401b803b045a0e7c7d680591dad00ee04a84eb00b2060a01bc03b0a5e19c433684d2804f009401b815d01ce087407e815b012a009c05781ed020600f404d8075001e0cdc033809d19de3b041cd8f4f008e04740f28f430e9a013c8c9409d806e056c012815d01fa009c05781ed020600f403380e7043a025404e803b1dae011c32785090a09027601b815b004a057407e8027015e07b4081803d00ce151c04e834f1ae502762a380950d2e1d4c39585051bde1d941be4067807a02546c48e391bd6011c0334097880e033a013c025006e025c0868025006e057404b826301ce087407e809d0352009c91080a91d863d2c71382151f1502a604a8ec11bde0854766409d806e00940ae8095012e098c07e8e391d5e37ac2ac8eaf02b606a4013922101da15f204bc0e702ba03f404a800f247e040c0808097230a00c204bce811e5601b613f8294806f009401b862d017a03f430b893b0056058403683d3105d01b6054802a806f00dc0f481ed0cf6009201ec06d1ce200f47a7405981ce08742ac8b2c806f009404a805903e20b940738037043a144403bc0951932) (ReplayFast.packedGroup 6 0x1c0f58025090a003c001803f170600841e3800c804b001c2428024804f000c01f8e28804b004400381df007e0b7481e90bf00470d240738027067d0086001803f01e20a141368d6e800f07ac00384e303be00fc00883b307ba00c40108403089a466c1b2806900520722010c011076600fc01984e3001e008402a802306f2048c10b8ed68047085c7c640218066000c13a8037011e197c2c982171d79007e0818050800f003c00f81eb09c6077c001803f000e13cc01085bb078e00a40c9401f80060a1c041400783be001c0738041000600fc097810306920cfc855869324c6062c7268024803b022c0114007801e000c02486a304ea00aa002c177030d000e003801f00061214007803d008e3bbc01e8007003e000c242800f0002001475f828502cd001600f80030a9e00f40038005083a19c433682df23e600744908d10800b007c3168003007a121401f8005001b0034073403d8006007c24281d5007e219a00fc03d003e001c0ef800303260004271800f007e0a1c0788ebf0ee6016c014403d803e001c00181df01ce00f402080d702ca220436a810309f500f600f803d0766000c00084e3007e00c4160848a807b007c16e801f000e477401e811701c6141c026403d85e6096a00fc00300020172003c2e3007e48b2001c0e7000600f404a801f015e001c0f585890b22121c16b86131fe500f600f81eb0079007e073821d000e01740ef803f003e13cc061879f0ee500f6027829d000e343200fc0450079002e153883c800f001c14c800b0eba083a005c2dd00ba02bc0038299041e001c02e80af003e078c029800b00c1007e14c88af090d002e2c88589000e00fc31590b505320cfc1a482570a0e007c0d9909d0da6002a030c4dd00b9014e02e8053000e0a6401f810f19160bcc26e8f291a061b848a2405d807e016604a81f080a7001c14c805300b205c4057848680b3078c81c4053800e00fc0f8867b02621d72003c03f091e013c14d80070c12014c672900712c5014e01f8fb0809f00fc09c404d8f8a0d22024c28b125d011e13c806c807f01ec008403b85c60d2201ac419016900c6297808909d6197c01d40298cbe0162013c6b1000e1acc316854f08fe009493184d303f607e4115822d0c06108441e84b507060392012c3512079006e8eb800e802b041c1c783e70746008a000c3d503d607b409c81e303d604240008041090a07b426e84b102d2006c28384dd001e3ca481b90b501f206c400a8081078900062b08000804703e427340118006039a002c011000a019200bc1110ba500461d98011090a040c8ce800f002a46740078507190a013200ac1eb021e070c16140118766121408181090d7a02b40718417070a02e40968015078e13ca006c21d0045002e13e80b4800b07ac0578074800700440318003000a12bc00b81e9004a011c1e183bd00523adc005800d004e098c149829f011e09dc2ff80cd106e1cec39e8751102e46cc4198eae804f001425781e9008e0ef41e18eb70016003418d800f004e0a2c13a816702ca023a013c005095e07a402383bd07863adc005800d001e186c18d8eaf05e221ac16c8e9f004e42148e34027801e30a424080a10e9d002e0f480050cb60254005848503aa11fc0078e2104ee023c1398eaf05e216cc751886b05b2034450340258006004400b81e9063608b400280630cb60f1c32f805d00aa0b8c28582dd002a0cfc35881fb00ed005e0088003012a07c40308027000a004411a8003095a018c3338663001a005c75b8031006a00940038230806b1744291808f0092059a018c01101b9009600286671d6e488411a809503e23abc53b80350826014c0e08030802f00143338663001a196c04a848503aa11fc13b808f04d2005c71b803f1d45005e0668269128e31242a1873706de3e8a008c00503d602bc00880890cc632f2008c0110212018c002865b021e11d40088017045602bc0f681eb0006003c1da83c3004a0f2c1a38168802f0a64027401180c6001432d847518e208b4057810f03da07ac04d82f3040e004400e8261002e123c002865b021e07ac057809b04c211d404a854d158a06043f7850702ad018e03581e9000a018c1f2406b8006018c032c05b09e5018e00281eb015e3bbc3318192809f08b404a82f304be081a005c2a1001500ae6fe82171bb1003645c8eb08007000c006832b017a0c8c007830d13c10036001830d000a196c0278b43247e24ec129800d00c643cc34e822d014e0f6c048815307da12d2006c003001a01f4027893b247e2d0c01581ad050100ae05e8b550d0602ac015800516ae3a64354865f056d013e1f4806500d5000e037802b000a196c027807d112a1e3c404800d0bda15c404280bd0a0e025407180ad1e0602ec04c8003012210940c280c707de292c65680b7013e0e3c2f080728007021405e8507015a00ac002865b009e01f444a800d01c6021c37a878f101217bc2e486bf0832000c79f8f631f421ac4359817308fe213c2a7849d00e1000e04280bd0a0e02b401580050cb6013c03e88950f221e2c3af800d012a038c20c86bf0806021c3c788090bda15cc37a85ef0aaa172c2e4807f0e662224055821d06ce30843db871f0e461d242fd80031d8e3b5c35886b302e611fc2a7849d1d8201c604280bd0a0e02b401580050cb6013c03e8895001a))) (q (q (ReplayFast.packedGroup 4 0x77c1d9806704c6039c2e7821d0009001e00981df00ce001c35e8c84802700341ee8067002600ec13186b10d660fc47d886b30c5a141c244863507ce09c41b185a90bba00d2009c00300761a7c0ef800d00720ecc0338263219e40f4073833f043a004c8e38c291bee04f469f8187082604fc71d40138aa2498c1268132801f0f747fe80570069003600181df00ce098c7d88867219e40f4006854f08fe039c01180090aee005c025850701be418411691f3002600641bf845f014a03ca006c0e703be0ecc00182f900ce098c00680ff00110036001821d219e098c27d8349067e1b5434f82eb023e471c7d78c291a7e061c6ea8e2f102238ea002c0030a5203c40178004800f000c2368003000e002475f85291c663f941628592800f000c29484131d0100160018ebf01e2061c7194003800a04240014005809e0b8c001c00f000a00fc03c8003042e025a002c1df03d600fc00380c3001e000c0028ebf04da017a002c033078e00143b94007800e077c0f5800d004200fc073801f0a5d00860f581df000e003401080e7003e13aa010c1eb03be001c00680210066039c0028183003f08ac00f402187660042006c00f001a085c013400d801e000c0108025001a023c1398166804b000c10b8e968043000c1e183c71e1100360168004800f) (ReplayFast.packedGroup 3 0xc207401584c6010a009c2631439003e13188e0801b07ec073400b800639c2004c0031c61001e03d8059000b00440f49085001a001c35e8507000a04bc094800907ba077c00586270c6a062c0998871071e00541ce85b10069003600380168013001c0028067116e000c6428008800f001c002803b0a0e019c131800b0316257400686270c6a04ca006c06704c6001401d8507000e002c4ae818b1502047a005c0f9020e20f4005800e800f001424281df007600142838a810792010407c837f029603bc05c801d1079001600c8013000e00340ef83b300ce098c7d8903d01ce0874002804b1e32418200cc013002f)) (q (ReplayFast.packedGroup 1 0x3ca400885910b32000c0058119158a005400683b88017003c04c8a270025001e00380108013006c008400583d60012001c3b30322002c27680091f9e) (ReplayFast.packedGroup 0 0x9000a001c00080af03da078c0bd81130272))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27452 : (runProg 6 (evenMask 217) (s27452,get4 s27452 0) p27452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h44 h76 h82 h84 h86 h88 h96 h104 h106 h110 h118
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1070 u86 86),(R Z5091 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,Z5862,Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z7107,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u6 (R u1 Z201 1) 6),Z4184,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨Z1303,Z5191,Z1303,Z1303⟩,⟨(R u106 Z2171 106),(R Z6195 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3124,(R (R Z7246 u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z497 76),(R Z4548 u96 96),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1493,Z5583,Z1493,Z1493⟩,⟨(R u44 Z2466 44),Z6547,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3291 127),(R Z7584 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4808,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1752 106),(R Z5750 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2673 u20 20),(R Z6755 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3593,(R Z7746 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1150 u24 24),Z5118,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2001 u40 40),Z5970,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u42 42),(R Z7167 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u22 (R u6 Z267 6) 22),Z4366,(R u22 (R u6 Z267 6) 22),(R u22 (R u6 Z267 6) 22)⟩,⟨Z1327,Z5470,Z1327,Z1327⟩,⟨(R Z2237 u108 108),(R Z6231 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3194,(R (R Z7270 u82 82) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4605,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z5623,Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6580,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z7633,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z762 15),Z4828,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1800,Z5777,Z1800,Z1800⟩,⟨(R u49 Z2707 49),Z6820,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7817 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1239,(R Z5147 u96 96),Z1239,Z1239⟩,⟨(R u104 Z2065 104),Z6019,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3024 63),(R Z7191 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4426 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1383,(R Z5532 u96 96),Z1383,Z1383⟩,⟨Z2319,(R Z6335 u110 110),Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R Z7341 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4688,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5670,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2547 49),(R Z6623 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z7674 u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4859,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z1832 44),Z5803,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u22 Z2769 22),(R Z6854 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3688⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,⟨Z1287,Z5166,Z1287,Z1287⟩,⟨(R u104 Z2081 104),(R Z6154 u110 110),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3086,(R Z7226 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R Z4513 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1430 76),Z5553,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2369 u42 42),Z6454,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3257 127),(R Z7440 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u6 Z691 6),Z4728,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1631 u24 24),(R Z5720 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),(R Z6702 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R Z7708 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z4878,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1873,Z5825,Z1873,Z1873⟩,⟨(R u127 Z2849 127),(R Z7044 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1075,(R Z5104 u96 96),Z1075,Z1075⟩,⟨Z1932,Z5867,Z1932,Z1932⟩,⟨(R u113 Z2947 113),Z7125,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4318,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,Z5421,Z1307,Z1307⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6203 u82 82),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u63 Z3139 63),(R Z7254 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4566,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1497,(R Z5598 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6558,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),Z7594,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4814,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1761,Z5756,Z1761,Z1761⟩,⟨(R u84 Z2683 84),(R (R Z6762 u82 82) u118 118),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3614,(R (R Z7764 u110 110) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3874,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u88 Z1156 88),(R Z5127 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2009 104),Z5992,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3001 106),Z7171,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4386,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1338 u82 82),Z5484,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u44 Z2247 44),Z6252,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3198,(R (R Z7287 u82 82) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z594 76),Z4614,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u22 Z1514 22),Z5642,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2533 113),Z6591,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,Z7640,Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4838 u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1812,Z5781,Z1812,Z1812⟩,⟨(R u113 Z2738 113),Z6829,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,(R Z7850 u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4006 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1248,Z5152,Z1248,Z1248⟩,⟨(R u104 Z2069 104),Z6028,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z3049 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4456,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1392,(R Z5537 u96 96),Z1392,Z1392⟩,⟨(R Z2345 u110 110),Z6346,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3239 63),Z7352,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4698,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5681,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2551 49),(R Z6660 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7684 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R Z888 u20 20),Z4864,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1845 104),Z5807,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2806,(R Z6861 u118 118),Z2806,Z2806⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4148 u96 96),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1291,Z5179,Z1291,Z1291⟩,⟨Z2099,(R Z6163 u118 118),Z2099,Z2099⟩,⟨Z3093,(R Z7230 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z480 u12 12),(R Z4520 u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5557,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2373 u42 42),(R Z6486 u118 118),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3263 127),(R Z7451 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4757 u96 96),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5724 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6710 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,(R Z7727 u110 110),Z3543,Z3543⟩⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z4890,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1896,Z5829,Z1896,Z1896⟩,⟨Z2859,(R Z7050 u82 82),Z2859,Z2859⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 (R u6 Z1086 6) 22),Z5109,(R u22 (R u6 Z1086 6) 22),(R u22 (R u6 Z1086 6) 22)⟩,⟨(R u6 Z1942 6),Z5871,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u113 Z2956 113),Z7129,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u6 Z249 6),Z4334,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1314,Z5433,Z1314,Z1314⟩,⟨Z2189,(R (R Z6218 u82 82) u110 110),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z7259 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4581,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u22 Z1502 22),(R Z5607 u96 96),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2516 49),(R Z6564 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,Z7604,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),Z4818,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,Z5760,Z1786,Z1786⟩,⟨(R u84 Z2689 84),(R Z6791 u118 118),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3618,(R Z7791 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3880,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5137,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2057 104),Z5998,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u106 Z3005 106),(R Z7176 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4406,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,Z5511,Z1355,Z1355⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6272,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3210,(R Z7291 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u76 Z605 76),Z4634,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u22 Z1518 22),Z5649,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2538 113),Z6600,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7644,Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4849 u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1817,Z5785,Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6837 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1264,Z5156,Z1264,Z1264⟩,⟨(R u104 Z2073 104),Z6107,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3057 127),(R Z7215 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4478,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,(R Z5541 u96 96),Z1398,Z1398⟩,⟨Z2352,Z6412,Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z7386 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4710,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5709 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6668 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3493,Z7688,Z3493,Z3493⟩⟩,⟨⟨(R Z940 u20 20),Z4868,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1851 104),Z5811,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2821 63),(R Z6881 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4158,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1295,Z5183,Z1295,Z1295⟩,⟨(R Z2108 u42 42),(R Z6172 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3110,(R (R Z7236 u82 82) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z484 u42 42),(R Z4532 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1471,Z5565,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6494,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7486 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4762,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5739 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6738,Z2647,Z2647⟩,⟨Z3563,Z7731,Z3563,Z3563⟩⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),Z4895,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1905,Z5853,Z1905,Z1905⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7080 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 (R u6 Z1096 6) 22),Z5113,(R u22 (R u6 Z1096 6) 22),(R u22 (R u6 Z1096 6) 22)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),Z5959,(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨Z2978,Z7142,Z2978,Z2978⟩⟩,⟨⟨(R u22 (R u6 Z261 6) 22),Z4354,(R u22 (R u6 Z261 6) 22),(R u22 (R u6 Z261 6) 22)⟩,⟨Z1320,Z5464,Z1320,Z1320⟩,⟨(R u44 Z2198 44),(R Z6224 u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3164 127),(R Z7264 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4588,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1506,Z5615,Z1506,Z1506⟩,⟨(R u49 Z2524 49),Z6571,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z7629 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),Z4823,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,Z5766,Z1791,Z1791⟩,⟨(R u84 Z2693 84),(R Z6816 u118 118),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3633,(R Z7806 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5142 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 Z2061 104),Z6008,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3010 106),(R (R Z7186 u82 82) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4416,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z5521 u96 96),Z1369,Z1369⟩,⟨Z2300,Z6292,Z2300,Z2300⟩,⟨(R Z3226 u110 110),(R Z7305 u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4676,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1533,(R Z5654 u96 96),Z1533,Z1533⟩,⟨(R u49 Z2543 49),(R Z6616 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,Z7651,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4854 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,Z5790,Z1822,Z1822⟩,⟨Z2764,(R Z6844 u110 110),Z2764,Z2764⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1282,Z5161,Z1282,Z1282⟩,⟨(R u104 Z2077 104),Z6136,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3068,(R Z7219 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),Z4500,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1422 84),Z5546,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2362,(R Z6442 u118 118),Z2362,Z2362⟩,⟨(R u127 Z3252 127),Z7412,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4718,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),(R Z5714 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),(R (R Z6694 u110 110) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R Z7695 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z951 84),Z4873,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1860,Z5815,Z1860,Z1860⟩,⟨(R u127 Z2837 127),(R Z7040 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4174,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1299,Z5187,Z1299,Z1299⟩,⟨(R u106 Z2115 106),(R Z6182 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3120 u108 108),(R Z7240 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4540 u96 96),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1481,Z5577,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6534,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7574 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4767,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1735,(R Z5746 u96 96),Z1735,Z1735⟩,⟨(R Z2669 u20 20),(R Z6751 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3577,Z7738,Z3577,Z3577⟩⟩,⟨⟨Z1063,Z4899,Z1063,Z1063⟩,⟨Z1918,Z5857,Z1918,Z1918⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7098,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1071 u86 86),Z5092,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1924,Z5863,Z1924,Z1924⟩,⟨(R u113 Z2940 113),(R Z7116 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4186,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,Z5192,Z1304,Z1304⟩,⟨(R u106 Z2172 106),(R Z6198 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3127 63),(R Z7247 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4550 u96 96),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1494,Z5584,Z1494,Z1494⟩,⟨(R u44 Z2467 44),Z6548,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3292 127),Z7585,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4809,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1753 106),(R Z5751 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2678,(R Z6758 u82 82),Z2678,Z2678⟩,⟨Z3594,Z7747,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1151 u24 24),Z5121,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2002 u40 40),Z5978,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2992,(R (R Z7168 u110 110) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z300,Z4374,Z300,Z300⟩,⟨Z1333,Z5471,Z1333,Z1333⟩,⟨(R Z2238 u108 108),Z6236,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,(R Z7280 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),Z4606,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1511 22),Z5628,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2529 113),(R Z6587 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,Z7634,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z766 15),Z4829,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1801,Z5778,Z1801,Z1801⟩,⟨(R u49 Z2712 49),(R Z6825 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3642,(R Z7840 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3990,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1241,Z5148,Z1241,Z1241⟩,⟨(R u104 Z2066 104),(R Z6022 u118 118),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3025 63),(R Z7192 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4438,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1388,(R Z5533 u96 96),Z1388,Z1388⟩,⟨(R Z2342 u110 110),Z6338,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3234 63),Z7344,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4692,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1549 u96 96),Z5671,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2548 49),(R Z6624 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z7676 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4860,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z1833 44),Z5804,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u22 Z2771 22),Z6855,(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3697⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4134,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1288,Z5168,Z1288,Z1288⟩,⟨(R u104 Z2082 104),(R Z6155 u110 110),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u44 Z3087 44),(R Z7227 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4514 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5554,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2370 u42 42),Z6456,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3258 127),Z7441,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z4730,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5721 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6703 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3538,(R Z7710 u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z4879,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1885,Z5826,Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z7045 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 (R u6 Z1082 6) 22),Z5105,(R u22 (R u6 Z1082 6) 22),(R u22 (R u6 Z1082 6) 22)⟩,⟨(R u6 Z1933 6),Z5868,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u113 Z2952 113),(R Z7126 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4322,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1308,Z5427,Z1308,Z1308⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6204 u82 82),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3140 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z502,Z4568,Z502,Z502⟩,⟨Z1499,(R Z5599 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6559,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R Z7595 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4815 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨Z2684,(R Z6763 u82 82),Z2684,Z2684⟩,⟨Z3615,(R Z7766 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1158 88),Z5128,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2010 104),Z5994,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3002,(R Z7172 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z314 15),Z4390,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1340 u82 82),Z5486,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u44 Z2248 44),Z6256,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3199,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z599 76),Z4618,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u22 Z1515 22),Z5643,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2534 113),(R Z6594 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7641 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z786 79),Z4839,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1813,Z5782,Z1813,Z1813⟩,⟨(R u113 Z2739 113),Z6830,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,(R (R Z7851 u110 110) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4008 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1259,Z5153,Z1259,Z1259⟩,⟨(R u104 Z2070 104),(R Z6102 u82 82),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z3050 127),(R Z7199 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,Z4466,Z406,Z406⟩,⟨Z1393,(R Z5538 u96 96),Z1393,Z1393⟩,⟨Z2347,Z6402,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z7354,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4704,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5683,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6662,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,(R Z7685 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z917,Z4865,Z917,Z917⟩,⟨Z1847,Z5808,Z1847,Z1847⟩,⟨(R u63 Z2808 63),(R Z6878 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4150,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1292,Z5180,Z1292,Z1292⟩,⟨(R Z2104 u42 42),(R Z6164 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3099,(R Z7232 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4522 u96 96),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1447,Z5558,Z1447,Z1447⟩,⟨(R Z2374 u42 42),(R Z6487 u118 118),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3264,(R Z7459 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R Z720 u110 110),Z4758,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5726 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6711 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z7728 u110 110) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z4891,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1899,Z5832,Z1899,Z1899⟩,⟨Z2860,(R (R Z7051 u82 82) u118 118),Z2860,Z2860⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 (R u6 Z1093 6) 22),Z5110,(R u22 (R u6 Z1093 6) 22),(R u22 (R u6 Z1093 6) 22)⟩,⟨(R u6 Z1943 6),Z5872,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u113 Z2958 113),Z7134,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 (R u6 Z250 6) 22),Z4338,(R u22 (R u6 Z250 6) 22),(R u22 (R u6 Z250 6) 22)⟩,⟨Z1315,Z5441,Z1315,Z1315⟩,⟨(R u44 Z2191 44),(R (R Z6219 u82 82) u110 110),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3154 127),(R (R Z7261 u82 82) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4582,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z5608,Z1503,Z1503⟩,⟨(R u49 Z2517 49),Z6566,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3319,Z7609,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),Z4820,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,Z5762,Z1787,Z1787⟩,⟨Z2690,Z6806,Z2690,Z2690⟩,⟨Z3619,(R Z7793 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3881,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5138 u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2058 104),Z5999,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u106 Z3007 106),(R Z7177 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4408,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1361,Z5517,Z1361,Z1361⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),(R Z6280 u110 110),(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨Z3216,(R (R Z7292 u82 82) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u76 Z612 76),Z4636,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1519,Z5650,Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z6607,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7648 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z793 79),(R Z4850 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨(R Z2750 u118 118),Z6838,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1268,Z5157,Z1268,Z1268⟩,⟨(R u104 Z2074 104),Z6119,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3061 127),(R Z7216 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4482,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z5542,Z1401,Z1401⟩,⟨Z2356,Z6414,Z2356,Z2356⟩,⟨(R u127 Z3249 127),(R (R Z7393 u110 110) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4712,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5711 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6672,Z2594,Z2594⟩,⟨Z3495,Z7689,Z3495,Z3495⟩⟩,⟨⟨(R Z941 u20 20),Z4870,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1854,Z5812,Z1854,Z1854⟩,⟨(R u63 Z2824 63),(R Z6883 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4168,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1296,Z5184,Z1296,Z1296⟩,⟨(R u106 Z2110 106),(R Z6174 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3112,(R Z7237 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4534 u96 96),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1478,Z5573,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6518 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7488 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4763,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R Z5741 u96 96),Z1712,Z1712⟩,⟨Z2658,(R Z6746 u118 118),Z2658,Z2658⟩,⟨Z3566,(R Z7732 u118 118),Z3566,Z3566⟩⟩,⟨⟨Z1023,Z4896,Z1023,Z1023⟩,⟨Z1906,Z5854,Z1906,Z1906⟩,⟨(R (R Z2885 u24 24) u40 40),Z7095,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u22 Z1098 22) u24 24),Z5114,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1977,Z5960,Z1977,Z1977⟩,⟨Z2980,Z7144,Z2980,Z2980⟩⟩,⟨⟨(R u6 Z262 6),Z4356,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1321,Z5467,Z1321,Z1321⟩,⟨Z2229,(R (R Z6226 u82 82) u118 118),Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z7266 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4590,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1507,Z5616,Z1507,Z1507⟩,⟨(R u113 Z2525 113),Z6572,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z7630 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z758,Z4824,Z758,Z758⟩,⟨Z1796,Z5774,Z1796,Z1796⟩,⟨Z2694,Z6817,Z2694,Z2694⟩,⟨Z3635,(R Z7812 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3903,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,(R Z5143 u96 96),Z1235,Z1235⟩,⟨(R u104 Z2062 104),(R Z6015 u110 110),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3011 106),(R Z7187 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4418,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,Z5522,Z1370,Z1370⟩,⟨Z2303,Z6298,Z2303,Z2303⟩,⟨(R (R Z3227 u110 110) u118 118),Z7321,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4678,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1536,(R Z5661 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z6618,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z7656 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4855 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z1826 44),Z5791,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u22 Z2766 22),Z6845,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1283,Z5162,Z1283,Z1283⟩,⟨(R u104 Z2078 104),Z6139,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,(R (R Z7223 u82 82) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),Z4502,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1423 76),Z5547,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2363,(R Z6444 u118 118),Z2363,Z2363⟩,⟨(R u127 Z3253 127),(R Z7419 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4720,Z671,Z671⟩,⟨(R Z1628 u24 24),(R Z5715 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),(R (R Z6695 u110 110) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7696,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z952 84),Z4874,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1863 104),Z5816,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2840 127),(R Z7041 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4176,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1300,Z5188,Z1300,Z1300⟩,⟨Z2121,(R Z6186 u82 82),Z2121,Z2121⟩,⟨(R Z3121 u108 108),(R Z7242 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z491,(R Z4542 u96 96),Z491,Z491⟩,⟨Z1482,Z5579,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6535,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z7575,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4802 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u42 42),(R Z5747 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2670 u20 20),(R Z6752 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3581,(R Z7739 u118 118),Z3581,Z3581⟩⟩,⟨⟨Z1064,Z4900,Z1064,Z1064⟩,⟨Z1919,Z5858,Z1919,Z1919⟩,⟨Z2912,Z7104,Z2912,Z2912⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1072 u86 86),Z5093,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1930,Z5864,Z1930,Z1930⟩,⟨(R u113 Z2943 113),Z7117,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4188,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1305,Z5418,Z1305,Z1305⟩,⟨(R u106 Z2182 106),(R Z6200 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3128 63),(R Z7248 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4552 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1495,Z5585,Z1495,Z1495⟩,⟨(R Z2478 u40 40),(R Z6555 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),(R Z7586 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4811,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1755 106),(R Z5752 u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2681,(R (R Z6760 u82 82) u110 110),Z2681,Z2681⟩,⟨Z3595,(R Z7757 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),Z5123,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2004 104),Z5986,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z2994 106),(R Z7169 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4378 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1335 u82 82),Z5472,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2240 u108 108),Z6244,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3196,(R (R Z7281 u82 82) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),Z4607,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1512,Z5638,Z1512,Z1512⟩,⟨(R u113 Z2530 113),(R Z6588 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z7637,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z767 15),Z4834,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z5779,Z1808,Z1808⟩,⟨(R u49 Z2717 49),(R Z6827 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3644,(R Z7842 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3994,Z88,Z88⟩,⟨Z1242,Z5149,Z1242,Z1242⟩,⟨(R u104 Z2067 104),(R Z6023 u118 118),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u63 Z3037 63),(R Z7193 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4448,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1389,(R Z5534 u96 96),Z1389,Z1389⟩,⟨(R Z2343 u110 110),(R Z6342 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3237 63),(R Z7349 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4694,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5676,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),Z6628,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7682 u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u22 Z881 22),Z4862,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1834,Z5805,Z1834,Z1834⟩,⟨(R u22 Z2773 22),(R Z6859 u110 110),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3699⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4142,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1289,Z5170,Z1289,Z1289⟩,⟨Z2083,(R Z6156 u110 110),Z2083,Z2083⟩,⟨(R u44 Z3088 44),(R Z7228 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z455,(R Z4516 u96 96),Z455,Z455⟩,⟨(R u84 Z1435 84),Z5555,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2371 u42 42),Z6460,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3259 127),(R Z7442 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z709,Z4753,Z709,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5722 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6704 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,(R Z7719 u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u84 Z1004 84),Z4881,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z5827,Z1893,Z1893⟩,⟨(R u127 Z2852 127),(R Z7047 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1083 22),Z5106,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u6 Z1934 6),Z5869,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u113 Z2953 113),Z7127,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4326 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1310,Z5429,Z1310,Z1310⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6210 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3151 127),(R Z7256 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4574,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1500,(R Z5604 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R Z6562 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3316 u96 96),Z7596,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z749 79),Z4816,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1770,Z5758,Z1770,Z1770⟩,⟨Z2687,(R Z6777 u118 118),Z2687,Z2687⟩,⟨Z3616,(R Z7768 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1159 88),Z5129,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2016,Z5995,Z2016,Z2016⟩,⟨(R u106 Z3003 106),(R Z7173 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4400,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z5495,Z1341,Z1341⟩,⟨(R u44 Z2250 44),Z6260,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3200,(R (R Z7289 u82 82) u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z602 76),Z4620,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1516,Z5645,Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R Z6595 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,Z7642,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z788 79),Z4844,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1814,Z5783,Z1814,Z1814⟩,⟨(R u113 Z2743 113),(R Z6835 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,(R Z7852 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1260,Z5154,Z1260,Z1260⟩,⟨(R u104 Z2071 104),(R Z6103 u82 82),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z3051 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4468,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z5539 u96 96),Z1394,Z1394⟩,⟨Z2350,Z6406,Z2350,Z2350⟩,⟨(R u63 Z3244 63),(R Z7360 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4706,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5707,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6663,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,Z7686,Z3488,Z3488⟩⟩,⟨⟨Z935,Z4866,Z935,Z935⟩,⟨Z1848,Z5809,Z1848,Z1848⟩,⟨(R u63 Z2814 63),(R (R Z6879 u110 110) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4152,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1293,Z5181,Z1293,Z1293⟩,⟨(R Z2105 u42 42),Z6168,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3101,(R (R Z7234 u82 82) u110 110),Z3101,Z3101⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4524 u96 96),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1469,Z5562,Z1469,Z1469⟩,⟨Z2401,Z6490,Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R (R Z7484 u110 110) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4759,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5727 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6731 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,(R Z7729 u110 110),Z3560,Z3560⟩⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z4893,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1900,Z5833,Z1900,Z1900⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7052 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1094 22),Z5111,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u6 Z1944 6),Z5914,(R u6 Z1944 6),(R u6 Z1944 6)⟩,⟨Z2961,(R Z7135 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u6 Z258 6),Z4346,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1317,(R Z5454 u96 96),Z1317,Z1317⟩,⟨(R u44 Z2192 44),(R (R Z6220 u82 82) u110 110),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3162 127),(R Z7262 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4584,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1504,Z5613,Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z6568,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7627 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),Z4821,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1788,Z5763,Z1788,Z1788⟩,⟨(R u84 Z2691 84),Z6809,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3620,(R Z7794 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3882,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u88 Z1218 88),(R Z5139 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2059 104),Z6000,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u106 Z3008 106),(R Z7180 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4410,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,Z5518,Z1364,Z1364⟩,⟨(R u44 (R (R Z2266 u12 12) u42 42) 44),(R Z6286 u118 118),(R u44 (R (R Z2266 u12 12) u42 42) 44),(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,⟨(R (R Z3224 u110 110) u118 118),Z7295,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4638,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u22 Z1520 22),Z5652,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2541,Z6608,Z2541,Z2541⟩,⟨Z3399,Z7649,Z3399,Z3399⟩⟩,⟨⟨Z811,(R Z4851 u96 96),Z811,Z811⟩,⟨(R u44 Z1820 44),Z5787,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u22 Z2757 22),Z6839,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1273,Z5159,Z1273,Z1273⟩,⟨(R u104 Z2075 104),Z6123,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3062 127),(R Z7217 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4492,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,Z5543,Z1407,Z1407⟩,⟨Z2357,Z6416,Z2357,Z2357⟩,⟨(R u127 Z3250 127),(R Z7395 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4714,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5712 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6690 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,(R Z7693 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z948 84),Z4871,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z1856 104),Z5813,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2826 63),(R Z7037 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4170,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1297,Z5185,Z1297,Z1297⟩,⟨(R u106 Z2112 106),(R Z6175 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3118 u108 108),(R Z7238 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4536 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1479,Z5575,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6522,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7567,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4764,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u42 42),(R Z5743 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2664,Z6747,Z2664,Z2664⟩,⟨Z3572,Z7733,Z3572,Z3572⟩⟩,⟨⟨(R u22 Z1025 22),Z4897,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1911,Z5855,Z1911,Z1911⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7096,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5116 u96 96),Z1129,Z1129⟩,⟨Z1989,(R Z5962 u82 82),Z1989,Z1989⟩,⟨(R Z2986 u42 42),Z7149,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u22 (R u6 Z263 6) 22),Z4358,(R u22 (R u6 Z263 6) 22),(R u22 (R u6 Z263 6) 22)⟩,⟨Z1324,Z5468,Z1324,Z1324⟩,⟨Z2235,(R (R Z6228 u82 82) u118 118),Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R (R Z7268 u82 82) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4602,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1508 22),Z5619,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2526 113),Z6578,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z7631,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),Z4825,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1798,Z5775,Z1798,Z1798⟩,⟨Z2700,Z6818,Z2700,Z2700⟩,⟨Z3637,(R (R Z7813 u110 110) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,(R Z5144 u96 96),Z1236,Z1236⟩,⟨(R u104 Z2063 104),(R Z6016 u110 110),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3013,(R Z7189 u82 82),Z3013,Z3013⟩⟩,⟨⟨Z349,Z4420,Z349,Z349⟩,⟨Z1371,Z5530,Z1371,Z1371⟩,⟨Z2304,Z6302,Z2304,Z2304⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7330 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4680,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1545,(R Z5662 u96 96),Z1545,Z1545⟩,⟨(R u49 Z2545 49),Z6619,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,Z7657,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4857 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z1827 44),Z5792,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2767,(R Z6846 u118 118),Z2767,Z2767⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1285,Z5163,Z1285,Z1285⟩,⟨(R u104 Z2079 104),Z6140,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u44 Z3079 44),(R Z7224 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5549,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2364,Z6446,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z7423,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u6 Z688 6),Z4724,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1629,(R Z5716 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2621 113),(R (R Z6696 u110 110) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3506,(R Z7701 u110 110),Z3506,Z3506⟩⟩,⟨⟨Z969,Z4875,Z969,Z969⟩,⟨(R Z1868 u108 108),Z5823,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2846 127),(R Z7042 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩,⟨⟨⟨Z194,Z4178,Z194,Z194⟩,⟨Z1301,Z5189,Z1301,Z1301⟩,⟨Z2135,(R Z6190 u82 82),Z2135,Z2135⟩,⟨(R Z3122 u108 108),(R (R Z7244 u82 82) u110 110),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4544 u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1490,Z5581,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6536,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7576 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4803,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1737 u42 42),(R Z5748 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2671 u20 20),(R Z6753 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3589,Z7742,Z3589,Z3589⟩⟩,⟨⟨Z1065,Z4901,Z1065,Z1065⟩,⟨Z1920,Z5859,Z1920,Z1920⟩,⟨(R u49 Z2920 49),(R Z7105 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1074 u86 86),Z5103,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u6 Z1931 6),Z5865,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u113 Z2946 113),(R Z7124 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4314,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1306,(R Z5420 u96 96),Z1306,Z1306⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6202 u82 82),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 Z3137 63),(R Z7249 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4554,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1496,Z5586,Z1496,Z1496⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6556 u110 110),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3295 127),Z7587,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4813,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1756 106),Z5755,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u84 Z2682 84),(R Z6761 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3613,(R Z7763 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R Z1154 u24 24),Z5125,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2007 104),Z5990,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z2997 106),(R Z7170 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4381,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1336 u82 82),Z5477,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2241,Z6248,Z2241,Z2241⟩,⟨Z3197,(R Z7282 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z593 76),Z4610,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1513,Z5641,Z1513,Z1513⟩,⟨(R u113 Z2531 113),Z6590,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z7639 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z768 15),Z4836,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,Z5780,Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6828,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,(R (R Z7849 u110 110) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1247,Z5151,Z1247,Z1247⟩,⟨(R u104 Z2068 104),Z6026,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3045 127),(R Z7196 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4454,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1390,(R Z5536 u96 96),Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R Z6344 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3238 63),(R Z7351 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4696,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1551 u86 86),Z5678,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2550 49),(R Z6659 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R (R Z7683 u110 110) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u22 Z882 22),Z4863,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u44 Z1838 44),Z5806,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2774,Z6860,Z2774,Z2774⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4146 u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1290,Z5178,Z1290,Z1290⟩,⟨Z2096,Z6159,Z2096,Z2096⟩,⟨(R u44 Z3091 44),(R Z7229 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z459,(R Z4518 u96 96),Z459,Z459⟩,⟨(R u76 Z1436 76),Z5556,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2372,Z6482,Z2372,Z2372⟩,⟨(R u127 Z3261 127),Z7443,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z718 u70 70),Z4754,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5723 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6706,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R Z7721 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u84 Z1006 84),Z4889,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1894,Z5828,Z1894,Z1894⟩,⟨Z2855,(R (R Z7049 u82 82) u110 110),Z2855,Z2855⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u6 Z1084 6) 22),Z5107,(R u22 (R u6 Z1084 6) 22),(R u22 (R u6 Z1084 6) 22)⟩,⟨Z1941,Z5870,Z1941,Z1941⟩,⟨(R u113 Z2955 113),Z7128,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4330,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1311,(R Z5432 u96 96),Z1311,Z1311⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6212 u82 82),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3152 127),(R Z7257 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4576,Z512,Z512⟩,⟨Z1501,(R Z5605 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2515 49),(R Z6563 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z7601 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z4817,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1782,Z5759,Z1782,Z1782⟩,⟨(R u84 Z2688 84),Z6782,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3617,(R Z7774 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,Z5136,Z1181,Z1181⟩,⟨Z2029,Z5996,Z2029,Z2029⟩,⟨Z3004,(R Z7175 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z328 79),Z4402,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,Z5504,Z1343,Z1343⟩,⟨(R u44 Z2259 44),Z6264,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3201,(R (R Z7290 u82 82) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z603 76),Z4630,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u22 Z1517 22),Z5648,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2537 113),Z6598,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,Z7643,Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4845,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1815,Z5784,Z1815,Z1815⟩,⟨(R u113 Z2744 113),Z6836,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4014,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1262,Z5155,Z1262,Z1262⟩,⟨(R u104 Z2072 104),(R Z6104 u82 82),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z3056 127),(R Z7201 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4470 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,(R Z5540 u96 96),Z1395,Z1395⟩,⟨Z2351,Z6410,Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7375 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4708,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5708 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6667 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R Z7687 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R Z938 u20 20),Z4867,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1850 104),Z5810,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2815 63),(R Z6880 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4154,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1294,Z5182,Z1294,Z1294⟩,⟨(R Z2107 u42 42),(R Z6170 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3108,(R Z7235 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4530 u96 96),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1470,Z5564,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6492,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7485 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4760,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5728 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,Z6735,Z2645,Z2645⟩,⟨Z3561,(R Z7730 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u84 Z1016 84),Z4894,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1901,Z5834,Z1901,Z1901⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7066 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 (R u6 Z1095 6) 22),Z5112,(R u22 (R u6 Z1095 6) 22),(R u22 (R u6 Z1095 6) 22)⟩,⟨(R u104 Z1951 104),Z5950,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2965,Z7136,Z2965,Z2965⟩⟩,⟨⟨(R u22 (R u6 Z259 6) 22),Z4350,(R u22 (R u6 Z259 6) 22),(R u22 (R u6 Z259 6) 22)⟩,⟨Z1318,(R Z5462 u96 96),Z1318,Z1318⟩,⟨(R u44 Z2197 44),(R Z6222 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3163 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4585,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u22 Z1505 22),Z5614,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2522 49),Z6570,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3321,(R (R Z7628 u110 110) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z754 79),Z4822,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1789,Z5764,Z1789,Z1789⟩,⟨(R u84 Z2692 84),(R Z6814 u110 110),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3632,(R Z7796 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5140 u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2060 104),Z6007,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z3009,(R Z7185 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z343 79),Z4414,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,Z5520,Z1366,Z1366⟩,⟨Z2295,(R Z6288 u118 118),Z2295,Z2295⟩,⟨(R Z3225 u118 118),Z7296,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4646,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1532,(R Z5653 u96 96),Z1532,Z1532⟩,⟨(R u49 Z2542 49),(R Z6615 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R Z7650 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4853 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1821,Z5788,Z1821,Z1821⟩,⟨Z2761,Z6840,Z2761,Z2761⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,Z5160,Z1274,Z1274⟩,⟨(R u104 Z2076 104),Z6135,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3063 127),(R Z7218 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4498,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5545,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2358,Z6438,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7397 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4716,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5713 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6691 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7694,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z949 84),Z4872,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z1857 104),Z5814,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2834 127),(R Z7038 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4172,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1298,Z5186,Z1298,Z1298⟩,⟨(R u106 Z2113 106),(R Z6176 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3119,(R Z7239 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z488 76),(R Z4538 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1480,Z5576,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6530,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),Z7568,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4766,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1734 u42 42),(R Z5745 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,(R Z6749 u82 82),Z2668,Z2668⟩,⟨Z3575,(R Z7737 u110 110),Z3575,Z3575⟩⟩,⟨⟨(R u22 Z1027 22),Z4898,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1912,Z5856,Z1912,Z1912⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7097,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1141,Z5117,Z1141,Z1141⟩,⟨Z1990,Z5968,Z1990,Z1990⟩,⟨(R Z2989 u42 42),(R Z7150 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u22 (R u6 Z264 6) 22),Z4362,(R u22 (R u6 Z264 6) 22),(R u22 (R u6 Z264 6) 22)⟩,⟨Z1326,Z5469,Z1326,Z1326⟩,⟨(R Z2236 u108 108),(R Z6230 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,(R Z7269 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4604,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1509 22),Z5621,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2527 113),Z6579,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z7632 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),(R Z4827 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1799,Z5776,Z1799,Z1799⟩,⟨(R u49 Z2706 49),Z6819,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7815 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1238,(R Z5146 u96 96),Z1238,Z1238⟩,⟨(R u104 Z2064 104),Z6018,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3018,(R Z7190 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z353,Z4422,Z353,Z353⟩,⟨Z1382,Z5531,Z1382,Z1382⟩,⟨Z2318,Z6314,Z2318,Z2318⟩,⟨(R (R Z3229 u110 110) u118 118),Z7332,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z618,Z4686,Z618,Z618⟩,⟨(R (R Z1547 u86 86) u96 96),Z5663,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),(R Z6622 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R Z7665 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4858 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,Z5802,Z1828,Z1828⟩,⟨(R u22 Z2768 22),Z6853,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3686⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,⟨Z1286,Z5164,Z1286,Z1286⟩,⟨(R u104 Z2080 104),Z6147,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u44 Z3085 44),(R (R Z7225 u82 82) u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1429 84),Z5550,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2368,Z6448,Z2368,Z2368⟩,⟨(R u127 Z3256 127),(R Z7432 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u6 Z689 6),Z4726,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R Z1630 u24 24),(R Z5719 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),(R Z6700 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3528,Z7702,Z3528,Z3528⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z4877,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z7043 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z4182,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1302,Z5190,Z1302,Z1302⟩,⟨(R u106 Z2170 106),(R Z6194 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3123 u108 108),(R Z7245 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4546 u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1491,Z5582,Z1491,Z1491⟩,⟨Z2454,Z6540,Z2454,Z2454⟩,⟨(R u63 Z3274 63),Z7577,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4804,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1749 106),(R Z5749 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2672 u20 20),(R Z6754 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3591,(R Z7744 u110 110),Z3591,Z3591⟩⟩,⟨⟨Z1069,Z4903,Z1069,Z1069⟩,⟨Z1922,Z5860,Z1922,Z1922⟩,⟨(R u49 Z2921 49),Z7106,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27452 ok27452)
