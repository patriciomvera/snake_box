import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s28017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 1098993765584830546) (lf 57349)) (node (lf 1466531) (lf 7896161322331974303790) (lf 1466531) (lf 1466531)) (node (lf 12249124504285802430476) (lf 882810542673657912) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175194287) (lf 7453331363877431509012) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 954870333050617872) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 9150593972437638709312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1044956066809110620) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 909830483788398628) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243039678521843730) (lf 1008922877850550356) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 16711622839) (lf 1004393985495842824) (lf 16711622839) (lf 16711622839)) (node (lf 8389402717) (lf 7231952413996934955016) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 882806686598234160) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 8043744265628499492880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 12818186276) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 8560090967907697573900) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 1044936275599687736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 3825524773) (lf 9298023804341949300790) (lf 3825524773) (lf 3825524773)) (node (lf 7583965263) (lf 945863680263340100) (lf 7583965263) (lf 7583965263)) (node (lf 111225344864161882050265136) (lf 1044916484390387732) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3154255887) (lf 878307492130979886) (lf 3154255887) (lf 3154255887)) (node (lf 63225878470707) (lf 8265123242996786741326) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151175) (lf 8559919828922833928200) (lf 5839151175) (lf 5839151175)) (node (lf 8121131113) (lf 111057922768932) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537312389) (lf 1117015865977405536) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 882810539720867852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 7453367386077380771848) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056415) (lf 1044942872669356080) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615890572) (lf 7084369465202851627036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503909063) (lf 14966161444) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 9002893890470824935436) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 1044938474622943292) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 7046897713) (lf 8855392020763685584954) (lf 7046897713) (lf 7046897713)) (node (lf 102158438020456222074355730) (lf 1004423676470984774) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 91264834125860) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398541) (lf 1008906383028650038) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443220147) (lf 8855419056655101018196) (lf 16443220147) (lf 16443220147)) (node (lf 189124053827668) (lf 882780298319003656) (lf 189124053827668) (lf 189124053827668)) (node (lf 8389615707) (lf 91264834207782) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416376969) (lf 8043564121643404345360) (lf 12416376969) (lf 12416376969)) (node (lf 16980123837) (lf 122605478903828) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 666609713080860684) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 7248412720) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 8855364982673246896156) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 1004418176765280294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016103) (lf 9003056020057410568204) (lf 16712016103) (lf 16712016103)) (node (lf 3375425) (lf 945863681135755332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1140924421) (lf 3375485) (lf 1140924421) (lf 1140924421)) (node (lf 8633913991695749628042) (lf 7896161332227578953792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820755) (lf 122609640030288) (lf 6241820755) (lf 6241820755)) (node (lf 13724936103172250566740) (lf 127550328537124) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570207763) (lf 1116998268757737507) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 9298276023513268551766) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 801715503818473480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 909818389563260966) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 8265006115321614434320) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241712) (lf 1004413777510744084) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 747674507178983436) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 846777890384609336) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 9298239962830412316700) (lf 10805813393) (lf 10805813393)) (node (lf 7315628107) (lf 122608834625584) (lf 7315628107) (lf 7315628107)) (node (lf 68727060930667) (lf 828743699055116308) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293511) (lf 8560235117180634153034) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 6912598055) (lf 9150539919346505515054) (lf 6912598055) (lf 6912598055)) (node (lf 100949364644900102929465414) (lf 101161445752888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 846758101054357524) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1080953530431176720) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 9298276011418640646208) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319301) (lf 127558314983528) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 1044938474622779428) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312403) (lf 981902379597906006) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 909801897895477256) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 8117396129536604045320) (lf 6241820701) (lf 6241820701)) (node (lf 1007711) (lf 1044936275599491120) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 9298122862643030704144) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295801989) (lf 108858027065380) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 8117396131735627300876) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 9002956965054864048184) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 3288653833) (lf 9150539923744552026166) (lf 3288653833) (lf 3288653833)) (node (lf 62127843434513) (lf 107764958199876) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 945837292856688660) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956871) (lf 963877534318641198) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 8855446074954330406990) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 666607514862911496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950943288) (lf 7248412708) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 6420169578360718196752) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 1004411577950584844) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 9002893888271801679880) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 945864778902454320) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 8855274910680699322396) (lf 221199) (lf 221199)) (node (lf 15637995717) (lf 860288695038050342) (lf 15637995717) (lf 15637995717)) (node (lf 15638257831) (lf 8117477196528920117260) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 1044938474891575356) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 10920940896786848202760) (lf 8265105217603160948794) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 133605361361107) (lf 111057050402890) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 1098969576328445988) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429028706310520840) (lf 954870335869190202) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16443187349) (lf 9298167936022699835476) (lf 16443187349) (lf 16443187349)) (node (lf 104575551798932480008470554) (lf 1044909887320260616) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 91266713255974) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416458889) (lf 9297942718657935556624) (lf 12416458889) (lf 12416458889)) (node (lf 16980091037) (lf 1004396185324437524) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668572) (lf 7453151215494289850380) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050865) (lf 1044956066809086000) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 8043735265026314502172) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 1044926379995160614) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621465828) (lf 846758097832935444) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506497) (lf 1044942872938086468) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 1392780) (lf 9150539929242110165056) (lf 1392780) (lf 1392780)) (node (lf 51132995624981) (lf 127550328922192) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662549) (lf 1044932977064558628) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 1135014321366990912) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9150666047623862812768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 891787497708060680) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 91266713518118) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 7822347307946563190800) (lf 14698111123) (lf 14698111123)) (node (lf 869299194305118368) (lf 1004418175557320724) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925351) (lf 747674511205515276) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 7748515317645549535288) (lf 3482023) (lf 3482023))) (node (node (lf 1581217) (lf 9150422825756193669166) (lf 1581217) (lf 1581217)) (node (lf 7315529797) (lf 115461539381296) (lf 7315529797) (lf 7315529797)) (node (lf 7584194661) (lf 81369229557780) (lf 7584194661) (lf 7584194661)) (node (lf 3391821) (lf 9003056054142271029322) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 8265123225404600696878) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 990895278490615868) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186217) (lf 8560172037099036901396) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537246859) (lf 783715955829489692) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446959) (lf 8855392031758801862734) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 5460866824533992112136) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 107757508788260) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 1080981571400237142) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 74774039224328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 7231970428395444469768) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 103359462211632) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572181645) (lf 9298167898639304491024) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 12818448420) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 7305757406889440149516) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 7305793462074738245692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 7046750217) (lf 9150593966940080570422) (lf 7046750217) (lf 7046750217)) (node (lf 62128917192721) (lf 1098986069003329604) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 1098959680724369428) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706443) (lf 1080959579020197934) (lf 13892706443) (lf 13892706443)) (node (lf 16308920467) (lf 9298239990318203011150) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 666607517010395144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 127550597431332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1761431) (lf 8264843985735028801552) (lf 1761431) (lf 1761431)) (node (lf 16980091067) (lf 1004418175020449804) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 945830694042075144) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 945866977925742640) (lf 2105473) (lf 2105473))) (node (node (lf 778255) (lf 8043645193033766928412) (lf 778255) (lf 778255)) (node (lf 15570878660) (lf 882810541465698342) (lf 15570878660) (lf 15570878660)) (node (lf 16577781927) (lf 990868890010124300) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 8560199085085080240196) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380318601250) (lf 9298276008120105762874) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953375891) (lf 1044946177043005514) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 101158828245028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 927848738507571264) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152768077972) (lf 8855419057754612645974) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003542139091) (lf 6789149491433807593480) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 8117396146029278461990) (lf 16846315707) (lf 16846315707))) (node (node (lf 101165137297544) (lf 7600896307069098344464) (lf 101165137297544) (lf 101165137297544)) (node (lf 516151) (lf 860288693830090772) (lf 516151) (lf 516151)) (node (lf 140752589668512) (lf 76969035464716) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018081) (lf 1099005860212703280) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627507527822) (lf 9298113862040845713436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 1098983323579875366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960491) (lf 1044916484390027284) (lf 7449960491) (lf 7449960491)) (node (lf 3195205) (lf 8117513257211776352326) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 95668450910254) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8855401031261475225664) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 134148203995216) (lf 6241820741) (lf 6241820741)) (node (lf 16712114389) (lf 882806686598234148) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161240211) (lf 1008919577168183374) (lf 14161240211) (lf 14161240211)) (node (lf 4362543159) (lf 107764958093380) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605909) (lf 990866690986606600) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 93465736511530) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 8855364976076177129488) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 105013293449236) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 891789696731316236) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 9002893914660080746552) (lf 3260681) (lf 3260681))) (node (node (lf 15101075617) (lf 8265006131814288850990) (lf 15101075617) (lf 15101075617)) (node (lf 7315529741) (lf 14966161456) (lf 7315529741) (lf 7315529741)) (node (lf 7584211051) (lf 1098959680723877908) (lf 7584211051) (lf 7584211051)) (node (lf 3408207) (lf 1098993765584617552) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 9298239972726016966702) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998050958) (lf 909834883244310596) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129454063665) (lf 909808493958610964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 702640716170477700) (lf 1008913529384468508) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703057) (lf 8265105228598277226574) (lf 7583703057) (lf 7583703057)) (node (lf 990909030104334484) (lf 6789032397843495747592) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 108857020432420) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 1008926176385433690) (lf 14295474325) (lf 14295474325)) (node (lf 7010609527555859234970) (lf 76972189581324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 8117414143935113560072) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 1098981670956531760) (lf 2105567) (lf 2105567))) (node (node (lf 8117288054694580748428) (lf 7822203199355556839452) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 120952655151140) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 134155989721284) (lf 882782498147827724) (lf 134155989721284) (lf 134155989721284)) (node (lf 3309861) (lf 7453376421863937851452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 3825508361) (lf 8855301948771138011194) (lf 3825508361) (lf 3825508361)) (node (lf 102158438020456222141603906) (lf 122608834707526) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 846767993437601828) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 1135002774548742190) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685090995) (lf 8855401042256591503444) (lf 12685090995) (lf 12685090995)) (node (lf 8120967253) (lf 74770012209160) (lf 8120967253) (lf 8120967253)) (node (lf 1121531563521933496) (lf 828753594659766310) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642887) (lf 7084333429808762830864) (lf 14429642887) (lf 14429642887)) (node (lf 1581245) (lf 1044957718492545036) (lf 1581245) (lf 1581245)) (node (lf 1843423) (lf 1098953083654373384) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 1098989367538040880) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 9298023790048298139676) (lf 1319055) (lf 1319055)) (node (lf 15570878600) (lf 909832139229970470) (lf 15570878600) (lf 15570878600)) (node (lf 7584161893) (lf 8560235083095773691916) (lf 7584161893) (lf 7584161893)) (node (lf 3391803) (lf 1044942872669454404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 8265069192104676802624) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 111057922941002) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 111055640854564) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 87970662170760) (lf 1008911880586788928) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772796967) (lf 9150593984532266614870) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 747672310303211528) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 882796791798988838) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 7600923328666862616592) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 1004410478975811604) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 909804095509135372) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 1044932977064804402) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346513) (lf 8265123215508996046876) (lf 4362346513) (lf 4362346513)) (node (lf 5436432397) (lf 105015708942384) (lf 5436432397) (lf 5436432397)) (node (lf 16846250187) (lf 6936723450620822208532) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 945866977925791818) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10403029131) (lf 864780748316999696) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 8855419045659984740416) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704818709) (lf 1044950569250971730) (lf 5704818709) (lf 5704818709)) (node (lf 16443547861) (lf 101162317971492) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190509587) (lf 1135020368882270286) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526455) (lf 666607518017028104) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 801715505831755784) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 1044932977064558640) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 8265096187314162008080) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 1099000914557960212) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 990868890009862156) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 8560199078488010473528) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 7822347324439237607470) (lf 352291) (lf 352291)) (node (lf 7315628045) (lf 882810542271004722) (lf 7315628045) (lf 7315628045)) (node (lf 7449731119) (lf 8117396136133673811988) (lf 7449731119) (lf 7449731119)) (node (lf 3211601) (lf 1099005860212703312) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3342675) (lf 1044956067077619804) (lf 90117)) (node (lf 1315106069256880132) (lf 8043735274921919152174) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 882806688410271800) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 846758099175309332) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 963877532305375248) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260750) (lf 9298167925027583557696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785989) (lf 120953527591004) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 103359462211620) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243039678052057092) (lf 1080980471888609364) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1581241) (lf 105012487651336) (lf 1581241) (lf 1581241)) (node (lf 6510321693) (lf 7453313342881852227592) (lf 6510321693) (lf 6510321693)) (node (lf 1056879) (lf 909828284765110320) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 8265105194513416765456) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 107764957872164) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 7231952416195958210572) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 101162318168120) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 2617548809) (lf 7896134305132256542774) (lf 2617548809) (lf 2617548809)) (node (lf 5436465169) (lf 1004418178778546244) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 81371108868116) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301739535) (lf 927837191689322542) (lf 5301739535) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 8855419053356566134862) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7986667591) (lf 630578721870413832) (lf 7986667591) (lf 7986667591)) (node (lf 66528306077753) (lf 115454224498724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295474325) (lf 1135030264486920288) (lf 14295474325) (lf 14295474325)) (node (lf 1548349) (lf 882782499154460684) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 882780299124572168) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056383) (lf 107759387836464) (lf 2056383) (lf 2056383))) (node (node (lf 270363) (lf 9150404801462079504412) (lf 270363) (lf 270363)) (node (lf 14430036103) (lf 134148203995172) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 8560181039900245147660) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 8117513251714218213436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 7046832137) (lf 9150539925943575281722) (lf 7046832137) (lf 7046832137)) (node (lf 120410953392339) (lf 1044943972181205062) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 990883183660941348) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 1008913531129298998) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443138197) (lf 9298140914424935563348) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 909801896485879816) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 945847186716229670) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805747849) (lf 8264925050528321617936) (lf 10805747849) (lf 10805747849)) (node (lf 139101174472861) (lf 860278798225293332) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510321745) (lf 666609713886167052) (lf 6510321745) (lf 6510321745)) (node (lf 8657969217) (lf 134148203872304) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 9150512887853136592924) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 990896932522786854) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145189) (lf 1098955282677858316) (lf 16175145189) (lf 16175145189)) (node (lf 3408193) (lf 9002956971651933814852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12684976269) (lf 8043735284817523802176) (lf 12684976269) (lf 12684976269)) (node (lf 5704933445) (lf 120952655151184) (lf 5704933445) (lf 5704933445)) (node (lf 16712114419) (lf 7248150564) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 1116998271643877440) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 8855446081551400173658) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 828737101985349640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 8560199068592405823526) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 8855301925681393827856) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 81370236452884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 7231871351402665394188) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 8560136028093227171896) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 9298275991627431346204) (lf 12953329821) (lf 12953329821)) (node (lf 6241738765) (lf 111057050353712) (lf 6241738765) (lf 6241738765)) (node (lf 7584194667) (lf 846758097833033748) (lf 7584194667) (lf 7584194667)) (node (lf 3342663) (lf 8560280153176907939914) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 3691307015) (lf 9298113871936450363438) (lf 3691307015) (lf 3691307015)) (node (lf 100949364644900102929465358) (lf 990893079467360312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 882786896194338836) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559947) (lf 1080971122617221136) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288719377) (lf 7896161339924160348238) (lf 3288719377) (lf 3288719377)) (node (lf 117112149942421) (lf 1099005860212703327) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 103361341259812) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220755) (lf 1008923975214694486) (lf 1220755) (lf 1220755)) (node (lf 33539064487979) (lf 74773166686216) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 8560117987306438590472) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 101162317971504) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 8265123208911926280208) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 122608834625572) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 8560117989505461846028) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 990893080339775544) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 7046832167) (lf 8043744286519220420662) (lf 7046832167) (lf 7046832167)) (node (lf 7584096337) (lf 107759388057668) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541480) (lf 9002956945263654748180) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745239183) (lf 981880387217866798) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 9150593980134220103758) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 6789068426640514777096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 134148203872292) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237139) (lf 6862891436130552741904) (lf 1237139) (lf 1237139)) (node (lf 68723839311901) (lf 909832137485139980) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135028616763703452) (lf 909801896888844296) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958111) (lf 1044943972181000240) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 9150422815860589019164) (lf 778267) (lf 778267)) (node (lf 13356277897) (lf 1004403883113906214) (lf 13356277897) (lf 13356277897)) (node (lf 16040911047) (lf 8560199054298754662412) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 9002902928456405270596) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786848186376) (lf 9150548933142830039098) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 120410819158163) (lf 122609103142986) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 93461709930532) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 963877535123947578) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443220117) (lf 9150666041026793046100) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357961242) (lf 74774038741000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 1098969576328527910) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302433935496) (lf 7084369458605781860368) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16980091037) (lf 105013292957716) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095008) (lf 666609716033650700) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050849) (lf 120953527566384) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826967) (lf 8265096193911231774748) (lf 1826967) (lf 1826967)) (node (lf 981897982089117834) (lf 105014501408806) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 882786895388770324) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 9003056050843736145988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9731907717) (lf 3359103) (lf 9731907717) (lf 9731907717)) (node (lf 12617859212) (lf 9298113881832055013440) (lf 12617859212) (lf 12617859212)) (node (lf 64327135158341) (lf 127558314950736) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 97863783039012) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 954876383787122766) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9298240000213807661152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 909801896485978120) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 8560280133385698639910) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 7896134284241535614992) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151800) (lf 990873288258060308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 8560054939110678544396) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 8117450199120411656248) (lf 3383707) (lf 3383707))) (node (node (lf 1843361) (lf 7600923345159537033262) (lf 1843361) (lf 1843361)) (node (lf 5436383245) (lf 120952655151152) (lf 5436383245) (lf 5436383245)) (node (lf 8389533805) (lf 990873288056373268) (lf 8389533805) (lf 8389533805)) (node (lf 3457357) (lf 990907372917112912) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 127005338427527) (lf 8855446057362144362542) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405532717199) (lf 1044938474623066172) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 882786898073387028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731940485) (lf 878307490923020316) (lf 9731940485) (lf 9731940485)) (node (lf 62125695688721) (lf 9150539936938691559502) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206549) (lf 630578717038575624) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 1044942872669356068) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 1117010368419266646) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124557991190806554) (lf 1098953083654496264) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977949) (lf 7453331357280361742344) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 990895278289027120) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730837) (lf 9150666003643397701648) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504854511682) (lf 6375997476) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443580645) (lf 7748479264659274694668) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 7748515319844572790844) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 3825606693) (lf 7822284280641524072506) (lf 3825606693) (lf 3825606693)) (node (lf 12396716473473078771728) (lf 1099000917779185732) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17181843688) (lf 91262686642212) (lf 17181843688) (lf 17181843688))) (node (node (lf 11745222791) (lf 1080971124630487086) (lf 11745222791) (lf 11745222791)) (node (lf 133602945163411) (lf 9298276019115222040654) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510272597) (lf 8559955857719852957704) (lf 6510272597) (lf 6510272597)) (node (lf 141303956185273) (lf 1099005860212703268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 8855139796094808195088) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 990868890211549196) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 990866690986868744) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 990902974870536240) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 8265006121918684200988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13289160840) (lf 882796792805621798) (lf 13289160840) (lf 13289160840)) (node (lf 15503777959) (lf 1044912086343876620) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 909834884116725828) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 7822347334334842257472) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 1044946171204460618) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 103358119936036) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 954870336271843392) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134153036513428) (lf 9150566962934502342742) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439131) (lf 6936723444023752441864) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 8560118003799113007142) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808402568) (lf 8264979093723850162192) (lf 101165808402568) (lf 101165808402568)) (node (lf 516143) (lf 846758100181942292) (lf 516143) (lf 516143)) (node (lf 843877) (lf 828739301008506892) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 134148204101680) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830097) (lf 8043744272225569259548) (lf 2214830097) (lf 2214830097)) (node (lf 5436432453) (lf 1099000915765919782) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 81371108507668) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 8560235114981610897478) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2885787659) (lf 783715955024183312) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 9150548936441364922432) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852499029) (lf 134155384815696) (lf 7852499029) (lf 7852499029)) (node (lf 139104664461525) (lf 909828284765110308) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161436819) (lf 1008919579315667022) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 120959097626716) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 1044909887320358920) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 882803388063301680) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 9150512881256066826256) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 81371108990996) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 909804095509233676) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8117459206319666413624) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 8855301942174068244526) (lf 1335331) (lf 1335331)) (node (lf 7315628101) (lf 134153237332016) (lf 7315628101) (lf 7315628101)) (node (lf 7584211047) (lf 7231952420594004721684) (lf 7584211047) (lf 7584211047)) (node (lf 3457359) (lf 1044956066809086032) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 7822284278442500816950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998018190) (lf 1004413780731969604) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926083956785) (lf 8560199058696801173524) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1171471) (lf 819750800632234030) (lf 1171471) (lf 1171471)) (node (lf 62126769446929) (lf 8855401038958056620110) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098995421161226388) (lf 6936606350433440595976) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150697582724241866934) (lf 1044943972181000228) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220741) (lf 1080987066810892384) (lf 1220741) (lf 1220741)) (node (lf 9224227824150620029098) (lf 860278797688422412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218709) (lf 8560136001704948105224) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105535) (lf 909834881834975280) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939732) (lf 8264925057125391384604) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430101703) (lf 127550328922148) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 8117450174931155845132) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 7748542341442337062972) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 7046897701) (lf 9150449853951027707962) (lf 7046897701) (lf 7046897701)) (node (lf 102157552558725185994768402) (lf 945864779774967878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 882796790993436708) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 878307492667850806) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 9150548947436481200212) (lf 12416606357) (lf 12416606357)) (node (lf 1549304248956272724) (lf 801715503818375176) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153058410315186360) (lf 846767993437683750) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429905047) (lf 7600842263873569800208) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 105012756578316) (lf 12953559197) (lf 12953559197)) (node (lf 1827035) (lf 8560280116893024223240) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 115454224498736) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 7896134290838605381660) (lf 1564833) (lf 1564833)) (node (lf 15570862216) (lf 105014501179430) (lf 15570862216) (lf 15570862216)) (node (lf 8121098345) (lf 8560280119092047478796) (lf 8121098345) (lf 8121098345)) (node (lf 3506491) (lf 107759387934788) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 8855365002464456196160) (lf 15772016811) (lf 15772016811)) (node (lf 8929206032956583854226) (lf 122609103372362) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250681428) (lf 5369102372) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 87970662154376) (lf 1008913531800387648) (lf 87970662154376) (lf 87970662154376)) (node (lf 65424767508531) (lf 9298167937122211463254) (lf 65424767508531) (lf 65424767508531)) (node (lf 120410684874907) (lf 8117315064743311228936) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 8560172046994641551398) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 7822284257551779889168) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 1004411578487455764) (lf 1564847) (lf 1564847)) (node (lf 942115) (lf 76971182948364) (lf 942115) (lf 942115)) (node (lf 9482761497348356702400) (lf 1098976173398556722) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6509830161) (lf 9298140883638609985564) (lf 6509830161) (lf 6509830161)) (node (lf 6241738821) (lf 105015977410608) (lf 6241738821) (lf 6241738821)) (node (lf 16846250155) (lf 7231871355800711905300) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 990902974870585418) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476770955) (lf 864770297789153296) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 9150566950839874437184) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433429) (lf 115455969452114) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040563618513108) (lf 1098979471933243428) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46731190509573) (lf 963886881576763476) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515703) (lf 105012487553032) (lf 1515703) (lf 1515703)) (node (lf 6510321749) (lf 8560090965708674318344) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606779068) (lf 97863783039024) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280084) (lf 8855391997673941401616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 105014500835364) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1044912086343614476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 909828287046959160) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 8043708253324154880046) (lf 417827) (lf 417827)) (node (lf 12249124504285802479684) (lf 882803389875388466) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16175194347) (lf 8560117993903508357140) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 134148204101712) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 1099005860212736104) (lf 155653)) (node (lf 1368103) (lf 8265096203806836424750) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1004410481391730744) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 8117414150532183326740) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 1008895936393117712) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664227982) (lf 9150666030031676768320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206611) (lf 122610311331932) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 945859281344233508) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 1117009268907638868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 882780300131205128) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 828737103596027912) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 101160438923312) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 8855401004873196158992) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 107758515421220) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 7453313345080875483148) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 1098979471933440056) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 7046750245) (lf 9298086854736732602422) (lf 7046750245) (lf 7046750245)) (node (lf 62128917192783) (lf 990899676537126980) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991730552880) (lf 1098959680724140052) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301985295) (lf 954858789453594670) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 9150566958536455831630) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164807) (lf 666607514057605128) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131065) (lf 120952453726244) (lf 8121131065) (lf 8121131065))) (node (node (lf 14295408773) (lf 1117024662070427760) (lf 14295408773) (lf 14295408773)) (node (lf 35738222026781) (lf 1004410478438940684) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 8560172030501967134728) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023663) (lf 1098986069003108400) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 7822257242551085383708) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 105014500917286) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 909804095912099852) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 9002956967253887303740) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (node (lf 7046897673) (lf 9298113878533520130106) (lf 7046897673) (lf 7046897673)) (node (lf 133605092925651) (lf 108858899685446) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 1044926379994693668) (lf 16443662515) (lf 16443662515))) (node (node (lf 82208726765350394861289480) (lf 1080963977066709046) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685090965) (lf 8855446078252865290324) (lf 12685090965) (lf 12685090965)) (node (lf 51133398278219) (lf 74772159692808) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 990883183661023270) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416458901) (lf 8855220860888101011472) (lf 12416458901) (lf 12416458901)) (node (lf 1548445) (lf 1004393986301149204) (lf 1548445) (lf 1548445)) (node (lf 106390194929471084095471648) (lf 6789068428839538032652) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 115455969345584) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 9298086840443081441308) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 1004423674323501094) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016101) (lf 747678904554389524) (lf 16712016101) (lf 16712016101)) (node (lf 3440961) (lf 990899677409542212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (node (lf 12617859212) (lf 8265096213702441074752) (lf 12617859212) (lf 12617859212)) (node (lf 7852433491) (lf 122610311200848) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576213) (lf 134148203610148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 1116998268757762112) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9150593986731289870426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 846751500763267080) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 909818391442309158) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 9150449830861283524624) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288176160) (lf 122605479264276) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876163) (lf 747674509326467084) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 7453367412465659838520) (lf 3293443) (lf 3293443))) (node (node (lf 15100813469) (lf 9150404811357684154414) (lf 15100813469) (lf 15100813469)) (node (lf 7315480589) (lf 122609103093808) (lf 7315480589) (lf 7315480589)) (node (lf 8389501035) (lf 882786895388868628) (lf 8389501035) (lf 8389501035)) (node (lf 3342667) (lf 990902975944425546) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 8265105211006091182126) (lf 6912663591) (lf 6912663591)) (node (lf 100949364644900102929432590) (lf 1098983324787834936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 7748515297854340235284) (lf 1974385) (lf 1974385))) (node (node (lf 1946296333) (lf 1116999919636250640) (lf 1946296333) (lf 1946296333)) (node (lf 7583703087) (lf 8043735292514105196622) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319253) (lf 134148204101727) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 1098981670956531748) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408787) (lf 1008923977362178134) (lf 14295408787) (lf 14295408787)) (node (lf 32439015923739) (lf 945830694914506760) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369885) (lf 828737105475076104) (lf 8389369885) (lf 8389369885)) (node (lf 974943) (lf 1098979471933243440) (lf 974943) (lf 974943))) (node (node (lf 121508719763613) (lf 8855446040869469945872) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630279) (lf 111057050353700) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 828739304498331660) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 1044936275868319800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 3825524745) (lf 8265105215404137693238) (lf 3825524745) (lf 3825524745)) (node (lf 6510223377) (lf 122608700719172) (lf 6510223377) (lf 6510223377)) (node (lf 16175186152) (lf 9003001981259928535060) (lf 16175186152) (lf 16175186152))) (node (node (lf 13892722831) (lf 1008901984982138926) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 9298167932724164952142) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 6936642379230459625480) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 1098993765584617508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237127) (lf 7084252365015470014480) (lf 1237127) (lf 1237127)) (node (lf 1548475) (lf 76972189941772) (lf 1548475) (lf 1548475)) (node (lf 1135030266232471708) (lf 8560199052099731406856) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1958079) (lf 108858899480624) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 7600923335263932383260) (lf 188431) (lf 188431)) (node (lf 15637995657) (lf 860290894061338662) (lf 15637995657) (lf 15637995657)) (node (lf 16040911015) (lf 909804097791148044) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 909834882237677636) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 9298167921729048674362) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 1004418179181199434) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315699) (lf 93463857414180) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072136) (lf 1008913531397734458) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103366442500244) (lf 9298239993616737894484) (lf 103366442500244) (lf 103366442500244)) (node (lf 104576584825608357357895706) (lf 1098953083654012936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 6936804525309719674918) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970997764232) (lf 9150404794865009737744) (lf 87970997764232) (lf 87970997764232)) (node (lf 532543) (lf 860285395295158292) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 8559955859918876213260) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 1098999263142838320) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 8855392004271011168284) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 91266713640998) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 81369229459476) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 1098986069003436100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 12617859212) (lf 8043744292016778559552) (lf 12617859212) (lf 12617859212)) (node (lf 46734814781461) (lf 7248535632) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582645) (lf 1098976173398310948) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 963883583041880142) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9298276037806919712880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 74772159791112) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 1044926380263669798) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 8043708236831480463376) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 1004423673115541524) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892547) (lf 828739301008605196) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 8560172056890246201400) (lf 3178761) (lf 3178761))) (node (node (lf 12953329809) (lf 7822284274044454305838) (lf 12953329809) (lf 12953329809)) (node (lf 7315628113) (lf 127556167467056) (lf 7315628113) (lf 7315628113)) (node (lf 13429788193594314408036) (lf 1044916484390125588) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490125) (lf 1044950569250865232) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 9150593962542034059310) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998051014) (lf 891820484734795844) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695729) (lf 9002893894868871446548) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537279629) (lf 954870333855924252) (lf 10537279629) (lf 10537279629)) (node (lf 4362477585) (lf 9298113889528636407886) (lf 4362477585) (lf 4362477585)) (node (lf 134704470204565) (lf 6124949611188743929864) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 107759387836452) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 1135024766928781398) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 666609717040283660) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766869) (lf 846751502105542664) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105591) (lf 1044938474622779440) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730829) (lf 9298239956233342550032) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027664488512300269574) (lf 14965932068) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241477) (lf 8560136003903971360780) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 8117450201319434911804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3260777) (lf 2483134469) (lf 2483134469)) (node (lf 3288637449) (lf 8043645209526441345082) (lf 3288637449) (lf 3288637449)) (node (lf 1728595) (lf 909835982755938374) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 801731996492808228) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 1116988376039227438) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 8043744303011894837332) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120885333) (lf 9002677715489687502856) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284712) (lf 134148204101668) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642899) (lf 9297861653864642740240) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 1004423672578670604) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 1044909887320621064) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 1044946171204288560) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 8855301932278463594524) (lf 1319067) (lf 1319067)) (node (lf 127556637982856) (lf 1004410480183771174) (lf 127556637982856) (lf 127556637982856)) (node (lf 9076870068535266164902) (lf 76973062357004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473719) (lf 945863679390908484) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 7896134310629814681664) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 1044957722653294666) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867109) (lf 107756703318052) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 79724123619464) (lf 963877535526600768) (lf 79724123619464) (lf 79724123619464)) (node (lf 134153036562580) (lf 9298140915524447191126) (lf 134153036562580) (lf 134153036562580)) (node (lf 138003542139083) (lf 7231871349203642138632) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 8117414160427787976742) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808386184) (lf 8855274904083629555728) (lf 101165808386184) (lf 101165808386184)) (node (lf 1581247) (lf 882810540257738772) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 846753699786424332) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 9002893911361545863218) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346525) (lf 8265105201110486532124) (lf 4362346525) (lf 4362346525)) (node (lf 6241787979) (lf 882810541734133802) (lf 6241787979) (lf 6241787979)) (node (lf 16040943819) (lf 1098959680723779604) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 990900776921169990) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033517067) (lf 878297594512916496) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060971) (lf 9298122889031309770816) (lf 61026184060971) (lf 61026184060971)) (node (lf 6241820693) (lf 990907373118521426) (lf 6241820693) (lf 6241820693)) (node (lf 16980549861) (lf 101160438923300) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 1080977171206242382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 12818677855) (lf 8120639543) (lf 8120639543)) (node (lf 8389369947) (lf 74774038839304) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975708) (lf 97861903990832) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569877) (lf 9298086833846011674640) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 122605479493652) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 76971183046668) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 909828285167910968) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 9150449847353957941294) (lf 303139) (lf 303139)) (node (lf 6241689613) (lf 134148203995184) (lf 6241689613) (lf 6241689613)) (node (lf 7584211023) (lf 7453313349478921994260) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 120953527566416) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 8265006136212335362102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 107758515519556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 945837291111841812) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140973579) (lf 837765199141748782) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 9150548944137946316878) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 7453115184498247565320) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 111056043720740) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 1080987068958376032) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029082) (lf 1004393985764278284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 846751503984590856) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056439) (lf 107757508788272) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615939724) (lf 8855220867485170778140) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503843527) (lf 12818677796) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 8560172032700990390284) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 8117477222917199183932) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 7046733833) (lf 8265069188806141919290) (lf 7046733833) (lf 7046733833)) (node (lf 102158438002440724053245970) (lf 1004418178912763974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 891803990382395428) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175837705) (lf 954870335600754742) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443187379) (lf 9298122900026426048596) (lf 16443187379) (lf 16443187379)) (node (lf 189122443133012) (lf 828737101985251336) (lf 189122443133012) (lf 189122443133012)) (node (lf 1153058410180968632) (lf 882796790993518630) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10134659209) (lf 7822203192758487072784) (lf 10134659209) (lf 10134659209)) (node (lf 16980123837) (lf 76973062479884) (lf 16980123837) (lf 16980123837)) (node (lf 1827031) (lf 1044909887589253128) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 120952453726256) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 8043708243428550230044) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 122606687223846) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 990868891083964428) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 1098986069003206724) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 15772115115) (lf 9150512907644345892928) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 1099000918181838922) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 115454224236580) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 1080969474624847936) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 9150666042126304673878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 8560036922513145774088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 882796793678037030) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 7896071233846752313360) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 909832138022010900) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1044912086343516172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 9003056040948131495986) (lf 3162371) (lf 3162371))) (node (node (lf 6510092321) (lf 8855446047466539712540) (lf 6510092321) (lf 6510092321)) (node (lf 7315480645) (lf 107764957872176) (lf 7315480645) (lf 7315480645)) (node (lf 15772246187) (lf 747678907372978196) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 1044946171204337738) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624254603) (lf 878307490117713936) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 9298140903429819285568) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 1098993770618060882) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 882808885621522468) (lf 2023543) (lf 2023543))) (node (node (lf 1243008891726479364) (lf 981901280086278228) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622839) (lf 74773166325768) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057749) (lf 9002812823478508863496) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054572732) (lf 1098976173398310960) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663781805736280076) (lf 9150539902853831098384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 122606686879780) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 76973062094860) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 9002920936257845018680) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 8265069182209072152622) (lf 1368227) (lf 1368227)) (node (lf 12249052440094292082700) (lf 1004410480989077554) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16175194343) (lf 828743702544842772) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 9003002015344788996178) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155655) (lf 3211609) (lf 155655) (lf 155655)) (node (lf 3691372583) (lf 8855392014166615818286) (lf 3691372583) (lf 3691372583)) (node (lf 61028197556295) (lf 1004411580903374904) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 8560136008302017871892) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 1008913528579162128) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 9298239982621621616704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 127550597431391) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 990895278289027108) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243039678521843716) (lf 1135023667417153620) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 2039993) (lf 1004411577682149384) (lf 2039993) (lf 2039993)) (node (lf 8389369941) (lf 7748461248061741924360) (lf 8389369941) (lf 8389369941)) (node (lf 1007727) (lf 990893079265738800) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730843) (lf 9150548910053085855760) (lf 121508719730843) (lf 121508719730843)) (node (lf 15369674949) (lf 122608700391460) (lf 15369674949) (lf 15369674949)) (node (lf 7852630117) (lf 828739302619283468) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8117513249515194957880) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606695) (lf 8855392018564662329398) (lf 3825606695) (lf 3825606695)) (node (lf 53331750412305) (lf 1044942872669577284) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279994892218925104) (lf 8117513229723985657876) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731956875) (lf 954870335063883822) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 9298140911126400680014) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 6124985639985762959368) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032761) (lf 127550328799268) (lf 8121032761) (lf 8121032761))) (node (node (lf 1237015) (lf 1135039060579942512) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 891789698409218060) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 882780301003620360) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023647) (lf 108857020432432) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 8264979100320919928860) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 860285396503117862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 7748542315054057996300) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 990895279363031100) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786848202788) (lf 8043744288718243676218) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 118211795902611) (lf 1099000917913403462) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 91266713174052) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 878307492936286266) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443220153) (lf 9150593983432754987092) (lf 16443220153) (lf 16443220153)) (node (lf 104576584825608357357961290) (lf 990866690986508296) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599027) (lf 1044926379994775590) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416360585) (lf 9150368766067990708240) (lf 12416360585) (lf 12416360585)) (node (lf 2072765) (lf 860280997248581652) (lf 2072765) (lf 2072765)) (node (lf 141302345474209) (lf 6936642381429482881036) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050873) (lf 1098993765584617520) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 7896161312436369653788) (lf 1237135) (lf 1237135)) (node (lf 129207314768011) (lf 1044940128051331110) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712081641) (lf 81367081975828) (lf 16712081641) (lf 16712081641)) (node (lf 3473729) (lf 9003002007648207601732) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9731907719) (lf 3506557) (lf 9731907719) (lf 9731907719)) (node (lf 1540266) (lf 8855392024062220468288) (lf 1540266) (lf 1540266)) (node (lf 5704933397) (lf 127556167467088) (lf 5704933397) (lf 5704933397)) (node (lf 16980549875) (lf 97861903990820) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 1116999922857476160) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 9298167939321234718810) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 882780298319101960) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 1044926379995037734) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 9298023783451228373008) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268019740704) (lf 945837291984273428) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876131) (lf 8560036924712169029644) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 882806687403638840) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 7084387489496965791790) (lf 1319057) (lf 1319057)) (node (lf 6241787973) (lf 12818448432) (lf 6241787973) (lf 6241787973)) (node (lf 68727060930661) (lf 909808493555744788) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375437) (lf 1044946171472969802) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 8855401021365870575662) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 882808887433527356) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 8117450179329202356244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940491) (lf 1135014318145765392) (lf 9731940491) (lf 9731940491)) (node (lf 35737416622097) (lf 8265096221399022469198) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206597) (lf 134155384815724) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 909834881834975268) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 1080981569252753494) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 990866691188293640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 9002839845076273135624) (lf 123709890978005) (lf 123709890978005)) (node (lf 909407) (lf 882808885621522480) (lf 909407) (lf 909407))) (node (node (lf 103914386137229) (lf 9150593946049359642640) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687948871) (lf 122609103093796) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 9002839847275296391180) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 1098979471933669432) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (node (lf 7046897703) (lf 8265123229802647207990) (lf 7046897703) (lf 7046897703)) (node (lf 7583965201) (lf 1098986074036666436) (lf 7583965201) (lf 7583965201)) (node (lf 17181843694) (lf 9003056024455457079316) (lf 17181843694) (lf 17181843694))) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 9150666037728258162766) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553853078) (lf 7231790284410349322248) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 1044956066809085988) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1499287) (lf 7895909104260166680592) (lf 1499287) (lf 1499287)) (node (lf 12685107357) (lf 122604942393356) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 909801898767892488) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 111056043720752) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778263) (lf 7822284264148849655836) (lf 778263) (lf 778263)) (node (lf 15637979273) (lf 846767995786592294) (lf 15637979273) (lf 15637979273)) (node (lf 16577781959) (lf 9002920912068589207564) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 8117477227315245695044) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 9298239979323086733370) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361377491) (lf 1004423676739420234) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 97859890708516) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849055752) (lf 927847087293972544) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134153036562610) (lf 8265123247394833252438) (lf 134153036562610) (lf 134153036562610)) (node (lf 121510733439179) (lf 747672308155727880) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 828753596270444582) (lf 16846315739) (lf 16846315739))) (node (node (lf 101165808402580) (lf 7084387473004291375120) (lf 101165808402580) (lf 101165808402580)) (node (lf 516155) (lf 1004400583371014164) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 747674506507878412) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 127550597431344) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 9150539909450900865052) (lf 1826959) (lf 1826959)) (node (lf 1053962173196812426) (lf 122606687453222) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 945837291111481364) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 1044943972181082182) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187977) (lf 3408255) (lf 1187977) (lf 1187977)) (node (lf 1540236) (lf 8265105220901695832128) (lf 1540236) (lf 1540236)) (node (lf 64327135158293) (lf 14966161488) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114405) (lf 846777889042399268) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 981897979403911246) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 12818571312) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 945830694041813000) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 909820588183650346) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 8265069165716397735952) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 1044916484390510612) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892515) (lf 882782497342357516) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 882806689282687032) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 7896071250339426730030) (lf 15100813457) (lf 15100813457)) (node (lf 6241787917) (lf 7248535600) (lf 6241787917) (lf 6241787917)) (node (lf 1957999) (lf 81371108605972) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 115455969345616) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 9150666020136072118318) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 999912930287337614) (lf 1004411581708681284) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722499121) (lf 8560181044298291658772) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537246853) (lf 963877533110681628) (lf 10537246853) (lf 10537246853)) (node (lf 7583834161) (lf 8043744299713359953998) (lf 7583834161) (lf 7583834161)) (node (lf 1098999269653364932) (lf 630578717843881992) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 1098986069003108388) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286293) (lf 1008926174237950042) (lf 1286293) (lf 1286293)) (node (lf 102816351084699) (lf 1004384090159480844) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 7748479262460251439112) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105583) (lf 103361341259824) (lf 2105583) (lf 2105583))) (node (node (lf 6936696433977169445004) (lf 7084333436405832597532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106338197510) (lf 115455096930340) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443547845) (lf 7453367388276404027404) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 8560172059089269456956) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 7046832165) (lf 8265006138411358617658) (lf 7046832165) (lf 7046832165)) (node (lf 50033618231379) (lf 108858027147334) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 828753594659684388) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892968591) (lf 1116999921649516590) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 8265105231896812109908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967255) (lf 747672307484622856) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 801731996492890150) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 6862972500923845558288) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 1044912086343999500) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 74774039101448) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 111057922768944) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 9150449837458353291292) (lf 1319063) (lf 1319063)) (node (lf 127556637982856) (lf 1004411579695415334) (lf 127556637982856) (lf 127556637982856)) (node (lf 1908841) (lf 1098955282677628940) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 990899676335702084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 12550791339) (lf 8043708263219759530048) (lf 12550791339) (lf 12550791339)) (node (lf 8043744303020015894674) (lf 111063493083210) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867093) (lf 108856349163556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662170764) (lf 981891934036115520) (lf 87970662170764) (lf 87970662170764)) (node (lf 1499191) (lf 8855446079352376918102) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 7453232278088559411208) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 8560136018197622521894) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 9297996761853464100880) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 882786897200971796) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 882782497342259212) (lf 942183) (lf 942183)) (node (lf 17248952513) (lf 990889780731052082) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830173) (lf 8855401011470265925660) (lf 6509830173) (lf 6509830173)) (node (lf 7315529803) (lf 1004410480452206634) (lf 7315529803) (lf 7315529803)) (node (lf 16040943787) (lf 747678905225494548) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 9003056051943247773766) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597722763) (lf 878301992559493136) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 8265123235300205346880) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433477) (lf 1004423677276291154) (lf 7852433477) (lf 7852433477)) (node (lf 16980549845) (lf 1044936275599491108) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 1080977173353726030) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 630578720997998600) (lf 8120705081) (lf 8120705081)) (node (lf 6241869853) (lf 1098953083654111240) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975676) (lf 990889780730806320) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85835946946058649289785356) (lf 7896161305839299887120) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 1098983322371915796) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 945832893065068556) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 8117477220718175928376) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 9298023799943902789678) (lf 319523) (lf 319523)) (node (lf 7315431437) (lf 860288695843356722) (lf 7315431437) (lf 7315431437)) (node (lf 7584210991) (lf 828743700665794580) (lf 7584210991) (lf 7584210991)) (node (lf 3178833) (lf 127550597431376) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 3288653861) (lf 8855301946572114755638) (lf 3288653861) (lf 3288653861)) (node (lf 6510223439) (lf 122608700489796) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184944) (lf 990873288056635412) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1140973575) (lf 864786796906020910) (lf 1140973575) (lf 1140973575)) (node (lf 32439284424723) (lf 9298122896727891165262) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 630578719991365640) (lf 1761367) (lf 1761367)) (node (lf 8658034805) (lf 1044946171204288548) (lf 8658034805) (lf 8658034805))) (node (node (lf 1745045) (lf 1117015863829921888) (lf 1745045) (lf 1745045)) (node (lf 9224227824150619963546) (lf 846753702135431180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 9002857859474782650376) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 990899676335603760) (lf 2056431) (lf 2056431))) (node (node (lf 8117414155484147122316) (lf 9150368772665060474908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13893165191) (lf 7248535588) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 882782500026875916) (lf 7047274535) (lf 7047274535)) (node (lf 3506473) (lf 990895278289190972) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 3825606665) (lf 9298086856935755857978) (lf 3825606665) (lf 3825606665)) (node (lf 102158438020455122562727954) (lf 990900776048754758) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 909818389160312868) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 963877534855512118) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685041813) (lf 8265123246295321624660) (lf 12685041813) (lf 12685041813)) (node (lf 189124053827670) (lf 846751500763168776) (lf 189124053827670) (lf 189124053827670)) (node (lf 2056315) (lf 891803990382477350) (lf 2056315) (lf 2056315))) (node (node (lf 12416376981) (lf 7895990169053459496976) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 122604942622732) (lf 12953559197) (lf 12953559197)) (node (lf 1827023) (lf 9003056017858387312648) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 127550328799280) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 8265069172313467502620) (lf 1269911) (lf 1269911)) (node (lf 6107553867) (lf 945860936248999974) (lf 6107553867) (lf 6107553867)) (node (lf 16175145191) (lf 1044912086612508684) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 8117513256112264724548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 9298086860234290741312) (lf 15771984011) (lf 15771984011)) (node (lf 1744981) (lf 115455096930384) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 120952453464100) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422724115) (lf 1080971125838446656) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 9298239994716249522262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 747672312182259720) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 9002893904764476096550) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 8043645186436697161744) (lf 10537361555) (lf 10537361555)) (node (lf 96716463925156082222497824) (lf 909808494965243924) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892581) (lf 76973061996556) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 1098976173398786098) (lf 3187075) (lf 3187075))) (node (node (lf 1319069) (lf 9298167905236374257692) (lf 1319069) (lf 1319069)) (node (lf 5033730061) (lf 107758515421232) (lf 5033730061) (lf 5033730061)) (node (lf 1126030764498567338) (lf 8560036929110215540756) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260743) (lf 111057922818122) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11476787339) (lf 927831143100301328) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 8855446067257749012544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 1099000918718709842) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147507) (lf 891816085010481188) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981046450943836164) (lf 1008922875703066708) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 860278797419986952) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 6936804508817045258248) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609204125884) (lf 846777889042399280) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663780156267462668) (lf 9298113855443775946768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 4228251684) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1098955282677366796) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 990893079265935416) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 9298086850338686091310) (lf 1400995) (lf 1400995)) (node (lf 12249124504285802479628) (lf 1004411580500721714) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194319) (lf 7231970434992514236436) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 1044950569519480914) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p28017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf489351238602448a872c38121c90d0e0f18342a06714f4819503d86b240f2319c1fd0c6520ce0238832a27300e41c24857a17e0e123cec8570f3943ee09890fb02991ece42b87b2a26f409415151358c0218aa899c1e701b144c632e912f870a1f5c427512d81be4412895c783109d44a60f58152a24f01742d983a6a24b02cc0578026870b0dcc1c2512386b21a3c09782e88a9b146c2a651218bfa18a288fc46508f611dc7064459870211626edc47b08ee376a88ec13121f9446e0ea8325223305640bd478d8f9a1e3288bc15d0d8a10dc26551158d9a0c6a889c4b9096a29ba2fec5fd0bf615ea888c359025e0b92887c15f004d443640f885590ae2152885c5a90b9144262bd85c920f6413a7e1ce1508ce3f0a883c7150e3a1bd2882c3730072040c85f838488b3193c22c510387020dec24d510182c202440cb50ff8e921bda87ec53d0d2a0e8425750fb8a7a40448738695095d43e67928df108da3d1a87bc1eb029d11660798458a1eb0dfc2ee857aa1e714e40f5874b0a990c761ab831ca1e306d40df814aa1df116c22a8135095d43b62e780730aba094c41787a78f7e1e9a875c1df037e066a874c0eb08b5439e029821aa1cb14ec29e8454a1c716c42d6872ea1c3095c18d42a383f60a8a86fc1df0295290e14989f4939f273c521832514d143761c080eb08b1436e366831ca09f1d2482747db870211621b6c1fd0b52085a19ec35503d20cf41b647a98fb61ea213cc0a104f10c7e1ab831ea1b30d5c366831ea1af078404a80d6850b0d6c14250d586aa078c1b450d38502434630486050af515463aa85509b5336a48688d9b07ba36f2868cda921a20f6c6cf50d187c236a66d68da907e6365a05fd0d119c602fc6b650d18182030c64c50cf8e3a1c4c35d50cd8e6a1baa865c131095943261f183df1f89431e0da81bf02991f5e40c87d6a18b06d40df8152a187038401b846f206a430681881028f0720643c150bf8fb21e163df87848db315a42b586d8a02316cc80844198a7202b420c50bd8eb207c41b750bb8bee0d4c14980a104ed42e6431886510790d0e1a1874d06dd42de39c8362a16b14c43a084310a8942ce0f6836e8dff025404886ff00ae009a858c587215f00bc82050ad8f421e42855c63b08f6037c08182a32153036c3bf50a7a0f61d1c39750a18eb24282852c6ad0d661cba3d6c47b020501d603a825281b721743d640d581b606e406a50a3851a0a5c49c50a18a7207c42a8509f83ce427605680d2a137426c2c7858b1f99426e74a85871d2d426611a82291c75425e72a82231d7905560aa8fbb0b1a3fea0aac5870b123ef20a8c151036e055284ac11f0939424e079845c85bb0d4416e476f8ede1f42848c37d00b202dc1d3508f85c24042846c02702660acc174508b80fa0f2a844c16502c20f2a843c86d0f5142166e382231bad420e298854502f2420640e878990ca1e2283fc1e920fb04c40a9507b8d921b1c2bd50799cb63b041118cec843307f410c507780fa0f32808c1fd202141d67a083dd1e5d36666da8fbb1b323eb26dad07507be0f746da50759fbe0fdc6d2507384463aa2838cd231a6e0f74695437186aa0dc2837c5930d621722836c1a9019541ae36585190df541a60ad84cc9b330f941ee8d98a0cf17dc1468624a0cb17dc1038278a04714fc05b9022a0c701f41e7506186fa0a1420c805d074d417e367844909c1417628c905b86961bf282cd0591f760fd46da505987e60fe46cc50579b623fd41fb8fb6a0a314c40ee90510a8a41563e48823904a208a829c35105e241460ee8366a09f17ec39741a18a760d5c36b872e833f067c0da81a0a09b16840268398a097079c0a950498f261dbe42f876ea08f180431746bd8db614aa35cc6bd0e2a1ae2822c75f0f9d11fe36f847f0cbd410e0fa8035040541060fa820290a7077c0a747d38fa620de4298836a07f1b8432f503d8d3204ec174503b828604f40e850398aee158c1c5503788de038408250358b1e080a819c699027612b2818c7970f0320e43c0502f8d561abc397502d8bfe18ba815c601050940a60de81b7095a1cbc22285db0af5409e29c855081cf0dfc07346338b520b8c02d821a8c5b18b438b863281cf177404383cc81cb039c07281d0a04b1eb442e8848a047182c20c428386b60a0a804c53f0c16107237fc183031202440e880e520111bf637e87130dfd40260fe8099004e060c0c49008a03f14fc20c47e190321f823edc86d10751d7e3af87da8fd7210c3f5483386f6407a3d0c85d0f411ffe09881d08ec71d8c3ff47618ec220ca3eec7610fb940863508d7ea03f165c24a838a84ff0d6c13f501d8f5e1e8e42987a2a037033c80cc8210ef3210c3bc5017826a04e40134133826e04cc0135015825a04ac013436f86aa0dba809c6cb02ca1382808c05d04351dae3db886d10c10d961a683648ed317dc21587410a6602840ed8545103620843b58769101a1de442084cd01960f94311500f92fa25e425b8976a01b186430b8f8c916705840b283ce91171c6c3898163063921d643a88df10fa0a4c450487590ea22cc147888a90eb0a4414d8874a0171c6c38c80572013016c0e84e2785220a6c4a34d41808a0e2a648c46308e2389a015d009192200ac0178d40992340246528035192140260168033006e324a803c1dd06c5) (ReplayFast.packedGroup 6 0x29e05380d6a3e705b418e5075a0ea3c728f8c1ef0e96409a8f7c39f083547b61cd83b0a3d734d4662822519b147a6407881ca3cf1584831436586ca05f48f2c78b0f91478e05180caa34f469c1c250b78bd642da8f0c1b9204d477e3a49046a3bb1c7c8c951db8eae42ca8b2c74b22c9476612b90d8a36305648d851d782be058401351d5826212ba8d8c329236106ce3bc81b2a3a7203c3f851d182c643628e7c7150e3a1bea8e6c74b0d9a1bea8e5cd791ade0f6c6b951c987be3c8a8e3c3bf238b17e420546498c921cba8e1c1e323831d5c1b748298c7620a21f1d1c107ea0f8c78d51c19e3e0f7c79951bf83be054a85bc0a10bee42da8dec159064a05f28ddc32b0e720d928cfc1d3236e0ca48cf51b981420a3c06551b78a0a46d639b8398a367208441c87791036421c14c80a10bee419c13c8231019946c63618310a35f1d542a747ff8a7a1ffa8d6c73906ca1bb48d5c82f0f85045608a8109004d46a60d49196a34f1e6c3ec51a58d8a0efc26651a382660baa8d0c6d709c9023e049808f004d467e0ac850503ae20743c4808d02f94676218829b22c1466e09782e8a2bb17d48ae5199808602628cbc36522ce032a8cac0ab2327095c14151718bd61cd4286815b0d820efc376917109994646376918f8f1a21a28c6c15d0999462e1308268a1af02ac86b51898372071c0a65187825e0baa8c2c39d0af5460e0298218a1db43b41cc506da0da05f28c0c5a9043145fe8b38364a2fb0794813517b82ca138a8bcc1a922ef17d420551758382034a8b9c6c1099945c63df8866a13f01bc84f516f8736105a8b6c39b0836189e39284ae8c43189c3818620a2d7075c1cc51698e860d928b3c77b0f91459628f9150a2c702ac8a251618e8a0d9482ad0550731457e097814ea2bb028c205515b907218928acc3e91add42060be90810731211e3e58846a2af07ac813515583de153a8a9c1ef204d45460f2854ea29f056c3608437099545362fa8624a2970e648a4c8231089451e0558257228b180414151438c160a0a87cd11f21f14506066877d0c49445e3b187d4a1f71b0426550ef838e054a876c6ed105e2072870d0b520320332869c2311cc143260f1837080a3013c02881d08ecb1d943b350c383d20dc280dc431203642d285bc0cb0c461df63be8846a15717fc20d50a38b1a44c284cc39b095d425e3608824a11b028c06650838bfe18c2834c60105011ef63de8826a0cb1bac2c386eca05307fc81446ff80861bfa830c35b20c141660fc90eca0af0e04877505386b242323b4c4eb0ed141460fe90faa09f0d6c86941fb83f642aa81ac1d721053f0e88f8fc2a00f426484b47ad805a1eb223fc58708fd21be2c7903e90db0a34832486b869a4142432d05920ad153629c854c90c714cc88b485f87ca4322364c6c9209d0e2e1bf838a84f30d4c13c485d86b64382426c2992145210e1a690b68ba707d486140758ba601d2420c7570c5d20962999068903300dc81a48158b1e41022a2c74520a50d9e1a6836684ef0d4c13b425183f2094212ac1f904a9094e0fc825287830ddc1e043998a6215121c9c37507250d461ba839885bf0d4416f424f83f2093a152c1fb05491f361a6900686c70d341b14361869a0d821afc34d06bd10f61bc843c872b0dd41ca439786ea0e5a21cc379087111061bc844088770de421d44c98a661322266c5330999102e29b840a898f14cc26347cb8f9a1f2a3dec7cd0f791df63e6877c8f1720943c547ed904a1fb23fac8250fe91efe41288148ef720943bd400d8f7e00323cdc7bf0f351dce3df87728ecb20643b248019032200241cc84310811fce42187f28f57210c3d5482f90ca218a407c865101d1fa643287e88f7321943dc482b90da20aa406c86d10191fbe43687ee8f6f21b43db482d90722132404c8391011201e42f88068ff3217c3fc482990ba20a23aec85d0eb91fee42e87fa8e2321bc388482b90d61c422aec82b0ab920a6414855c8f1f20bc2ae4767905a15720d9c78f036500363b3800c8ecb1d94006475d8eba0032101c1f50b0e080a89fc047092244ea189c34f06250c3e1a7830e86230d3c18844cb8a66132a204c5370811103629b840c887f0de421f4c9188f2324288ac3572229154629c8550a1cf07f48734d4186f63502865c53d219543d60ff90f4a1b70d5c86d50e9870243a219ec3030679423e2d9908ea16b076c85a508986fe4222845c37f2115424e3279092a0c70dfc83150438b16410a83bc37f20ed41361ba904ca073011481c505f8a76417a815c35b2055404e28c901285030d6c140428786b60a1a20ec53f083944f61bf8d4089bb14ec26e513b86f60e2a1e8c37f07a10f2e1bf83ca87930dfc1e444178a7e105a20ac53f0829106e29f841a85cf0d6417342eb86b20baa176c35905d911561c0845486430d5c190431b86ae0c6a18cc3570631086e0fe821a842f07f410b421d83fa087222ec38108b9115e1c08456842b07f410a44b18a7a12c2257c53d095d12b629e84ac85cb0d6417242e986b20ba215bc201056d09860ff8260874f0df41d343cd86fe0f321e7c37f079d116e1c0845a895314f425444ab8a7a12aa1b5c35506d50da61aa836889cb14ec27244e18a76138226fc53b09bd138e29d84e291670dfc459454b8a72152a2a4c5390a91153e29c854ea24f)) (q (ReplayFast.packedGroup 6 0x2c86151830d81b61e420e4cb2104c62f545ae8bf916aa037c191872903ee0d6c1aa8ba703922d345bb89ed058e30bc1a28347103230a44cc8a0b0f22075436f80db06192dde1318bd525761ca20e4cb55039206ec23d8b76974f07240dd863b16ef30bc5a8c2c7029d2d360e481bb029d2d1e0048b471721082e0fb820b041a1d925a3cb4b08f22d1c23b8b76968f1ca4163822116a12cee0ea8364861b0a8c15282d9061a05f48f2884284e7164401d904080132e440048729043e2f6a127c3dd167500265c88b5d207e00ec2c890410f321f5c00492bd1699002601d859120821e4406d87a1169611e45a3830b04e60944127855900120a92139c2730e512d2e2c88ba684e709cc5a54bf386ce216e3e5885a97d315541c24b9d8ac215c433d4b5d96ba2e465c18b9d07d22e425aec72916ba16442c78c0097b3119c0814bd18026007c04c4b7181ba44125aec72904422f625a3cb4717a22d741ee8b7097b340fc5fb8729043e2d2c394821f17d22fcc15e8bd897d31ca410f803b254641045f4846f01c24302600cc2f057a0884600503f8e52087c5ee4c7d88de18e481f4bf7a56a15c415f8bf716424afc1334bf785760b0c951829d18fa2fdc01d91a710292fde394822117ed4afe1ab835b255131f623b846318f94af623c8384a57709cc5ee425586160952606c0e102052fde60682c317ed4ae60c8826ea56f15c4130476f8ede0e125d3c03b174d4ad61ab8359256703a415b52ad85360a4c4f64a2985e228a2955c48122594aa603d8260a51306541334bd186ae0d6c5e5c5dd010e09825e3c00f22752d0e009913a8e531ca49448b42978744ac3d64bb18b022ec25dfc3510aae10f25ddc43d17731d8c3ef476982ba1b143b44b4396860d641ad836d07712ec631d92aa96870d641ad85b300ba0872394c72917862eec1f68bca9637006404c4aff8f364102394c72917622eec1f48bca8e532eec57f8b430e5a1c6c3948833227e12445d68bd10ac22f2c5e386290c260fc41eb8b1b1772418c2678bbf0d6a11943508aca975b165489f4ba98b0a00ec2318ba7a34e41025d2c59d07252bfe9598aff25592dee267906295ff4acc9548ba716f600dc5d287990f0603f4959845f0e361ca423c846717622efc95285970c862c6c0b88bad058e1bcc5d4867b0d760ebc11c8afea5672e9c5bd803721822e92958c78302052e965bd8037208216442c28bb1178e0ebc57f8ba516f54abe3cc9040a55b11ec5e852ab8d4211ec32e52a58b2e4a92954c47517854a9e321867aa54b123c6a04ba781c2037c5df8ba725470d5c1ac92a181e6193c15b501d8b2a350241bc8370bd90956001800504aa4074152529fa256040a94ec1032256197294dd01f074d4a6631e80e308794a5e820865d252b20b43cb52938b2e4a46020913aa51f18ec32e4ba5846a2e92946c64321d14a2e183811f029d4a261ac835b250f014c10a52218bee48821a7c34f0d8620aa8cbc74303b20a6c8cb528583fe07f4140464d88a612c2324c64d0c914a0e36186eca40f009c89292068ed30a4c3b45281811a074c0be51558eaa455293fc1eb0262153c38a84aea4fb1d5431752118b6e185490883b6a4f706fc27251c5814a471293cd01f08360f0c8c252778262053293ac7150e4a18aa1b4c1e906d149ce0b686d709c149c63a886b6a4df1d448a8406b80d647fa936d16706cd49ae0ac86c3061d436619a90d8a4d31cdc2768398a4cf13ac1df841f1fb50cfe19f836ea4cb14140be52638a1a46420f6c30303d949567a78d3d046a3ac20f6c1ed24a9498611c8e60a4bf16441c2525d860a1d4c1b851918652464292dd25b048208cc758525b9cc608ec7a74d0b9a16496c73b82351e11496e121823d1ca1342e6718d0b046e32f292cc133004e0aa4174525789f213cc564525586720da2188c15906521b0c188514d8b764532929c6c121d949460af81969f5f36a442f8faf07ee3f92927c0f101da0742926c5010a0613ac4ed524b888612a2924c4430935491e0898026a48b466c09782bf029d490e280850309f62742920c163065e065a91fc1e50a3a152a91ed23d131e107c4b9523d885a108c555523b86ae058c0e851ef816a17fc8f752398e2618ba91bca93084e25f2919c11902992ba69198ae8a46b182c05b841aa42b04a490a47b98f721f0a8e8c33723a10c463db8310a31b1b148c65233883e2aba918d231131e10ac4c95231885a10bc574522f83b242ec3a190870f820d9a85bc1d30e6a023485b506d83a61dec3c5906ca45702340e9842d245548b605181d3084e48ae8db9229a032032a8ecc16323b102ce059820f05090436086811d823a009a0d9c1b30195489e22184aca42f182c90b42ed84fe071c17652258eb2153a911c6c10dd9488614986228f771eec0bd521f8fe6208290ec13b095d43b639b90eca4374494142521987020dfc26f5217816e0a1290ac68705b9484e0b481d0a423017c066520f8e261c5c906c4e32417070480f5209a31e05f23ddc78b0f7546460ac86c3232205f2903c259050548160989098a40707042715201888640ca8a1c0b7228547fe03380268e471c8c37d510f8a7e106c0e8839f221d46be0f291aea3fb00fc02880269dab346476a82231d0d47ee0e080d8a3f307bc2a851f7873e105a8fac36d20220ee28b0c1dd22c1) (ReplayFast.packedGroup 6 0x21b61a9886c9717117c5c5464d8d221932935c32924d5476619a91d8a37707548dd51b783ae46da963c1eb20f94b0e3a5854c80eb07e403a47cd8e8a1f32946c48d25194afe05690aa867b1d3419e50138a76404a598c46f16614986685823304823322919c58d0709489626783cea43f15e42bb9017004e0e8c257521d8162105a909c699243946f62d185a50e5d0cfe0f1833e98ef145c63b51a98d0a0b7289bc3332263095c8e550ad80f601dc14150938732487c2064c77888631ae0b284e0989b07942a54c4183be48ca61ec7250e3e19442fe4199837e06dc0cc4c07847e09149304b038e52088c10f8b0297ff14fc05681d097c314c429a8ad897b3180c2bd4bd3852602842189229216921ae3a2886a979f028c21485f5081907c60f89224978b021426b83ce97831c5c38f86f4977b1d1c35a4bb78a76484a1b8c75306e12eae33886b8975317d49664b8b88ce11ec23c8c332586308a5bec1d702f52dc60eb817c96c307548de4b439686115a598c03718a92c0631d82a2839f2d8496f8b31039e2d6c63b41cf96622c045b88b6109422d6c0e781bd18ca035c9684b75990a0fc46324b3196022dc45b085390a7a06f40e2853b09ce2cc4250883303322dd428184f7159d2dd629c853d0a76274c27589d496632dc45b092df16620fbc6304b7196c24b7c58085b7206e4a945b88b75189a0f546304b75a5be4a945b8903709422dd462583e118dd2dd639587190a7214f429f8543153210843188ad696e340dc63b8c4f09421cac38c85390a7a14fc6328405153210ac3188a9a96cb128494c4b6196020e342db83b0939327244e54b4f80020e125a4c0df0c7644dc5d8481983ea206485680749653095c86c4527832e1bdc2934b01960214f429f8b7c96032ca45804b458b2e3502594cb2917162ca411b8be0965314fc29e9127177a0eac5da83e9179d2c7629c853f158e01bc91b4b1781c22f62583c46f0cb9167e2ce859f163a2c1c5e98b1718822ca45a74b178b3a167c2db8b61168a2c5c5a78147160308f45804b458b3a167c5b0859b01ee072c0de814d05f60eac8738bb696531a842a9855716c92c1e58e859d0b3e154c29e853b16522c1c5a492c30912190c5a28c4116e211725b6c03702052ca65b68b1d16c216742cf85570b360b2415e8b4f168a00dc07081030efe036c11e8b0107562edc5ff8b2921cd2db66208ba9169d2da60c88524963b16742cf845f16d22f4c9618b1d160e118c6204b698b3a167c2db846508e611ec5838bc519122c5a58ec45f0b3a167c2db92c3160e11845c78bc5254a2c725b0c59f0b3a2d8411d8b4e96cb00ec8984b078a7a14fc5e0912718792c0629e853f160e449c5804b618a7a14fc603912717552c7629e853f16392d3e29e853f18d52d2624692be962f2c5c5ba4b418702424c1694b17971e2c5c29d853f16d22d040fa8b6d167216145b28b49168a2de45a783770aba1d843098c2e969317342e78b6125b62d225b6cb8f162e46a45ac92a516da40dc1f08b60a35314ec29f83dd16d3422c5b04b4f8a7a14ec31c863b16d246a45a7501b906216f255dc46515752fc60ed901a97cb12149614ba18bc216f25c7cb8f25b602241344b8f96722e3c11b8be507ca2fc25c7cb8f17414b062028396971f0f945c747d1a5821f4216cc2d91769322624392be98d7167c2ce8b7d96fa449c5c54b5b8a7214ec2478c6b19112d1629e853f0b3e16745a2912716b5310629e853f0b3e16745da9127182d2f4e29e853f17a6449c6234bc58a7a14fc2cf859d178a449c62052c18ec216f281bc53b0a7e422a644d2a50a7206f40e2853b10664b02635c6f30a450e5e02685a1072d315631c92c7206d2ce66358c5516720fc46444c558a7614fc8458c5507ae3222970c7210e3214e429d85230a4a065437b4b438ac62d0a96fc48925854b7629e853b0a7e0f2c1e4801f0ae2117296dc53b0a7e021c2ee83d08e071c0c1cc52cf85364b3a96cc53d0a7646a2964c103258f44ac32f40d38a7a14fc96392c91536034c2138984a5974b2c1cc50bfa17e03fa96bc4bd25ab201c3e852d3884e25da968c5390a7a14fc9688983083e25aa968c42d0a7214f429f84231531034e0e781bd01a54b3e3a185f503b210a48add15b06cd4b363a08431216a4b2e8a48624a593073c29e81bd0a7e109421880d312d54b1e0e785390a7a06f429f8a9915ae10a44c180d380de034a1b0c74306c1456e8ad87c6a58b46ac37552bf8a7a14ec95f52c38c864392960c1970a494afe0758456a3530e048494b2985ae0a8a58ecb29224e2c721b2c50d085e02340e9873506560a6c8d483649393274427689c8a3971b5c0b6831e87c70f8c8e5437183d20c241b850db8662436a854c74f0d750a9606f863b020642a41525175836a45d295dc5a916ed4ad63fd877ea54720043d8525f95fe200a8d3c6a10975430636584dca07f19642f585bc985f1a842de4c2983ea2062600c56904312fe62ee83ce97ef0d2c1374bdb848639925eac26904de0cb41304ba78a4605942964b9182ca13925bbc2e104352d76860904296ab1c7438a8b4d8cea1bda186c0e3054a0c348204b47899e43a20e4c03b24bd00265c881c90012117c5a541c980122e445ae8b55006e0724820858b185107265fc8b5501be00dc22f90c080132e440048b470391))) (q (q (ReplayFast.packedGroup 6 0x4f36679823b19714f2e11e8225199d197e31c865e99a74f2c68d8cbf044a334a9e5d3cb1d1208c471c53cb844608f476b53c18cea4f025a6c71f0e2e1bdc5a693c18cce17f29c8c325278147ae8f59391046208f472053919d4e088c77345cd8b9a3bba800d0011f9a11947e0500188c611dc8004ebf8072120485140498096012475f464f8c9e4e429e4c037195d4f1e2c4909aa78b0f5c1f48f1aa7871c7c38b86f7169a199c5ec51e582f647948b453c182b22cea9dfcd8d07b23dea9dec15b09de2df29ddc74306cd45268a48620a7731d0c30f53b78e86187c4239168a76b0df41bd83b6949b0df41bd83b2934f2934193832b134d2936526832513bd4ece12b816327630ccc18f53af8d82056c27c84caa31f463c376537b84ae0cb413353778fd220723ded1b70f7a46c2528c16926f5278e2158ae89357278c193832b1355278e4f1832514a14cfe224852ca0d70d2c8354e29a67e38a2840c92b12cd3ebe396872b0bae09849bb807f03a136a621681db2101217e6d48faf10be0fe41fa8fb2a10302342819080817b361c05e8d049b4b0efc6d253ad83fe09929d5cbcb04d124ae495892d0652253a9d4c5eb25051dae3b591b0a74f199c16953a5910a236414788ac8f6b0ac416947ab8f561ed29d1c03d013124ae193832b12554e862118aa8a55b4ab4533828f140d0a46148895a9f0b3e043508f84852325ec148893ca73f01ec133539d865a0c7a9cdc82f0dcd4e662158962a03340641cc53978e3e4dcc9bc85fca72b40540a953938736484a9c8c0f308b54e3e9c78266a6f30d1c5a650938e6e424a713c1b50a9d283e5078e27127d290e5219378941f283c149828f14e1290e521829b2725283e4f7829b141d4de69c8898c9c4f25741488984948729fc1478a12942f4de45218a85051e285a521ce2714854de69bc8992a7270a4c4f8539192860a444b053799c4e25929a8c72526a22f621b7c26706de01ec0da9378a71f01ec04c4021802a008404c4b1b801e2c6a997c71f0e4a4cba9c6c34704dd4e2e199826aa7130d14137537781064dda9c3c73f06c528de4d98a3706522a0a9c2c5ab074d494e2f59252a6f74dec2725383815a105a9c0c73d0e7e29fa9bfc4ef14f54df621089bea6f7138c225852ca6f31c7c131831d26ed4d9e02d9366a6ef175c1305375950e26d41948a389c33386471183dd1c154dce1a3866721fd0ace100857b0566023a06cc1b701b14dc60ff8268a6df04340a6536d863a098297dd2fb0856108452c53678e5a1c7c395871726cd4dae2ea83cca6d301e403b81d0a6cf438c10e5365896629ca9afd01526be009a9b1d133038e412a8fdc1b523f54d861c0837b092d4b9e46d841f11a1035e0db80d68ed71dac941432f865e0abc973534f8a2e4d3a176c1ff03fa08041764cd999b208d4720535f8216052a155c2fb055547ce15791f2a6bb0ba41738137043103660e380d881af071c06b532b8a164caa9adc11702a14d6633686b6a6af16ac1da5355854e0c728a7c1fd04020b9a388c535229e1b0440787108b47168c2e45353a4d60ca40ac87baa6a30e6c99e4bd98c0e2f62714d34b0af5384e71484631c254d3e2248c6aa69b047c0a8534b87020df4254534984020e04327857a8c4f06dc313534785f6466a9a2c3070d6d0aae155919aa6871c5c392866305fa1ada6efcddf043e3742055c1ff03fa02aa9a0c29d0ca14cfe22290caa67b11142545261a4c208fc685533b83d6154299cc6570dd54cde05c81d0a66b075c49653338262310298dc4af263612a2998d1a523a60292997c4e5037e12c2996c6c102b64cae375918fa31e05ea66ec237043e3372994d3291d4e087c7735329846e08ac7204e45848608a411a8e44a2f714648bd53279276107c4a149fd885a108c4fe5325803e006c05c5323846a37428e1c33b23854c867fc82371d554c4e03793129b63140c0468db0a63f0c0c861531d836a138298dc13508b5349674982351a494c5e98b8243046e331298cc4e309ba05a43ed53179d4e08d469a50558e8a41543e653158a22138a2ccc3870cf21662989c0ad22654c4636e882a827704ec17548378cea16623cac8370f29406680c80c6a61f3f9c6df83df1f914c360ea930b8656210a984c80f0f85068e927845a830320348d2417f82fe068c0c04b4d8e3e1c5c5a65307a24e424413f530585ea287a981c2412603089c72252ff80b6086a65bc23f044e32da97ece951abe0f7c75052e5a5ca3a541f58d5ea5f729fc20f8a5aa5f3037c3b252f780ba0862664ccb704563322975c0af25d525c64b8841f13194bd638b87250d754bce6ad80bd19894bc680883b2a5df4bc430b92eea5e33ac430c8ea8a5df185475352ed8d4a3aca975c07b04fd4ba638b87250d694b9e0b1831c815702ac13f4d59904220e430e4d579ab23a3c1f28d569ab30fdc1ee8d58a5cb0fa41f88d56a5c7037c58052df8ac6157c1708b7700360ada91cc15f01e91bfe0fe86fea0c342448304c5588de3152186c63d06192d7601a8b5ca40f4a1490350e58e3e48e282bd0e520ad414e2bb9052a43f1a4490f525389da494a932c1d724c9491617d9244a16f10bc85b525788ee48ca5e9c1db17a544e62c19138a45f13bc92b51c7853648ba052c0a5238d46960ae91a4a37307648dc519d83b646728a7c4f3229d) (ReplayFast.packedGroup 6 0x2bbc5db8adc8fef14d42988ad7075651ca219c62d046e184c02285370a62090c57e87f708660fb41eb80bb17322e3403e906316f6026428b8b970a26119456247f78fee1d7c5d283ab17112cde5cf823717dd2c6629a8531234d186630c8bee95ef2bdc58c4b27964e2e7c1f88b18964f15f459b8b26990314d42988805234d2c9e59e861315ef2c9c11e8af6964f0eac5938c0d8b3a2e94350875f20352cde11b83f117dd1fe601485950ff22cdc2ca83f1190d1fe601485951736321c2b08b13181a1fe2609c513189930360b783ed07ae32046298b7b0322065463c8b6f18261b8459847f9805201142ca8c870ac21fe404c83d718a64c4c83b47f980fa0f5c62940298ac22c4c29b853128da51c461583f107ae2c8c60c8b7b1842518c40187fd0ff61e143fc88490052518421940298176158403e8b7b184230340148098a8eb1a9494b5473a02e12aaa38d46d18560fb4612546f8ff651a296ac5350a6211dc350838525aa12eaa36cb1307d251b2874c48721d12d1e2438b46a8db15f45cf803b28de0f9ca36546f88d651baa36c3eb07a651b2a37c385222e51a2a36c56128d7320c59e8c5916f631eaa34c5330a6a18e421c4c0d832206545ab8c7d181d00a6014804316ae11bc60654638c7214cc29a9462a8cf2fec8478bb2a8cb01f4013546388ca10e2a30c61717bd517e25e804b100a1d7c1ca545d8a6a14c423384bd191a516e3fd8804a8b320243ef545780ee01f480f4ba58a6e14d45d25455901212f2646c5330a6a038421d4c8b81d6009a618c7550a912fd634690ca9747012c1ca4b1397463234618945516260ebc645823717e9515611a8bf4991b0fa464642a38c7a0a8aa29c74d06d5115e269845b08ae1a448ea54518e820e6282ac1dd20a9513e1ac868f0e5d2fe60438bf8a89b07ac2a5544b8d2a12ba94bc58f252d1eee0ac87bb2361512628684f513a5192e32586470e5d511e2d4821aa547190431f872e960318ec0718b01254610f2a22c6c109e21b9a9b7c90d1216017c9b74121821e0484892544395b60c9c52453bd86564ef2a20c755208d1a2e34586890af543263a983052191188e2fa84290c4503360ec80cca87f076405187430bea10a48a0543d8d32475497b82fb027550ee1809186a8731a3435a54378d1a50d61cd90992867071c20d54318b8e42a2359c6b10d661bda066d26d01994eee14d93baa0f70e6c1dc486d8b82171483d46f58e8e1bd23d4c5bb0e76028483387a910d950be244913aa81f1a3425752ad8ea21522148d2ad05215036a06940f047608bc719542d8ea2153aa15d285004e449402982849da7087c1198ed2a85307f41435427a06203f28bfc1d922fe0312a12c64308a9465e2149196a81b3c24a068e50a847148437e542199e20f84675541f8b7e170c83d541da552099aa0dc7130e3a1ad2a0cc66d282f0d1c37e41cf839e2ce2a0ac1eb020f1d448134101820e001408052cb8e82075c965461d877e17d439a85eb09ea1b0430e88450f7e1fd42668a378352102a4f0c32713c1269e4d38a36a8271d0439b8a86a7ab12045a552bd805a4af2598c58f166131f62c38c7ca16f0a4c85b53818b224f529b9c73b27014c5636593148d8f1b1c9b951f38dae47ca99ec691267915360f5854ca4af00c492b52e1a54a4b82a08c75122a50aae34982aaa69f1b3c9a7432f8da20cba8bdc6cb22f504ee34c813aa5ef16cc97b464d826a1932908c613242140a60dd9028a5630384958540f9d8e0884730540d844a3ae26c2c3f107ae36125dbc135176d36666cc8dad9b5a0fa41f883d71b2d360ea06940f07d20fc46c1540f9b0e0fdc7b3540d9f063dbc1f58d8c9ecb0f5c7b2540b88ee2d2aa04c6a50d4e3d42a03c3e707aa3c6aa02c2251d91434e869847708f237c2049c06f0125500e952826e9f671e743e24dad9b5a0f641f58fb29b5b367c1e98daca8031a8489752fba6524fca88fc14103a123de47b92fa9f87396c5a58f1c9c573f0c88f847908c638aa9ffc05327a14ff638f872509624fee0df84e0a7f300e401d8dcca25f163401c8481225e19829fbcd7b044a358247bc29711ee107c48e53f59d763c529f9ce5b1e7e08947604ebb9ca6089475d4e45868e43fa518ce4505e20bdc51845ad8b5a085a9f8c2572739211e42393baa2971d048a5862299e726fc1928a3c9993332467953ef854e44526acc7411ab20e629f6d25527c733d411e8e62a6f3037c5ae50739dd241cc69b4d3d88422aaa66fccdf1dda3ac41118d3c99bf4de4665822519bd4de611e93e2a1b70af416490c721b5211e42393b89c8b2a0417a8a1c8ecb119c23a8ffc82e735446e381731cbd024e04980d4809b01343b2409381260d1c526939719bb07fc1334093a6f2024c9f54cc99c8a337466453eb8e3e1c5c9f4c3470ded4f9e2c68eb2a7cb0a3414b889ea7c7391c1188eb0a7c308e466753df83ce0532049c66d0b4619dc33393b501254d5e070846d2209024e1a382670bae07fc049913b26ae15ea9eec2d505c20b4a824c02f00c6412482053db8dee4a9437d53d98b1e3d4a802c58520094f5e83883d307d234ba9eac5890b063ac29e9c5850b1616447e44ee587a63b929e8c5ad04314f3e75483dd1d394f2e0039104a1a73c9423d8de499e7434c67993cb1971434e9e790d31c654f3e11e82231d8d)) (q (ReplayFast.packedGroup 6 0x39128d0c7472689427627380f70a6e14c45478535153206ac0d386571556171c5548117060e26fc825907f12de296414c832b23c9211e14b8846a05314dc29888f315c60ecc4788535153210cc5e68451074604925e6c5370a622c4c014843315c60eec1d985a70a6a2a641d1811d151e23c447986d3187613940b58169024b046c013411d8a6214dc47888f30da614d454c8443092e126c63b8515024a1394528816b0239049629b85310a2a2ab42738bcd024a14dc29888f311e2491a5e6c5310a6e23c447986d30a6a2a6463b89bf01ee110c0d383c70af62a94328829d055e4d4c51e4ae38a6e14c447988f10a6a2a64219806700522b8c5e68443093600fc55383ad184e0fa46434bcd962600a4033843315c614dc2988a8f145e0eb45e64e45885e2aa25e6c5370a622a3c29a8a9902622c4c014843315c60ec429a85310a6e2a64257940f21fa1c745558657155a2ece72285c895c714dc29888f311e214d454c83ab008244ec553c443267a492c255871d0d2a06fc80b857b078e1392551cbd9082a106c1e181c7289615ea4c0d27b09591fde0e0841109c910ce29b85330a6a14c43fb8981159e2a842198a8d895612a40e38725083527ee0f0909c930314cc29a898113f6505456949fb8a6a14cc4de898115aa2c4c32b8ab511df14d42998ad522ae4284536923f289223ba4c0c7f7122f432c38a91568fef14cc29a89170fee26044de8ad49303245c85085350a661fdc536806716261c3c0d391570ea21d545698ad10cae2ad491f89d3065627ec27386df0a964edc0f7829b130127ee29a87f70a662c4c48b91570ea22b4c32b8ab5214229b4477c5350a6648fc4e9832b0eaa2b4438481a70bd62eca3fbc029122e2a345898ae3073623bc4fd94150fed27ee48b89bd8e96455a477cb130052245c5468ae3073614dc29988ef154e25b63a5854c91df14dc5898029122e2a34571839b0a6648fc4de90a114ae0cac5e681ef12da06e422288ef094a0e040d58705085e02342868aa316761d542fe828f205245144fd4bcd8a6e0e6c299923f137a428452b8709034e152c2a892c309ce2a8c55385eb06562ece14b91ac95c72b8c0f5854b0aa2041c24185c907612b8e0f58107204e1c5438b874b095e50cc3fb4a8d951a409c38b911d0ad615a429b85330a6a2a5c22e839d003e0f3c20a4a8d8a6e14cc29a81b7037243f454b839d0c0e106a3fbc5370a661fdc5464a2f88ee309a48bc5310a66245c29b8aa10a6a2b3c1c080290866484c91a8a2f14222b8c55f844726a2105420d81c7010202d4a258027043a0e241038bb307d22f32571c5310a6614dc5508433246a284429a8acf242628bc0148b1308be4684571842f13164e0c056841b0e4a175425783cf26ce004489d820708ee2eca8d0c45f086614dc2998531154214d456785ff21561054a1b81c701020f3c57290990bb2195c38a8ae7220e1bdc1a48524987730ec610848116cd30ee2358c3aa0f7105420b87252037071c2584e27882a105c38f81c109c9320629a853115ae14d4298938318a710bc4c14c458d96139261dc46f16ad30d620a84170e3e480a26fc4dd09be1c7c9054c1582da46825c2c5370a6a2e125f7c74b17dd303662983d3184d300e4bb842f15711fde29b85330fed2fbe2888e2726292fae99784148da71b3c369857a97c717fc80f4bdf8bd6320a5dbc983173310bc56b4b89815a106a5c2ca8b153a195c54f4b339312195c4c34b19810a0f3a57bc725081e12c2577c7d90f361f3c3fd848128d230a45cb4aa58b4a1a442bd47f7954a195c55344bb87da0fc489d80451665019e58987f707d2184c2c085b70052019c1eb84bb07da2bbc6068c15186a120c1c5804107712bbe2c08c0d187d12ee0338b130fee0fa425d8b1915ee2bba58cc4731731019e58987f707d2019c25d8b1907da2bba25dc5350a6230843508465171212ea58cc06715ed2c3e022807d01312bde0148b1315ee11ec232913f16cd2bde58986a10fee184c2c08b191012201c41a884b0b7a155c32e4aef98ea119457740678fee0f5c58983e907da0fc457b8c19184a2c8c2678b7b0ae243a45ab806717092bde3fb83f10c262c4c2c08af70fee0fb45898029008a44ec1d58483161e090c5f54b9f816a009a5cccc810ebe1fec5d2946918752e365d2945916312bbe5778c749713516ca344b0f88be2c3c58c8483100a51bc5864b378d422a4a57cc47b15f12c9e23d8b6a95fb0fbc59e47f7964e320c3fb8b130a6a14c4350847315f92c9e3fb8029162614d4298913f16e61a8423d8afd897620143af8ba5188a0eac5cf823d16211fde3fb83eb0fee2c4c57e846b15dd2bf657e83d318b12bf61f383bd18f61604641946b099e15c48748b7300724b52577d4690ffa201c58c47f9900e212a3fbcb85046e2f7a219c5370a6614d42988acf07362a82033c47b16322014403875f10962e9411d8bb1182a300c1129466805300a42ca862d0ff22c4c3508029166e184c59385950abe14dc29a853100ce10cc56b907b155110ce02283b908664ba4a0881070ea206e40f286b501322c6c346807d253510ce29b8535155e41ec56e40d18ea250e2033cb130ac200a43fc8b27166e165421986a10c26159c2b283ed07ae2f8c5f5907720c601f4022853516f61fdc2898099015a019c0689411011e) (ReplayFast.packedGroup 6 0x1ace2c9867a874b181c1d2841a894f0e6c546444f823a11261cd841a886730ac231847118f6133c641441987d2184c61341b18052165c0d7c44f18b20f4c615411d8e4a4812014c11d22ae0474014944c80cf10bc4b44029886604740148715089210643a587550ea242840338537035e294c54a8a93152217ac36741af8866047428984e708321d2c3aa87510e264284589870f0a6e06ac0d781b10e0a129c35985eb07e2185c52f8ab3138a2cec1918325147e05b418e82a7239644c414e8a25049a27fc17991a90f5609da359c537162604743a8874b08321d5425390a100ce1acc52f8ab30d9f1c3c0d382f7108d1ace29b8b13023a1d443a5841908661d5425385132142019c38781a70cae29744e1832b052e4eda253cab10cae2aba227c3d707d23062224c50f244e06dc2a5441980520c1638b8715286905a62b5856f074a2a8a014c11d08662c4c29b8535005205a438b87510eaa1d2c54e8ae115ba10bc2f5898703de10642a584cf0a1e2aec63d428d8bfe171c3184169a2ae0472014c11d086600a458985370a6a0a34182865702d21524813851103722a7c224901e82d32c4c1828657051a047421980290a6e14d43aa874b153e05a420c8449962a2eca182c11d086614dc29a83051516143c2a4854b0eaa07bc54d842f12d50c16146811d086600a4182850f12da4d842a48c4d0a96483c3aa81b5037207bc1e1905f083614d4224842f121e4612224c5351312261449785eb0a1a320a182c433023a0a34850806716261c240d581a70e0a14d453091570eaa1d2c55c8abd085e17ac4bb80ad03de106420d854b099e139c2898c87138e0ea41d6832b18562c448c78aef24ad0a3634e811d08662c4c29a87170a92454c288850f170a17fc60181698d3a195c5998125885e2b7a08ec43300ce00a458985350a6204742538449145e2ecc0b48381089e0e6c1ce890b0da6049480f85ff17b22b5c1468ad90cae2b6c049842f164d0a361cd85350a6217fc56b87170e4a2ecc8118a0d0d6e4bdc14690d30a6a14c45069343060a0b145168a6f23e6081c3599443175d0496367811d016214d4298844f0736242c0b48381073e03ac09246cf805210cc08e8169070202b45938449089e2c4c03384a7145e0eb457c80c321a5113e08e8b130866129c2248bb3082a105c39285ff038e42646404169962610cc2538449176604747138b130866129c2248bb3023a30ec0338a2f005214d4298837d07360e7c1ce83ad12161b4c3fb84e5203e05ac0b485ff004e2b5c021917518a51126253811d086600a429a85310892113c1be839b073e0e744858ab70da6125c24d87f709ce145428b80f715b6275436783c502191b3e29a85311216069c60a901f14921c945ec934126a5113e224811d086614d42988a8d156e113c1e2921c889f10cc014811d094e0ecc2988535151a2434485849b0f261b3c01f844f083642ac3928ad70ca210bc07491ff1305113e29a853112162434227479397b2105420d83c5089f02d40864449894e047421980290a5e14d429883810f260ecc227890b156e112c2248bd9082a106c1e284db099e06e40e691fd09391e4e1c084a7023a10cc03380290a6a14c41cd839f073a242c55b844917b215ec1e1901f0372071c0588c0d075a4dbc58483d31609129e08e8433005214d4298837b094e1e4c586839b073e242c55b844b08920e240138bd9078a02c480f4b0d86f614d4298844f12162adc22584490712120c5ec8c3508360f145cf444f889e110c47f8aa28f27047403384a716262d9c5e387fd0f2651a45868b970b1e42ba5e3c5350a62129c5ccc80709792d9e29b853507560ebc91a8c4318f251a43fe87dd072641342cd91831791129e2538b13005210cc08e8b1506f6019c5b38bc7075210549c184170e4a2c9c0e39099023a17fc29a853117312f1e23d8b6e96cf117c5af4b278a6a14c444289830736113c55144a7962600a4219811d162a129c89f84de962b117c89d804708e62c9c26784a788f611945b3411d8a6e14c40148067086614d454c88f111e604742538bc7151e2c4c23d8473162a2c9c5afc04722752c5629b853111e623c40148535153210cc033811d094e2f1c6a0913f162a0f645af4bc788860e2455383a107521b4c63c84dd28ba12445b744a7823a14dc29888f311e214d454c843300ce00a42538a8f08860e2455383a307420ea43698c7928ba2dbc89f84e1010a2b8e0b48026894f047457185370a6223cc4788535153210cc033802916262f1c1dc846507460e842538c78978f00a408e845f0a6e14c447988f10a6a2a642198b13205242745e384a6a13b14d42988537223a2a62814c11d075214dc298853515322f3609884aa894f114422784cf0af60f1c013804708e62c9a08ecae30a6a14c429b8a99086600a458983bb0766169c1d1811d151e129c5d9c47708e6119461284cf1841129e29b8531162600a42198ae307760ecc2d3853515320e8c08e8a8f1766129c556865715561b261838150894f2ecc29b8531005210cc57183bb0766169c29a8a9911e623c45e6844f0af61294253852f029a06ec0f386c8976714dc29888f315c60ecc1dd85a711e200a429a8a9908662f3425284a716260e8c08e86d3205205ac271909d155a46845d951a78a6e14bc2988153209606ec364c96f0d92)))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc80f440f8a6a14c456b8adb156e190c5d385eb074a1392092c1cd023a00a437884e70c861c5c0d587050a6a1d543ac8513081e48d420a841b015a283c092844914e2275c4c2832b011a2cea224c0290a6a10bc2f583a512ed04960928988881f047401486f10eaa151c2898759039a190c2bc85770ad61c6c38b87130a5e14d43fb901f09ae0f140e882ab202a046c0368151058e41bc97f83bb0892337c30985eb081e2af2224ca7113ae2b7c1958cd2881f190c41983a916de119c63c43a5886631ec419846716e5073608e80290c861c5c38a81698736406c20d411d8052103c08e864302d20e6c83d411d881e00a408e85970b2647b20b4c449074a1e4c207411d881e11240e68619023a14bc298816911fe110c25341cd87020dfc1be8bea82d32f640b48aa30da615ec1e1901f039a13643974449874a103c30c811d005214cc29887ab157d0e96207839b0a66186429883a5081e047455f8029151a104e24486ce874b103c1d2839b18690e962078619023a00a42978531074a07040e6841308224a8c258871d09c2110c47f89c4874b103c1d2871f08910e9620783a506fe186408e80290a5e14c426f839b08364ff422184db11fe24bc50644df8c8613840df81c315ee4a8a207c619023a00a429985350a622b3c486890b156e219c2078adb0cca1b2c3398bd9241a0f0c2bd8a250a6214d430c890d1216047455b8029081e2b6c33986650a662b3c43386cb17b248341e1857b0a5e07040e6841109c246f424483b0881f186429a853110ce047455b8533159e00a420784df091206ba207c619023a14c429a8ab710ce247c5178ad70bd6270c485890d0a662b3c014852f0786103c3678af50b2e4a8c2bd4a2f8a6214d456b842f130602b42f58533159e00a420d871f0d9e320c244850d18d627524e1c5310a6a181c2178983073a2e2248fc867023a18642988535156e242c4868533159e00a42ff89c3123e27549a78165141a048c5178345033528be2ff81b9144b0e7420d4a0d8da615ec1e184e2923f00a4433811d0c3214c429a8533159e247c4b6850d182125b616385350a622adc3388ad9067229bc28682f71815219e08e86190a6214d455b8533159e00a428a851715b62754433891f86460cac1948a6f149205b436b831d057a0daa433c0290c3204742988535156e14cc56785150a2e275456d848f09ce194c38481ab034e1c1437588670f16113c0be46198a92247c30c850f12da23ba30cc91f023a14d430c8ab9085e454c4bb4619805217fc29a811d123e14cc55a85490a2214bc5068619254528362ff89c3051a19ea3d5c485094d1e4e26784a68c3306ec813444f87e20fac61544198c32321a08ed1570239068620c8432823b068434e811d08be00a429985350a622b3c22787930f56275441b892f0cf520de320864318d51eae29a853115b6117c297850b15e61eac2ff92a3138619ea3d5c5350a622b6c5ef8ad68f27047429a8531089e2b6c2998acf00521eac2cb859321062b5c3c981b08f5700a422f844f03421a7433d86430c82139c29985310a6a0474567852f0a5a2e443d5913d227601044fd8983085e2b5c2ff862925460ea40e6841a8f5714cc2988535023a2b3c01486430c822e4431f844f15b6243c3d585ff15ae1e4e2f58432889f14cc2988535023a2b3c22f80290a5e1b2c5068a250a32113c0d88793203e10540e680ad0fee4a8c3ed801317a244ec6cc47938a6a14c422f8a0d121624349e1444f8052113c2cb8593106d113e29985310a6a047456783c30052117c50686cb1216243433393c30af61e4c89e844f15ae16fc31447938a6614c429a8acf0a5e243c3c991bd0b5e18a420d8ad7015a314a512c5330a6214d456786cb0df5283629985310a6a2b3c36580290de628343678597227a284625d8afd1905283698c864309bd262e0b686d706390c26184836a8343455c29a811d0a6206844ea8be1005219b41838adb0a16262c506832b06d629ba506c11d22ae2f84298853503422754014866d15b6142c4c5845f0a5a30424c5c5350a6200a43368adb0ca61c24382832305821bac8918869145a1f2c4c5833914dd262e0d3870505e20d8a0d0d1570a62047429a8be112162434014866d0cde198c08b90c917b229bc0d0834503be14cc2988535159e05940cd819716a64a9423c8c0e889f14d4298842f213e260a147c5070dd5068629a8531121624342998acf0646510c8e5825d0d16068208ec44f0372071c08e828f204e14cc2988ae511831a3484c428f823a113c05b80ad038e06e422f80290ca61c3429981a70e0a14c434e891f131628441cd88c121322a3431f89ff251a19ec2db814f067a0bbc53b86a9051e2fca4ffc3b125220ee24e1c5930c51247e8f0844e823b113c0dc90270239211e1f58b3c823b113c08e84b11386136420a84cf0d1a1a640e6852f00524a8c05b80ad108d23062cb85930761211e22f80290ca61c340d387050a62271400a8567123e211c460913b067a0ec446c93a50b6e0bcc4e3c36710b7216c35449c586fe00a44978aa29387047422784b1151a136638e84a50fed12c60e681c70a5e1cbc1cd84b109b21052497c5970d9d211e2b385790cf51b3e42386ce8f2714bc4238793121f2bc41f48af4908f0f9c1f68c2a8f5714bc3c9c72f09aa1b3e61283e91905) (ReplayFast.packedGroup 6 0x469c164814d037644220d0c5350a6214dc0568a9900520e9409283ad0262171c3588aa9209610bc4b7416b8a6e14cc2988aa111e623c4369853515321c240d38705088623cc47886530262432c3468aab02d6138427384930a2a05340a88aad03d20bbc20c8a5882d705ac08690c6824b00a40d08671034200a433185370a6202b454785351532068434681cd0a662a8447988f1074a0e8436983a3033226fc01486530e1206ac0d38705071203dc1e383bb008e12a4336830705860b2c556907f02490f1e07b8a8f137e23cc4788653007e051c25486bb0cda0b0c1658753024a2ab21c4c5350a6214dc0568a990a662a840d0868d2196114447883a507420734479857b0da60e8c0cc89bf0052194c384870507121b24036806f004e25bc1e384e309ce19b41838aad28621aec5548753053229648dd832b25890e26254806d218d06861d285350a6214dc0568a99074623cc4788533154206840da84a900da046c93b41a1839a02b429b85330a622a8447988f10a6a2a641d283a10da612ec27284e109b200441c48a8f033200a429686f10962068225dc4d90a6e14c40568389151e07340cc89bf09b6142436784bb1905136e0148389039a190c33d85310a6e02b40cc85331542133c25883bb007a36b226cc389039a44ec26c83ba82d305a44238c2a834314dc29880ad0a662a849b5862903422aa226cc1cd015a14dc2998531154223cc478853515320e941d086d3074600a429783ab00de25bc26c864308a2129433d857b004e0f1c271842f0de21bcc554890f169a1cba26cc06f074a0eac29a85310a6e02b454c8a8f039a14cc55088f311e20e84369819900521394865863f0af60f1c219809902d10e260e680ad0a6e14cc2988aa111e623c429a8a99074a0e8436983a30052110c1c483bb219601bc38a872512de18a47224389891e0e2427084a982d62b8a227c03d28c90e9629880ad0a6e14d454c8029074a190c31f84a8874b14c405685370332073447988f10a6a2a642998aa100520e942278131281e19ec89d84b18a6a14c429b8a99026226fc0238041008a05340a881e903ce29644b790db058e02346798b1e889f0e2455343a58a6202b429b81cd0a6a2a641d8909d02624754a0787150e4a18bc2e441998a6a14c429b80ad153206642b583a109b10666258844f0a6e14c405685331542066428b8a8f039a23cc47880290da615ec3218b9120ee05a41d244b18a6202b429b844f0a662a840cc8519155a145c27381cd0052194c38787090e0a15c433d90c914b2136425883bb0b6e171c55485eb052e1b9c85c93b889b314dc29880ad005214cc55081990a32073428b867b0a6a2a6426bc68d23a912c629b8531015a0eb4258806f12dd12c62b885370a6202b42998aa10332145c0e68029085e2aa42fd84b10c6105a61f88168889f073405685370a6614c455081990a2e44ec0208029106614d454c84498262104e0ef814c83331b3c0e685370a6202b447988f10a6a2a642998aa10332011489d8c77154e0e84369419980521b3c41985370a6202b42998aa1039a23cc47885351532066487e86d318ee28420e6c1b10052165c2b080ad20ee07340148597089d073659e816987d22c8a08ed2090dd502b608e830501590496995831d134d02b6224853502d214c4485890d039a049408e87170052104c2588ad7085e260c056927889631d3c3a4867a882714d429881690892242c48681cd024a0474258920f078615ec4e18ad70e92047425881cd0e2600a426b841318d5135e2248125005204740b485350a6212c4485890d039a483c1e1857b13862b5c56d875714de117c4ea850d065625b460844b1889214d40b48531121624340e68125023a1c5c3898029091e121425883c30af605a408e87170a6a14c41ce841b076202b42df8bb6889300a433c81690a6a14c408e80290b2e07342c986cf0de20ec40d88411078a242c486871b0e2e14b455b843307e20fa45918097031640548874169839a0474389802902d2143c2a581b5082613820b4c169039a04743ac874b0eaa1d4409280290a6a19ec2cb859303621b3c2898449157a068456f444980521b3c26786530e1206ac0d387050a6a112421985eb07d2275c5388c210656119c99544498d9e133c29a8ab9077601bc224441986560a3a0e6c11d09ae1d6420c81cd0a6614d418282f714d9135e08e85330a6214d426b4419823a14cc29a85310832135e1828ace8833073429a811d0eaa14cc0b48ad10eb229b426b802909b2164c20c44d9823a1d2c0e6869d024a00a4477867a89af00a4329870d034e1c143098617138d073608e81690a6614d42988acf0ea22b4a0b4c3050239049608e81690eb21d2c3a881250052191438a86530e1214cc0d387050a6a073456a8a6d15a6513427384d7051e0bbc179919b1455135e299853506460cac19389d31116291a147c6eb23564e1a0b4c531024a14cc08e87150e2e00a4321853502d22b3a092c0290c86047438987150a6a14c409284e118d606fc14784d7095a2adc4ea850918ea119c2318b6b1066309226bc11d0e2600a43218125081f13840da854a851f19a40144125805219a408e80290de21c4c38481a70e0a14d429881cd024a14b42078adb156e194c3a7875715b229bc1979443051e21a43e5938705e60aac51644b1882a)) (q (ReplayFast.packedGroup 6 0x2140e84aa783f63d62551c13509592a867b484651ee12a7e70a84731c1d2a761eb8e8e952f0fc46b144db89b636fc26d8a971b6529de1f48a76952f136c1f48d9c952b0eac1d69329145e0fa4546ca8d045608dc7234a8d9d62087c7764a7787ae3ec2537ce1108f63f2a524c303149129b6536828b0512256a536c9ed052a24f252ac52d0a52133c24d4a5194a214a2517ca2f1c7608ac7494a2f846e087c76d4a11942208dc10f8ee294233a7c1158e3e93ab108c52c49d38b1a4aaa424c571109121361158d5c8cf321345368a548b57237414c887885530eb402a89d51422274c037806d0c5a29245368a55145e0a5415487250e2e18142d5860b270a19e425c9157131919e64448b4b12f638a433c8a2a85530df4903810b025643dc0a7898d037212dc14282a9130928be524837d12c628bc903810b025643dc0a78a7f037212dc14282a914e128be38b860b14b628bc8ab8a7e945f12e42138a2e94db0a2c144896294ab251414a89f294930ce41b442a9a0220aa481e4453822e214a1d0c37d074204d42294a4780ee407a4fec9fd264d114e25684530af528fe51e8e37045639da51ec2371da528be5a58e74945b39d41f48e78945739dc3508e7a93a708cc4e94a25a73e09ba4e9c6a713a60eb43528a2505863aca512c3ad1ba2274c50883ad1d4e11e4100805506fa28941e983eb220a3a7c6ae80dd089d28961d6938093a70eb47348a11075a274c5128dd101be11e49c09104944b1a9475982cb1d11274e51283ad260216cc0fe83ad007e2ce402a837d25ee274c808827d207a4184043810b004d289619182cc94230eac1d68a111d2628441d583ad04663db2511c467256128461d586a7141b08dc73849d593aa283430a86a71f0528364ea83ad1f02275e1198ea693ab0eb480683ad0c2e496a4e9d2f72022450c81e912683d30be40f4924506d1271e2ff9384938b1d1c37b871d1779270e7a184771e3923be0ad88ee937f0a6496649bb83ae13bc1cc461d884218724c4c74f0b8e44d24c0c42f244125b609792fe90af215c080492f899e193a424c25b209d0e261c4912681ff119c07f483181ce09a232cc485125d15761e7855d180113562ec84d5079d15765fc91430795156ea2a87de86a3086c1b680570505002e250859d06ea1a8423286390ab6002c00383510fbe1d7c3ee882d106215745d086588ab718e42ce858709421a8421e87fd0ff61d84424903e81ff03841bc8033009612844b6855b0aae0d443f187850ee6003407f808b00c525b607080330096128421e896d100525de1bc804b09420034401843c92db1e143b980ff011a018a497c643123f133c22d490f8d1e50ea485d167019123fe0ac832902f923be0eb84ef28a247a4265488b852e0a644b3486783364a940cb4649899e4a320d2c649056d05761df86c502ba46943398813034a1fcc2054847811209ba3fbc49d244a126a3d5c63901c24a723c9c48f0ea7165c89d470f865a44c2386c03f1915032606481a5019d1c2621592528e0b11d42398df08de71ca457d822917011b3e32a85e70dcd1aee39c815b09f22cea339c39923d21332184c75306110dae3ab836a8ccb0d04a29464188564b2a31fc7352751186621891492169068e05b864b034515b6110822319c515269f08eb88a8f19b435c44df89be370c6d083e91b6d14be1f783ed1b3d0a8e07182a289bf137c1f583f71ff5137e7e683f11f79136e26d83eb07ee3fda26dcfc907e23ee20ddc3e90375136604a93888977160c9f344b1a2760eac2b1931a88670fac1fb8ea888333fdc1ec8fe6881f15a42b085c8878f15b42b285c8874b15bc2b385c8874707fca144389a066404209dd21325ee04ea0f0c35b0eaa180439741cd97ba1ca410f8b8283770e0c43283eb07ce36f20d8ce1308f2119c7e041af85f6461a026c1f70099069e0d39037189e31941eb8c84834f2dd459a41a182de117c082419d885651420ccc0e108de18e421f416b808a02620b4c16503ca144c0cd412586b61824397410783c202540ce40ad85962d42014c125005205a40d080ad0356165c2a58549036a1d440b58643091219ea056c1250342304c0d5802902d2165c85080ad0e1214dc0d387050a6a143c0838a5513760e240cc4107805205a42cb81250342143c89d8011015a06bc81381070e2a1c4c2b88643079a26020d7c1eb0249068609289bd02d200a42cb81b1091e14cc29b80ad0a6a2a5c89d8041106611242954169834202b40d7908b02d106c6a268124834306842b080ad037606c20d0c125182606ac85080ad00521c2429b81a70e0a14d40d086410c86073452a89bb0712143c2074389953e2a2c329850b0656505454e82ab051e0bcc51141cd805218fc32186410ae202b425681bf09ca06ee83b816883571d2c2888548834300a4092819983d6041a0b5c4e10e261522083d0270a96041c378850f0cf5049605685370a6614d42988aa1153223c447983a5074604941d6816b0952046c863416b8a6e14c40568029039a066429a8a99074a0e8409283a9137e0e8c1d6816b02620684256863f0d1a19ec19e8a5911e223cc547853315421b4c27284e121ea10cc86c86f307d228f41928c0e834314d42988537015a2a6401481cd03320e941d08125137e0e8c1d6816b026223cc478852f0c8612942bd81a10cf6) (ReplayFast.packedGroup 6 0x207460a87891712231a31fc09311420df41bf87e68303024c450837d06fe0e040c08329118e305431f88d103da237c3f3d0b7270621f231fc8d70a1a024c45083bf212e204c3f980a50846108443e91f911bd06060b7802306f6005c1bf818111be36648fc809883db0df41bf8b228303024c450837d06fe42dc43e8181270623420c0c093114242dc43e85f70e6a14341bf83810a6e45c446b8c15118e18fc43087e7069d024e59a8181176e024c0f688d1112623a429b8bc711be17d439a8bdd17be231c361850d0bd618fc2108861147e0d3c46d87e78fce50444734bdf97ba024c0c08bb703da23a45e388df166a2344449837f070230548b888d697bb06045db809303da23a4449832926f6231a5e3cbb70302024c0f688932882236c8b1824d11d22f1c3de9147118d2f1e0c081ed28822cd49734093830207b40c091f1012505762888b3c8127236c59a88d1083e2edc44985030302024c463837f0702477c46f85f50e82057446b86cb09ca01bc8fd4093812646525dbd0d703012ece9a588d4975f1de44108398974f028c21485f5053216ec8a0433b86760c0c86a4181949206025d0c08911fd2e7e1be838109552e5e1bd837f1b31223625b888c970b12dc4434b8386f60e04091849896e70f747ed4b3d86fe0e048604703885a108c47946e78eae411a2a6c54d0a161414480454d912a13f444c4181830218042a6468da2ee474c41241818302236ca20854c880f21f42118b72830321f459a88d1084615dc2b2837b06fa0dfc1c081db1706139c0c088d7182a231c381868d11d21cdc3618399103a1e244178b85080e2cf44738b891126145c469867b0cae1b9c1ee8faa9713023447f4b3d8a9a171c59e854c970b2e0c273887d166a234421181db0d1a23a439b839910360e041bf818111ae3054463854d0a6e0d3c3f3898911cd2cf63a791348fcf0df459e468d87020dfc0c088d7182a231c29d8b8309ce21f40ed8b3511a2108c2a680a306b61d2480986cb0a2a224c39784e511a602340ac81b5037e1a34473873d203240d402f80f702991a3634684b311a91c0e0c088d71706139c43e81db166a234421180a30046005c1bf83810e061f9c1fe8b850e6e2e225c2c87d166a23442118b8309ce028c0ed87030fce0ff40c088d70a9a008c00b837f07020e6440e8789170a2e2647490130a2a026446984631b4d2e161c0837f182a231c27388ff1126145c5c888d30e2644d42e384b911cd1f9e1bd837f01123662381c7e70fd61fbc41087030815060659a88d11706139c43e81db08461534051818117120e645c2881a97131cc439e91350b8e239a5c2cb3511a20efc3f7880d0816469438388c7104a095c9c58892830321f40ed8b3511a2108c2a68023002e02640c0904697072cd45c188d0830313ac59a88d10e621c4c1cc93b3103606044634b8390fa108c011801706fe499c46b8b1f112602646d84b6b963e235a2a6c8df10fa2cd446885f50852028c1bd837d06fe153446d81db0e822b6c5b588e90bd614046cc8d59011216dc80c805f07692dae59a88d10702404c8ec88d7118e13ac0ae4adb80460dec00b837f15b51536468837f07022dac2a688d70d96144426e4b75895623525b5c87d11a2237c21488e90bd6008c1bd801706fe36647ef8fbb01320efc1ed8b6b11ad2dce43e8023002e0dfc8b28bef1126026446b808d1b492dbe2898b1e96d7144c7fa4b6786524a0a2a6c87d00460dec00b837f07021d2c2a690f311a6147c04c8893077e02346d384631b2d2d4e335936096a302345f84b3d8cfa1a0c8ea88d4966b182c1be837f016e1072599c1470d712c9e1be838117992c8e2ff8414963f059490c4b0d912a2c3458ac37b06fe217a586cb1103822c34480816511fa0df41bf841724ce23aa586c095162202240b188c90382220485e88d3161a0df41bf9165235e105c483890311d60c9c8cb4b0d86fa0dfc05080a316192c4e05b90089623077c08b819a961b23ac80488a69613057c087819a960b0c048af42f986720be41b54afda022485a57dc1df24752be66ab92fc95ef299414a89788f7346c43dc930c8ed70ca43b54af59d1208ac71c4af38eae4c7a325c64b08b52bc6712846d1fe12bbe1fb83df18ad28fe28281d721d928f651e9303147d2136577821f10992bbe6b382371a9d0bae9b493368567190c16940d785ce0bac15980d695c7265414a8a86952b0a5c4ad4a4f852a29fa4f0c2c504dd26a69ba89e113520cac52749e1864a27820f4ca950b6617740f44adf953a3a541e98ea0953b0fa454e4281a42e4dac14045dd85f6439a154c3dd1ee907a62ee81e9075a0aa2140c0e705010aa6316806f05522aea56ec75122f92b4e12d82668bbb0eb454a92f520224bdc2d98ad300aa0df4036896d2246481c074814f03721772569c1fd1529177656e8a950b660eb497a86b906fa4bdc14185dd15a52b761d690cf25ea2b7c56e85df152a096c97b4adf8b662a5256ec3ad25ea407c54a8055074e0eb435c9011071240f4337934895b702646cc4ad59b32021c1344ad38cc619bc2bd4ad1a7a64e0474a857f1d252b3e19c826e83d307a454a4abd8216053a0f4c1e90e2a430a0f4c1e920212aee55d8299052e259255dc993052a2a1255ac1b9029d2aa6554897a9567485c0734aa9852a299a057c35b015e))) (q (q (ReplayFast.packedGroup 6 0x940528b9701120cfc38080bb099a243448a8737112e075c273837f070214a42f58c152322232a380c09315b50cfe0128339014906c60498025014a2e5c01180170eb2454c04c409383622e5c0c88025012622a4052808909ce243419f83030eae0544488806f17a6220a147cb970046005ca08809882fb06440c58b04804b2e5c04484e7004a05f408f84410a36143c881851d122624544848653112e1cfc0ad86c103aa0cac08e417d804a2e5c0118017051e13240be88a0851f5054012cb9706f60e04486828f11aa23ec1838025030219b434788df05e222fa012c307121a02242738577004a0dfc1c089150e02225c0ca819103160b3458282b7182a148a380c32b104a2934476806f11060a54916428f921a1d140ee8b9709ce0dfc1c0811f0882440c48986530cee245417b88d1112e0cac14786c30d821c02468c2f709ce0254441842d11a106c65cb818b0a3a06c447d48df954211dc2318f8891b7077c0cb81bf029d235e25984b71209235647d84b91225234e39c80cc91a30a5443548c786460cac18480a4915f0d341a98093115d22de2fa85f711e62cd4457429385360a4c04980a506e222da45dc37b06fa2ccc1db41b18aa2459448a837b070224442f581b0914f0c8c18480a5065624543368307059d228647d89150aee15941bd8381122619ec25c890d2676224e48885eb200121f625a892090eb248c25989068ce30dec1be8a3e881302943a281dd12060674215881b10421fbc4068779107219c443a88eb22f2102243ac0a503ba240c0ce882110721de43a2837b06fa2cd408388a7052222042fb80a1130248449664671877e23ac59a8107114e22044c083e5237111061bd83810ce21102407c3c7076113260378a4c87bf132440783df10c70dec1be83811f2612847c8482586fa0dfc4129383110520968ce81ed1221203e1be83811b2212846c94179811a05e23f8c08d17a5133648891db110513261be837f07023e642508f9a881313342648707094210223f2c3bf212d1da6111821f19c11c064658c15121115ce0ea815b02f5147e36087390dd5131634782e68883047c24d416382c60c621e0c5350a661102006c00d0fca0f02203c38106f60cda1f1c37f070223f459e9219163e137448381b50e26153c2a64337823e12620f2d045070906ce38e87130d6d06063a3935882bb1c7437b4127947a5032052c127014a041e1be837f2705029605288d7030223a420381bf167a1454469815d11b60df41c084b316e902960ae92e711a2236c093818111d2024c45084eb077e029499887f10fde231c407881b03ca224c19b8163020e14840d988d283cb209438089ba83670dec1bf8fad0702118c7ec415d824e06048f888e8824f0604474812711b60574011801702fb459404c4127830223a40938b3d11ae0574044809303ca237c450887d09d62f4a093c15d0112079446f887d01262284273812717a6236a0aec87d030223a43b488db02ba05f428f857282fb024c0f2887506f60dfc1f1415d830223a43b488db02ba235c04981e510ea0dfc1c0817d1ae613146bb417d8ed2236c093809303ca21d46bc4127830223a40ae88d70a66024c0f2887511be228443e80a106a6139c28f851b1126234c21781d302b6032c0d987750eee049c843880d0f12235485d817d10c604a41268323118e4fbc45d476983ca237c43e809311422c542738bd310fa060447483810ed2235c80985728ed321f447384c3012622840f288df10fa139c85a881b210e42ec1268541030223a4292876923a2231a473c18111d214842b9c08d112507960f28bb6880f0dfc1c08c4483cb21f420388db178e076c5b584e703ca06044748749012622842b988d7014a4cc43f788c710361b3419a83990dee1cf433688e68ae7024c011857306fe0e0460a918a880f060447481ed080e23425b5cb1503cb0604474887d0046005c04c834b03ca234c3f3c5210c7f19dc37e41e586fe0604474917b11ae079461887e711b507960f288e7030223a428f84b911b507960c088e9012622841bd8381283219b40c8828b21f106061bf83810302224c0f288db176618fc5c885170e3a2e7c469463f96de235c5ee8b6b03ca236c39b8093114221f40ed839910361fbc31f80a511a118fe0f6863f0bd6237a5d9cbb316d7079446d81811126139c2768b6a97bb079446d837d06fe2f1c43e938325cd2f1e218842711be2ede0f688d096df2dbc5cb4bb383ca236c0c088930126228458f8b1511ae02245b7887d17a61f9c46f4b9f89662eca3f3c37f03da499c468463f83ca236c3f388df06f60df431f88e7147f171c1d847e78fce06049c488928fcf079446d8a3f09ce1f9c5b7c181012a224a51fc1e511b606044498b1f11ae13b43f3809516291f9e04988a10bee183443e887503b610c48a541e58302224c0f285510302224c3f3851d11be17ac469818111260dec1c081b1822e06c23f3c18111262dbc46b84f503ca0df41bf854f235e1c5c46f84150bd63f544688ff5080a3f92093c127173d18fe25b8b2711a906061be81810fce28fc31f92bf11bd28fe46d81d70e6e143404988a106fe0e0446892e70732206c40e87ef0f1220bc05291c511ae305446388ff07ca2d9a3f3c18111b6075c39b850d02de1b6c011837b002e0dfc1c0887d013210b442f83990a52) (ReplayFast.packedGroup 6 0x1e2c10082d101ee143488d416382ae224445c811d04020bbc16782d1065a22740ac80f705de035444f832b03aa08040fe811f2222229444d850b05e605ec45a878d004a50544564157823a08041a2811705a5047606a889f03ae22e408e832b064e22440b1889c823b22c40eb88b90ca6035444f874303fe04744488163068a22742f586c30dd221a43e5815710860764439809504c9055e10082ef022e0b3208ec8b103ae22e432980d5113e1d0c0ea81571156056c27c86c10239055e06a889f03aa22c40eb88b90ca61d0c054889d02b21b0c286811d82ae04720b1c20103fe0ccc0b141d7868e33720abc08926e1035619c8cdc804b141439b886904020cac06a87c90f16009407b82d10ca6147c37588ab0d8602a444e40d58656080406a889d015222ac28f8653065a0b3a06ad30d065608040fe86c30dd61a9445a84c505e2226a054c16d06410096195850503ae00949de8b7d113a22ac0ab8320814f08040ff83312229023e39f80cc80d701042584065802e079c054806500d6023c05340a9802e035489980a9011d13ce14b85bb088113361a282d48993182c9b544a38b52439a24bc0170cd61c744368bbc8883077421285f503d910de0c8840980fa4662203c4671cb90e0601c838087c71c146f543df985200dca1343c7807203841c0d0bf07090dfe1bf94071e660f4c78f437f9e5e3cf41ed8f1c86fb02648cc803d24ed01362d0804c86f713cc28584ff15cd0d060eb81d503a62582190c20103fe1b5c190433f83ae140c216808d20310cde28286ec852735cc78d83f71e6d0a3e5548299152907b63a1915a837f086c8f541b189f621aa0bec117023e1492083c56d0a91033e38e86f8815b38942358e0a814b1fd43df8421077e28dc8b9402586524462011d39b1039005e59381070882009408392ad014a033c48081bf1246153400b891d116e02b439a81b503da486448c4017802e033c0528025020e4ab448081bf124615340be8899118e06c401185c7099222ec165809907bd06fe0528025020e4ab448080cf113206c41bd8381167a246421b84f31f7e11dc3368ffc815b009408392ad014a22dc48080cf113206c41bf83810a9a231c39a830703da246490c84dd037e06cc056886308c63e8a0f6c0a5004a041c95688af019e22640d8837d070210dc38884a31fa1041e012944d020e02940d8887d1201041e0128406814b06c4012837b070212cc25b80a5066e2412052c1b10966033c0528441112902960d884b30a8200940838323118e0c24052832503da1d1c14788c90cda1b3437c41ed8362110443a410783da00941c0837b067e125c329849901ee0d04277815b16fa1e2440e829303ae0df40838a3f124d041ea2890b5084a223c08388f8868313bc0eb873726590cfe0f684ef0526075c0d884b30a8221d4338870912050a4e0d884b3004a0df41c0828f060e060419e868f014a22f41788f8709423dca147c02516a507b60f681b1096600941bd837f0702125c47e84dd060e06ca0f6c1b109661504012837d06fe0e04220830711fa0f8c90c84dd036a06fc0e090c50e3a1c7c86780ad00de50c420e85b70612220448188eb175223dc7cf41b1804a0dec1c081b1066e23ea0d8c0cf112e00942bb856506fe0e0422f81b1121a07c40f5854f014a50b439887130e96075448984dd122a19ec484832b0a16195c3b2932c8363117c0678897004a0dec1c088d509fe05f40d88fbf08ee3ff416582c3114e3e8a0d8c0cf08be225c27f817d11aa00941bd846308ca3f1c16582c3114e3e520bec02506f60e040f640cf804a0dec1c08b1f02fa033c93781b1121223ec48684e9022e07b66488e0f08ce3efa0d8c117004a49bc58f837b070206c42598c91123210dc70684751f7d06c6012817d02de2c341a4867102fa009458f88fd24de240443a84ed21921022067c17d004a033c46b81170362513448041b191ae00942bb856506f60e0425a8e2b124243cc33d417d804a2e0a067c0250aee15941bd838111aa23ec48690f32676245433d8892804b06c45938025172e033c0f6891d051e008c00b84c9110e026434e8293116e22bc29a837f070206540c2817d0612230c05286870e86076417883670f8a1f043d9882b242a1afc14e8b91063a246436288cc83db033c5938025096612dc0f68903088224920f6cb970112139c1bd837d08560d041e3833f076e017c0378bf103d90f1e264808909ce008c00b8099032a06440be8309014a0774435945105de209c0a887cb00be2fc42a2887686832c9c01284b705260f1c1a081ec878f01bc9da833f06830dc414b80a4867f033c1e341ed83622c9c2668024819f13240d88b27004a2e5c011837b002e0df404c80cf032a062c8e08521014a293402f834103da0ec42e3833f0e062e1491e433f83622c9c0128b970112139c19f84cd911a221a19fc295067d0d063a2873912450cfe0ec80c90ef220843e3839906ce0bdc49040cf83622c9c0128b970112139c011837b002e0df404c819503164704052833f120222040ee874511ae10b41cc85c710420edc3bc805f052a033a19fc1b1164e00941bd837d096612d451f892083634cec0d8828f86f60df440741b195ba0a3a049cf011e0a0f4c7814025804a02940d88341004a02940d8874d01262e5c0118017216602620d8c0930362)) (q (ReplayFast.packedGroup 6 0x40dc59292db17ae01cc2e781f902fa14e429e814716b201bc01982d925a62ada16ccc171126073c619888509420e3c1c892f911050a8e0be87190a7214f4393853f15162a3c25b93451639073e44081a7039614e40de853b05b20a8c59281cf029e124c5b441cf85b22e1c0e782d902fa051c5ac8b8b170e22040d38be5184603845b6877f0ff60eb460b8b65057a2ff20e7cb39044a073a151c881034e2f9416c8c2302fa072c393889b16b22e3c1d68c170586051c15182e90f62128c3f0888d1769226e16c8c2d05b22e2c44081a717ca308c070889796ba2e1a0bec881034e14e429d817d112d22661d985a70b91225e0e581bd029922562b185c88e4322040d38b8b0e4230cc5bc8463191231fa390cb8b1102069c23b846516b23224611452785ee26aa0e2c881034e1c8438c8539037a071429d852691270dcc1ba8c169123014c95d42d991022d6c0d342a3980a072c39382e917fa128c16c82a2911f14f429f83a78b4e0e9a2cfc4a1111a2ee494c430b8b3e30ba010c30b0041215e01c8856911b1284826488985ee28a2443c42714a521260258848910b18e431d888398464b645fe48819102220c1f683e11895220e62d83d518dd220629d853f2116220459f83ef18dd22061f683f9165d21fe280886a8347182c29f835b034521f63a4862e90f321a435b48778af6005a43ac0830292447a439c54113c521c608f86c890db140482a48698cde198c2a848638e92195431748498942038425e88050ebe1fec5df4843816202d4086482787f23c8a412c7350bd62602312c7410c4920560e9850d17111fc628187f08957110c25544998ada0532088c44b02221262407c5c50b8215423f2c74122d51f36046906c8f9705b436b832d26a91e9e280819c8f1f077c87881968ecb02d4013475985f6457a0b2c34902ca1464588474d868e18fa3a5c1df022e0532198c33104ba2d542a840cd8a2e0594066474582b643ec984930c8e2310c40ed90e08003000400381028beb1b2c37b421d8e321c5c102872903a2402c097856d215a0872052c4f50bea0292386c7350bd6488a243c48721b91c26287854f036e489a381c34b033d1c062d481fd0b261abc81792a30bb6154200bc01724351bfe00b88488df3005c386444f802e113a369c0170da51bce00b8aa48ddb005c89044a9802e12a2375c01728551ba600b91d68d9b005c436468b802e1a2a090c01702411afe00b91a28d77005ca0f468d802e4e52343c017278119c600b8b4c8cab005c9cb461f802e4d7a2fec01717b1174600b8c3c8b57005c90345a1802e496208ac0170229043600b810c8af7005c8684577802e47f22bac0170bf915ce00b86fe8adf005c8534133802e04ca2b6c0172029159600b9016804f005c0134551802e15ea2a6c63b252d152606f863b16410a363a7828c89e70bdc279454589ea1f9228fc32b0d7513e610f856c82f715e40bd44c596061bca25dc035102912c62c884ba888307649dd41e18a7207821d2c74528250e8e0148b62869b00a460e432180522c2a179c02918d10bb60148c6285b700a460442a180522e4a14fc029165909960148c6c84ab00a4624422d8052317a106c02918e107ce0148c3683db005c13880032249075e0ed901883630e0c9eb417b8d26414a0bbd143260d058e0838e331ca208b465c411d885a06c206bd229073103360ef8119033500962a88528804318f412a830c8007000c0fe81ff20d2000c01280ab0042033406b8889084e23d2066c00303fe07f413f81b925f60e9492e802100064a1439282ed03fe07f413f809b0156047444488dd118a0a543a282f120f2017c066411d8042000c0558741023a0a5c2d5411d83fa4bec2db800303fe09fc04d80ab20f2396c760805f04423c1408e80cd02c5008600180ab004200940fe88f11236221414c80d720f2396c76092fb00be08941d28371287e23620b1c0210006009443c88cf11b21d040ed8307174e238a08ec02100060094442887f088221e206bc0210006009408e80d7110904760108003004a10c421488f081af109443f40d585ee16ec0f64025816e182c1d14021800602ac9428025004102a61df868c804b1c5c8a8937103fe4a22001ccdd0646000c08e8157004a22b43aa834711720cb444e80170d86035444f8739000602a444881d5069a00742b3857503fa15bc9b8902d0c5e022445187250bde2d8429b87870f121edc41587c324d60d8c17782db01ae226a012c025068e22e2012c11d064602a444880d5113e0cb444e937101122d843c4878d0f86009417787cc82af02a4010411d8152224400184e70a0622b48aa802180424dc2054c34519b9000e00181571121000e00180a7113a047406a889f11621d0c10081d502b20c941a382d3059e03dc17783630f921e2c0bb40039172035444f815711220cac0ea811d0402058c98587c90f16000c16980f702f6227405488ab09f215ca0bdc0d5113e0cac0ea815902ef05dc04493ac800722e406a889f02ae22440ea816326161f1c41c87c10f6e1f243c587c510aa0cac08e88b10e8621c40f981fd065a22740ac926b236205ec17d8307074a226c45a93e50b760a7c15086850d52195c32a81d7000617cc1068bc9069d000e3b3878f0f061e9c129800300e6040c0bb41d78ba2178430f417b81aa227c0ea930b0f92) (ReplayFast.packedGroup 6 0x41cc11488de924f249c6be91591ae9249e4938f1d07ee3d02493c3f107d63c8a492cd05046a39d248dc91b07ce0fb47b74923953a0f5c11a821f19ad24862418458862b09a418a826e923b08dc7c046bfa29e1afa3e9c4e509061e722f6c7d30bd9246e7c18f6707e63dfa463c8c713be141c4e5431f868e227a15accdd056a0c7a032c06500de4d8a48ccf8b1ed60fa47bf48e78b8e18b2471c9b705ea2682463c5090a1a2b222fac6fd0bea149218ec6d30ca10ad612e82b5063915962b885db0b4a07420f3c565095903662ba88c680cb079c03780d911c63374473806491c701bc06c88e2922b19346788ec50446397a268c52d09a2126a2b7c3970add244e11a8eae91f3140428189b880471cdc01183988fc7140427d8a6a89f3041c7288cbd045238da1e5c64301e9041e08384f9046a08cc6684085810a0f2a3f0c7e30fc223e2488cdc7044a375a486c5c30aa124261eb8d208c9b193466d821f198d18c62e38630920b1c7c37d422f920a39bc71c822f1d112416482823b04423b5a45ec71d1179241e08d810b004d1e563ca9040871f1ca41c749059d9a08947b1490388b238aa480c4a9163123f615393468397072c68548fba7ee354247cce5b1d82088478248f7a00e339a314c7490c521c7c9ed48f589d2276a479c0e5072e126a478c3d71b5523b62af856b0cf50f4604284a907a123ae7728edc91d306c469348e782160532471c2c527bd237e76c83dd1dc123761e68d9891b311944bb404d86ea013246bcea91ab60f9474e48d59b0a4efa468c5f50a59233e281886a8b4b169434d48cd8072371a465c58b27b11a4e349919a9193071c55a4633838e18cc14248c78bbe1542326c2350452390a1d0d21f07421932462d33f0a511b4636a86d1101d16362c68591278e3ad2461c8af1c5922fe0ad8a348d6f1c9438b86b685472f0415148bd8bbe1bca23fd02508fd22ee3a4862a8b6b16d42a848b98e32085245bc0570435225e00c8896916b40441d848b383d20ec2458c38f0435225e0078896915f11e423d84751f8d1a4e34b86930aa122b62b681ce915310ac45448ab8bb20742454c42d12e1229e6c586a11b1d2296950849a8c0b1c9438b860490f306e40e387450295181630288789147077c0cb48a181ce3662338ccdd0e9219c4315489f8cda22763a386f69137086c3748133039d225e00d86ea91270704447c1b9033522360c58185039d0ad615a8550910b08dc11a8d1a91070abc16748818292050429e474f829205040e746318e9e4bd431848758dd2073a372c6df0dca3c62429c56d10a5138625484e090e71c54392862e909715a4130480b92860a244b04807a4e62f2a1bcc37506f23ca23fcc0850102148a3f1ce751e0a087c76747e1844e08cc720479d8da6138a395c4a101c218e45dd888c827b0ae41374051808604f40a1853d0e5602640c180508f0b41d43bfd3c51e6e0f4c791435986b204bc0e74761a396193a3a2c10b023607b2397c2fb237d15de2bb8235046e34fa395c1570a7a010c08a8098838b142c0e2472785ee4c12390c1eb0262053a143c1ed050d1c6602d8057039d1c060e090891166180c20d46b58b2244b234fc597285d192e05b90aa8aef39947a8823d19ed01ce03987008ae701cc43a40af80e602ba175c07305d515be039864a8a7f01cc57d41a580e60692092c073024914f603993688a7701cc951453980e6513a291c0732075124e03991bc872f01cc927439180e615da028c07300a10e3e03990e2861701cc2b942d980e64292151c0730add092e039902e81cb01cc07241d180e61cba0e7c07303a1072e1778c0724c24f320e2c7332671069e144828b12b9034e35290a280e7069c03980d307d20f4c62d41a780e6034c1f583e9206e2cfa0bec0532301034e03980d316962e52069c073070622040d3872108c62f94630407380e605f41d581cf075e2ce40698c73187231bc0e28c610017160400541c580e6073c44081a70a7214ec644848325c2148c29283490389034e039817d075e1c640e787270d6a1cac3148b390a7214fc0698613191e1a840dec8731a79034e039817d075e1c640e787270d6a1cac3148b39075614e429f8ae90d42311c64783d718ba40dc96e80d3094231fa039c1cf0e4230cc442817d054601a40398c17111e2ce42c086a10cba1fe4260407384960a8c0e787211866221438c872705b2130440588070f0a212c32d934500e6073c3908881039614e429e81bd0a762b64572811f09422d640a782ef060604043a28a8085b301cc0e78721186605f43528c05028e126c5ac8c1f086a10144418c1b01be40dc61688971649092e0be806f054601cc0e787211866017c0e58539037a14fc4b7928b023e2aac24d8b59029e1d6435286a10d3e10d41818b39110629641d684a301be076414a8c17176a0d9c1cb87c50fc61e743c28b6d04950a8e1518c1f083e05f438c81cf0e4e1ad41d68c170d6e1a743908c33110a0bf42518bb5072e1f7c416865d0b1e2e1a151c17d0a7214fc60f806f25a212dc91e4073839e1c84619888502fa017c44087190a7214f4393853f00e62ce435a85810d4219745638a93109601bc3b0900f0616028c14c871080e7307c0be83ad00e6073c3908c3302fa1c643938c050d6e1a9458e4073839e30cc60b87210546101460d8c2d0b0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ac93b4bbf8e2a409a571c88b15c52ef68108d7a977709ec10a4bb99086106a564cf150d423c62258cac909623a5c2c08e928ecb1d94215842d13292ede381841a976b12a42724bb384b209fa5d3c703089e105a5cfc15717a2113a45ac2fb11692e5e24292a695233994765822319ed019e033897b08462a42379c6f323a92e560dc854e95cf13dc5734b898452087c6624b2797962c9a447cb8905091c0620d8701111d2ace5598bca9487290c50b84b9052115de2bb8eb317b6333213fc1ed04fd2e4e1218237198d2e4614c8618971f38cc5a58ebc971711547154a0f942e283c25a829097131d148c44b87a1220a125c2c243046e3302313c627204d2e0e8a18bf916252df672a8f21047a339a5bcc091012e009a5bac091012e2dd2087c2050e52043a5bac1df022a12625b7cdd702e235824d4c417082a02d49e8496f9352222c14c892a915322a44b74b6b838206e40cb4b69a62e396c79f823d19d92d760f6828295d7397c7a4823d19e12ab61c68bce92e34bdc10a85ad00ae10724b7caad12de10844b84765932210bc575470381621d9208cc1190e05033e38a80ce959312c42c785851f95272e53289cb06562b224d1c5bb0c411d862dd906689e3277c27889d88c9f0234064445b8ec24a82159c64f0566116a153c2a711fa1c7418d4187830e14b23c7cb5d0f1d139636984e491c7238c17b82f113452d8e35286a71b812d864b3850512592d7604b80910ada437a586cf191e2e1b7c7894aa3810e2c32330c191233118fe330862c856f0adc9508aa28a37146c31f4b5b8a7a02625a9d08b01b119860a8811b023e2cfc330498f831a260c67f8eff01863d824c1d00f16a6260c25a898e8cc3170c33047058c022a52330c0bf16724bc4155866100ca055c10891448bbf177c04c418d8e0a269c25c818c96b3098c450430b859e4acc16a410f821e0c2a2efc07d04be177a5aac233047e331248cc065123117b62c485ed070924665aa8d8303222462222c44509352d5615484091b052d4e25c84b3130d26ae3708c5485530aa47b78f651ecd06364d5818c969b3de43508f7c967f165489d4b3d8262484ca25821a90d307fc2ed8868967306e48774b3599722d2c67344f9883602d48c041639cb633b4083c2391e0902fe0b184f9020e32da05ec0bf017a3c12599c4930aa12c862ca910a86a316a41a84b05a6ba0db2522c03100c528ce2c985c891eb203c2edc5d70bb6092a330d2f70765196e33085550cb5230e7c08d05047a39d210bc719230104e609d821525ee085c09c944a8bfb17f420a48af86f613f447a418d831a28ec1948a88863f19b4a0d831e90cb230c4574705948a1c145358329146514be54384ed14f111a62348f92837721940dd852e955b10bc9d04a458e0a0cac1928a4493ab2754216841f12b127564ea89608a5f14bc7e283f11b35019e2108066910f119423d8dce8bb3256c4438a64884b1764212899108522ab2212c425086225d2042c4a90109209e74e83e51d5110ce9728432831b26ac4db4187831a061c0e747f79cae38cc5908e4e8bb326545758427156111769128571123d0fd61fa8d6f104e3c7a1fac45d07e60fd46be445d9e960fdc6bc43c38fee126c2b883c308b90a4e58282928bab17542ec82d9081d10ce74884331ab52cbe2168ac4915717544554b2d80821e4a4ebc24113ad22c61128eca8a7314e4458454d8a9a3ada48ec91d1ce92c9e20b8415246a06e40e38fae964b231424d4b218b3e3972581c8d516052c665908b25163235f2592c3f107ae35ca590cd751e5e0f947a04b1f9ada0fc47854b1d865a4eaa58cc3d91e6d2bd657a8237043e3b5a58ac52d249214a2588c269246a2282586c28115692c2e5468a2f07ee2132582cb05239235f2582c3dd16092bf657e9234960b0f946b74b039b0e3e0c1f28f74862f0c5c95b82b68423096c1084afb8d1e0f4a572c697230509ae043826a95bb48d407349a58532269256dd4051cc522d625188b4956b2fe44c58bca9553106c4e8c7250e3e19442fe48958ad622524d2c29712c1101e2038dc68e0b26944e88327135d0f8e38283e308f63d32552cec51e92089472f4a4d949a3c82550d4091e121a847864a9f8bfa106a54ec57b05092a5605985aa949b3af41128e54842308442a84a3f893a126c287845c8b674bdc2d981769207117c48147d1858e09ba236c5830fa20e121e3c46d078d1c3627a870c8223145c0884017a50a005a37fc5610dfd1cbe097872e8f7710a48ae40ab8156055a1c7c4cf090615841e7801f0ac6116a1bbc205071d00361bb800c8f5711bc3d546cf8e76453219bc737066d190639d86ce88af140c32040f181e2115a2d0c3290f750f4e8a785a085530f4c1f482a887a73dec1e98f82856b01ec13192a9004e059e0b382b4946f048c8cc48c388e2230a457c8af153d28d60ef910110a5246e013825f118a154248cc91b123128a6950825d2691286e6ed8ede93431c6c31740d980ca055c06c48899112286c17a8a688ae70ebc4d0407f80fe15ca461c477118527be25189e3a056276e3a288c893430cb44c0cbcb1b310f2e32283ca92ef0fcc79e45079506141c532492393de12dc4fa48eb9e7a34cc11a8ea491d33c4474182371f410fee1fd937707310c56134831504c1237e46f892311d608a447448dfa0e2) (ReplayFast.packedGroup 6 0x11d40ba81008c5339b477e8629046e3d72314c6c719fa0ebc31446c79dfa08d473646299eb63d541f48f5e8acb276c142446f899e2fe214dc47904e60986818810083c71c64a2341c38536242c22040958e0645ba035c06b17ee165c33b81d080d70d2c137834b0dfa0644a118095015a18a48b286f720ba07442b09063038622a466e8097012215b42af903903160f1c24c885300d601a422a802702122ddc97d41c3882a407c1d591888213042491c40ad822e02b20dccaa304cd02b6056866d0696070c1308bf7015a11bc2c98cdd081e168c2e4910b0aca169c1a5889903721c0483b41b9812e0d2c66e81b9033601a437441b9812a06e40f182850d7719e43c2446f81121c8c0c88008815b0d2c1e381c317ee025404b86fd03223374048856d0caa41742079063112a1bdca11826122ca104c1d684151152415c05643c78e2a0572056c78502aa05bc1a1828f171202b41e3846f1f79195666e889c8b4b1bc4377866d092617222b7ccdd0d9a227a130c34b0fce09822b2c6f10dde14ec59942618b2a2fdc0e8c0972275070e1a58cdd0e921aec37d90ff2806098431f82610b8e0d2c66e86bb0b7e170c2d285fb0ae215943a481c305f615bc0e842618a9e477c13045a58696337436385508adf11242d245658e920d2c66e86bb25721bea29fd31b171509863a4834b19ba098435d86fa84c30d2c032874920d6337432a852104c20ebc08b81c3115a236a130c3af075a0c1c17d81df022e0504880804f04c2070e0e180090112228a130c53f03be22342b7826d179a159413048ad80ca062c0c28097012218fc02788ac8c4f28ac35392ec860b189c18243a780ca0e9a3b4ce4f0ed23ada572cae520f11eee1df87ba95df1cd42f58622860b0e6c18291e10835189e1cd87170c4d2a5e76c8a971db92276366889c849f2bbc1278b2a97df3eec7d683e11f6d2dce1f98b72920b1c5c482470980ca04fa2a7c5ff10f902e628784430e12153c38e931c809f013c05c411182222de25f5cef919c208f47274969838225a25f3cdc717cb37b411e8ca89777354464b823d1af505e60e98178973f35fc1fb8f24972711442954b899f6a3fbc1ee8fd8970b0f5c79946e5890644ea34dc6e30dca3d4a323cf4b0dc23d322e6c5870afe3d422d7c5cf0b99129625285af0c8e1a6a468c8d10a491bde38b871f0ded2b965c48cd8957b04ac55e42e585ca2b948cd498b8a565132425cbf904cd03c693f80f11799139666e898b109613925bed3cf1d2103d6a1280f495d32a645be41bd837a2ba24b8cbf912e116367f083d71ffd11f62c6909a88d311f42344b5583fa01740134a45a6fa2772391c71b0e45084e10985508edf2914018876e96a7496c7858f8d046e39e2489cb9312252a964658e630afe3982010c5cf004129467eb8fd31c2e174c74d49c7954a271c757821f1dd5271e11b822b1c8526069bf89b68c1f183c9884969838e03d4381491b84ba099a484c87323a923de8428ca887cf0f9c79143a7874e0aec1628b548787242469343a7893618b42df85c3074e0bec51482d3068a098c17d933b074e055c31685c30b7e218c872849b093a09bc19688f700d201b41e18a51123523de8c483b3202240ac4c043c3a1ea021c1e143a784d2099c044834500120e9c268c149028200f45ad43a782ae218c1348267068a0e9a226c8f7200e330410f8cd4888b3ad473589d31ba50e9e1d383b28787113401343a78c5a170c2df90e509362f4458d83a7088a110c1cd8b52874f18b424e83a7138e40b4a2b83c30eaa16fc2e180d992d214a426880d896ab09bc5128a3705a52a665c28d24888f2a6478e41e7803e111c0f345078fc6141a495c50112551e763ce84f512292a6623c8de89387270c7e149d78a6214d429b8a9882c7058c492cb55124924765cf89d712392e7e79f8e5b04763c12592c02713bf01a424c4913922634ea4ecc0f5036a053a4bcc663101d24ae2758a7c89eb24ac92689df09ea2762062c1d924da03124b4cb250a5904fe0a28043027e045c5ad431382b20c4a462c8c512f2108c54748c5883e10b44b443fb83b60fea18ec529118a0c7257dc23704863292549c9a7085a0c92461c8c3152634d411d8cc49527091411c8ea688532a4c4be842915952126233884895eb2bd49fa4a9d96362e7a495c503125504662908118862f020c18b49c985fa2bea46cc0ab153902d605a91f6917b015c5dd46ff81561bfa365c06502ad0ad60ff82b489a31b2c268489b83fa226a10ec1fd043922be31c88d88743158c1d047d38e4a22f22ebc6d30fa515962eb8564866311e488240a7814e0cc2278c9c9115e13c22fec5fd082e0ac4381439f873e2eda5f0cc9f047a36ca5efc42d27312f760f68bdb8af60a0a5ecc06d17af01a40134bcba256196a573cae71f092d462818b50978f072c88580be95cf1a943538ff8913322641dd495783b64cd249ac2f705ea252a495c50d15cd0c96840892b12ae0c9449a4ab1885e108c558488797962f1c4dc4607910e3ab42338dd4873b0e7430384148897007c07a844b079d26a60e08901082d25c68088b1312e1264e81192f7135125ce4b9842f08462aba4b9c993084225ca54dcbd7085e108c54d4bd7930a10844b54bd388ce11ec7d24bcb89ee143453e4bc991522f9a5e3c4f5136105360f5814c9783)) (q (ReplayFast.packedGroup 6 0x904517822b147a0194181862d0cf21bfc546921726520fc40009077010d09061208cc9147a051c1ed84b188ee11e44e243db999228f40a3822b1bbe002427c8cc900ca28f4440803d04820e0c25883da89f30e0c5854241801228f46648241145e08ac0a38ddf08f20194568806d00d205040a4815709f2220401380dd07022d6a27ccb0b048328f41638cc900ca055c51e81470292010403485b515ea07a418182bd048213e22dac6e910cd13e631686788483165c0ab937b0dfe18b4137896f254a473c48293a70b6908ae51e8009199208dc115824100ca353c4408303151a390431683d70cf20a0471f43db82ae01a401380dd07b50e060b7838087b70e040b793a284830224137822b046e090466481e91c6e2a3471e81470c2a15fc2ce8dc507b6392435085bd106a20b45d882b91c690f6e115823704820b1c71b439f873e3f7c1ed8ff489ef17fc91a84f8898b380c70484c507ae3802262c62b1c0e1c2427b8dff098a380c2ca8e0900ca2c3c03e913d07da381402d85170ab91c266ec8dc90e12088c65647098c56381c27b83af1bfd13166a384c51c1118ae6e482371bc513de70483e91c0513161f88e0286b729ac2f58a6686af25fc2f5897a815313dc054431984ae0c640e0872286ab28949d1826e849f162c2c28f4e839b398c1eb8e588013002403281cd0e5a1c6c1ad83550c5507363948b81044a2fb4004c009075e1312004c1cd011200220e6c1cd06ae0d6c9d5824e8013263400443778dde1bc41bb46f78b522c1232fc703082d167e3c087ac8b071b84a00452588f600b429e445d93ee0a2c4b3443f96ca12845cc87fc876b4bdc8c083b4871f160c6e6802d19890df62b582ab0435064e416886e810f35740008db307da36ec0438db901cf0e3c241913b0022004c22e40879b660fb46dd80871b821e4c0208a44810f021c2e98d4c810f039c6d18047106636cc1f68dbb092244fc000838f010e36046dc855f1b8211941be859f07722c046b382d721cd039e6d983ed1b7600044198dc1008e124489f838f1b72021c07381931b02038c31c83ab194200bc232821d087e130c29289bd0a5508762c5925e81cf36042c58d950dc200846b58ab501ce48d41d58ca1043a4a5485840218b160082043c5671b8236cc1f68dbb000203a415f8d950dc2197c3848087004e00748f787170dee455c3b288d100de27ea384c2bf04d9197e073826c893f020438183cc86fb127c2508db9091643742b18b5e800322dc00083dd037e0f5c7dc41bf80020f5c32f92a51ff20df40df8491090638842e98fec837f00041eb865f254a3fe41be8d410abe1c24710803713ba34d41dc82231dce017446181bf16ee0b5c55349dd80020f5c32f92a51ff20df481c87091c4200dc6a0855f00de0eac7e785d31fda277424f92131ff2080c3c8875f209a439c77349dd93ba1f6c5e8816f07bd23c603780508e13319c03280510e12230a37ac02f28e9197e00083e107ae3fca29ec0df0c764b221bec00107ae3a9a1acc0e1178631f210ec4650cbd02ee098853d06f900067ee8a77116e0fb47f188f1017608740008e1a843b3374952804518a212440c890390a5a14ac0328b1b013212a403d807703d604fc1ac86f5061502ee53b88b707da3f8c4788045032a000470d849116be14b429585670abe065462890a100ca2c6c04c862d1e6a12a403b941503d6455c028813f258e283c38b821d0509000653b88b707da3f8c9528fe90b0e11ec59980bb1d3e01bc01b90411a5a1e643c1800120912dce3cd8c2896670f5c74f803707ae29dc1f68fe3254a3fa423d8587008a41043cc8783149a3f842419039166605bc0804b3382ae2f443ed80950c5a019a526c799006e288a478c06507ae29dc1f68fe3254a4fac45d806b008a0264a2b89bd115122de45b83f111e122de45b8db2874315c41d0439f87d22dca0f3c01303cd007600e839e862f1d54816410982560422077c0ef062d255e1c1878491f7086c2b581fd0abe2f6c10a45fd83ba01944ab4201840217f22bcc03d174d0e862bc83a086fb01941be439f801e0e7a055c0ab17b9213642688fa945f28bc526421183fe08423b7c4790b124f2c3b746f582da1b5c9ce466b8cd61bd2595c1a91b512c3628291b70f7a20741268789174209a20ebc08903ad2a8e23183fc948b32845dd82351ab92706522842b083e27024eec0dd01c21f6c7f64583805e00dc65845438a863a9c2c18e908a8716142c88fb882eb05d42a1861313b9271655189c5196a375411a8df0954738bc5518dd4960f48fc60991e722752a8e11b8df094570bfc94349c59c620ebc70a83e91c4922de1f28fdc80b708143948b1b00ae016c446469b802201f45da42e9838e0ba445b4647961a1a6c32349a196364602028c051131b019408b898d0e36455a4c6c98d06b60d5433c872d2332515c5e4498d8e5a2682315c62b0cf1242e032815716e9227e183889e915b11e42388dea833f077c0328157114649445ec90c68337077c03281570336067c863807902be00f45eb489f82a201940ef814f02ae01b42b6889d868a44020b3c33302cd2176209812d03be01940ab8b7524810e46032815707221a32173c2bf05cd1f9e4d2898c8e47477442e47198c722c1a380c66d138914e686792f50a711bee91e82f713a91b362ca8b5e8d8f) (ReplayFast.packedGroup 6 0x2ec54b41c380a2067e04b824082d301b4034811510a504b66868d0507e23262064cbd3098903165a1845480cf0d14033408f801e00644ef408983be01940ab91010931019e99d916503be01940ab8117025a227444f90bd033605a402f806d0ada067c28e87290482022404d82ef00ce023c2db83ad081e45f429f90630e621c5c1478415018a298c5298a670c3a29aa047c1df022e2274096806d00ca055c034802701ba15b4394809b0112017c99d889f0eb2459435680c903860a54469808f15d9032699d916501121ab428e84e700be05bc3e384f3150e29e453384030d820efc84587ff01921dd43bb880d0fd22a8c26347ff942222f422047c7853203248ab8777105e1cc43e385bb14d22a2453d85eb1c463aa41ef94448f8f38847fb8ea70b161892356d17d0e62026c02f8423085e13cc14a80c489e7296c05b928701f9019e08b812d00da077c44e819f00ca055c2b6819b0e5214740b490bd2676227c3e386ad09e645f438b83ad081e14fc831841500cd13ce032933b022e04b444f90bd033605a40ef889d033e055c036856d0e521f1c28e916509e625f41ab897b0b763d3a279c11703be1d64279901101f913ce032933b022e04b444f90bd033605a40ef889d033e055c036856d0e521f1c356917d0e2e1c548ea83b1160e105427947c78a3a0a9c33c81e9088209ec07e853fa2ca0ebc44a917d0d661c5429f46ad83be045c44e812d00da01940ab819f0ada066c394851d0eb24cec8b28267117a1ab407e83af088d1ab61ab8f408c4b00dca13904089e725cc25a8a9a855701940ab81ed04b20aaa275c9c508ce3d1a0b0c8a302c2067a220d28904d10aae2b681ce832f045c096c413025a431c0ef83451216065a153c065051d0a8e03282ab140e0a9c49e9415140a10c422085c10b8a0a6427589ed09e6058c7a082a700060bbc35886ad10d63d0c27386df0546282a279c2a708820aac0329415140a24f4503829908620ebc7e144eb86e20a9a220c065127a0aac50382a7282a2814218844101fa4a1c180891c88830ee41b2d2f701f90aae47382a7854e29244f642a7854e0aac99d8a048557019449e835d05560a9c536842d10fe21ac505850309d61d244cc906b14050a9e0328a49052227b45038a09127a0d942208a05086213cc4fc82a710d612dc2738a010a024814505834b239d13ce5038441140a29244f684f3141111061b291651416281c2f58065127a10bc52482911e810d9650382ab133228242dd844106ca282a220c065127a281c52489ed08821f24411862509ce42d44de8a048c4b019449e8a07149227b496789f908821f1c41c87c510aa0a44504873b21e628142188625096e1c2c50086a9240a194c8834365949227b4503806506ca24f2155ca4913da0a9e17b8a08814f0d1c15582a7014e23f23fcc7ad0df100ce2db803289c3009c22884e08e6b1cd493143eba46e2b1a187c159061d02ee05d83eb07ee3ba205dcd6907d23592004c00901751d3e004874e872300241c847ad80121fe22d2c0090b4914e6004853883c700240f1413f801204fa151c00905451cb60048b5a830f00240c347298012223210bc009042d1c8e00488688bb700242ed471b801223ca2eac0090ba91c2600488aa8dff002445c46e98012226a03fc00900fd0bae00482ea834b00240d2453b801214ea315c00917fd185600487fe8a47002429144938012124a1cbc009072d0b6600482d88497002412540e5801203920e7c009039d1606913844327f5147e7cf8f9d07ae3e9a278cac1159a299c28f89cc80e7002413e807283ff00240ff88f486f713c4917837b1586141455f454d97b2072a268c00909a10896008822489f319d42a844bb89562e0a256c10f271109860a88b39228a0964483422b8012077c43a4225803e2eca0f3c25704cd05d60f38b930959049e9918cb281fb4bec019822b1e9e000403283e907e20fb4790884d138e2c3c0ca8126806703f4019826881fb03f4093c03304cd03f60048cc900ca049c01e814102922d6c1158adb032a271c1f692fa806708ac019822501fa098c75d40fd801203f430a8cc9024e08943508033007a13e423d8141029208ac0328adb0dc2196c427878302ea0402112c22b1e9e13e41158e61006e00cc07e861508f6019410187990f061f5c080862b02de2c3c0df417182e2098425d4033845600cc730884d09f203f430a847b1e9e1ba42a6403389f2213401980fd0c2a11ec11586a10b021ba41128e4f251e037c94f46e9827a049a2a6d3791df10896112854c8c2b08ac73288b11ea10e2e35087aa82eb05bc5ad40fd89f205d401b80fc82eb0024664822b024e39841c5861500fe09bc664803d0456398427c806502ae01a401380dd02ea0cc45174175999201a401e822b15b62bd427c81270292051c0328157254a16d44e392fb0a9618b40ba438b8afe398a07ec22b049e03f4112861515ea13e4664822b20821e443cc875f0f061f5c36389c70c5601041d58597091e0e2c7958f3525824bea315c4f9145e11e40e440fd8c2a2bd409384f9045638cc76380370b0a41043cc878301fa037c15e8eb681fb13e41158e33006e332409381470d8e040c07e89c708f22dbc9528ebc870303741c04615858e049a27cccc9024e051c11589111bd90f6e08f90f6848301940ab8a348457))) (q (q (ReplayFast.packedGroup 6 0x475447180f7023e222425c84b309fe292c2d08ae0817b411c3a487570eaa1c544c4860100ca079c4f78b3902a2431481591452326078c80881df23aa02f408f898e817b098c05e811f1305079e82387150c0202cc8cd91870b5209841d7803f1192451412c825b02f600f46c1417b8c0202cc032815702f6243201fc03f03cd098630080b300ca055c130425592ca0bc44a642419a96382c1fb8e22838737dc0e182411be60ebc0a841c39bc209040e18df284830fa46fe422d844a0a020e1cdf7045a32ac0378dfd07ae0fb41f88df51bf235145878195038508b61218dfa84530c9c436421d840e09e438582de84270454652821f194d049e57d8126841f428445440e5808603945aa420d8bfe21020f9c455101507be57e821483cf03a42d541e591f603f20d2c71b147d064619682af05a5062e10789c8831322b423a8de483070fcc1f48ea482cb00bc9e441619a721b7c69b4133873e2fba092ca9d1566110208ac2350452371207ac1e70cf103c600d81a481db01940ab857481a309c4001857a819f045c0b04005800a183a062c005069d02b6002882a80b7016c4668e5480b700ec01b8de48053077c06780ad069613641a1826f012e00a448280d1117619e4584801680530d2c1378097005206441204029805203b437786f10a42146406780ad069613640ab834304de289404b8191030a016c062855f0ad61bb433c812510ee15b415e869501e90316076834b04de06140c8809704ce289401484d902ae15b439480f104b603140f640f186960d0c26c80cf015a19c433c40c5879613e202dc0ed069609bc0c5809704ce289401484d906ee016c062821881a30d2c137809700d603c426c8157021e15b444980d1045503c6048826b10bd03b6056834b120a22ec067802909b20d0c8b286670cda19d433b82c9112603b446c8a4281db0d2c137809700520b24875889304ce19d433380ad120a22ec06784d902ae0d0c115867904b6084a071c0e31e820f9c7a540e381c63c741f68f1e81c70fa44bb40cf8696033c13340d180a60222067c16517f201ac3c240c584f61ba202cc431134500a61a4826f012e0d24014905b09b2099c056809102ae15b439488bd01f900a61a484d902ae00a402c82fb05aa01dc1a48191022a033c02b86be80b300f4397402989b2055c048809720b604cc39440078b2614ec2a840058542001400384790189001e1a6800503e600a42cb804528ba50bc1164005874607bc00383a3000a07ac02c81f3008600a424681eb0c864374032815701d6009c164907d07220154078405983e600a4246864321ba01dc03c8614800b07cc014806502ae03ac021800501c606241658059004e4e7c0f94059963607ca002c1f3005201940ab80eb251a010c00280770e06009c221805908e2034461f40e383e6019402180e300f2060c04c40e380521234321861521b9001e150803b000e08b2062c5350a624b5c0e440078a6a14c423184bd0a6614d440288090ff61f545f48438800b00141798007005214d42988ba50fbe20241d182c905b61a9c25f4007800e001423c80ed1736001c23c85910189001e003834c800b0994002822d01c6001c0148643069a0f7412a81e5090a0fcc17641e583e601bc54e80ad02ae00a435986af0d561c2440740e3800e0014014834d045a0c842c483dd0c86103412a875f0f9e4af41f983a3168e0bb2068c0650cc1001e0f980450052001434f822c800b0014068845f08ce079400340d1800a0d3407187fd0fba034419083af174a0bca0f2c00503dd038e0028c8d01c607941d18029092a0b0c5fd41e58052001c161883317f5001e0f98029168a2d5a002c5370a6614d423181e5087610e4002800683cb14dc29a87fd0ec61f743ea8393072a154c5a74007800e15540f28394817302e438a820c83e70a7c0f983f704c90836389858083e707bc14f834d03e60a7c17683f904c907ce1d1945d045a039c12a83e504c907be01488330699038e31e80e3078103b624c913881a314d4298855b0819031629b85350a6212f440288090ebe1f542654029841a03140148477069900a61068513053e13cc062847b07460644289829f018a117c2798d410b2a159c022820d08ca08b40739039005214dc29880eb090e0194004813f012a07ac35c8ae7155503162798513053e083410e834d018a08b4a3488030f36034424883a318520a82068d4690ffa1f746a0859505420bcc5d281f3075608f419040c589e6144c14f821d069a011429b85330a6a14c407384830dca159c0628a8f157e2adc2288094818b08741a684f30a260a7c02286e50b2a0bcc241820d0a6e14d40628a8b01a22cda062c48320720c1406287db0806134c07681ef0c550876279820d04ca144c14f821d054114763ec879b0405087610e822d07ba09542678b7b0ae243a49ea83a2843b00ec10e946889e7099417684f307e60d32279c2ed09e6083428e82f30a7e0eac5c681f28a7f0c84179823d0541147629b85350a620ebc1d4832128be07ca289c2650a260fe41764513841a099428983f70699144e289822d01ce0f9412a451388ca51a4401879b20860a82221c5370a62275c2218a8e89e711cc10644cb969e0e5224cd0451749115614a828b13e1103629b85351745100e22a87db0a262f42147c7ef101a103438384ca8177) (ReplayFast.packedGroup 6 0x332a1cfc80717f10e761a2819a872701b40cb408f80ca055c0474207840e24e20c7c267031e09a20eec1dd03b6259201dc031007632e21c8c06515ed029e05388fc86f3045c44f436f8e761d821abc06f09a10d3e34883a084bb1b5412e42618e8609820b2c03b02c9007600d801c863b15ac18e434d808a2c1a1a5c02d0f55034e23b80d2800b18440024349885a0fea172c12f05c9045608a9084827f019409f41fd83fa15ac10d85710c8a1a4a066c34501990d0e8a18971242d029e34b80a6865f019455d408b83be0d1408b889d01150c7e33683470caa0c7a190c5eb0e690c6e0378a9c837f01bc54e84d1002a0ebc18d81bf06420c9e11b8f0286432d4c11b83d71e0906fe0df8f8c863701bc54e84d1002a0ebc11d81bf16a50bce23c81c285db09c48c0401580de134400a823300de2a743c2427980de0d5200ac06f04f24e8a008c0150022003c48342e385c609ec0e742db8b7e243212ec25d063509561838baa845f4e0c0ab865e83031eb4483415d83021d1c336834702b907d6059817c83df019c4c541c788be1d4c1f141c18e2e0dba091c3f319e9044e97b85ad083501fe08983af00fe01bc31688e9024622a2089c3ab246a0ebc0208cdd00d2044c20b841b0c064ffc480874f045d044e66e807f0072010438181c7038201a408983ab246a0ebc07e9183132607bc2b482e10895048e91f8354822701fc1d58cdd0082044c24a838709161c0c5548a9f03ea01bc09182af153a02f41364113822601fa0fac4150cbe03a44e8407f80fe0146037805104dd01fe03f80410ea60b5203fc30700fe01bc03380b504dd05c61d7862c80ff01fc02081470ea60b4a03fc2bb057a010403782fb00d201fc06483ab179a0c0c1d7898311d203f40f785d907d60a54564407f99ba116c079807f004d041e39284a50839022e0a88cdd11b600f4429403990862322017c1711e8600bc15e808b123900be0458b691dea00bc0b88f43252600e2017c02f1bd2396c06f803902e23d0c22f84891e76041c1d58f2716ca4ad45b6410796d2022e01c83af02c600e40b88f43005e37a41d78e5b19da0e3c0fa83a91e4e0dd402582bd1dea3d0406f858b2082189482487910f321d743c1808b16da35d423a92a51e7900e678e8e5b005e111c0b88f431bd200e415e82da8073396c0b88f4304aa041c0178de91e3a00e422382ed0f02040c58b80df1e763bd41608f110d8e3cf42428459075a484c25187e085db1f540e44255805e111c78e8de91cb6095416dc6b51de9095648e8171057a3d0a083c02f1bd233b42238f1d02e23d0c72d86b51dea0af40834171805e37a472d847b02e23c740e48b730fb105c60b88255075e247212ac16302e3396c2c7802f1bd200dc16d8ef505723c440b88ced075e0bec79f81490d424fcc3d5825520a23cec4908f3c82e300bc6f48e5b08f6194c11e8f3f004a05c46ba42db9cb600bc6f480df05b61e043cb8c2885b700bc6f48e5b08f62db2017c02f056b2da40a3891c805f0b6c79d802f08c611841768f1c805f0b6c79d8e5b005e3c1415a8f430c72163c35286f50cba33b442783af0fae072478e42b59cb600bc78282db1e760b0c77a82f31e3a0ad47938239075a33b2179c02f1e0a0c8472d42ed975a3cf2017c2ed1cb60b247a182db1e7618e40a38ced005e21bc7a0402f9cb6163c0178aff10a10b6e72d82f31e0a3d0416d8f3d07e63c74190c3af047233b2179c2db1cb60b247a18321028e33b40178f3d1e8211cc1798f1c8643122c36642db85b62eb44e142f38a3a0722176c2c51e210b6e4198f1d0c92255a15acb65222e0722158c7ad02190aa6032815710862f8a150c6210efa193a14fc5fd068226ca142cb41093507b60e081ed07961ed2141c96d225109fe3a8853884f301f4154426b81a20a0a05cc50f0171099636c849284c31cfc39c8aec84ab11ec36386e31795082e23d872a83cf0fc4043412187da0f5479b410f821e048414241cd89ba31ac58741b79d5637347548e8313563a8a0bdc76506ae17ac597415f90f20a12044c93504a900960328025203a047c1d78045011202d6022938e804b16546a0834504c601142ca8bd1163602d408f8024816b511c8c08a950e0a02ac9a185a2804b0d1419c8263068e02d41d7802505720542012cbd1008a09fc04c8079161e055c1d78595004a06dc0af86790b7e175c0a684f50a5224520afc59502ae0ebc83c81eb02be14a445485bf0bad00965e8804504fe026403c80711636117c5878157075e0ea42ca817b0dca009433c907906f207344658769152223dc31d80370ba607ec06f853d1d863d142f2820a804b16fc34d802482f70ebc2a58ae502bf055c1d78595115216fc3ce40b5816a01940ab83a9008a0d145878bd10cbd02d6032859507520ebc5128267017a097405a815f073a2c8c2e4415fa27a2c3c51b885c816b0ea405e8157246a01142ca86d10b82203c15a832f161e02d205ed235164d02ce1d6803f0c9616fc05983af0bba2d6483440b3807e180444b81470c6601940ab80b30b56170c2df826704de096c2a882b105a60f2c0af84d0816700f4137403fa08e1c5430089e30b5202f4059919b04c200fc464914504b2096c036817a817b411c38a8757017a278c2d4896d0e921d544c48601146227bc1a89011237e17f40a8824d04ae)) (q (ReplayFast.packedGroup 6 0x14b4294866904ce0d54512800721ea431c2724291850e164c3588b9705920af4163810903be01940ab80cf011e2de2143c06502ae1d24343862e85031cf4354910d0731099600d88988453162c3ca421d971e2cd411187f6842b07640ea893283c70a2c49641b98cf200ba0c4cd051a1a04b41f683e91a124a9468041858d1e0db20bfd07103620f0a004c1eb001104a619a91cc81c70a9435440d9830a05fc55c812901b22b2c17a81b9159a078c1538189139a299c8dd87c50f6601944bd87c1210e087415187c90f16085438780e2842b06e40f182a703122734032897b011a13c20f1d0a102fe2ae406c8229159505fe5248189139a06e4566817f158a141406c8acb030a0bd453382a7042a21aa0bfc0d9159606e4566873303122734032897b03d6428453382a703c60cac8dd87c90f16023459d817f035203dc8bf805f24ed06165248a2701b22b2c0dc8acd0e6606244e68a67054e078c0c2939109e21f2c520418583122734032818483c7062428689cc8373036419e8a67054e2b2c0c489cd05ee06e44de88cf158906e60dc89bd15890366a0a8ac501b206244e6806512f610b428181e314ce4584435832b05de057456641e3a82a2b1406c8189139a01944bd8309067a0c8c0f18acc8497140c06b4229896e2b120c4c24b00ce2b141ae8a6704ca01940998189052200a49bd8acd045229020c4c18904cb01944bd8067165d035e0ed80d684970cec53342278262230210ac065165e25ea0dcc065085a25ea0c4c87f00522b320c2c08d12f5038e40a8a4081b30dc4153406f91e2038c0378025068a0d1c131801b153a16fc2e1933b01b1038e037802506720614478909510ca29b407141858166006a0becdc7047a37b20b4c91315d505869718bea82670bbc04541138d3212ba088c117089102ee0b08d3280af2bf410a8057022500e645681891e3d007e45481328037006c00f8039007a42841d7806f00ce455c9d18bd1153a1c5c03d82870d7500e601e806f0b52019c0f5896d0e59007e00d83ad075e5054207801f17aa48d446e401f875e2b5200dca49037200bc00f85610afa006c01e83af00de0eb433c923511e241dc70c813316fa00540b7844103be061415580dd0c49007e00d803d00de007c251817d22160c04045809917a201ec85693430155007e00f801b037201bc01c93a3068a099a01cc02f25d619e200fc01b00de01ec9d18029003e1d6c0b7803d037200bc1318157075e19e42d185c901ea0a0400b889711e209945be8e1901ba04441ef829b11da3ef200fc01b00de01ec1bc93a2803701bc0ab83af1b3206ec1d680bb0026007c113840f178a0f34912923500361d3c0a3831512d1006e1d78d9903760eb405d801f044e103c1e69235079e2254037801b02ae05a4125852d055a164c01c424b837614543328a43124d089e03783af1b3206ec1d680bb003e135400d81b902ae089c26482d9049605a40ae82ad8a5a0ac452a4227805e0dc433c40bb81760ebc0dd8d990ae22f14037815700da0dec045849f0a460ebc0dd82271b3102ee1d78d99069e128c05d82ad0b8a170487a8268855b0ebc037840f037636645e2843302ae0dec156434f875e10cc1a78b1102f90d3e48783af037636640378157081e2f141a7837b80da127c3a7434f875e02ec156c2211b05089e44a866302ba29520dcc06f11520eb491a817d075e06e405d8433043e249a0dcc06f02ae22a4036822700d20eb4177837b081e26a43a78703075e48d40be81b906ad089e0378069075a22a40ab808b069e0ebc6c1806f11520eb491a817d075e02ec11389268373051c19d86790efe0d141ce81b9055a04921bdc06f11520eb41d7830700d2055c0458d83069f2f442bc403980722a7a18cc4e7064645820f6c029135d07461968882839b1a2432841c1914209a20c6c26f038221020a2c2c501cb04fc137405d81661804319874b00ca09bc05a806502ae099c12d82db144a09bc05985bf0c020ecc02e8011069e42445c3814501c901768c4902b00ba0df2003c06502ae099c12d82db0c8609bc1e086010166164c31982c90cd207b400381d1112620dc815906320460e241d94007878226243008633057a01940ab85bf000e1d5c1378267059207b412d82db0cd2190c3898319072206341bd81cd01c506360c68f1287230f044c486010c660af403281570b7e001c3ab826f04ce0b240f6825b05b619a4321871301660c641c883cb031a3e7c7d383e91f2a2c3c28f43cb8782490a1c8c9a7098a0f2c1bd8391039a11a21e5ce87046a34620f6c06502ae096c16d86690a5a025c0f68728800f2b4c00343c180ca055c431414f80da01a403281570ada1be40a742e585ca4a1a16fc58b2009021e0438dbe848b2ebc3274231848a08c416f43a39d4a2d2c7db4321a486231a171c1d3011a0c8206ac2f70b7603541b3870b10b508660a9814f00d20ac20f1c737165648aa0ebc1170f1d052e17d83d28123075c03281572712024404b856d00ce045c0a589d50bfe47bc872862d004e08ac2e185bf016e059c0f9821908260eb41d78415024a038a0a5c1d72712019c032802f03e618b405980650052055c04880970ada045c0ef8067029631042838ae511d6061422082e303c5075e033806512c229fc4d2842f005d026e04d81d716d50e869f18243046e) (ReplayFast.packedGroup 6 0x258219ec06512c90c360328990860301944b342c980ca257a00fc065003d0a6e31d847f25c50a1e30981e683c33c0472a823919cd06de732823919ed061e0c38cbe817706142d480ba830b061437b419fa54a00920c3c1b71a3a34540c38d1d033e34541f683d71a32344c5d680e7254a131468b85d31a3d06de68e8d1107d234520cfc88519c9061e1f88c9a82c7206c3f241558b0a15fc745407f8592328a025ce8b009601fa080c065246101fe041807f197e090c729404b80fe32fc2ca83a91cfe3a0c02581011d0e055480e913f254a117c24184c51d1a3a1401688490c720384250843d10061ff43b987dd00c6109c1ca41559d060fc46aa410187da3a0a041c10100fe020a080ce89110a3c52041cf971f420fa47d4407980f2020c13440ff95e211ac2408e1c802b00541a7803d01fe061a00ac0ff002a18b4032826f02c62b9402e89a081ff045c00a862d01fe001c0cf833c81ff0054169816f00060e0c31682d5005e099c02e80ff04e60a6c10f8799061a22443c181011bb903fe00193f90706055407f80151d4a06dc2378b7c83634cec2944187802a05fe032938e81ff000c1f98ea900060fcc0c3401581fe00541808355002b03fc0bf818700060fcc475800302fe0e0c1a28014830f00bc3168235043e34dc0fa8ee882ff000c07f81831d5103fe0f0817f01fe01940c38cb1000610dc0d84187830e08d401741e186aa061e001838303c2061c14341e181fe37340018065086e4f3a07fc0ff02ff0d3c0ca81bf0c5a0d3c1d78065153a2df207fc0ff1a6e00bc11a8ea881ff03dc31680ff04c6065401790e510e60d740a8800700060a6c11a838323be078452a817e870b18b41bdc00700490d7672681f90b9e18b41ae80070c7d0d7607b838f0c5a1834755847b06ba0ddc1328b7d0c7e17b426783a70d790dde241901c86bb3aac662806501ee0e3c3168ea301c20d740b583a900e222bc74c435d9d463aac2c3935704c903fe316820307ee09941aa8cc5104e039c75180ff07523a621aac0030c5a0e0c1aa434f8c5a0d3c1d7826506ab0cf45a5847709bd0d3e31683af0865061e0c381c18706000a0c3d1df0c5a0cf430090e510e606ec0f0826f007e0e9c31981c1016e061a19ec33d005e001c492433d84de09a4003803f0ae5080e19e862d06aa36dc6ad8007069d064e10182290f2e15640c9433d867a36dc1aacd5b2816000a19ec35500360d540018383067a0ec21aacc9f1ab6017c11c8be1000e361a1a7cd87046600ba19ec1e9005d0976046825c838b1b0c0e243358be64162199c30705570aac0a88041075e1ae45d587528557011c15583af10e22cfa16fc58f05bd0c561838315075e2eb40a843158d72123c2cb8b5f0d722cb40a84165861a059418a823521a50c562588d2908f632ba186c30902ca0c3418a823721a50c562588a6e861b12c450d81f5003508a637082288613059410f90d28603356c75483f91d490bfe7c78f7107ba3df217ac029136d048e678812319cd00c6018838485d317ac54442c99abe08f46df42b587424952158c001261d0ab613780b580ca02d2155c8330d710a96977802e81e3104419980bc8007099400182a5058a03c2152c00304ca0ad40788007004a09ba0fdd2ad18622c82078c02f123a0ebc49240bb8d56198c03982e904d5014e17080f116ed000e0fd8265005e000c5b4816315ca0e3c00382a500a608d46588d39185211ec3cc8797149a1e0c4168d310176017415c8cf901be040a05dcd3916420a9c34e84830176196a152c6e706e22c82029cb6902c60e3c6e68cc507523a640258cc5000e3aac017802525e604f40318e670ee2037c2cf400383f6099401783af123a0a9475380fd00a60524032862d008209c40018a49060e2aec3509321058e09bc2da80b4854b00bc1d7891d01fa014c02082fb21ce18242d580dd21ce08dc710856b0abe08dc7fb858b006e41043cc83070f06040c22f847b08ea4c847f983770cf507ee132802f03f60a6c1d780650c5a03f448e8a2b0cf10a6e017823516d2058c5728cb1000e0db469c82d705c230a42a48cf883f7373414d8ea7075e058c572838f000e0db475582d705c207ec733429b805e16dc019862d16d2247494382ff0523019433c426584ca00bc0f48d23046a3a42143cb1d1b3109961328f67005e08cc748426587663a4401788b5043e3b6212ec42323c5087610e83f107de3e2a10ecd8d07da36220b2c4b11b9611ec74b41578a5a06ea084c1652081008656e839e800f00842c986b1000e169444a867b091e117c2e485a7172e168c18182bd22160194084806d111e19e410e4109857a0b2401085930d62001c2d28b97058e2894084826f0133019404c410980ca055c0ef839302122c92010c2c9073a1f442c986b1000e019416380b504c9001e1648291073a0a1c16482bd058e0194358933b00422e741338355144a001c87290c726d9008603281570cd20b6c2e5845f267616fc148828705920af41638af30c1a097414d84f5054a0ebc24482ab1f3e3d5c7528ff51c3e3fac1c789a70b1608a406f80210c4a1ef418642ab952613147d18fa71d0e00dc511858b255d0a961d18a931f4e0fa47ca429b8cd20a4416482c700ca055c2c986d304ce0d5487a90c709c50a4614382c9057a0b1c03286b10b262e5c14885bf2676)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2205dc10301760b42081c1030177164c33180bb01a21592081c103059e098c1a2843300221adc5ae410391ce006c13782cb0206043200bc6b7002d043635b815e820709a412c801106e2239c2d4818b20224bfc26b887102a60a9c0f58075096603c60788355052e0f0a078c295053229c2076c015003502c602682668063170c018863f00d20eb40a18bcd23aa12940a784dd04be11ba018c151075a242200ed33b01da0a3400a820d020602c4316854f01e2007431f8007074e0f2c2168197000e14b419081bb10ca00c44e58ed481e304c48c4916c803b18b42e180b1020617fc00e83b509ee511c2d9837d042102c62ff887d020603b431683ad2156232400383a70bfe01b4251933b016210cc0ab40b181da18b41d690ab119201b42ff84a3164607d405880cf01e209a2058c3ad215602c42e185bf009a224c26a81670249040e0b880ed2312043485540ed8bfe03b4081849f021b0ea4316410381da046c59f862c81db40b43aa87490236045c2ff801d01da06eca2b809881db045c29681b1021a0f1415440e188d612f42468309089a0a246eb84811d95036e2fd860101da10e415782b9283a09ba03bc1d9071d01d625f8471149d01361a2803080732b7c5be4031809a001c012803106ae0eca018c04d000e00e41d4803107820e9c99d852c80630134162803900620ea42d3826300ea05dc1a3800700122c5203ac339052101361ab826300620b1409382c70aee0eec07e82b50882112c0b5800100ee090c11b81e505ae0b845a48cba8063036c01882c71cc900c616280db1b8e098c2208031009a05ac72a89d30572393a026ce6101fa01dc0f282d705c22d24727403181b6398c2c3835719720b146e3802d04c6392c2e780390882040c719807500e201f472c81151cba00c407086390752013472b411586ee0f7472a407586ae036c220803904c6392c1628dc70206194c731843302d63954018807507ba396203acb7b0ae217541d3891e806339541b98653197207c47198e630b0e173c0fc8e5d0c7200c43d28767041201d472c822d09360a8a018ce5519721f5c01841038b6e398c2e784e705de08148c092bb288e091c1388e4f05ae1e7c97187bf0f621ebc40087a300ea094c1288e59231a01c42ae8199099e397206dc03906ae0b1413184330882048c081816b039a036c654811502c205f20e6c577152205861bb81cc81b701dc614879101b605841bb81cd149a3b0c1118cee839b165402291812576511c856870501561c7c0e68b2082c303f40f282d705c20582081c441058a0d5c01c8123020507c608a844d09022a42081d0d303e2232c08487990f06016c5a58ae9089a040c95d80df1de507c65a58de48247001c9528ae9169611e45f3403986ae0b14131844103e200e42258123058e0bb411183e1053637ba1f0c02f07da2e12176d42119e90a6e7a98ef1056a3cdc76482ed1031048e7318e5f07c2396201cc29b0072398c1f98e54807300e4574844d000e4aec091403980722d2a14dc0391e3e2d2c72f41f186ae098c2198441053607c4225816b00ee01140b4864d0752460411788eb03f6451423a41f1858e0a6c1ab82c504c6110424e886502d219348c0914303e20a9c61884e483e307c4272c4bd11d50a6e1ab829b000e0ad41f983e11532112c272800085370ce41ab8263058a505c14d844b004a0ad400083e109cb090c11b8cc28537059424e82a7064211548a287551729048e091829b1ea63c8c6f793d51cc50a6e272829b1bd60fcc6f244e59e4a0fcc7a6429b85363c7c4e98ef685370fcc8038ae91de6511c16b829a89c71b2c30241b98d962f62032c06503710856032821483c701940f1416b80ca05aa0eec06503b9081e032820684331b2c10c44e18d9625e20c0c6cb03010b6e36582da853f019414f44df80ca4c920bdc06502f5043e365810e89bb1b2c3fc412580ca049207ac06501e913663658b7883e701940f9420f80ca083a0ebc6cb03ad134e36584e084571b2c11544d18d9615320bac6cb02e9132e03286fa88bb019422e44c980ca2b8a25fc0650fcd02563658094809f0194027431d8d960c7225ec065118910a60328428896301945ef44a980ca25ca252c6cb0de5128e3658bb6893f1b2c5dc449980ca4e8a24bc0650ec910260328408892b01942ef408980ca0222249c06516c10f4636583d0891b01944fe447f80ca48f2192c065064910960328424810b1b2c042447580ca22a2238c065134911be36587d288d701944ea44698d96214a0d3c065034d118e365880e886f019421b44618d96125a22dc06523310d06032834085d70194175445580ca29b2228c0651115113e365844e8897019458744498d9612a2223c6cb0d15110e365868c8883019458d443d8d96187a21dc065142d10e636585d0886701945e8410d8d96043220ec6cb0ad9106e0328936882f019443d40278d96009a20ac06512a9104e0328952882301944a7440d80ca2502201c06512510fee032894887f3019449c43eb80ca250a1f3c06512a10f8e032897487bf01944b543d580ca24ea1e9c06512b10f3e0328986879b01944ad43cb80ca260a1e1c06513090e8e0328962873f019449f439d80ca251a1cac06512950e4e032892c87230194499438f80ca24c21c4c06513290d76032894486ab01944ae434f80ca) (ReplayFast.packedGroup 6 0x6f421484832899062e7a78e631e5a08ec785802f0322062c7a28bcd094200540cc83cf0b760f0a0ccc015033210b456b4199886216ec56c4191a89a4a943e8418b8b2e12244ff4187967a03f2042c015003500fe791803f1bde398c02f93d527da08e47a980071e1500fe73182391e1604fc4934035806a00dc6a4401d82b222fa00ac187007e366431685c7003a062c1778187007e0ea4134826f002a21cc58c8191049a0c8c01886010dce411c8ef94410c66095c03b873108d611fc257829506c602141c787c108260c441864191807e4e220c5c187007e062c373818d80622c620c5c01d002a061c01f88d50c624cec2654187803a00fc4184085883e10b425b83de810301b403480850e9e137c04040ef80963a149ab84c4816716c48c14081810206e2049c503048901be1798174807f239c03781870c5a0ebc01f803115e60054045933b003a0c6c265809280df18b40c3800700de001c0c3801d05f6051c059826700d205240a082d301de0baa0c3c18b0c7e061c00383a7003a005499d813f02ca12f20c5c18706f618fa0c4ce631ca61b8473241878c7e0eec02681970559043e08784cc82fb02444d9409980fa0262043c2b10002106404341779aa6360c1c180ad046a35b20bac12d015a05d400d8f01016600c20bac0ad1e0228347b6416784e2094a056c12d0082059c001817502fa05dc02083af015a1e4c10e417d96060ebc1f683d71eee4a945a640ad87e202b20bac167025a05d400e83af24ea42a499d847e82eb05d40be8187062a12a20c3d44d08e905f61d5923500622c7a0bac04102ea05de18d807d028505d61eb83af1ce60c9c7bc41718202007423f4167825a0ebc5a9412d9a0a059c6808d0d07da0f5c0968d091a064a94073844b086e343c683816f032a070c0c386e1166232f20b3cd0d07d2341203fc13f02ce01fc57c8235052501fe0b3807f02e251341f8813f175a000411e88d682e3059ca268bad02e23ac411a8f4e82e3051c1d0407f82e205dc0ba813f028e01fa0bbc13f1b3105c609f8d9902e205d65d6944c82e34cec1998833070604fc000944d0006124489f828707ae158c06c8daf08ca1a846d384a9060a121a0b3c13f028e059c64e8ca307ae080a0b3c14702ce34bc1ec8d3682cf051c1f283f11a55058638991568257143ca26408181021d3a054c4610cd5026e1cd81310975025e05180a880330654273811709b2025c485812b0456017c04d400f801e00640f5844282bf15bc3804157825627620a9c1d304b9053e08b819a8287045c2344065802a0192004c067001104ee00381888273005c19741378ac60c7209ac045038d049609a81748247158c0fe411fa50e47d202cc29900b102a621080a8822b0d34225410d896e0d5202ec00700ce045c02e810d022a0ebc0cb4115805e00741d390d30979044e2408856821b006c0cb40e188ea00ba02ec1df022e00c49c4889d068a025c02e841d00361d2a06dc3bd098d01de1a085fd00ee0a7a05cc459090e0b4a056cb63114d022681a81a901ad013e30484e28097012c73e4031822a02e402780ad144a09bc22d80ad0062001c137826701c202b40188007020602242fd891b074e210406d845482074f741b640db90e615c400382d3035e0adc481404f8062001c04480ad01b6099c512811705a6040c0ef91c32712025c20e8117000e085c0e7804f01c34aa40c882da809f001c2fd801d074e18bc02780150eaa0382081c2fb01dd036e19d82908113022419d80ad0559022601880ad04de0e14148403180620a2c018828901b60a4404483c10601022604580310512005c06d833d0db60a4408181f3021a12e40d3808908a9040e08f80db815a0da2018c031022603f2018c1030172036c0918031073d048e05680b901b60dac00b8103021a0e72089c0ad0172036c1b5801702060e7409c810d073d036e06d80fd25ee0bec94383b881b7040c00b80ad017216fc2e180db000e09bc01283a705460e7499d84b903e5036e133800705f2036a081c0b9015a044c07e810306d60be400382670b7e170c06dc18d108228a406d410382060a5405c801d13d6109c00a4113820602e400b92f7022a0db48c0813705f20a540898922822b18b405c410382064cec05c410381722bcc0f940b994920a42056c33905220d141968347015a02e414a899708ba279c081919f084e00744f540b9815a0d1c196834505220c8c00b840307f20fec20d839d05ee4c340ea86c302b21f243e188230f161efc41781c50546048c05c81f30a0a04548da40b9862e02e41ea85450819048e1fc930d0f82005c1ce873f073e1a0c06285ef096e49f41f540ad802e0a24145833d015a069c08f84b703e5047e99d8290815b0a2400b828b067a0d1c22e8733065a10441a281e30646048c0448455038a21840568685287a0e52044c131002e0f6c08f81f3027604e40a8849301120e540f48207095614a47684123868a0a240f1832d051610440ac834708ba1b0c00b833d0e660a4419182fb072a1a14056878710c24cec1a081f3161a045693283f1066d043625b8103a67607ca056c6c306a61edc05682752361005e473801706e20a42074c17f04dd02ee21083d2802f0c1c00b80bb03d20ccc1dd40bb802e0aac1d840178176040c15f80e9058600441378017095a05fa081c8e70036)) (q (ReplayFast.packedGroup 6 0xb9a052c0a5108902860a9877d0d9d027e361809f11fe2d9c3de90650d0219fc82c409f8f6e1d0447f86c324d62d9c06283290f7a1904866863b06690276046824a804701bc096400d801a2a2419e8115004626dc04e90b713e902760068a89067a045401189b705c61c3c51d4023801a2a2402d8a81067a045421882e90a02008c28b8ff48047045402d833d001a2a2454081dd0f4e208441c882513ea14041748741086229a404e8a5d013e0ef41a4913714761b0c23b8022813f2a04589839b26c9027608a805b067a00345448a8103ba1e9c410883905d21d0414c8622801b0bd408a805b15020284534833d0fe227d43878a3b0272016c54084fb067a023408a81dd033a20740ac8741086240d407d80f910421de43f484c311ca23840658bf102a6027404f875d0f9e03b42f485e3001a4af41fe40ed833a20743f4914b0be200341ff40a18a2a1d3202dcc13136e016c51d8115067a0b8c0d58a8880b705b436b805b27e2070a02dc11500b62a240b686d7067a1c3c4fa85f7014242dc41289b71076421c13b824d2761016e2888128800b01bc076940900422a9405690d3000a2d2c11d8f20800b016c6e38b7f1cc2399472a8ebf246644bc08985570c6e1f5436f83e908da20240028163098103b645980ed0c4e0eac0188139246a081c48e40ed846601be02f817500de2d2c02f8a2d02e901be02f817500de11dc076806900be05d41c1818105fd03b602f806f01330b2c02840558336108c0c8403980aa03b475380391b9901567548099106609941c180fe807307042db83b100aa070413284790b6e150c01c831b0702113a04cc18301da0a9404c418380060e0c75480ff807210dc0c140998006373475580ed1d4e3aa42c180ff27aa0f741f98ea51d063a7404c83f7040503fe4e28e230706386412083f327f2373418d8e1f032a131411481930b962dec07f4099807a065404c403b807612f20dbc00b124d034e00583f4809f07cc21080c88077078c28581e4801f0bbc0078a49269a072c2d4836d03e2005c027833303c20d4401d825b0e46118c0db863501a507c617781cb0b52222451881f1041212e409c81e108ee06da007c1510236431459c81eb001e10f410b86fe843b0bbc05f4217844a096447d42158bd60082078c871010a095200ac01501e1007e00a801e841f005410a40d9802a0362106c01504c1082e00a84968413005451940f5802a03d2103c015041d080600a8bc683fb00541ad41fb802a132203ac01500e907e600a84b083eb005444c41f3802a2ac20f8c0151641079e00a852e83cb005421241e3802a27020eac0151129073e00a82a68273005409c41cd802a103a0e3c0150749071600a93728387005421d41bd802a1c9a0d8c015221506be00a85c8834f005420a419f802a27ca0cdc01514b5064600a83a282f700541c84177802a26d209fc015143d045600a8a848203005453f40eb802a28e2070c01514f1032600a8388817300541ae4095802a284a023c015133900b600a8a70803700545434013802a2862005c021002a011c00d8045005a15fc00980951afe2ef40178b19050e039c6bb8465001603646b884910756350c1a58c968027011c419801b008a004c04a8d42802702e402387930026006c02280951aee196458c40b9802a011c247801b008a119c06c8287005d01169528044805b006c0f3802e80370054023801b175a165401783f1033e325c6a18b19005a039c6bb8d510b1608e40bb80071afe1eac111869d22163582023c0150172006c1f0802f07e20fb46bc8cf11cbe01f408a8047092e08e4783800701c102e605c802f07da0f5c7a48f330896397c11d8f07009a053a05cc0951af20fb4017409587e200ba022c015015a00bc022804d032211d2022c10101d604040568045004204fc02680b503360b4c04a83870a2e212c81183650401025600a82d30db600bc022903902f6032449780b901e60252064c0c90dc213aa0cdc04d0323019c05a4101802a00bc056804d016a00a4033849681d702b4070c04d0c8d02b600a81cb005e038455086b900420e0c02f80ad01d604041eb811504763cd2070c1cb005e0eac01083f116320fb46bf8d7901ce0382075c02f1cc2008430981cb0082394473286a30b9a1ae41d58e570b3a16f441a882d01d60fb472f40eb802a395c732802f0322124406c84651cba039c0758e59045e10145574191802a39946e3871908f6397424180d8824333dc36f8cf081c335dc6bd800b1ae101ae6748ca9199e33dc1058cee808f01ac0b54043868e19dc00a851b0dfa14541e380470086011401e815109360c0c17d82d3050a4a8409880f521320382023c02902fd00fe00a803f136a0a541c8403f85320a5c1c94021802a06640108cf5028e0642010c02100be0ad2010c03f0332011c2ca8b3f227e0ea4017848b1e960fbc0908d7d089600840c741998332062c7a78e630336001c7a98f2327aa37ba0c5ce63031608f467a419b8316398c15a801503363d2c2ca818b19ea088c76483152215066e00a81990b2a062c67a84e7044600bc764910b03f611d417e8056833305440c5c18b1bde06647318f2308f21ad477d93d5057a3d4a0ccc0150323006c5a9418b802a0ebc7a78def075600bc7318037049e08ec785833303163d4c23d86a101fa1eac17d8f4500ae) (ReplayFast.packedGroup 6 0x17c088401b804e003400c81db003a071c00080170012010c00d80e101b213f4259802d09ae089c1c6846b03360e640519093104217e43bc819f211a017c0888177233e1c3c0754043801a006401381db003a000400b87e3033a20843bc8043042a26e453581530966297c1138a7480870de4000402781e2000200cc019003b0c7c0004019860206440768000801b00240808001002e0c7c10a8a8280030024006834f0002074c0be4001801200340be8009001a2a040e2801d0b760004532834f00ea016c889801914b21b3c41f884510aa1fd45e7838d24264754518867d0e2a1c7435486530cae4fa45414019800200240068a651502444c0b781c5003a16ec1a7807500b648141cd93930cfa1c5450e8a310f5227c458983bd0032211442c89a30d5217ac3298a83068e17d200cc08d0a121e2c3bd87ed01960ff40d4847902f1003600e80010032003419e8a6914f613a485a881b0fde009c9b2833d2726484c5568a5c804f007402d8019000229a40ee8741067a003453d84e9216a46cc4fa881b101a1fbc2598a73004e1eec52e4027801a29ec00080b7240a129c0138715020e068c36086c517f206d454490d91475009e90284a7020e10d406d40198002006425c83cc80330004004801909f6141c28181ec8033076c00e85bb033a2e4440e87890032023400084b903da07f200cc01d0b762e4414c8ba903b61d04000805b01ae2fc40d4805f003212dc03f84b90ca607f45298a61032e48144d783c706462dc200cc01d05322fc402f87410002016c17780190972054403089ae80330bbc9ad4001803a016c00480011502003419e81dd0e8229ec0138a8909da49a440e87890fd220bc174870d17220c8c2dc8043136e045c0ef814f019e023c00c404389da1b040ad88ef011a05e49ab8400804f00040068a7b003a00245408741067a04e402d8043010226dc4c089bb0fe2206c40e89f50f6e1e240068a7b02b61d0419e8b511b5205e402f832301ee431c5948a3b0cee0b4c362826d053a0934189400180120004013807500ab010c58c80d30086145402a4027804e016c0e04027800200742dd802700b200c414c809b0219016600080590a2a021e02180d280b300040218b1900ab2fe4134402780b6000c0218db50376136c28a81cd07910006013805900be00240e2801d0b76016c0428055012224ac04385eb00020c042288a7d077a076c38889bf03521c1c3394087810a00742dd805b1fed0156042801d0b76002444380550a522a0c2f59002804f016402f801d0b76016c00480cd00aa26cc03a834f004e2a0a02ac00900ee017c00e85bb00b623e40ce881b103a20843c4882f10720dbc043829904f20cb402a40878c4217ac1808b51137101660048059150600742f5800900ea008202cc01d0b7601640438197137223e42f58b90810f065c1c9407f8b7626fc385828080b300240e2801d00b60d0402c8451060216ec28180fb011a024c04e84570732186404481ad0e16207c2f480f70f6621540a882ef096e1aa453a852527260b74510405980120d040b7801d00b646dc40d881d10421e24417883906de17ac02c89a300aa0cb407a406181ee022200ec07f003a017c0cb817708be045402d934d05de0bec09f80610036010c9c640618012071408081910a0a467c8db80eb103e0cb43d9885501ea211c34280610112035c0d6823101c60b7200ec0090202045400e84b7005902060218118803b01fc0048115038a040402d8131010e008c22981bd02ee1a649c9920111fa066c00e80808127076c049408780b600bc03f8009022a071408081910062026c0cd80a3010e0cfc0bb4087a666017403481e9030d02060c880a32402484c81980e1071a10d44dd84ef051e206a03fc0090202045425c80d880b7002402d81f90201016e0fc8009085e0d3a02ac411072606443a084170602124c192809e804f17ac150400980ce505400489bd110e009c03f808100b601545448a7b067a025c52e405580aa03ec2f589a3108a20f43c5877b0f7e1fb44178087011a02840e980cb0802295c0d486c1275e05e43209356810f0f4c2a282c8810304e40fd82990b760f4c30e82c880ff0154443819102ee006c0cd80e1022a02340e98733014615140ad83bf1022204c40b88550ef21fac3f9878d02a6031c1ff840b250208fc121870b0dc21aa2013c009004e01fc0408031036d02060f58343204604bc17d821880ff26f400481ee804f26f40048887282a009c0b5849900fe14ac0409063039a05a2040c99311be0dfa013d45700fa182c018802680ff10cc182845b02d612641dd81f503aa164c51f40558176015202dc39302ee26e44d680a51361009e00587848013016c0988009010201fa004c05b282a0034057808700120c146098085028e009c00085bb032205dc0cd808d0846080a057c00903d641f4390806d00d2112430a89db03020632043c05b010e020648b84cf2899009e098816103d60c144de8bc1011e020403680af004e134c5df8124810f016ca0a800d001204c4609807f010a021c2dd819102ee02346af82370041016e07c941500b501fe0a6807f225103e609580f901fe10bc14c802e81ff0d5425a83cc817710bc05d40fb8602028452f40f9825600b406c9415096a0032076c0170429025e3608096814b029457740c5858a))) (q (q (ReplayFast.packedGroup 6 0x37c198803c802b000c09982ef269a23240368005009216643348677003e019402d8055002a098c020805900960b044718157090a017a001c0230006045c0ef808f032e03f400d93888007008c001802904f2007405a83ba8053000c026801d84de1f44196801d008600bc01286a102e1000e001802380de072a001c1eb0a82008c02682ad07760ec40f4800300420fa401e402385f609a4137813d0fa20cb4162801d008600cc0309011117a01041dc81b9072e019c011401d84d209340008047052a0072011c031004610fc00c400b8052002a001c003007101ce001844480e309c4059406b80060622033c0030c0d0196135800a80c709c4172406184e2047a02fc00302e5016e068800a80b30844005405591b2002a029c003080d01461389286809f1d14005404b8dd6002a024d37b0015011e00192ee808b16ac005404380063982020c259001500f60018e54806f000c6e340358006397a018c0031c9d00b60018e528057000c65c402780063942012c0031cc9008e0018e568033000c72e401580060144166804b002a03cc0dc826f00fa006200fc527000100660018e8b07ba3a0200ac003010605540774013914a0b4a006c0030c5227148968e96800700640128009001a000c00980bf002a0084011827307ba0b3c16887910f320d143d087d7003e098c220840908b6460477785af00e2059a00fc02107ee007c64b4025804a006601382ef001a000c0a28235003200ac09d82d28057009c0a2800d000608d411b82b5024e33ec2c5803701be41043cc8783003209bc16983bb016a06845a24019804e013419c8269049a0062013c0210b1600340018145005609bc169800717d6009c01b80df20821e643c187d7005a2ba423c92bd166900b605a804502de04d4082402b809a06da013c00317c9007e92b8b9e801b0034013801f0006065c05a4027803e09ba006c02b003e003401382bd05760594001847d02121e643eb826726f6072422685a925be09f402981b10e260b62015c01f001a009c00180fd211e0eda013c003039602fc2d48027144a09bc133802b00e60822015c45b05a900a607982b322624a82006c00d003e000c15e82bb0062434c014810316961132014d0d300062d2c59a823d1e410036006801f004f000c0eb400d803e00341378a2508b5009600181ca803f0afc00f40238b2600440d840138006004a00fc2b90019005600181e1002708d4119812c801b0544001c0150006004c02f8023047608cc0108085001900660008233052a0a5c9c4826f065a4e340134015802a09345248001002600640188295052e095c00ec2ef271a4e2401340198026000c4934015802609a2001c01d067200740048003006203f4059811f05f64d1c16080ac8007002407e8013008200741c18003075648d41028069167a0c8c004805f04d2096413d825b083a06e41158333003e008c0a481470e9e0e5c1e882c705be005411b818b07ae00d479c8f310716379a00ac0010032294400a84a10b1900661248fb30031007e17784cb03d62af200ec26f0027004c02f802300d2021407e81bf0037050401e822b01620bec45e401986be0d84107401380d2021411d822104663b1c177803d00264a1c10d8609215a050c0df4013825e0bbc22981be80172924005801d085e0192005c01b137a000400e80310026019c010800b008e46ec195808d0a1a1f2483693c507d206dc18d8f0f009a006200dc01d003602542168064803700c401085eb0036082c032401b8062000400e81d9085e007c0af832322d21f244118025033a006c27d82a2804b057c1918029006200744cd87cd09ce506200fc01d085e00a400087430062007c012899b023a21ac15184e7010d0096000801d03b21d0c0188029003e0d9c3e4877b0f1610bc04688cf019628540d480d500aa0a8c23d847302f1007e17882f713ca28544cf80a7011a140c9c889e8803b000401880b9004217ac1fd89bd00520fac201842b119e0bbc17b815d0739006e0af8319015100460428151002200ac00d86b724e200742b881d1003e099c13792a9021e05fa00fc01b063e005c0048345057e04dc069840908b6291c00f401d802e17042e280250039006e165801a804b05442e28011004a00ac016826300f605fc25686be805b0044133818f057e031421980ab030900962318011004a0b2c0ff8266804b06cc35b80248057004400b85c10b8a1c7439286890d1e1aac223801d004b12541a2891b0615007613490f51631006e27085db04cd006601083e903c1002619980090b2a0ebc10040098382165419981b1000e0ebc01280090016030c0608c95043e324a004c3af0752001c2ca833303620064012801d04d209bc19680bd049a4e349c48acf00560bbc013802d004200242f085e7003601248248063035e395c7198e651c9e1db42cd837503ee20a200dc06b0036039c090402d85de001c0128acf27124e34137832d04d20934013861b0c2e010c0fd802d007d010e1d480bd08420f9a016c50d0ed5009e0bd81a701921ee40c8401d800e009409e401b992e0f946754019804a2782004c1f30011003679083f71af5002602783e28003003400c80090002005c00e80270036010c26181db038e079c06c84b3005a2fd426b8227086a0e34235819b0732028c40d8821051e1de40ad908d02ee) (ReplayFast.packedGroup 4 0x9c015803d004a1a9492b84770faa20b494782bf0061001e0a880058606000c042800501ca0b14002c00300ba000c0038009000a1a7400b800b006e00f4012806b225d002e001800700120ae401e801b004900160018007001205940e6800105de0bec00282d304ce09bc126800d01b2073c01b8021007a00ac016802506b21dbc00c91c70015003624e849b00262dec07a8784800b000c003800902ca11f415c800d000a073c00d803c800b000c003800902ca11f415c800d00020d1c106832d06460754177800500ee0d8c3e087b7002a00042268073003607ec01f8297052a084c36e81a713a60c3a00dc03713a600c200ac00300120bec9784005a31207ac5e081a48007292400180150d72001404c81ca800b000c00b8199002a022c35c92f50a8e0544464806900da03f4021803706fa09fc2bf82550cde0014032804500b20374198803d062a070401a80570075005618380038036005400182ef021613440e580fd144a0afc031401b802a000c177800581fa072c034806d00c600140388051058228940a54015802a000c177804f0216072c29180790371005600a800300020bdc09c4015802a000c099802105de05440348005008600dc02486a70afe03f4091801b144a00b416681b9139e03cc029401b868e0b0433d80310b2e)) (q (ReplayFast.packedGroup 1 0x6004821d000616a400382bf001600140088009269a0004141800f052a40f41e54009800a001c00180091231002e00382cb000e000c002800908fa) (ReplayFast.packedGroup 0 0x1492000c04280050002054408d81d701d1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28017 : (runProg 6 (evenMask 217) (s28017,get4 s28017 0) p28017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,(R Z7842 u118 118),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5488,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1950 38),Z6454,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 Z2841 127),Z7120,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4024,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),Z5748,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z6691,Z2156,Z2156⟩,⟨(R u63 Z3023 63),(R Z7240 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4660,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u76 Z1430 76),Z5968,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u38 Z2362 38),Z6819,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3232 63),(R Z7502 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,Z4889,Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6178 u82 82) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6968,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7670 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z972 20),Z5607,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z2033 38),Z6547,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2882,(R Z7155 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z308 15),Z4328,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1248,Z5828,Z1248,Z1248⟩,⟨(R u44 Z2191 44),Z6728,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3085 44),(R (R Z7270 u82 82) u118 118),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u90 Z502 90),Z4716,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1499,Z6062,Z1499,Z1499⟩,⟨Z2393,Z6840,Z2393,Z2393⟩,⟨(R u127 Z3255 127),(R Z7528 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z723,Z5116,Z723,Z723⟩,⟨(R u100 Z1799 100),(R (R Z6228 u82 82) u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2610 49),Z7000,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R Z7715 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z988 20),Z5690,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2109,Z6588,Z2109,Z2109⟩,⟨(R u113 Z2943 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z369,Z4454,Z369,Z369⟩,⟨(R u90 Z1321 90),Z5844,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R Z6754 u82 82),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R u63 Z3127 63),(R (R Z7313 u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4808,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u86 Z1541 86),(R Z6104 u82 82),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2454,(R Z6884 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R (R (R Z7550 u88 88) u104 104) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),Z5169,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,Z6272,Z1897,Z1897⟩,⟨(R u100 Z2681 100),Z7035,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3614,(R Z7757 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3873,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1075,Z5732,Z1075,Z1075⟩,⟨(R u44 Z2137 44),(R Z6632 u104 104),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2991 u26 26),(R (R Z7212 u82 82) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4545,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5862,Z1369,Z1369⟩,⟨Z2344,(R Z6793 u88 88),Z2344,Z2344⟩,⟨Z3195,(R Z7370 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),Z4855,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1628,Z6140,Z1628,Z1628⟩,⟨(R u113 Z2526 113),(R Z6918 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z7636 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),Z5191,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1932 38),(R Z6368 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2755,(R Z7083 u88 88),Z2755,Z2755⟩,⟨Z3649,Z7805,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z924 20),Z5492,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1998,(R Z6467 u104 104),Z1998,Z1998⟩,⟨(R u127 Z2850 127),(R Z7126 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z4038,Z247,Z247⟩,⟨(R u20 Z1187 20),Z5752,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2170,(R Z6704 u118 118),Z2170,Z2170⟩,⟨(R u127 Z3045 127),(R Z7245 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4676,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1439 76),Z5999,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u38 Z2366 38),Z6825,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3239 63),(R Z7509 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,Z4893,Z708,Z708⟩,⟨(R u100 Z1753 100),(R Z6199 u82 82),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2547 49),Z6978,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7677,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u20 Z976 20),Z5636,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2040,(R Z6562 u118 118),Z2040,Z2040⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7161 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4348,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),Z5832,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2236 u108 108),(R Z6734 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3093,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),Z4753,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z6068,Z1510,Z1510⟩,⟨(R Z2398 u102 102),Z6847,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3259 127),(R Z7533 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5135,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1847 100),Z6246,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2624 113),Z7012,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,(R Z7730 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z995 20),Z5694,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2115,(R Z6603 u104 104),Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R Z7187 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z376,Z4488,Z376,Z376⟩,⟨(R u90 Z1330 90),Z5849,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2317,(R Z6761 u82 82),Z2317,Z2317⟩,⟨(R u127 Z3152 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4812,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u90 Z1545 90),Z6112,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6893,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3292 127),(R Z7561 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5173,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),Z6283,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2695 u84 84),(R Z7042 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3618,(R Z7766 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3879,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5736,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2143,(R Z6643 u104 104),Z2143,Z2143⟩,⟨(R u90 Z3001 90),(R Z7224 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4552,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5869,Z1390,Z1390⟩,⟨Z2349,(R Z6797 u88 88),Z2349,Z2349⟩,⟨Z3199,(R (R Z7381 u104 104) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),Z4876,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1653 u88 88),Z6148,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2530 113),(R Z6930 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3335,Z7646,Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5452,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u38 Z1936 38),(R Z6378 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2765 38),(R (R Z7088 u88 88) u104 104),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3672,Z7816,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z5499,Z961,Z961⟩,⟨Z2016,Z6519,Z2016,Z2016⟩,⟨Z2870,Z7134,Z2870,Z2870⟩⟩,⟨⟨(R u86 Z281 86),Z4130,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1191,Z5820,Z1191,Z1191⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,⟨(R u127 Z3056 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,Z4684,Z492,Z492⟩,⟨Z1471,(R Z6023 u118 118),Z1471,Z1471⟩,⟨Z2377,Z6829,Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R (R Z7515 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z715,Z4900,Z715,Z715⟩,⟨Z1783,(R (R Z6206 u82 82) u104 104),Z1783,Z1783⟩,⟨(R u49 Z2551 49),Z6983,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,Z7688,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z980 20),Z5648,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2050,Z6567,Z2050,Z2050⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7172 u118 118),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),Z4358,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1271 90),Z5836,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2241,(R Z6741 u104 104),Z2241,Z2241⟩,⟨Z3112,(R (R Z7290 u82 82) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4764,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 Z1533 90),Z6080,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6863 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z7540 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z739 15),Z5143,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6254,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2635 113),(R Z7018 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,Z7745,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1045 u22 22),Z5707,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2122,Z6618,Z2122,Z2122⟩,⟨Z2961,(R (R Z7203 u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z390,Z4524,Z390,Z390⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5854,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2327,Z6767,Z2327,Z2327⟩,⟨(R u127 Z3163 127),Z7339,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4841,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6122,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6903 u82 82) u88 88),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3296 127),(R Z7565 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5177,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,Z6290,Z1923,Z1923⟩,⟨(R u49 Z2713 49),(R Z7050 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3633,Z7783,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z194,Z3915,Z194,Z194⟩,⟨Z1129,Z5740,Z1129,Z1129⟩,⟨(R u44 Z2147 44),(R Z6651 u104 104),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z3007 90),(R Z7228 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4634,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1399 20),Z5915,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2354,(R Z6802 u88 88),Z2354,Z2354⟩,⟨Z3215,(R (R Z7409 u88 88) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z688,Z4880,Z688,Z688⟩,⟨(R Z1657 u88 88),(R Z6162 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2534 113),(R Z6950 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,Z7651,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z794 79),Z5460,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1940 38),(R (R Z6396 u88 88) u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2808 63),(R Z7094 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3682,(R Z7822 u104 104),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),Z5507,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2027 u104 104),Z6539,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2878,(R Z7145 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R Z295 u102 102),Z4176,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u20 Z1201 20),Z5824,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2184 u108 108),Z6719,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4696,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1494,(R Z6035 u82 82),Z1494,Z1494⟩,⟨Z2384,Z6835,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z7521 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z719,Z5095,Z719,Z719⟩,⟨(R Z1789 u36 36),(R Z6219 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6994 u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3495,Z7697,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z984 20),Z5660,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2104,(R Z6576 u104 104),Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R Z7177 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z4366,Z349,Z349⟩,⟨(R u90 Z1315 90),Z5840,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2254 44),(R (R Z6750 u82 82) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3121 u108 108),(R Z7308 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4802,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6092,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6868 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7545 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z5147,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6262,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u20 Z2660 20),Z7024,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3591,(R Z7751 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),Z5728,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2133,(R Z6623 u118 118),Z2133,Z2133⟩,⟨Z2986,(R (R Z7207 u82 82) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4538,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1343,Z5858,Z1343,Z1343⟩,⟨Z2338,(R Z6772 u104 104),Z2338,Z2338⟩,⟨Z3175,(R Z7355 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4851,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6132,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6909 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3300 127),(R Z7615 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5183,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1928 38),(R Z6354 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2743 113),Z7057,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R Z7797 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,Z5744,Z1154,Z1154⟩,⟨(R u44 Z2151 44),Z6663,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3011 90),(R (R Z7236 u82 82) u118 118),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z466,Z4648,Z466,Z466⟩,⟨(R u90 Z1421 90),Z5959,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2358,(R Z6811 u104 104),Z2358,Z2358⟩,⟨Z3226,(R Z7498 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z693,Z4885,Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6168,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6955 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7664,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5481,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1944 38),Z6410,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2826 63),Z7114,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3690,(R Z7831 u104 104),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,(R Z7849 u118 118),(R u1 Z4 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5489,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1977,Z6455,Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z7121 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4028,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),Z5749,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2167,(R Z6695 u118 118),Z2167,Z2167⟩,⟨(R u63 Z3024 63),(R (R Z7241 u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4664,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5974 u88 88),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u38 Z2363 38),Z6821,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3234 63),(R Z7504 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,Z4890,Z702,Z702⟩,⟨Z1712,(R Z6194 u82 82),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6972,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R (R Z7671 u104 104) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),Z5626,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z2034 38),Z6548,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2883,(R (R Z7156 u104 104) u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z309 15),Z4338,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),Z5829,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2197 44),(R Z6729 u118 118),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3086,(R (R Z7272 u82 82) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z504 90),Z4720,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1500,Z6063,Z1500,Z1500⟩,⟨(R Z2395 u102 102),(R Z6841 u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3256 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z726 15),Z5125,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1800 100),(R Z6231 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2621 113),Z7006,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,Z7719,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z989 20),Z5691,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2110,Z6591,Z2110,Z2110⟩,⟨(R u113 Z2946 113),(R Z7184 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z372,Z4456,Z372,Z372⟩,⟨(R u90 Z1324 90),Z5846,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,(R Z6756 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z7314 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4809,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1542,Z6106,Z1542,Z1542⟩,⟨(R u44 Z2465 44),(R Z6887 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3273 63),(R (R Z7551 u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5170,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,Z6278,Z1911,Z1911⟩,⟨(R u100 Z2685 100),(R Z7036 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3615,Z7758,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3874,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u86 Z1110 86),Z5733,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2138 44),(R Z6639 u104 104),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u90 Z2995 90),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4546,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,Z5863,Z1375,Z1375⟩,⟨Z2345,(R Z6794 u88 88),Z2345,Z2345⟩,⟨Z3196,Z7374,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),Z4856,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R Z6143 u104 104),Z1629,Z1629⟩,⟨(R u113 Z2527 113),Z6922,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7640,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z787 79),Z5192,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1933 38),(R Z6371 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2756 38),(R Z7084 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3651,Z7812,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z925 20),Z5493,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2001,Z6479,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R Z7130 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z249,Z4040,Z249,Z249⟩,⟨(R u20 Z1188 20),Z5817,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2171,Z6707,Z2171,Z2171⟩,⟨(R u127 Z3049 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4678,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1452,(R Z6003 u104 104),Z1452,Z1452⟩,⟨Z2367,Z6826,Z2367,Z2367⟩,⟨(R u63 Z3241 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,Z4894,Z712,Z712⟩,⟨(R Z1763 u102 102),(R Z6200 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2548 49),Z6979,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,(R Z7683 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z977 20),Z5638,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u38 Z2044 38),(R Z6563 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7162,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4350,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),Z5833,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2237 u108 108),Z6736,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,(R (R Z7277 u82 82) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4756,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1516,Z6070,Z1516,Z1516⟩,⟨(R Z2399 u102 102),(R Z6856 u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3260 127),(R Z7536 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5136,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1848 100),Z6248,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2632 113),Z7013,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3540,Z7740,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z996 20),Z5696,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2116,(R Z6604 u104 104),Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z377,Z4492,Z377,Z377⟩,⟨(R u90 Z1333 90),Z5850,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2318,(R (R Z6762 u82 82) u118 118),Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R Z7319 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4827,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u86 Z1546 86),(R Z6114 u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6894 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5174,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1919 u102 102),(R Z6286 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,(R Z7043 u82 82),Z2700,Z2700⟩,⟨Z3619,Z7767,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3880,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5737,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2144,(R Z6644 u104 104),Z2144,Z2144⟩,⟨Z3003,(R (R Z7225 u82 82) u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z441 65),Z4624,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z5870,Z1392,Z1392⟩,⟨(R u38 Z2350 38),(R Z6798 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3200,Z7392,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4877,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1654 u88 88),Z6155,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2531 113),Z6943,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3341,Z7648,Z3341,Z3341⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5456,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 Z1937 38),(R Z6387 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2767 38),(R Z7091 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3675,(R Z7819 u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,Z5503,Z962,Z962⟩,⟨Z2019,Z6523,Z2019,Z2019⟩,⟨Z2871,(R Z7135 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u86 Z285 86),Z4148,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1192,Z5821,Z1192,Z1192⟩,⟨Z2181,(R Z6714 u82 82),Z2181,Z2181⟩,⟨(R u127 Z3057 127),(R Z7254 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4688,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1473,Z6027,Z1473,Z1473⟩,⟨Z2378,Z6831,Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R Z7518 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z716,Z4901,Z716,Z716⟩,⟨(R Z1786 u36 36),(R (R Z6207 u82 82) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2569 113),Z6986,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,Z7691,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z981 20),Z5656,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z2055 u36 36),Z6568,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z7174 u82 82) u88 88),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z4360,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1277,Z5837,Z1277,Z1277⟩,⟨(R u44 Z2243 44),Z6745,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3115,(R Z7291 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),Z4765,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),Z6087,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6865 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7542 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z5144,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6255,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2636 113),(R Z7019 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7746 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),Z5725,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,Z6619,Z2125,Z2125⟩,⟨Z2965,(R (R Z7204 u82 82) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z401 u104 104),Z4528,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5855,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2328,Z6768,Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z7340,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4845,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6127,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6905 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z760 15),Z5178,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1925 38),Z6292,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,Z7784,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3990,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1130,Z5741,Z1130,Z1130⟩,⟨(R u44 Z2148 44),(R Z6652 u104 104),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3008,(R Z7230 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z452 65),Z4636,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z5939,Z1401,Z1401⟩,⟨Z2355,(R Z6803 u88 88),Z2355,Z2355⟩,⟨Z3222,(R Z7491 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z689,Z4881,Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6163 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6951 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7656,Z3359,Z3359⟩⟩,⟨⟨Z811,Z5461,Z811,Z811⟩,⟨(R u38 Z1941 38),(R Z6398 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2811 63),Z7108,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3684,(R Z7827 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z5601,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2028 u104 104),Z6540,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2879,Z7149,Z2879,Z2879⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨Z1202,Z5825,Z1202,Z1202⟩,⟨(R Z2186 u108 108),Z6720,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3068,(R Z7262 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4710,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1495,Z6038,Z1495,Z1495⟩,⟨Z2386,Z6836,Z2386,Z2386⟩,⟨(R u127 Z3252 127),(R Z7523 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z720,Z5098,Z720,Z720⟩,⟨(R u100 Z1796 100),(R Z6223 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2594,Z6997,Z2594,Z2594⟩,⟨Z3496,Z7706,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z985 20),Z5661,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2105,Z6579,Z2105,Z2105⟩,⟨(R u49 Z2921 49),(R Z7178 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z4428,Z353,Z353⟩,⟨(R u90 Z1317 90),Z5841,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6751 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3122 u108 108),(R Z7309 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4805,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1538 90),(R Z6094 u118 118),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6878,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z5166,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6266 u104 104),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u20 Z2665 20),Z7031,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3595,(R (R Z7752 u104 104) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),Z5729,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2134,(R Z6624 u118 118),Z2134,Z2134⟩,⟨(R Z2988 u26 26),(R (R (R Z7208 u82 82) u88 88) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4540,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1345,Z5859,Z1345,Z1345⟩,⟨Z2339,Z6775,Z2339,Z2339⟩,⟨Z3177,Z7359,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z4852,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6136,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2522 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3316,(R Z7617 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z767 15),Z5186,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1929 38),(R Z6358 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2744 113),Z7058,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,(R Z7799 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5745,Z1167,Z1167⟩,⟨(R u44 Z2152 44),(R Z6667 u118 118),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3012,(R Z7237 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z477,Z4652,Z477,Z477⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5962 u82 82),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u38 Z2359 38),Z6815,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3227 u118 118),(R (R Z7499 u88 88) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z694,Z4886,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6170 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6956 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7665 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5483,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1945 38),Z6411,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2834 127),Z7115,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,(R (R Z7832 u104 104) u118 118),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R Z7852 u118 118),(R u1 Z5 1)⟩,⟨Z917,Z5490,Z917,Z917⟩,⟨Z1978,Z6456,Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z7124,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),Z5750,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2168,(R Z6696 u118 118),Z2168,Z2168⟩,⟨(R u63 Z3025 63),(R Z7242 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4668,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1433 90),Z5991,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2364,(R Z6822 u104 104),Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R (R Z7505 u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,Z4891,Z706,Z706⟩,⟨(R Z1736 u36 36),(R Z6195 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2545 49),Z6974,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z7672 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),Z5631,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2038,Z6555,Z2038,Z2038⟩,⟨Z2884,(R Z7157 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z320 15),Z4342,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),Z5830,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2229,(R Z6731 u82 82),Z2229,Z2229⟩,⟨(R u44 Z3087 44),(R (R Z7274 u82 82) u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u90 Z505 90),Z4724,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1503,Z6064,Z1503,Z1503⟩,⟨(R Z2396 u102 102),Z6845,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3257 127),(R Z7530 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5131,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R Z6238 u88 88),Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R Z7009 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,Z7722,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z990 20),Z5692,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2112,(R Z6595 u118 118),Z2112,Z2112⟩,⟨(R u113 Z2947 113),(R Z7185 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z374,Z4458,Z374,Z374⟩,⟨(R u90 Z1326 90),Z5847,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2300,(R (R Z6757 u82 82) u104 104),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z7316 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4810,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6108,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2478,Z6889,Z2478,Z2478⟩,⟨(R u63 Z3274 63),(R (R Z7555 u88 88) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5171,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,Z6280,Z1912,Z1912⟩,⟨(R u100 Z2687 100),(R Z7037 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3616,(R Z7764 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3875,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5734,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2139 44),(R Z6640 u104 104),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2997,(R (R Z7214 u82 82) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z4547,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5864,Z1388,Z1388⟩,⟨Z2347,(R Z6795 u88 88),Z2347,Z2347⟩,⟨Z3197,(R Z7375 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z4857,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1630,(R Z6144 u104 104),Z1630,Z1630⟩,⟨(R u113 Z2528 113),(R Z6925 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7644,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z788 79),Z5441,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1934 38),(R Z6372 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2761 38),(R Z7085 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3670,(R Z7813 u118 118),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z926 20),Z5495,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2002,Z6490,Z2002,Z2002⟩,⟨Z2859,Z7131,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z262 38),Z4044,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u20 Z1189 20),Z5818,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2172,(R Z6711 u118 118),Z2172,Z2172⟩,⟨(R u127 Z3050 127),(R Z7247 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4680,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1464,Z6007,Z1464,Z1464⟩,⟨(R u38 Z2368 38),(R Z6827 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3242 63),(R Z7511 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z713,Z4898,Z713,Z713⟩,⟨Z1765,(R Z6203 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R Z6980 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7685 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z978 20),Z5639,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u38 Z2045 38),(R Z6564 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z7169,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z4354,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),Z5834,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2238 u108 108),Z6737,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3106,(R Z7282 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4757,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z6075 u104 104),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2400 u102 102),Z6860,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3261 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),Z5140,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1854 100),Z6250,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2633 113),(R Z7014 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,(R Z7741 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,Z5704,Z1023,Z1023⟩,⟨Z2119,Z6608,Z2119,Z2119⟩,⟨(R u113 Z2956 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z378,Z4500,Z378,Z378⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5851,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2319,(R Z6763 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z7332,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4836,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6118,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2503 u108 108),Z6898,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3294 127),(R Z7563 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5175,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),(R Z6287 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R Z7768 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3881,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5738,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2145,(R (R Z6647 u104 104) u118 118),Z2145,Z2145⟩,⟨(R u90 Z3004 90),(R Z7226 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4628,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5872,Z1393,Z1393⟩,⟨Z2351,(R (R Z6799 u88 88) u104 104),Z2351,Z2351⟩,⟨Z3201,(R Z7395 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4878,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,Z6156,Z1655,Z1655⟩,⟨(R u113 Z2532 113),(R Z6947 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,Z7649,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z792 79),Z5457,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1938 38),(R Z6390 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2775 u22 22),(R Z7092 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3677,(R Z7820 u104 104),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z5504,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u104 104),Z6535,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2872,Z7136,Z2872,Z2872⟩⟩,⟨⟨(R u86 Z287 86),Z4164,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u20 Z1199 20),Z5822,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2182,Z6715,Z2182,Z2182⟩,⟨(R u127 Z3061 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4692,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1478,Z6031,Z1478,Z1478⟩,⟨Z2380,(R Z6832 u104 104),Z2380,Z2380⟩,⟨(R u127 Z3249 127),(R Z7519 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z717,Z4902,Z717,Z717⟩,⟨(R Z1787 u36 36),(R (R Z6208 u82 82) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2570 113),Z6989,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,Z7693,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3797,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z982 20),Z5658,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2083,Z6571,Z2083,Z2083⟩,⟨Z2912,(R Z7175 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z4362,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z5838,Z1280,Z1280⟩,⟨(R u44 Z2245 44),Z6747,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3118 u108 108),(R (R Z7292 u82 82) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4767,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),Z6088,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6866 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7543 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5145,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6256,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2645,(R (R Z7020 u104 104) u118 118),Z2645,Z2645⟩,⟨Z3577,(R Z7748 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),Z5726,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2130,Z6620,Z2130,Z2130⟩,⟨Z2976,(R (R Z7205 u82 82) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4532,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5856,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2329,Z6769,Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z7349,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4846,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6130,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6906 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),Z7596,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z761 15),Z5179,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1926 38),Z6310,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2738 113),(R Z7052 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R Z7792 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3992,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1133,Z5742,Z1133,Z1133⟩,⟨(R u44 Z2149 44),Z6659,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z3009 90),(R (R Z7231 u82 82) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z455,Z4638,Z455,Z455⟩,⟨(R u20 Z1403 20),(R Z5947 u118 118),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u38 Z2356 38),(R (R Z6804 u88 88) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3224 u118 118),(R (R Z7494 u88 88) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z690,Z4882,Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6164 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R Z7660 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5462,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1942 38),(R Z6399 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2814 63),Z7110,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R (R Z7828 u104 104) u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z5604,Z969,Z969⟩,⟨Z2029,(R Z6543 u104 104),Z2029,Z2029⟩,⟨Z2880,(R Z7152 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z302 15),Z4322,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1235,Z5826,Z1235,Z1235⟩,⟨(R Z2188 u108 108),Z6723,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3071,(R (R Z7265 u82 82) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z500 76),Z4712,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1496,Z6040,Z1496,Z1496⟩,⟨Z2387,(R Z6837 u118 118),Z2387,Z2387⟩,⟨(R u127 Z3253 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z721,Z5099,Z721,Z721⟩,⟨(R u100 Z1797 100),(R (R Z6226 u82 82) u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2597 49),Z6998,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3510,Z7708,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z986 20),Z5683,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2107,Z6580,Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R Z7179 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z365,Z4444,Z365,Z365⟩,⟨(R u90 Z1318 90),Z5842,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z6752 u82 82),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R Z3123 u108 108),(R Z7310 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z593 76),Z4806,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 Z1539 90),(R Z6095 u118 118),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6881 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7548 u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5167,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z6268 u104 104),Z1871,Z1871⟩,⟨(R Z2668 u36 36),(R Z7032 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3596,(R Z7753 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),Z5730,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,Z6628,Z2135,Z2135⟩,⟨(R Z2989 u26 26),(R (R Z7209 u82 82) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z406,Z4542,Z406,Z406⟩,⟨Z1364,Z5860,Z1364,Z1364⟩,⟨Z2342,Z6776,Z2342,Z2342⟩,⟨Z3182,(R Z7360 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4853,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6914 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7631,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z768 15),Z5187,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1930 38),(R Z6362 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2745 113),(R Z7061 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,(R Z7800 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,Z5746,Z1168,Z1168⟩,⟨Z2154,Z6670,Z2154,Z2154⟩,⟨Z3018,(R Z7238 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4656,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1424 90),(R Z5963 u82 82),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2360,Z6817,Z2360,Z2360⟩,⟨(R Z3228 u118 118),(R Z7500 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z695,Z4887,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6172 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R (R Z6957 u88 88) u118 118),Z2541,Z2541⟩,⟨Z3399,Z7666,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5484,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1946 38),Z6412,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2837 127),(R Z7116 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,Z7839,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z922 20),Z5491,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1989,Z6460,Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z7125,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,Z5751,Z1181,Z1181⟩,⟨Z2169,(R Z6703 u118 118),Z2169,Z2169⟩,⟨(R u63 Z3037 63),(R Z7244 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4672,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5996,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u38 Z2365 38),Z6823,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3238 63),(R Z7508 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z707,Z4892,Z707,Z707⟩,⟨(R u100 Z1752 100),(R Z6196 u82 82),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2546 49),(R Z6975 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7674,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z975 20),Z5635,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2039,Z6559,Z2039,Z2039⟩,⟨Z2885,Z7159,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z328 79),Z4344,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),Z5831,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2230,Z6732,Z2230,Z2230⟩,⟨(R u44 Z3091 44),(R (R Z7275 u82 82) u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z512,Z4728,Z512,Z512⟩,⟨Z1504,Z6067,Z1504,Z1504⟩,⟨Z2397,(R Z6846 u118 118),Z2397,Z2397⟩,⟨(R u127 Z3258 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5134,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z6242,Z1817,Z1817⟩,⟨(R u113 Z2623 113),Z7010,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,(R Z7728 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z992 20),Z5693,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2113,Z6600,Z2113,Z2113⟩,⟨(R u113 Z2952 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z375,Z4472,Z375,Z375⟩,⟨(R u90 Z1327 90),Z5848,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2316,(R Z6760 u82 82),Z2316,Z2316⟩,⟨(R u127 Z3151 127),(R Z7317 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4811,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6110,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2496,Z6890,Z2496,Z2496⟩,⟨(R u127 Z3291 127),(R Z7556 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5172,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1917,Z6282,Z1917,Z1917⟩,⟨(R u100 Z2690 100),(R (R Z7039 u82 82) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3617,Z7765,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3878,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5735,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 Z2140 44),(R Z6642 u104 104),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u90 Z2998 90),(R (R Z7220 u82 82) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4548,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z5865,Z1389,Z1389⟩,⟨Z2348,(R Z6796 u88 88),Z2348,Z2348⟩,⟨Z3198,(R Z7380 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4858,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1631,Z6147,Z1631,Z1631⟩,⟨(R u113 Z2529 113),Z6929,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R Z7645 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5443,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1935 38),(R (R Z6374 u88 88) u104 104),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2764,(R Z7087 u88 88),Z2764,Z2764⟩,⟨Z3671,(R Z7815 u118 118),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z5496,Z960,Z960⟩,⟨Z2015,Z6495,Z2015,Z2015⟩,⟨Z2860,Z7133,Z2860,Z2860⟩⟩,⟨⟨(R u86 Z276 86),Z4048,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1190,Z5819,Z1190,Z1190⟩,⟨Z2179,(R Z6712 u118 118),Z2179,Z2179⟩,⟨(R u127 Z3051 127),(R Z7249 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4682,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1470,Z6015,Z1470,Z1470⟩,⟨Z2375,Z6828,Z2375,Z2375⟩,⟨(R u63 Z3244 63),(R Z7512 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z714,Z4899,Z714,Z714⟩,⟨Z1782,(R Z6204 u82 82),Z1782,Z1782⟩,⟨(R u49 Z2550 49),Z6981,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,(R Z7687 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z979 20),Z5643,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u38 Z2046 38),Z6566,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z7171,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4356,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),Z5835,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2240 u108 108),Z6738,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3108,(R Z7287 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4762,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 Z1532 90),(R Z6076 u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2401,(R Z6861 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z737 15),Z5141,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1860 100),Z6251,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2634 113),Z7015,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,Z7744,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1044 u22 22),Z5706,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2121,Z6616,Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z379,Z4522,Z379,Z379⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5853,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2326,(R Z6765 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R Z7336 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4838,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6120,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6901 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3295 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5176,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1922 u102 102),(R Z6288 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),(R Z7047 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z7779 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3882,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5739,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2146,(R (R Z6648 u104 104) u118 118),Z2146,Z2146⟩,⟨(R u90 Z3006 90),(R Z7227 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4630,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R Z5899 u88 88),Z1394,Z1394⟩,⟨Z2352,(R Z6800 u88 88),Z2352,Z2352⟩,⟨Z3209,(R Z7403 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z671,Z4879,Z671,Z671⟩,⟨(R Z1656 u88 88),Z6159,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2533 113),(R Z6949 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7650 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z793 79),Z5458,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1939 38),(R (R Z6395 u88 88) u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2806,(R (R Z7093 u88 88) u118 118),Z2806,Z2806⟩,⟨Z3680,(R (R Z7821 u104 104) u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z965 u84 84),Z5506,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2025 u104 104),Z6536,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2875,Z7142,Z2875,Z2875⟩⟩,⟨⟨(R u86 Z290 86),Z4168,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u20 Z1200 20),Z5823,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2183 u108 108),(R Z6717 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7256 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4694,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1490,Z6032,Z1490,Z1490⟩,⟨Z2381,Z6833,Z2381,Z2381⟩,⟨(R u127 Z3250 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z718,Z5091,Z718,Z718⟩,⟨(R Z1788 u36 36),(R Z6211 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2575 113),Z6993,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z7694,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z983 20),Z5659,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2084,(R Z6575 u104 104),Z2084,Z2084⟩,⟨(R u49 Z2914 49),(R Z7176 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4364,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,Z5839,Z1287,Z1287⟩,⟨(R u44 Z2248 44),(R Z6748 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3120 u108 108),(R Z7307 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4801,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,Z6091,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6867 u104 104) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5146,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6260,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2647,(R Z7021 u104 104),Z2647,Z2647⟩,⟨Z3589,(R Z7750 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),Z5727,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2131,(R Z6622 u118 118),Z2131,Z2131⟩,⟨Z2977,(R (R Z7206 u82 82) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4536,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1341,Z5857,Z1341,Z1341⟩,⟨Z2330,Z6771,Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z7350,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4848,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6131,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6907 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3299 127),(R Z7614 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5180,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1927 38),Z6312,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2739 113),(R Z7054 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7795,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4000,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,Z5743,Z1153,Z1153⟩,⟨(R u44 Z2150 44),Z6660,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3010 90),(R Z7235 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z459,Z4640,Z459,Z459⟩,⟨(R u20 Z1412 20),Z5955,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u38 Z2357 38),(R Z6805 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3225 u118 118),(R Z7497 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z692,Z4883,Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6166,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6953 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,Z7663,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5463,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1943 38),Z6402,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2815 63),(R Z7111 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3689,(R (R Z7830 u104 104) u118 118),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z971 20),Z5605,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u38 Z2032 38),(R Z6544 u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2881,(R Z7154 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z305 15),Z4326,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1247,Z5827,Z1247,Z1247⟩,⟨Z2189,(R Z6724 u104 104),Z2189,Z2189⟩,⟨(R u44 Z3083 44),(R Z7269 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4714,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1497,Z6059,Z1497,Z1497⟩,⟨Z2390,Z6838,Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R Z7527 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z722,Z5100,Z722,Z722⟩,⟨(R u100 Z1798 100),(R (R Z6227 u82 82) u118 118),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2598 49),(R Z6999 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3514,(R Z7714 u104 104),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z987 20),Z5686,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2108,Z6587,Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z7180 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,Z4448,Z366,Z366⟩,⟨(R u90 Z1320 90),Z5843,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z6753 u82 82),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3124,(R Z7311 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z594 76),Z4807,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u86 Z1540 86),(R Z6096 u118 118),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6882,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z7549 u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5168,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),Z6270,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2679 100),(R Z7034 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3613,Z7755,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u86 Z1059 86),Z5731,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2136,(R Z6631 u104 104),Z2136,Z2136⟩,⟨(R Z2990 u26 26),(R (R Z7211 u82 82) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4544,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,Z5861,Z1366,Z1366⟩,⟨Z2343,(R Z6777 u118 118),Z2343,Z2343⟩,⟨Z3194,Z7361,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z4854,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1627,Z6139,Z1627,Z1627⟩,⟨(R u113 Z2525 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z7632 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5189,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1931 38),(R Z6363 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2750 u118 118),Z7065,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3647,(R (R Z7801 u104 104) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4018,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),Z5747,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z6672,Z2155,Z2155⟩,⟨(R u63 Z3019 63),(R Z7239 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4658,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1426 76),Z5966,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2361,Z6818,Z2361,Z2361⟩,⟨(R Z3229 u118 118),(R Z7501 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z696,Z4888,Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6177 u82 82) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6958 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R Z7669 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5487,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1948 38),Z6416,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2840 127),Z7118,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,(R Z7840 u118 118),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28017 ok28017)
