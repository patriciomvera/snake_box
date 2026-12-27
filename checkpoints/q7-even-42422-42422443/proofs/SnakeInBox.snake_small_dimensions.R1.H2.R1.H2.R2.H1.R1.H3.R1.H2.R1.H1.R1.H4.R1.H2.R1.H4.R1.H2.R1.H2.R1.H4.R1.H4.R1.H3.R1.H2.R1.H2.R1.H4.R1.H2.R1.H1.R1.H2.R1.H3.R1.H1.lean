import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s38165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 846753699786588172) (lf 57349)) (node (lf 6510092321) (lf 981870486713761808) (lf 1062957271447273528) (lf 6510092321)) (node (lf 1630279) (lf 8855419045659984740416) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1098976173398679602) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740061028098951421958) (lf 3195235) (lf 972875385979420692) (lf 9740061028098951421958)) (node (lf 92919873962120) (lf 6420169582758764707864) (lf 990899676335702084) (lf 92919873962120)) (node (lf 131405532717255) (lf 122604673957896) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 945864779774967878) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946329107) (lf 131948911812624) (lf 8707628904894762926116) (lf 1946329107)) (node (lf 7583834129) (lf 9150404801462079504412) (lf 7583834129) (lf 7583834129)) (node (lf 123709622509721) (lf 1004393986301149204) (lf 123709622509721) (lf 123709622509721)) (node (lf 68726792364093) (lf 134154915053663) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 927848738104918074) (lf 118758396526630) (lf 15944730714125)) (node (lf 67624059232307) (lf 9150422825756193669166) (lf 67624059232307) (lf 67624059232307)) (node (lf 1153045214564942040) (lf 105014367158308) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952513) (lf 846751503716155400) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597575) (lf 3547567) (lf 972880883000770572) (lf 1597575)) (node (lf 1351717) (lf 837765192095219728) (lf 120960775323704) (lf 1351717)) (node (lf 14564237449) (lf 9298140911126400680014) (lf 14564237449) (lf 14564237449)) (node (lf 139104396091621) (lf 14966128696) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3342709) (lf 7305793440084505690132) (lf 11476770955)) (node (lf 499755) (lf 7600842268271616311320) (lf 9002920943954426413126) (lf 499755)) (node (lf 1513271053890756624) (lf 860268902083624972) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16712130791) (lf 945866978798223434) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 1080953530968047640) (lf 8117414159328276348964) (lf 5838659603)) (node (lf 133602945163411) (lf 8043744272225569259548) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 122605479264276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 1099008064269221996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914654638229) (lf 1135012670153392192) (lf 1062942977796014122) (lf 103914654638229)) (node (lf 68723839311931) (lf 9150593962542034059310) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 1004410480183771174) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 8707854069482969071624) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 76972793921548) (lf 4630683653)) (node (lf 100617059360903) (lf 1135007169977434128) (lf 9002893916859104002108) (lf 100617059360903)) (node (lf 13893197963) (lf 9298239996915272777818) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 105015977771068) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3359103) (lf 81370840432660) (lf 5301739535)) (node (lf 7315365925) (lf 9150449835259330035736) (lf 1098997069891141706) (lf 7315365925)) (node (lf 6241804357) (lf 882810539720867852) (lf 6241804357) (lf 6241804357)) (node (lf 13872528070710259417144) (lf 14967046224) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345598996) (lf 1135014318951071772) (lf 90166933454884) (lf 10330428900450345598996)) (node (lf 134152365310100) (lf 9297942731852075089960) (lf 134152365310100) (lf 134152365310100)) (node (lf 8389402717) (lf 860280998322323492) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 6051198663690790535176) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 1135024766928781398) (lf 9002902914162754109482) (lf 270359)) (node (lf 139101174472861) (lf 8043744286519220420662) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693605) (lf 846770192662364202) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 6125057699778824273932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 6936714443421567451156) (lf 2617319431)) (node (lf 31338833174537) (lf 1117005965339246608) (lf 9003002003250161090620) (lf 31338833174537)) (node (lf 15906611341) (lf 860280996443275272) (lf 15906611341) (lf 15906611341)) (node (lf 1990771) (lf 118760409915460) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 107212852920336) (lf 747687701855387684) (lf 3422724115)) (node (lf 532527) (lf 9298239960631389061144) (lf 1098997070428012626) (lf 532527)) (node (lf 12617996332616565440534) (lf 122610043158540) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114248065300118170422165562) (lf 1062964968028889170) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1269787) (lf 963877534318641198) (lf 846767993437749286) (lf 1269787)) (node (lf 35737953558553) (lf 8043744278822639026216) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 1004411579561197604) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 6936741458422261956616) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 783709901133381648) (lf 1098997068280528946) (lf 1237135)) (node (lf 1153027620231151776) (lf 8265123232001670463546) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 122606955855914) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 972868788372684812) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548869) (lf 3309881) (lf 76971183112204) (lf 548869)) (node (lf 12953329817) (lf 1134992876326060048) (lf 118760812396600) (lf 12953329817)) (node (lf 12027664488512300269574) (lf 9298167925027583557696) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726059) (lf 107764957872184) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520455) (lf 3178857) (lf 945837291111645204) (lf 11342520455)) (node (lf 1400875) (lf 8043483061248158040088) (lf 972892981386952772) (lf 1400875)) (node (lf 1071978770998051014) (lf 122610043125768) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028069) (lf 990900776048754758) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657363) (lf 136352529055760) (lf 882795691481956388) (lf 86321931657363)) (node (lf 11289920815357227327522) (lf 9150422815860589019164) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16711950553) (lf 1004400583371014164) (lf 16711950553) (lf 16711950553)) (node (lf 114852675792889672121417788) (lf 122610311299164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 1080966176089964602) (lf 118758396723238) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 8855301942174068244526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564909216) (lf 1062939679261450276) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 7748515291257270468616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3293509) (lf 9002857861673805905932) (lf 1335443)) (node (lf 1026913085091496068) (lf 1008901980485435408) (lf 1062970465587003448) (lf 1026913085091496068)) (node (lf 14497120392) (lf 9150666037728258162766) (lf 14497120392) (lf 14497120392)) (node (lf 1135039063399416036) (lf 134153237332024) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3449251) (lf 972885281584218132) (lf 11476885643)) (node (lf 2885984269) (lf 9297942723055982067736) (lf 8117513257211776352326) (lf 2885984269)) (node (lf 7718199315) (lf 738667311078342668) (lf 7718199315) (lf 7718199315)) (node (lf 16577880247) (lf 990902975072010314) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 783715955829489692) (lf 7748515306650433257508) (lf 10268893319)) (node (lf 12685041813) (lf 9298140883638609985564) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029675210) (lf 122610043224084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 6051162634893771505672) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719763613) (lf 1008919577168183374) (lf 7748479281151949111338) (lf 121508719763613)) (node (lf 4362575901) (lf 9298276001523035996206) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 105014501179430) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 6272559594774731063308) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 9002956940865608237068) (lf 11074084997)) (node (lf 8486322024707362447522) (lf 1116994970222805008) (lf 8707773033276978577468) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 122605479125012) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 1062972120223285308) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3473791) (lf 8117513229723985657876) (lf 13892706443)) (node (lf 1433647) (lf 8265069170114444247064) (lf 990907372917112912) (lf 1433647)) (node (lf 5570600981) (lf 891789698409218060) (lf 5570600981) (lf 5570600981)) (node (lf 140754200477940) (lf 129755190755408) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 119307280507029) (lf 864783498371137576) (lf 8117513238520078680100) (lf 119307280507029)) (node (lf 31339772796951) (lf 8043618178033072422952) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438441861148) (lf 1004400584444756004) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056431) (lf 7748299118475156291592) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 1135026965952036954) (lf 1062968270724628522) (lf 188431)) (node (lf 516155) (lf 9150666024534118629430) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 882798991828877354) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 7231862344203410636812) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 972867689397911572) (lf 10134560903)) (node (lf 2751766537) (lf 1080981565829988368) (lf 891820483728162884) (lf 2751766537)) (node (lf 129757137682572) (lf 860290892048072712) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577896691) (lf 107764958167108) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 107214597963792) (lf 747687705076613156) (lf 10403094675)) (node (lf 4362461201) (lf 8855193845887406506012) (lf 120960775422044) (lf 4362461201)) (node (lf 135804250415315) (lf 76972794044428) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 1098993765584724050) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127827) (lf 1116999921649516590) (lf 91266444886054) (lf 6107127827)) (node (lf 66524279136281) (lf 9150666016837537234984) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 105014366961700) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 9002776794681489833992) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 927825091356721168) (lf 909830483788398648) (lf 1826959)) (node (lf 565315) (lf 9150666026733141884986) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 105015306289202) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 765688906225369100) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 76972793724940) (lf 77978150488493595035746308)) (node (lf 303139) (lf 864783491727163408) (lf 14496170040) (lf 303139)) (node (lf 15503843527) (lf 8043744299713359953998) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 14965932088) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342651529) (lf 3342697) (lf 1098959680723943444) (lf 11342651529)) (node (lf 129204361715851) (lf 9297861658262689251352) (lf 990910678431400004) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 74773770788872) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863588) (lf 122608834904134) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537345173) (lf 878301993096364056) (lf 90166933258276) (lf 10537345173)) (node (lf 12550856883) (lf 8855301932278463594524) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867454570648) (lf 1004406080929234964) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 141304224719085) (lf 1098999268176199772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 927848738507571264) (lf 846770192461004842) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 8855364992568851546158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1099000915631702052) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 118756383260680) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3227975) (lf 891789697402585100) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 837769590141796368) (lf 7305793462074738245692) (lf 88859811120685952419553314)) (node (lf 58829174300683) (lf 9150566962934502342742) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960495) (lf 1004410481660166204) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 3219847) (lf 9002893894868871446548) (lf 1155085)) (node (lf 7315218445) (lf 9150404799263056248856) (lf 9003002008747719229510) (lf 7315218445)) (node (lf 120410953375891) (lf 860280996711710732) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 122609103339594) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 8707745998485074772004) (lf 14429642899)) (node (lf 16443138197) (lf 9150666010240467468316) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 81370840555540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 6936606350433440595976) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 1080977173353726030) (lf 8707709972986590625834) (lf 121508719730829)) (node (lf 12953559227) (lf 9297996782744185028662) (lf 12953559227) (lf 12953559227)) (node (lf 8929278100447367282850) (lf 118758396649510) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 1098997065730392076) (lf 13221601413)) (node (lf 1384489) (lf 1008911876090232848) (lf 1098981670956695612) (lf 1384489)) (node (lf 15906463941) (lf 630578720997998600) (lf 15906463941) (lf 15906463941)) (node (lf 7584161873) (lf 891820484734795844) (lf 7584161873) (lf 7584161873))) (node (node (lf 927837190347636870) (lf 107213658325027) (lf 118757188763668) (lf 927837190347636870)) (node (lf 131403384971431) (lf 8265105198911463276568) (lf 129756868477008) (lf 131403384971431)) (node (lf 7852498965) (lf 1004413776973873164) (lf 7852498965) (lf 7852498965)) (node (lf 2056315) (lf 118761349439570) (lf 2056315) (lf 2056315))) (node (node (lf 119307280490633) (lf 1080956280485314600) (lf 1098997067341004836) (lf 119307280490633)) (node (lf 93696104730988573316399126) (lf 8043645199630836695080) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353243) (lf 860290893927120932) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 738665109437841416) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 1117015865977405536) (lf 9003001993354556440618) (lf 1319063)) (node (lf 1564859) (lf 8265006138411358617658) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 909832139498405930) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 7748371178268217606156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 765693304271880212) (lf 13355835527)) (node (lf 57727112224777) (lf 1117012562409111568) (lf 9002902928456405270596) (lf 57727112224777)) (node (lf 44535523139655) (lf 1004410478170505224) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 1062957271447494724) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 105557613084688) (lf 7231889378995314442276) (lf 14161207443)) (node (lf 335889) (lf 7084333436405832597532) (lf 1099008065946943596) (lf 335889)) (node (lf 135804116066455) (lf 1062972117002059788) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 122610312216668) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 7453331373773036159014) (lf 12550643867)) (node (lf 66524279021593) (lf 8264961095818015064110) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 1004418176631062564) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 118756383064072) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830097) (lf 1116976278524854288) (lf 103361072824376) (lf 2214830097)) (node (lf 1614019) (lf 8043708263219759530048) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 1004418177570586674) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 765688907835981836) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 7305757406889440149516) (lf 1335429)) (node (lf 1351843) (lf 1080956277062172688) (lf 134148203872312) (lf 1351843)) (node (lf 8486466157489704943750) (lf 9298122896727891165262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 14967046200) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3285391) (lf 972880883537641492) (lf 5033271307)) (node (lf 1053937981793255562) (lf 9150341748868272947224) (lf 9003002007648207601732) (lf 1053937981793255562)) (node (lf 62128917192721) (lf 1062972116733624328) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 1098987168514752575) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 963859940656201752) (lf 7453331372673524531236) (lf 1237015)) (node (lf 16308986035) (lf 8043708243428550230044) (lf 16308986035) (lf 16308986035)) (node (lf 50033349713947) (lf 891794096455729172) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527069) (lf 129757338239080) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386186389) (lf 1008913531800387648) (lf 93463857528874) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 8855401021365870575662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 105014500982822) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1098953083654373384) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 972888579582279692) (lf 1409392645)) (node (lf 96218610196615) (lf 981884780365135888) (lf 972885284268572732) (lf 96218610196615)) (node (lf 12175328519691862294538) (lf 9298167937122211463254) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 945860937725395004) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 3416479) (lf 9002920916466635718676) (lf 10537246853)) (node (lf 499725) (lf 9150422813661565763608) (lf 972892981789605962) (lf 499725)) (node (lf 981902380672499858) (lf 105012756152332) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 1098989367538040895) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7896026202252887867526) (lf 1008913529384468508) (lf 972888581192892452) (lf 7896026202252887867526)) (node (lf 16443023509) (lf 6862972514117985091624) (lf 16443023509) (lf 16443023509)) (node (lf 53332555816989) (lf 1098959680724262932) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 8117197971152999383048) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 1008923975214694486) (lf 8707746001783609655338) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 7896134305132256542774) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 1062954526560845862) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 8117234002149041668108) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 1062926485121990668) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 963883575726948368) (lf 1062968271932588092) (lf 57727112241189)) (node (lf 15906463885) (lf 860277697908342792) (lf 15906463885) (lf 15906463885)) (node (lf 16175186156) (lf 107764957970500) (lf 16175186156) (lf 16175186156))) (node (node (lf 5435957261) (lf 117660831105059) (lf 8707854076080038838292) (lf 5435957261)) (node (lf 1071961176664260750) (lf 9298140881439586730008) (lf 1099008059235991632) (lf 1071961176664260750)) (node (lf 1531287651155066900) (lf 945832893937762316) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 8389615675) (lf 1004423677276291154) (lf 8389615675) (lf 8389615675))) (node (node (lf 972865490711134356) (lf 878304193596047406) (lf 6936741474914936373286) (lf 972865490711134356)) (node (lf 1107989974220161174) (lf 9298023796645367906344) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 882795693293994020) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 8707601867903835865096) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 1135039060579942512) (lf 972885283597484082) (lf 1269911)) (node (lf 4362575929) (lf 8265069188806141919290) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 118758665084970) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 9002749775282748817420) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 8117333085738890510356) (lf 13745036271623)) (node (lf 57728185999369) (lf 1135030259721961488) (lf 8117477227315245695044) (lf 57728185999369)) (node (lf 61028197556295) (lf 909832137216704520) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 1099000917779185732) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 117660831105040) (lf 7748398213060121411620) (lf 7748434236364146507923)) (node (lf 925713) (lf 9150368772665060474908) (lf 925713) (lf 925713)) (node (lf 9076798002144061472918) (lf 860277698713649172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732019261) (lf 129756869156972) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 8117414160427787976742) (lf 12550627467)) (node (lf 11511308769138242289688) (lf 7084387489496965791790) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12987084341976450695200) (lf 122610043355172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 846751502105542664) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346521) (lf 819740897712504848) (lf 107757508788280) (lf 4362346521)) (node (lf 1613893) (lf 8043744292016778559552) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028456) (lf 105015306682418) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326259) (lf 8707628891700623392780) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 882782497342423052) (lf 90117)) (node (lf 10805813401) (lf 1008892084880637968) (lf 1098986069003108408) (lf 10805813401)) (node (lf 56630687948871) (lf 9298140903429819285568) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 1099000916571226162) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740061028098951421956) (lf 3228003) (lf 846758097833099284) (lf 9740061028098951421956)) (node (lf 92919873962120) (lf 6715317487938654404632) (lf 107759119499332) (lf 92919873962120)) (node (lf 113813078204559) (lf 945860934235734024) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 1004418178912763974) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946361877) (lf 131952334995472) (lf 9002776810074652622884) (lf 1946361877)) (node (lf 11216124835161132302352) (lf 8043618171436002656284) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 16711885015) (lf 860280997248581652) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 134155385634932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 963877535123947578) (lf 91266445082662) (lf 51129237069837)) (node (lf 67623924949019) (lf 7600923345159537033262) (lf 67623924949019) (lf 67623924949019)) (node (lf 1013431976714764448) (lf 90166933577764) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248821441) (lf 8707709954294892953608) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3178821) (lf 8117414146134136815628) (lf 1204363)) (node (lf 10773348921001831055364) (lf 864786790262095888) (lf 14496366648) (lf 10773348921001831055364)) (node (lf 14497136836) (lf 8855446074954330406990) (lf 14497136836) (lf 14497136836)) (node (lf 16175177957) (lf 129755190755384) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 3252619) (lf 7453367392674450538516) (lf 13624254603)) (node (lf 352269) (lf 8264925054926368129048) (lf 945864778902536262) (lf 352269)) (node (lf 1728595) (lf 666609717040283660) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1004418179181199434) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659591) (lf 1080971123154092056) (lf 846766896878944292) (lf 5838659591)) (node (lf 133603213598867) (lf 8265105201110486532124) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 1004418175557320724) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 1099008059235991647) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506840682645) (lf 1135014321366990912) (lf 1098971775351849002) (lf 121506840682645)) (node (lf 4094124061) (lf 9298167915131978907694) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 891817740720455718) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 9003001974662858768392) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 1062926485121794060) (lf 4630814725)) (node (lf 127005875364007) (lf 864793387331960848) (lf 891816087292264508) (lf 127005875364007)) (node (lf 15772377291) (lf 9150666047623862812768) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 122608163815484) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239499) (lf 3383707) (lf 1062930883168305172) (lf 3154239499)) (node (lf 7315169293) (lf 9298023787849274884120) (lf 9003002010946742485066) (lf 7315169293)) (node (lf 7852499027) (lf 882782499154460684) (lf 7852499027) (lf 7852499027)) (node (lf 136905775554777) (lf 122610311200848) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10330428900450345598984) (lf 783718705078321192) (lf 1062939679261327396) (lf 10330428900450345598984)) (node (lf 134153036398740) (lf 7084369471799921393704) (lf 134153036398740) (lf 134153036398740)) (node (lf 6510321693) (lf 765702102982148132) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 6936642379230459625480) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 1008926176385433690) (lf 1062942977796210730) (lf 778273)) (node (lf 16980091037) (lf 8855401025763917086774) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 846770194809847850) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 6272631652368769122316) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 7231862348601457147924) (lf 4764803079)) (node (lf 57728185999399) (lf 1135020364117164048) (lf 1062952873401057340) (lf 57728185999399)) (node (lf 129757137682628) (lf 1004400582565707784) (lf 129757137682628) (lf 129757137682628)) (node (lf 7852679251) (lf 122610043617348) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 92369915805712) (lf 6936723459416915230756) (lf 5570207763)) (node (lf 385041) (lf 6420223628153316507676) (lf 990907373722501202) (lf 385041)) (node (lf 12618104422856248672278) (lf 990868890211549196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 1062972121699680338) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 981891932828155950) (lf 882796790993584166) (lf 1946378251)) (node (lf 66524816023607) (lf 8265123222106065813544) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 909832139095752740) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 8117333079141820743688) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 819738698689216528) (lf 9003001997752602951730) (lf 1564823)) (node (lf 1153027620231151776) (lf 8855419042361449857082) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 1062954526829281322) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 747674510937079820) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 90119) (lf 3326265) (lf 945832893065134092) (lf 90119)) (node (lf 15100813465) (lf 783718697226534928) (lf 1062960569982206008) (lf 15100813465)) (node (lf 12027736546106338197510) (lf 9150666030031676768320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 122608700391480) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001325701) (lf 3211625) (lf 118757188370452) (lf 92919001325701)) (node (lf 3959808043) (lf 8264843990133075312664) (lf 8117513256112264724548) (lf 3959808043)) (node (lf 999912930287337614) (lf 990866691188293640) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582645) (lf 1004423676470984774) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876947) (lf 138551552344080) (lf 891802890870915108) (lf 10268876947)) (node (lf 11289920813158002606098) (lf 7600923335263932383260) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272217) (lf 105013293023252) (lf 15101272217) (lf 15101272217)) (node (lf 114852565098911132447113276) (lf 1062970471157170268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 1080971125435793466) (lf 1062968270456193062) (lf 51131384569869)) (node (lf 103916399648939) (lf 9150449847353957941294) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 1062972118612672548) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 8707745983091911983112) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3342661) (lf 882782498147827724) (lf 1597587)) (node (lf 1368103) (lf 1080959575597105168) (lf 1098999263142838328) (lf 1368103)) (node (lf 1663051) (lf 9298239990318203011150) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 134148203995192) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3506553) (lf 8117450179329202356244) (lf 13624369291)) (node (lf 7315218469) (lf 6863008534118911098904) (lf 9002956972751445442630) (lf 7315218469)) (node (lf 63228026183699) (lf 1004392886252634124) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 1004423676739420234) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 878297595318222876) (lf 972885282657959972) (lf 12282175639)) (node (lf 16443220147) (lf 8855446047466539712540) (lf 16443220147) (lf 16443220147)) (node (lf 8191345281055680184474) (lf 990873288258060308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872510601273245884) (lf 6272523563778688778248) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 1008919579315667022) (lf 972880885014036522) (lf 103914386137229)) (node (lf 8389140541) (lf 7084387493895012302902) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 122606687223846) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 666609714423037964) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 990910674673303564) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 927847081589604368) (lf 9002920938456868274236) (lf 8486285992611741450374)) (node (lf 129206509461643) (lf 120959097626716) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722695761) (lf 1098983325056270396) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 3506559) (lf 945837292588253204) (lf 11745222791)) (node (lf 3154468903) (lf 8855364980474223640600) (lf 1098993765584617552) (lf 3154468903)) (node (lf 7852417045) (lf 1004411577950584844) (lf 7852417045) (lf 7852417045)) (node (lf 136905708437720) (lf 129757338239056) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 119307280507017) (lf 963877533915988008) (lf 990910676283916324) (lf 119307280507017)) (node (lf 31339772698647) (lf 8855274917277769089064) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305051) (lf 105014366765092) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 9002677715489687502856) (lf 2056415) (lf 2056415))) (node (node (lf 778263) (lf 1080987066810892384) (lf 1098997067743658026) (lf 778263)) (node (lf 516151) (lf 9298239977124063477814) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 1004410480452206634) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 7305649320498383061004) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 8117306064141126238228) (lf 11208302727)) (node (lf 7046766629) (lf 1117010363385823248) (lf 7748524331441874059332) (lf 7046766629)) (node (lf 1062970471896088716) (lf 1004406080123928584) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846332147) (lf 107759119622212) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 102265520603152) (lf 8707610890496253411364) (lf 12013707411)) (node (lf 7583834159) (lf 9150341751067296202780) (lf 1098999269853921372) (lf 7583834159)) (node (lf 119311441748119) (lf 122604942589964) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 1099000918718709842) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 1135014320159031342) (lf 1062940778772758566) (lf 6107389979)) (node (lf 35737953443865) (lf 9298239969427482083368) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843423) (lf 122606553006116) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 846751500763332616) (lf 8657969249) (lf 8657969249))) (node (node (lf 8191210140627507527822) (lf 981868287690473488) (lf 103359462211640) (lf 8191210140627507527822)) (node (lf 581699) (lf 9298239979323086733370) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 882810542271004722) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244337) (lf 6936741460621285212172) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1062926485121597452) (lf 1106053)) (node (lf 319523) (lf 927833887449874448) (lf 120952453726264) (lf 319523)) (node (lf 13893165191) (lf 8265105228598277226574) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 115461539381304) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756688309476966532) (lf 3178861) (lf 7453331363877431509012) (lf 756688309476966532)) (node (lf 129205167022219) (lf 6715371531134182948888) (lf 118760409989188) (lf 129205167022219)) (node (lf 62128917192783) (lf 122604674154504) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 1062958376529264710) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 878304192119652376) (lf 1062939679261130788) (lf 10268876933)) (node (lf 12282388627) (lf 9150449837458353291292) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 882810540257738772) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 1099000919389798492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 981890282822516800) (lf 882798990016839722) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 9150512897748741242926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 860280998456541222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 990866690986868744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 972886380558991372) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 864791188308672528) (lf 7453367414664683094076) (lf 88859811084653856798556166)) (node (lf 12175328519692063694914) (lf 9298140915524447191126) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 891816086688284732) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 3244411) (lf 7748524305053594992660) (lf 1946296333)) (node (lf 499749) (lf 7084387477402337886232) (lf 1062958370959196230) (lf 499749)) (node (lf 133605092909203) (lf 1004396184787566604) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 1062960575552520266) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 972886382169604132) (lf 12282159239)) (node (lf 12684927125) (lf 9298239962830412316700) (lf 12684927125) (lf 12684927125)) (node (lf 1810525) (lf 122605479460884) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 7305541231908302716936) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 1117005970372755534) (lf 9002857878166480322602) (lf 6936696433977169445004)) (node (lf 106115557187741) (lf 8855301946572114755638) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 122610043371558) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 7453151215494289850380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 990868890815528972) (lf 11074183301)) (node (lf 2751782949) (lf 1080969471201902608) (lf 945859282820808764) (lf 2751782949)) (node (lf 13624713357) (lf 1004379691844468744) (lf 13624713357) (lf 13624713357)) (node (lf 111225898279995991999184976) (lf 1004411581708681284) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5435957263) (lf 107214061027363) (lf 1062968269248233492) (lf 5435957263)) (node (lf 131403384971407) (lf 8855401009271242670104) (lf 134154915053648) (lf 131403384971407)) (node (lf 7852302357) (lf 105012756348940) (lf 7852302357) (lf 7852302357)) (node (lf 8389615731) (lf 122610043732050) (lf 8389615731) (lf 8389615731))) (node (node (lf 119307817394313) (lf 1080956277062393896) (lf 8707854084876131860516) (lf 119307817394313)) (node (lf 135801968418983) (lf 8265006128515753967656) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 846766896274964516) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 6936714436824497684488) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 1135030262339436640) (lf 1062942977796407338) (lf 1319055)) (node (lf 1564855) (lf 8855301948771138011194) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 105014769614890) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 972867688861040652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 6936741465019331723284) (lf 11208417415)) (node (lf 3825541129) (lf 1135026961187029008) (lf 909834882237677636) (lf 3825541129)) (node (lf 61028331806795) (lf 891817738707189768) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315731) (lf 1062972120760156228) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 107215269134352) (lf 7305676355290286866468) (lf 12013756563)) (node (lf 925737) (lf 7600842270470639566876) (lf 1098999263142936668) (lf 925737)) (node (lf 9076798002144061571270) (lf 1098983321835044876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 14497079400) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 846767994779959334) (lf 14698127515)) (node (lf 11511056563710617518104) (lf 8855256906177794457646) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1843297) (lf 118758262169636) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 74773770469384) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346525) (lf 1134990677302771728) (lf 1062952873400696888) (lf 4362346525)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 118760075051058) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195187) (lf 972870987395973132) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 7453331359479384997900) (lf 1597573)) (node (lf 1368227) (lf 1116985074618007568) (lf 118761349333048) (lf 1368227)) (node (lf 14564253893) (lf 8265123242996786741326) (lf 14564253893) (lf 14564253893)) (node (lf 139104396091627) (lf 120959097602104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3441009) (lf 8117414150532183326740) (lf 5033517067)) (node (lf 1053944578863022218) (lf 6715398552731947221016) (lf 1062957271447568452) (lf 1053944578863022218)) (node (lf 1513271053890756686) (lf 1098983321566609416) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121147447) (lf 1098987168514957382) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 963877532842246168) (lf 846766895268331556) (lf 3691192343)) (node (lf 16308920467) (lf 8265069172313467502620) (lf 16308920467) (lf 16308920467)) (node (lf 67626072629275) (lf 1004411578487455764) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104664527037) (lf 134153237332072) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230805) (lf 1080969474624847936) (lf 118758664765482) (lf 121506572230805)) (node (lf 1548349) (lf 8265123225404600696878) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 122606687027238) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 8117513223126915891208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 945832893065330700) (lf 2483134469)) (node (lf 127005338443943) (lf 1008906378532012048) (lf 8117450201319434911804) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 8855446081551400173658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 1004418178241675324) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771370446980) (lf 3441021) (lf 945837291111841812) (lf 85771370446980)) (node (lf 892989) (lf 8043645190834743672856) (lf 8117513259410799607882) (lf 892989)) (node (lf 1089988771729391762) (lf 122604942196748) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621024313) (lf 1098989367538212938) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1253401) (lf 1080953531236483100) (lf 8707773020082839044132) (lf 1253401)) (node (lf 103366039732372) (lf 7084333443002902364200) (lf 103366039732372) (lf 103366039732372)) (node (lf 8389369947) (lf 1099000914557960212) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 630578721601978376) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 1008923977362178134) (lf 9002893906963499352106) (lf 8117414155484147122316)) (node (lf 139100906021021) (lf 8043708257722201391158) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 1062972118746890278) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 666609717644263436) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1098955282677825548) (lf 1105927)) (node (lf 3825541159) (lf 981897974504865808) (lf 1098997068951617596) (lf 3825541159)) (node (lf 15906611397) (lf 1004392885984198664) (lf 15906611397) (lf 15906611397)) (node (lf 140753663541484) (lf 122608700489796) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5435957257) (lf 123158389325859) (lf 9003001981259928535060) (lf 5435957257)) (node (lf 1071961176664227982) (lf 8855446045267516456984) (lf 990910679370924114) (lf 1071961176664227982)) (node (lf 1531287651154952212) (lf 1004418175020449804) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 8255332443) (lf 115461539561554) (lf 8255332443) (lf 8255332443))) (node (node (lf 972861642219094152) (lf 864786796906020910) (lf 972870989140803622) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 8043708250025619996712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139103322218653) (lf 1004410480049553444) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 9002749773083725561864) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 1135043458626453624) (lf 7748524321546269409330) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 8855364999165921312826) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 990896932791222314) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 6272640659568023879692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 765693307493105684) (lf 9739988966106397196292)) (node (lf 92919941079177) (lf 1117024657037197328) (lf 9002920942854914785348) (lf 92919941079177)) (node (lf 100949364644900102929465414) (lf 909801897895477256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121131123) (lf 909835982755938374) (lf 8121131123) (lf 8121131123))) (node (node (lf 1220629) (lf 119859854393360) (lf 972870989006585892) (lf 1220629)) (node (lf 4362412049) (lf 6863008536317934354460) (lf 4362412049) (lf 4362412049)) (node (lf 9076798001593970114710) (lf 738671709124853780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 129756868477023) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 846767996390572070) (lf 14698111115)) (node (lf 1531963) (lf 7600896323561772761134) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 990896932388569124) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018081) (lf 7748479262460251439112) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830169) (lf 864776894657298448) (lf 945863679390810168) (lf 6509830169)) (node (lf 1459221259480481796) (lf 8265105220901695832128) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 122607492726834) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 9002776796880513089548) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 891789696731381772) (lf 155653)) (node (lf 12953329821) (lf 1080949679992307728) (lf 118760543928376) (lf 12953329821)) (node (lf 56630687883271) (lf 8855446067257749012544) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846266603) (lf 103358321360952) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001325703) (lf 3309923) (lf 882786895388934164) (lf 92919001325703)) (node (lf 11342758024) (lf 7084252369413516525592) (lf 1062957271447371844) (lf 11342758024)) (node (lf 131405532717199) (lf 1004418174752014344) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114419) (lf 118760544133190) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677893637) (lf 131948912074768) (lf 972875387053162532) (lf 1677893637)) (node (lf 1466419) (lf 8264979100320919928860) (lf 1466419) (lf 1466419)) (node (lf 14564384921) (lf 1004396185324437524) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419772) (lf 120959097700444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 981891933633462330) (lf 1098969576328790054) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 7896071250339426730030) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9445746397716005191840) (lf 122606553202724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9482761497348356702400) (lf 9002857859474782650376) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335435) (lf 3195205) (lf 846753702739410956) (lf 1335435)) (node (lf 11342749829) (lf 963865983540641808) (lf 129756868476984) (lf 11342749829)) (node (lf 13289160840) (lf 9150593980134220103758) (lf 13289160840) (lf 13289160840)) (node (lf 16980517101) (lf 129749620613176) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 3375481) (lf 882786896194338836) (lf 11476787339)) (node (lf 892971) (lf 8855220865286147522584) (lf 1098987168514834502) (lf 892971)) (node (lf 6107619411) (lf 1004384090159480844) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 118760812568650) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 1116999920173121560) (lf 8707709969688055742500) (lf 5838921751)) (node (lf 8929061901273685835922) (lf 8265123215508996046876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 118760074805268) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 1099008066416705644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 963883583041880142) (lf 7231970447087142141994) (lf 103914654638221)) (node (lf 8389107771) (lf 9150666020136072118318) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 1004411579695415334) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 1062924286098735112) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 1098955282677628940) (lf 9463472261)) (node (lf 127005338427527) (lf 1008908577555300368) (lf 8707755018878469062716) (lf 127005338427527)) (node (lf 14698504331) (lf 9298240000213807661152) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 1062952873400721468) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3408255) (lf 1098959680724140052) (lf 5301985295)) (node (lf 7315365901) (lf 7896134288639582126104) (lf 1062960569982451786) (lf 7315365901)) (node (lf 6241804309) (lf 1004410478438940684) (lf 6241804309) (lf 6241804309)) (node (lf 141303956283609) (lf 12818645072) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10330428900450345582600) (lf 878297596123529256) (lf 1098968476817162276) (lf 10330428900450345582600)) (node (lf 1499191) (lf 8855256902879259574312) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 1004396186398179364) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 7231790284410349322248) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 1080983770423492698) (lf 8117513241818613563434) (lf 221207)) (node (lf 1135012671898730652) (lf 8265123229802647207990) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 1004406082405629994) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 738667308461096972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 7453223277486374420500) (lf 4765048839)) (node (lf 57727112241161) (lf 981902372551442448) (lf 1098981670956892220) (lf 57727112241161)) (node (lf 120959836651660) (lf 105012487716872) (lf 120959836651660) (lf 120959836651660)) (node (lf 7852679219) (lf 990899676537126980) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 107213658325008) (lf 747687703466000420) (lf 5570453523)) (node (lf 925743) (lf 7084306414808068325404) (lf 9003002015344788996178) (lf 925743)) (node (lf 12618104422856248573974) (lf 1004423672578670604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 1098993765584617535) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 1008913530592428078) (lf 891803990382542886) (lf 3959660571)) (node (lf 31339772715033) (lf 8855419032465845207080) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 909817291058266148) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 765686710423339016) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 837753097467133968) (lf 882808885621522488) (lf 1826967)) (node (lf 140750441922720) (lf 8855446063959214129210) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781959) (lf 1098983323848310826) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 8707610877302113878028) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 118756651499532) (lf 155655)) (node (lf 15101075617) (lf 819747494782369808) (lf 1098989367538040888) (lf 15101075617)) (node (lf 12027736550504384708614) (lf 9298239982621621616704) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 122608834625592) (lf 16846250187) (lf 16846250187))) (node (node (lf 10268778629) (lf 3228009) (lf 990873288056438804) (lf 10268778629)) (node (lf 102816082649227) (lf 8855139800492854706200) (lf 945863680867319876) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 1004423672310235144) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114405) (lf 108864469794886) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 878287699444989976) (lf 90165322645540) (lf 10537312403)) (node (lf 11289920815357025861650) (lf 8043645193033766928412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136904298930329) (lf 122605479067668) (lf 136904298930329) (lf 136904298930329)) (node (lf 114852675792886373586534460) (lf 1062970465587028060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 1116999922454822970) (lf 1098997067475222566) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 9298023799943902789678) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 1098983323445657636) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 9002893888271801679880) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 972885281047347212) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 1116988373152940048) (lf 129749620686904) (lf 30239724216359)) (node (lf 58829979639883) (lf 8265123247394833252438) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 134155384815672) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3539321) (lf 882786897804951572) (lf 13624500363)) (node (lf 4093992973) (lf 7084369463003828371480) (lf 1062968272603676742) (lf 4093992973)) (node (lf 102158438020456222074355730) (lf 860278797688422412) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 111063493050442) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 878301993364799516) (lf 8117450188125295378468) (lf 14429659287)) (node (lf 12013838485) (lf 9150593952646429409308) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029675162) (lf 1004423673115541524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 6567671468958578475016) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 1080977167783411747) (lf 8117414162626811232298) (lf 121506572181645)) (node (lf 68723839311901) (lf 8855274924974350483510) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 6936642381429482881036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 118756651892748) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 963875879145439248) (lf 103361072988220) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 12818645087) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 1099000917242314812) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706439) (lf 3539327) (lf 9002956945263654748180) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 9298086838244058185752) (lf 120960775323728) (lf 91277957943849737030778894)) (node (lf 7852499013) (lf 909832137485139980) (lf 7852499013) (lf 7852499013)) (node (lf 140754200477912) (lf 134155384815696) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 88520954912905) (lf 1008913530189774888) (lf 118758262505508) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 7600923341861002149928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 122606552809508) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 6125057697579801018376) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 1080987068958376032) (lf 990885383489945642) (lf 86441664369572614215221262)) (node (lf 516143) (lf 7600923351756606799930) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 891817740988891178) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 7453223273088327909388) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 8707601874500905631764) (lf 13355786375)) (node (lf 31338833158153) (lf 1008926169741606928) (lf 972886384317087812) (lf 31338833158153)) (node (lf 129757137633420) (lf 882810539452432392) (lf 129757137633420) (lf 129757137633420)) (node (lf 16443662547) (lf 122608700686404) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 107214866432016) (lf 765702100364902436) (lf 14161191059)) (node (lf 7583686673) (lf 9297915703657241051164) (lf 129756868477032) (lf 7583686673)) (node (lf 119311441649815) (lf 1062954524816015372) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 120960776134748) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 878304194132918326) (lf 7231970444888118886438) (lf 10537361555)) (node (lf 66524816023593) (lf 6863008546213539004462) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 945860936114782244) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 882780298319167496) (lf 8657969217) (lf 8657969217))) (node (node (lf 1318945) (lf 1008889885857349648) (lf 118759872757816) (lf 1318945)) (node (lf 614467) (lf 9298276008120105762874) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 1004410480989077554) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309873) (lf 7231889365801174908940) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1098955282677432332) (lf 1138821)) (node (lf 352291) (lf 981877083783626768) (lf 6979977272) (lf 352291)) (node (lf 15503909063) (lf 8855401038958056620110) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 122609640030264) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3195245) (lf 846758099175309332) (lf 1138699)) (node (lf 837765199679471754) (lf 7084306412609045069848) (lf 1062968272469459012) (lf 837765199679471754)) (node (lf 53331750412305) (lf 1062954524547579912) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147507) (lf 1062958370959122502) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312389) (lf 878307490654584856) (lf 7231970443788607258660) (lf 10537312389)) (node (lf 16308953267) (lf 9298023790048298139676) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 129755190755432) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736230924) (lf 981891934036115520) (lf 891806189405798442) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 9298086850338686091310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 860285396503117862) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 74773770665992) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 909804095912099852) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 927841584031383568) (lf 882808886426894396) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 8855446079352376918102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 1004411581171810364) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 9002902902068126203924) (lf 9887580933094851559428)) (node (lf 303117) (lf 8043618169236979400728) (lf 945866977925791818) (lf 303117)) (node (lf 133605361344659) (lf 860285394758287372) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440295481) (lf 1062960569982378058) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 8707755005684329529380) (lf 14429642887)) (node (lf 16443220133) (lf 9298275991627431346204) (lf 16443220133) (lf 16443220133)) (node (lf 6510321755) (lf 1062930883168428052) (lf 6510321755) (lf 6510321755)) (node (lf 1007727) (lf 7453115184498247565320) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 1135020368882270286) (lf 7305793452179133595690) (lf 8117288054694580748428)) (node (lf 139101174472891) (lf 9150449851752004452406) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 1004423674323501094) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 666609716033650700) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 8707854071681992327180) (lf 13221666949)) (node (lf 31338833174565) (lf 1116998268757737488) (lf 9002956967253887303740) (lf 31338833174565)) (node (lf 15906611403) (lf 860268901815189512) (lf 15906611403) (lf 15906611403)) (node (lf 140753663541484) (lf 909834883244310596) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140957193) (lf 107214597963811) (lf 1098997066267262996) (lf 1140957193)) (node (lf 855780147877691534) (lf 8265123213309972791320) (lf 1098999263142838352) (lf 855780147877691534)) (node (lf 1531287651155066948) (lf 122604942393356) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 8389615723) (lf 990907379560972370) (lf 8389615723) (lf 8389615723))) (node (node (lf 720660063086346376) (lf 1135014319756378152) (lf 1062939679261524004) (lf 720660063086346376)) (node (lf 855784546461073558) (lf 8855301938875533361192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103053766813) (lf 1004406082002976804) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 738665111048454152) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 1135030264486920288) (lf 9003074050948594499626) (lf 1564833)) (node (lf 1564847) (lf 9150449853951027707962) (lf 1564847) (lf 1564847)) (node (lf 1099008066820014244) (lf 945860936517435434) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309861) (lf 738667311682322444) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 7231889370199221420052) (lf 13356032135)) (node (lf 7046897705) (lf 1080987063388209168) (lf 7748542345840383574084) (lf 7046897705)) (node (lf 44535523139599) (lf 891787499385962504) (lf 44535523139599) (lf 44535523139599)) (node (lf 16309182643) (lf 1098986074036666436) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 113260637044752) (lf 7453250307880231714852) (lf 14161240211)) (node (lf 532497) (lf 8264925057125391384604) (lf 1099008059235991656) (lf 532497)) (node (lf 8191327264458147414166) (lf 1098955282677751820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 14496366687) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 7748479278952925855782) (lf 12550627475)) (node (lf 11511308769138242404392) (lf 9150404811357684154414) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12987084341976450695248) (lf 118760074936356) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050849) (lf 1062924286098341896) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830173) (lf 756690501989793808) (lf 1098981670956531768) (lf 6509830173)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 990896933328093234) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277107) (lf 8117333081340843999244) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 846753701128798220) (lf 1138823)) (node (lf 1400995) (lf 1134999473395925008) (lf 990907372917112888) (lf 1400995)) (node (lf 13356277897) (lf 8855419053356566134862) (lf 13356277897) (lf 13356277897)) (node (lf 16175177963) (lf 122610311200824) (lf 16175177963) (lf 16175177963))) (node (node (lf 9597722763) (lf 3457393) (lf 8707709960891962720276) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 6862972505321892069400) (lf 1098986069003403332) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 1098953083654496264) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 1099000917913403462) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 981891931351760920) (lf 7748479277853414228004) (lf 5838675991)) (node (lf 102816619585683) (lf 8855364982673246896156) (lf 102816619585683) (lf 102816619585683)) (node (lf 104575551798932480008470554) (lf 909808494965243924) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664395965) (lf 134148204068959) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 1080971125838446656) (lf 990885382684344362) (lf 103914386186381)) (node (lf 4362575931) (lf 8855419035764380090414) (lf 4362575931) (lf 4362575931)) (node (lf 1876131) (lf 860290894061338662) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 9002956938666584981512) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 118756651696140) (lf 4630618117)) (node (lf 100616656707719) (lf 1080963973643681808) (lf 882808888037507132) (lf 100616656707719)) (node (lf 14698537163) (lf 9150593986731289870426) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 118760075132988) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3506557) (lf 118757188567060) (lf 1171471)) (node (lf 892941) (lf 8265006119719660945432) (lf 9002956974950468698186) (lf 892941)) (node (lf 1089990970752647314) (lf 846753702135431180) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515496) (lf 1099000918181838922) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31337759285257) (lf 1080971123422527516) (lf 118758262308900) (lf 31337759285257)) (node (lf 134153036513444) (lf 7600842277067709333544) (lf 134153036513444) (lf 134153036513444)) (node (lf 6241869853) (lf 860278799299035172) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 8707493781512778776584) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 1080981571400237142) (lf 891806191687614506) (lf 8117414157133615890572)) (node (lf 12953559197) (lf 8265069186607118663734) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 1098983323579875366) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 8707529812508821061644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 9003074034455920082956) (lf 1006706695)) (node (lf 2751782921) (lf 1008919572671741968) (lf 990895279094595644) (lf 2751782921)) (node (lf 14832672909) (lf 860278797419986952) (lf 14832672909) (lf 14832672909)) (node (lf 17181843694) (lf 945863680263340100) (lf 17181843694) (lf 17181843694))) (node (node (lf 82209907356971112272592904) (lf 107212584452112) (lf 1062930883168501780) (lf 82209907356971112272592904)) (node (lf 8781505959233624260750) (lf 9298167903037351002136) (lf 118761349513298) (lf 8781505959233624260750)) (node (lf 1761367) (lf 118760074739724) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 115455701016658) (lf 8255266907) (lf 8255266907))) (node (node (lf 972865490711134344) (lf 878307492130979886) (lf 8707628905994274553894) (lf 972865490711134344)) (node (lf 9076653868811560468630) (lf 8265069178910537269288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 891817740586237988) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 6936723444023752441864) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 702645106632753168) (lf 945853783786258482) (lf 1564827)) (node (lf 106115624304800) (lf 8043744288718243676218) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274535) (lf 1004423674591936554) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 747674507715854348) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 8707628896098669903892) (lf 9740061023700435124228)) (node (lf 92919873962120) (lf 1135039055815114768) (lf 945863679390908484) (lf 92919873962120)) (node (lf 100949364644900102929465358) (lf 1004413776705437704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389599349) (lf 1004413780866187334) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944596496403) (lf 123156241842192) (lf 8117333094534983532580) (lf 15944596496403)) (node (lf 7583834153) (lf 7084369465202851627036) (lf 7583834153) (lf 7583834153)) (node (lf 15101272279) (lf 1004392886789505044) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366077) (lf 129757339123820) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 1116999922186387510) (lf 8707709970787567370278) (lf 14698373275)) (node (lf 33539064487979) (lf 8264979110216524578862) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450596896) (lf 990882084351082532) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018049) (lf 972880882732335112) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346513) (lf 927827290380009488) (lf 118760409694264) (lf 4362346513)) (node (lf 1876165) (lf 8855401031261475225664) (lf 1876165) (lf 1876165)) (node (lf 7315742795) (lf 1062972119552196658) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 6936777489418304241676) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 909804095509299212) (lf 286725)) (node (lf 15100813469) (lf 1116978477548142608) (lf 1062958370958917688) (lf 15100813469)) (node (lf 12027736550504854511682) (lf 9150593972437638709312) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726091) (lf 103360468844600) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778631) (lf 3342691) (lf 81369229623316) (lf 10268778631)) (node (lf 11342741640) (lf 7600761203478323494936) (lf 1098986069003206724) (lf 11342741640)) (node (lf 131405532684431) (lf 118756383383560) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549875) (lf 122610043633734) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182728842672787832836) (lf 131954482479120) (lf 846766893926121508) (lf 10182728842672787832836)) (node (lf 11289668611578869858322) (lf 8855274910680699322396) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136903762043033) (lf 860285395295158292) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852675792889672658288700) (lf 120953259155548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 1008913531397734458) (lf 9002956955159259398182) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 8265006131814288850990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 1062954526426628132) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 882780299124572168) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3227973) (lf 8707709956493916209164) (lf 1597579)) (node (lf 15369314469) (lf 981880382318559248) (lf 134154915053624) (lf 15369314469)) (node (lf 14497136776) (lf 9298167932724164952142) (lf 14497136776) (lf 14497136776)) (node (lf 16980484325) (lf 129757338239032) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 3424633) (lf 7748515297854340235284) (lf 13624270987)) (node (lf 4093992997) (lf 9150368770466037219352) (lf 972892981521170502) (lf 4093992997)) (node (lf 7718232147) (lf 860277698176778252) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 122610043666506) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 1135014318682636312) (lf 9002857874867945439268) (lf 10268893331)) (node (lf 12685041829) (lf 8855419025868775440412) (lf 12685041829) (lf 12685041829)) (node (lf 138003542139083) (lf 118757188689940) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 5460866824533992112136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682637) (lf 981897981551394894) (lf 846770193803214890) (lf 121506840682637)) (node (lf 68723570860061) (lf 9298239972726016966702) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 1004413778718703654) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 6051198665889813790732) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 972892977628856332) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 1080966172666970128) (lf 909830485801779260) (lf 6715398561535624495238)) (node (lf 15772246155) (lf 9298276037806919712880) (lf 15772246155) (lf 15772246155)) (node (lf 8855513644349823500462) (lf 1062952873400983612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3441023) (lf 972892978165727252) (lf 11745222795)) (node (lf 11068532865973654683660) (lf 8043708241229526974488) (lf 118761349333072) (lf 11068532865973654683660)) (node (lf 7852417093) (lf 891817738975625228) (lf 7852417093) (lf 7852417093)) (node (lf 1153058410315284696) (lf 14966128720) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84122774184073) (lf 878304193193394216) (lf 972892979239469092) (lf 84122774184073)) (node (lf 31339772796967) (lf 9150404808059149271080) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 860285396368900132) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 666607517010395144) (lf 2056439) (lf 2056439))) (node (node (lf 778267) (lf 1117012567442522202) (lf 118758665158698) (lf 778267)) (node (lf 532543) (lf 8855446061760190873654) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 882810541734133802) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 6936714439023520940044) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 7748371182666264117268) (lf 9597689991)) (node (lf 3825541157) (lf 1008923970718318608) (lf 9003074060844199149628) (lf 3825541157)) (node (lf 129755929673868) (lf 122604673761288) (lf 129755929673868) (lf 129755929673868)) (node (lf 7718199347) (lf 1004423676336767044) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 107214061027344) (lf 972868789983297572) (lf 10134659219)) (node (lf 4362461225) (lf 8043537106642709839900) (lf 1098993765584797778) (lf 4362461225)) (node (lf 119311441748167) (lf 105012756545548) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 1098993770618060882) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 1080971124630487086) (lf 118758396330022) (lf 6107144219)) (node (lf 66524279136297) (lf 8855446054063609479208) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1004413778584485924) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 8707628889501600137224) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564815) (lf 864774695634010128) (lf 891816085010481208) (lf 1564815)) (node (lf 1597507) (lf 9298167921729048674362) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1099000916034355242) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 6567806579146423091212) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 990868890009927692) (lf 155659)) (node (lf 1008911880453062808) (lf 837761893560287248) (lf 115454224498744) (lf 1008911880453062808)) (node (lf 14430101703) (lf 9298276011418640646208) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 6375997496) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342520453) (lf 3309929) (lf 1062930883168108564) (lf 11342520453)) (node (lf 129205167055019) (lf 9150287705672744402968) (lf 9002956971651933814852) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 105012488110088) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549861) (lf 108858631249990) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657349) (lf 878297595049787416) (lf 118758262112292) (lf 86321931657349)) (node (lf 92487031319406406267060242) (lf 8265006121918684200988) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16711884953) (lf 860290892853379092) (lf 16711884953) (lf 16711884953)) (node (lf 139105067180221) (lf 1062972122370768988) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736280084) (lf 1135014320964337722) (lf 1062940778773151782) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 8265069182209072152622) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 1098968476817285156) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 945830694042075144) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3211591) (lf 8707745985290935238668) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 1135002771930857488) (lf 1099008059235991608) (lf 88858040197222780681601030)) (node (lf 50033081278475) (lf 8855419057754612645974) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 882810542942093372) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 8707745989688981749780) (lf 7453250302387237781643)) (node (lf 7315365931) (lf 8855256894083166552088) (lf 1098997069622706246) (lf 7315365931)) (node (lf 133605361377491) (lf 1004393985764278284) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 111057654505546) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 878304192388087836) (lf 882795693897973796) (lf 12282159251)) (node (lf 16443138213) (lf 9298167905236374257692) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956933029609626) (lf 105013293416468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 630578718380752904) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 1080977171206242382) (lf 846770195413827626) (lf 121508719730837)) (node (lf 8389107741) (lf 9150422830154240180278) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 118760074952742) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 7231790286609372577804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 1062968268711362572) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 981890277923356688) (lf 1062952873400860732) (lf 8486322024707295297670)) (node (lf 14832722117) (lf 860264503768612872) (lf 14832722117) (lf 14832722117)) (node (lf 7584194641) (lf 891820491177246788) (lf 7584194641) (lf 7584194641))) (node (node (lf 13892968591) (lf 13086515216) (lf 990910675210174484) (lf 13892968591)) (node (lf 96218744414351) (lf 8043744270026546003992) (lf 14496366672) (lf 96218744414351)) (node (lf 6241689621) (lf 909804096918732812) (lf 6241689621) (lf 6241689621)) (node (lf 140754200461528) (lf 118761350226002) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 119307817394325) (lf 1080956277062172707) (lf 1062968270321975332) (lf 119307817394325)) (node (lf 93696104730989123407757334) (lf 7896071247040891846696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890977949) (lf 846766894127480868) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 6272631650169745866760) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 1117015863829921888) (lf 8707854088174666743850) (lf 1319067)) (node (lf 1581247) (lf 8043645209526441345082) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 1004411579963850794) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 738667310071709708) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 972868788909555732) (lf 11208351879)) (node (lf 57728185999397) (lf 1080983764853276688) (lf 8117459212916736180292) (lf 57728185999397)) (node (lf 1695823) (lf 882780300131205128) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1062957277017636932) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 105564055535632) (lf 6936741473815424745508) (lf 12013723795)) (node (lf 532521) (lf 6715398554930970476572) (lf 134154915053672) (lf 532521)) (node (lf 118211661586583) (lf 1062926485121916940) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 120960775348316) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 878307492667850806) (lf 7305757421183091310630) (lf 10537361547)) (node (lf 66524816023577) (lf 7084369475098456277038) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 945846088077295652) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 74772159856648) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830105) (lf 1080947480969019408) (lf 990895278289027128) (lf 2214830105)) (node (lf 680003) (lf 7896134310629814681664) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 1004411580500721714) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326257) (lf 7305676342096147333132) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7231970430594467725324) (lf 1204357)) (node (lf 417827) (lf 1008898681950502928) (lf 129749620490296) (lf 417827)) (node (lf 14430036103) (lf 9150548944137946316878) (lf 14430036103) (lf 14430036103)) (node (lf 8389533805) (lf 14497079352) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 3244397) (lf 7748479269057321205780) (lf 2885787659)) (node (lf 1053944579064422562) (lf 8855193843688383250456) (lf 1098997069488488516) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 1062924286098661384) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147495) (lf 1062972120894373958) (lf 8121147495) (lf 8121147495))) (node (node (lf 702645114753925252) (lf 927848735823216664) (lf 7305757420083579682852) (lf 702645114753925252)) (node (lf 12550824083) (lf 7896134290838605381660) (lf 12550824083) (lf 12550824083)) (node (lf 67626072694859) (lf 1004410478975811604) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224522429) (lf 129749620686943) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86322065875085) (lf 1008911880586788928) (lf 909820588183715882) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 8265105211006091182126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 1004400584578973734) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 1062924286098538504) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 7748542315054057996300) (lf 4630585349)) (node (lf 100617059377319) (lf 963870381587218448) (lf 7748515319844572790844) (lf 100617059377319)) (node (lf 12175328513094792527882) (lf 9150593984532266614870) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 122608163618876) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246859) (lf 3391869) (lf 7748542319452104507412) (lf 10537246859)) (node (lf 892965) (lf 8855274908481676066840) (lf 1098989367538090058) (lf 892965)) (node (lf 1089990970954113218) (lf 1004400582834143244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621122665) (lf 1062972121162809418) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 9002902910864219226148) (lf 14429905047)) (node (lf 16443220117) (lf 6715398561528040243240) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057755) (lf 1062972117538930708) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 972854494452875272) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 981902379597906006) (lf 972885283060613162) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 9298023804341949300790) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 105014501376038) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 972858892767887372) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 9003001976861882023948) (lf 13221798021)) (node (lf 22542605918217) (lf 1135012667535654928) (lf 118759873118268) (lf 22542605918217)) (node (lf 14832722061) (lf 1004384089891045384) (lf 14832722061) (lf 14832722061)) (node (lf 140753663541484) (lf 1004413780731969604) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44531361882121) (lf 107214866432035) (lf 990873288862040084) (lf 44531361882121)) (node (lf 1071961176664260774) (lf 8855419023669752184856) (lf 129749620686928) (lf 1071961176664260774)) (node (lf 1531274456344330260) (lf 945860934504169484) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 8389615707) (lf 990907373118521426) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969714099905612644488) (lf 878301994572759086) (lf 9003074047650059616292) (lf 7969714099905612644488)) (node (lf 1107989974220161190) (lf 9150449844055423057960) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 882810541331480612) (lf 16980386013) (lf 16980386013)) (node (lf 1958079) (lf 738665112659066888) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 1117024662070427760) (lf 972880885550907442) (lf 1826977)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 118760074985514) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 8707601870102859120652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3473761) (lf 972870987932844052) (lf 1122313)) (node (lf 7046766601) (lf 1117015860944044048) (lf 972888583340376132) (lf 7046766601)) (node (lf 61028331806791) (lf 1004411577682149384) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224480056519836713138) (lf 1098986069003329604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 113262784528400) (lf 765702101975515172) (lf 14161436819)) (node (lf 925761) (lf 8855220867485170778140) (lf 925761) (lf 925761)) (node (lf 9076798002144061571222) (lf 1099000914021089292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084829) (lf 14967046248) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 972880884745601062) (lf 14698111123)) (node (lf 11511308765289750265880) (lf 9297978763947629002798) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12986944728738600452128) (lf 118758262431780) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050817) (lf 7231970428395444469768) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214797329) (lf 783712100156669968) (lf 891820483057057848) (lf 2214797329)) (node (lf 1728707) (lf 9298086860234290741312) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 1004423675128807474) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309875) (lf 765688909446594572) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 7748479264659274694668) (lf 1204359)) (node (lf 1466531) (lf 819750793317302288) (lf 1098993765584617528) (lf 1466531)) (node (lf 14564253833) (lf 9150566958536455831630) (lf 14564253833) (lf 14564253833)) (node (lf 16980484331) (lf 12818645048) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403029131) (lf 3482023) (lf 9002857866071852417044) (lf 10403029131)) (node (lf 352293) (lf 7084333434206809341976) (lf 7748542346939895201862) (lf 352293)) (node (lf 1513271052884099088) (lf 1099000913752653832) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130803) (lf 122609103142986) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 1008913529116033048) (lf 972880884611383332) (lf 3691175955)) (node (lf 133603213631667) (lf 9150512887853136592924) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 1004413777510744084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 134155384815720) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223348365) (lf 1116999922857476160) (lf 93465468141610) (lf 88521223348365)) (node (lf 35738222026781) (lf 8855446057362144362542) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 882810541465698342) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 1062968268442927112) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 990868890010124300) (lf 2483200005)) (node (lf 127005875314855) (lf 1116992771199516688) (lf 8707746011679214305340) (lf 127005875314855)) (node (lf 15772278987) (lf 9298167939321234718810) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 1004423675799896124) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3539325) (lf 990873288056635412) (lf 3154255887)) (node (lf 4093943821) (lf 8855301930079440338968) (lf 1062968272872112202) (lf 4093943821)) (node (lf 8929206034056095482002) (lf 1004406080392364044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 122609640030288) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330320810210796666888) (lf 1116999920441557020) (lf 990882084149657636) (lf 10330320810210796666888)) (node (lf 134153036513428) (lf 8855220874082240544808) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718605853) (lf 1004393987374891044) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 9002641686692668473352) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 1117010368419266646) (lf 8707755008982864412714) (lf 270363)) (node (lf 16980123837) (lf 8855364996966898057270) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 1099000915765919782) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 9002677717688710758412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 6272631656766815633428) (lf 1543577607)) (node (lf 7046766631) (lf 1080977167783411728) (lf 8707854098070271393852) (lf 7046766631)) (node (lf 15906414733) (lf 1004393985495842824) (lf 15906414733) (lf 15906414733)) (node (lf 17181843692) (lf 1004418178778546244) (lf 17181843692) (lf 17181843692))) (node (node (lf 1204243) (lf 89620666875920) (lf 1098959680724336660) (lf 1204243)) (node (lf 385065) (lf 9150666008041444212760) (lf 1062968273408983122) (lf 385065)) (node (lf 12618104422856248672326) (lf 118756651819020) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255135803) (lf 122609640210514) (lf 8255135803) (lf 8255135803))) (node (node (lf 972865490711117960) (lf 927848737299611694) (lf 972875387187380262) (lf 972865490711117960)) (node (lf 35737953558569) (lf 8855364989270316662824) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520860) (lf 891802892548751396) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 747672311913824264) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 756688302966505488) (lf 118759202029618) (lf 1826971)) (node (lf 140750441922748) (lf 8265105217603160948794) (lf 140750441922748) (lf 140750441922748)) (node (lf 6912794663) (lf 105014769811498) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 6936723446222775697420) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061028098481635332) (lf 3162467) (lf 9002776801278559600660) (lf 9740061028098481635332)) (node (lf 11342758052) (lf 1135043453861691408) (lf 118760409792580) (lf 11342758052)) (node (lf 100949364644900102929432590) (lf 105012487913480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131109) (lf 122608834707526) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677893651) (lf 123158389325840) (lf 765702103586127908) (lf 1677893651)) (node (lf 7583637521) (lf 8855256896282189807644) (lf 7583637521) (lf 7583637521)) (node (lf 136904298930391) (lf 860278798225293332) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329235005) (lf 134154915668084) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 972885282792177702) (lf 1286173)) (node (lf 33539064487963) (lf 8855274920576303972398) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709890961569) (lf 1004423674189283364) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248952545) (lf 8117414143935113560072) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830161) (lf 963856087935844368) (lf 107759119401016) (lf 6509830161)) (node (lf 1613957) (lf 8265123235300205346880) (lf 1613957) (lf 1613957)) (node (lf 8255266891) (lf 1098983324385181746) (lf 8255266891) (lf 8255266891)) (node (lf 3506487) (lf 972875385442549772) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p38165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f0607684bca77f006c0108092a77b4ec49da53bba28e130489553b98ade15ac28853b7864a00b41468179072d4ed6035824ca76715b42b784b6a763179c2f187588617085c18553af840605529d6c2ed17154eae1d183a917a945261fb80ed097541ae3748394a0cf452483384c120d5452626784c922914ea61fb84baa74f176c03185f500fe4e9644787a390de1e8a938d27124f611c494343e1879e08241df83e0872f0f441cb53a387a21ba41cb53a18c2202b414d42db87aa0b6a9cfc3cf040a0f729ced39d1fd60a94813539d85760a847fc530785724c1a9cdc5b90be94e665058a1105d628629cbc6430c7e16c22c4c77f0b110f963c183e4a72b08641ac824ea727036406d8f2ea7231d1c39e86cca71f1d7c383538d825a13da9c5c3d10cd619bc1c9482990de20a23dac8150f69015e02b82289f373e6c26884c51f393e6e7cd84cb1f454c562f49314848b1d343a4824505b94e263c18586a70f1ddc39353858f0608341f143c187824e0e3bb83e28ec71d8c1ed538187d216fc1fd537f8dca1dc43ac537d87e615c42b7841882bf1e0c0af47f1915e1fc20afc56b041a16220adc15b03a2057a9bdc0f7097d0d361e5834ca6f300dc1fd807b26ef1e744125375806e0fea038c3f300e2033c20c4321805a4c641908358a6e7013c11453718ade04d49b7c02d02da07aa3f2c8c30fc94dae43987c191721f029b4c209025a0572372c6e50dc616c2114c2190451092e10d824aa62b086c98a5365879e1df41f25363879e0f929aec6e70aaa1c9a99ec571019e4cf2246c3f305b6123403a8418a6b7207443cc87b10f106f6026933f005906ee0dd81cf037948262dd82229ee3177c032840c91271f443cec8b10f391f6631d865a8077488c01d910f0fb2172c9b146cf84221f3c111403b8076174c21446cb8d9e1cfc3654837842209c411147d9807610a23c4c85b11861eda01dc789007648923cac71f078900ee2d99365244e00ec2e591fd0fb220a43ca87d50b9a443c108936f26e51e2601d8789241202b4051919b056240323ecc3e907f600f4806809f1ee11e262fe803b0fb2443c2e991fd26ca489c2d992110c961e2430c86fd23da174c8fe9365244e134c9b4478987d20254011859b0b32224c3c488370872144c263935a8fb34d7401dd371221e1f648459365244e00ec8fe85cb244a13449b547d9a6e2443c01d91fd0b96489402582c3201a0b043ec91eca6d7488422e82c3201900ee9b292270076011c269908a807700ec9b292270b3a166c9b5802ca6e709ac1115371807616742cd8049005a174c8fe9365244e4dae269908b098e03b490d47d9835602ea01dc7d926d647b401d85d323fa01049b4c333211500ee3ec936b23da16742cb8e171c32443c01d900d26d2466c9b8829aa6d31f649b4936f8b9a172c887804323f94dae3ec936b221e010c8fe85cb058248929b5c5cd05764892416c0bb032e067c0f547d98b3a165c70b8e190fb220b488785cd244a4dac8cd936f201a0a6c9b882bb23d94dc60348067002648141c681eaa6df1f64416910f0b9a4db615e9224912f228c44b536b8fb220b488785cd26d30a949125205834a02ea416c06b22ce084c2d9825904451f66036920500b6007c41691fd0fb2174c88747d980b601b490287cf0f121f6403591670426176c12c823326d20b2c8cd482d8f9e1e2441685db07d64d94913859b0b32103426e84c70976486a9b4c06d240a176c03591670f9e1e243ec805b0426096411982c90b3a165c14c53678c9a17ca9b2c5d1221e17249b1c2b724494d86357813706b14d7e41b88af10454d7615582c323360284806535b897a486a7b8c3e909a6422c01180151c2e38641fd84cd007a00dc910900d1ee206b404e811726b305340a381eaa6af1abc09b84f6a6ab07d40e685790f8e230c43853538fa61ece44c87b2a6a31ef443d88aaa69f18e432d534d83a6074416d874f06b54d2e30485b1004e0a6a9a4c63b05b54d1e1e5811b0d360d3c36087fb118622929a2c6e70a594d0e9a182b7056a3cf29a1cf29057a3d629a0c0a10175197e2b585888cb319643a0865ea377464c35c91baa67f03a407381eaa6574cac3ec533d8c8a123299dc3d50c8a0b6a99cc3d505b14cde2b8864509211cae15790fc8e531ca439e872aa64700240019322a66b04ac0aa47e18ae212323ccc7990fc120ce4378832a66722bc41b53318f1220b2997c00700021774119532d905a4cae4578888a653117c8a15327905e20e2992c12d03d5202e3cc880a9117002400087f58bb6102a3c6c78d11151e463c887f4905f1e3441753238bfa10da42ac83b114621523edc7db11621fca990c8b10fb50b561ea82d4907b1e5441e531f915e1f6298ec5dd0be94c6e43b87ad913e1eb209ac131026a00b298cc133025e00b298bc129024e00b21f1c3cf07c54c5603a824ca62715b421e848ca6230ecc10283e2a61f203446188b4a61b0adc15a829f1ff14c2e8a782bd1fa54c268ab82bd1fb14c1e15e82a323614c16328864f24594c0e0e881d90371066e3a287430336068c0f5530183a6076c0dc52ff8e8a1cf40b88394a5fb193c3289262a5f701bc03981ea9f4f0bac1808a2c9e834bec7a08031006a3e9a7a0d2fb1e8200ec79352fb806600e401f8f28a5f316bc2d68089011e00b297bc20107b5) (ReplayFast.packedGroup 6 0x509e21e942582fa1bcc29754238206063aa10c3d50ae24cf43ac843f0cd216c223dc40108f5507e9b58190a83b007414d541b82ca0642a0cc7bd1039505e0b386d7094a147aa0ac63b2671504e3229338a8231b5c28f540f913222caa06c7092817226443943e5879e0f929fec50b0416197a9f6c5590b0d4f261fd88290f954ef64418870a76f1e5c4385389840a4d8a034c06700d207aa9bcc7930f954dd61049362a6ab0734443534d8c72123a9a5c01d01254d1e20784f8a5ef18e432e52098ec248162a29408a2534d0405d80c705a9233631d82d691970e24409c81310f923261ea93fc918f087c9db448d87aa1232416c04d10590c861e98320918b158c9aa42d984360b620e0c6990381230e10d93bc91730fa49bc48b78aca4f222bcc7670af122c610e934a915f0da49a348a985de4fb21b5c56522510d9e1b3836a914715ac9c44763878e1d8a44fc3e926e921ee0ea934c8feb0fac3fa486f84224822435c04524090c1e10b830688770fb421d457b8ac615ea203c3eb080d10361f5840c869f0f2c1a74235842608d2118c213046108ce1098232845f084c117443787da10da1a8c3cb06a10e161e48384859b0f3416642238422088a187c217061d0c3610b830c8613085c1844821878e4bda1edc3c707b50fee1f483fa88130fac204440b87d6102a256c3ef095914762b2851c8a431594290447d8ad211f23e4c8210f91207e410881e902720844094801904220020e6c87b03991f0e43d87c2908b21ec422481590f621aa3dec87b0f79004640a80108fdf20543f747d7902a1f5a3d5c8150f551e9640a87a48ff320543fc479390de1e4a427c86f109d227644f889c9087227c42147e7913e1f9a42cc8a910b1217e454885e913322e445b4869917221a242bc8b910ad203e45c880e8fc722e43f148839186220a3cbc8c30f2d219e461886690b7230c42d484191862102406c8c310191fee46187fa90db226443648079132201a370c8a30dc1212e451884a9077228c41d47eb91461faa3d4c8a30f5121264588848900b22c4402487f915e21fa3c3c8af0f0d214e45788528e77232439d48c1919a1cea459c8c50e75221e465873a910b231c39d488391821cea370c8b30dc1164e4418592910322042c9487f90fe164a3e6c8870b251f2e4428592839b1f2c0e647c98f9a07323e3c7c903991e5e3e381cc80231e5c00847938f2600423c7c78f00211e2e3c580108f0f1e1c008438787920e1a1c4c3c90711147e2b2851e89bf159c26f44e38ace138a270c56709c113962b384e488f715a423d447f8ad211fa21ac3ed086910e61f6843888670fb421954098ac615e22bac5630ae915de2b18576a7df08049f753e584f64f92833c3d120cd4d162b693448b1315ac2c44b4784f62d1a1f2c20d07c94ed610d93b4a71b15bc9c653c7843a4f1a835c3d120d54f061fb93c0848b032c122537b8cea4dea7b8c3eb1ee14d261ea934885af0f5416b42dd87aa0b72248c57109210a5610e82948533087414c4297843a0a5a294c56d0a5111361fa844c891715c424544898ae21222247c571091d0d5e1e9835686b70f4c1ad435d87a60d7225bc3f7096d0e661e8839887270f441c9439187a20e42126c21b0499092610d8248849f086c127429b843a0a6a25fc3f7097d12e61fb84b8848f086c12344fb8ade13ea27cc56f09f113de2b784f686ab0f4c1aa435987a60d62988c3d126210c9610f8324853b087414e441987e6106225ec3f7097913ce2b784f289eb15bc27a43df879e0f7a1eec3cf07b916162b58584a80f18e498945318ada14c2296c56d0a5914ae2b6852a8a5f15b429745838ad6160a2c0c56b0b01161e2b58586a7ef0fcc9fb53e78a0a4f9aa02c5cd26e54ece1fb93b2a74308749d043c1840a0f029abc56f26ad4d861e99360a80718ec32e540182824ffe43a87bb91521eea16cc247049a178c16c53fd81da4cfc9c6807090c721ec43147fd91521ff29fdc20507c54fe610483e28bcf179c36453f780ea17a420c53f58196031c01653f38b46008412553f187a61a940958358a7df158c3b78578a7db0bc41798a52a7d71dbc2a1810315264dac9f053e9a7d2132c26390a8a7d3431c269928889770fdc25d53e7825a4f3a9f2c21900924ed49f1c59504514f860f9839f02ca063a9efc4d309964a320e0c7670ace44a4252886710d2230c45c887110ba15e40e084e2a7bb1d9c2a18a9303ea21f40c787c590421f12896c2f505ee2862894c16b0dbe129428f50678dd20e4a831d0672252418c262912c8afb158c2be53dba0de45dc0c28fe0a7b34a4c86884cf25d14f5e31b86350b614f561e9812b06a92ab643a88a79152229a549c56303ea150c2bc436786ce2ab454a836315252ab61b7836916850d9e1b8836706da2ab25a7cb4f094a2d429e9cbfd094a30029e8c06b008e024a02bc5d300ad4eae86d929909924b9254cc73f0e8e1c8225dc67509750dae1b58a9896134eac589839d16114f3e2b786ab082a13e2920cd3b1dd6132473c509fa13e49542649240a79b082c2858158897703dc25d53cb95820e7455c53c982ce129428e53c787ea18442d8439587a20e529e2c1cf03b205525a3c04900d6024a1b5d3c506d60d845a353c596ae0d945da4ab183ae07940aa4a9995622a641af8ac0a7874ebc10181d9036d)) (q (ReplayFast.packedGroup 6 0x561e13d9540ab0b0a847175583ab0616ec2dc8d56ab0739a42e38d80ab03371c1538e2eaaff0f441e980eb064955f608e94f52af74d440a05579aa8a35742ed954104a217cc3288d68aaef05440d68116aaeb132426984cf1ada36346bd866d2ae7172438c8690aae3148c25b556b808655ac111556f80c601faab6c66d229155ae3e8878d2a9555a6031813d00fd559e050829caacb1f54414889eaac70f441ea95618c2202b414e555f90c6221aaaec03510dd556e3008436a8e351c43ff54778b7651dc437555993c60d8c4f3554f8cce21fa666c7570e8a19740f3848f19ce331c666954788e2194452f554587a60f549e5c5e900ea093a779ce171dfe1ae47794dbd8b3e00741274db983561c926dbc5db080d36be04d8601087136a638f8d9d83620f126ccc1b107a20f3c69ec71d078932b61e983d5079e2dbc1b48a9e95732ae469e8cad157234f46cf95572a89365633686909b270f441e98cff81ee19d41924cad853e364a62ecc0b06d22eca55cccad1b3e364c6cc83d10e8a0f4c3a983cf1b6e2ae467f8339065a0ccc6de86c91b2a367435c8b0906fa2ebc0888bd506c24f2a55ccd991b522ae419a83d91b392ae607d8db7195a367c6c98d9903c60f443a281d50ea60f546de86c90d72551c62e8155027a2a9c1458ab89b5336dc6568d9f1b2636643ab87450ea60f3c1508d9d066a36a432e8dbd0d92194435c8c0a9b4729541718b8a9b3f0f441ea954e995b36dc6568db9066633fc01c83351b7a36642db86b909a636bc6cf805704a2551c20d8c5d1b4604f49d34db9995a367416282ad1b72364caabc3d107aa518aaa3c4d32a8e36baaa9d5530445555643795538faa554641483faaa9f028414a554d8bb6018c206554b8bb64e6aaa4c4e72291551e2108d9eaa8b36e41618cacaa8719b49e0554187a60f540358246aa7f0f2436c8882aa7b1fec40b5075808600fc83a553b843a086c16b55398f024dd2a9bc7790cad54d636c8708aa670c6c07c95318cda0d02a3ec0c528f9055e0968156aa5f012401640a7814e027423354c983fe0304a64857caa5b08241ee552b806a09b42e2952980fe549e4498222aa4b1004212552382fa1bcc29654bf8ec252faa90c20b286b1dd4a1a551f82ca1b641c348a3841a228a3d6c7610a6e15ea0c0c1f110e221dc3cb87ad03020372a8ec69d024a0d3aa8dc2db289e1d049885469875e0a2ca3455198a8a0642a8bc11d0d32138aa8ac545287b0e9ca1e4f739ee609dc13491109ee73dcc1358f50aa27204ca045511a63200b41898358aa1f0c5c1ca41bd814208740de550d83ea059c29c941fa83e5022a75c36929d5232e36c81651195542e1b4811b0d360d3aa84c2bd056e3f52a83c2bd056e3f12a82d013056a444aa81d155056a4162a80c5a1276953fe9d0821d0a6202a40bb829b0b5200b2985d30b056e0ad482754fd84ce09d48a654fb8c2e1c32a7cc13709f52a4629b8a90a9ef07ec0a154f58d321afaa75c11b29d553ce0b681b2a9e303d407881eaa9df2d2c5b5946915d153b6a21812b06520562a75c76728a307eca284be38db21b5c5f154e987a205c40f554e782e20e5aa72c17329c7110c29754e18e7a1972a6fc76b0c2e1b5c29b870894c329846218a7b092a30a2530ca610932125c6124a6194ee124c53054dd8c8a033c24754b7824a52daa6dc1a1267d536605094d78c120a629ffc3bb27fd53560b8906a8483032c12082daa9a7011405d53b78ac604749db857ca9a3018411a54b98c8a52e2a67c2d503c20d72a66c60f0535532e36b8708a99311f4a63c84310ed53162a081fb297d530e09b84f8a98304b427c54bfa812502c3834801869a2004460540d8ec25032a5ed3f505b552ee1fb83f50a5552e606782daa96f1a741a654b5a67a4e84a0954b3888a05ec29754b1887a1cf43a0852f295f076c3f0549ba6c61cfc3a0949aa95b50ec0c8543d82ca1b64a1e8190a9571eec3e354a98b720feaa53d43b0e0d529602680baa94704b49a354a182ce147aa4fc1db0a5d52763c68880a93308dc16b82d50e9e5262a4dc23705b652660f0835aa827033ca0954978f1a2092a40c077290151961039464a92b103c2475493881e1222a48d25b2132134c91c548f80d2024aa46d40b281150b6373942c828b07d408181451525522e9d08462a91321a4439548780ee1092a42c241063a00b2a33c16528cd520e0b6816f005952061158284a8cf0e9ca3353ff82e24e8a0a2d3ff028951fe3538758a8fb18cc23e547b840a51e63c083e2a8ef17d4a3ac78d0fa151ce40e947190f215f2a37c83d0f9551b62a287610af551ae3a48396a8d30594a33c6d9071151963bf8586a8c7182414b5461856a3fc2992c56f2649517e3bf93eca8bb1e0432e545b91322062a2cc10f021200b2a2bc23706b607849a4545585160e22422c845110d156e3ba855aa8a705cca1654518afa4ffc0a1544f85aa0b6c31f829aa89b189432c542b8aae1dd4a15544b83c20552a0cc3db2832050aa24c0c508fd511e3798530a88b0494272544382560d62a20c6ed02ea0c8c1cc543f82fa14baa1ec70928771f1445f543982d61b7c1c4543782560d6aa06d40d0af5156e103855b0b0d50d62ab8586a86705cc297543182ce14fca17c6d70a4150b621e852ea85708342c35429887a4cf29f6c20727d9) (q (ReplayFast.packedGroup 6 0x1e5419e4cd7848e3504004834707a20f4c1e783371aa233361be83d917553196118859106152ae66c98ab918ca355c6b68ccd1b1a0cc42648cf8999b2ae46328d571b26131c6b64cb19b3a35ea632cc65064e0cb46c98cb11942343c6cf82a11a0532c62658cd71c72367c1508dd498cb0c9c1978cf31c96367c6324c9b8d921ae45844c698542371a632c2a11bc92ae6110958318d2319455c8d2f1b26132476d4c9580c2095ca944c8f8086554a634cab91cd13196abf85a7065231946608e2f19060a9c6e34c658662364c6328cd7098e33ca632c0eb0662364c6348c6495370d8c1b78a9a99070f441ea956698d301346348ee709823bfcabb8f1098d3013426384cd1d9e55dc76a4c65809a010c19480eb0662364c632822319061f4c4038c69192a131c2668e39191e3b5264ac04318ca088c3e98807009a3b9c72584c11e22323e0d6811702760f641bc4c658012095412b8c6499071acc02183d3066208846c9800904560f3c11187d50f4631a4641806100fe04ec13e83669907320c2638c9a98d3364c1828de9098e384a55ccab90086002412c9554957333040048259157221bc01f8d131b3e0ca4ac04ab98fa21e3455c4c5587b22d5255cc0090bba0964634424787a20f5430495668013323c64a8009048e010cac44247957236f400482470b7632c443787d510520fec62a8dc699630a7c0044c95856e0022647c24704d6002263fc5db18f3192c2f94c738bb6318262ac3f918aa0022636c7c910ca545a634ce5918c319442f94c55856e5622123cab900120a7c123435f88be1092123cdbd1bbd00260048cb106bd0026123800918c200dc62a8ab898c30d7c63f8008911b11c4991932711150026004824700022ae4aa28d811aba562c6ab9593199900261af824700062ae4aa283d307aa5504035958704a2093c6c08d5d0bae00246ab84531ad2358c2fe84711b9a10dc41d888c80132ae4ac3954106be360432685b507a60f54035824f0bae1684aa28d5d04a2091c0048001000e010467c85f311121e34998840d09ba45246b684a7098222046bd85fd08ae358a1afc247157255141af8d811aba361c2ed8c611d1a1164ac585b91ac635a4aa0847104a2222c3289331111217ca630c24706be361c55c95451aba36043ab81e70e8a329c01e8c691aad0d7e55c958706be31846398c6d006e00c46604c6d98da00f46274c739572561caa287570e8a114432e8c79191e31cc6274c79957255140188c7898c333b40188c9486bf000c55c954506be114c22f8ec91d663c547498471111620c441d84370c0236f46f1435f9572561cac7424795725514abc824704a231847118e8d2b0e374c6368e4f1cd20d7c7378e09111e555c3d18e1e9ba72ae4ac387570e8a117c32a8ec91e2a325432880db1ba53a366ab845f1b0d388e630957918fe1d5c3a286150cae3184abc8ab92a8a079c1ea83cf1b0235746ab864d08a6123c6b48d6308e22e441708bf498ff2ae4ac38e231cd231fc2298eac9c471d5c3a286150cae19346e983d5079e2e2617182f51711374e1ea83cf19cf294c1708a2a98ff1d5c55c954503ce10ac24887450c2a195c7468c8f1d8a193c23880db14bd31861238c6118fe374c78a82bd19cd374e55c958704a232c43ab87450cae2ae4aa28e93192a388c67685db00c6035403e87a51122374c3288ec89ba70f4c1e785f714a637461b18a3c99632ae415282bd1b7a32c26e6c5b526cd334e2ed85f298ff31846538d8718fe0ac46a04c7f9b7a2ae2630d579157231fc6308ccd9b7a3502630cab92a8a1d5c0f387452b0e555c6e38ddf18c2373465880d508a2123c6e9865d2a8e374263fd579273233342288ab92b0e31fa666c2a3198131fe55c95450546313c63cccd301b63332639c1e70eae123c6398c7f18f2194406c847114bd4e66abc8ab92a8a1d5c0f387451b0235746ab8ca718d311442478d691ac611c4124c65d0ca2036452f4247aaf22ae4aa283d107a60f54123824900b600742cf829d18d236046ae8d411aae564c6538097273211446b48d6308e21804ac8539987a20f5455c83d30492167c123801d053a55e46348d4100b63604aa28d5d1aae5504ac98c591b021d5c3a295850cae4e62ac9c45308be35a46b18d870bfa11c404d95918fea4c9c21b4c6998d22ae29ccc3d5079e09dc9cc557987f22ae4ac895872b0636041fd88250f1a561cabc559195720fe4ac7d5450849562655c8dbd056a0a7cac48cb108be378a714c66d275137a671483311bd156363eb8222ab17010c01b8c58ab130a7c6de8dc6ab0b035465353e390661f2a720c279006e20ac41287a50f1a01fc1b4939a86bf551472785db1c1209441af85f50be61ae432695849c3f1d143a980632ade01f409e8e1f0d920ce468183350542343a70fc13b07aa0f3c17a82e3195a2e2a634c3d307aa091c0098e1e98ab36f4ac38c6118aa0cd46344c55ab0e326c6de958718c2134c62a833318d30a846344e1f87a60f549f182489bf3004c1144dbd87a20f4c1ea8aab852e36f414a435fab1239a42df8f1506be555c6ef435fab1239a42e18f1b2a8a3a34ac38c8f006e163470f8c8f03c60f440ea83d3079e0cbc19a83391bf23904697815506fa04f40708ab315560c341af87f70f4655baac4c5b50b7216dcac2ce6f1cea555c6e383352b09) (ReplayFast.packedGroup 6 0x1d0c2b88abb1a663b1c32a8d5d1cda113c7588d990c9e2b2a6ccc4711d22106c77b4ad9914e1b0255dcd0f0ada333476f8abb094a2b6255dcd990d161d0c2b5856f0ea21b2455d4acd956a36a422d8acd1cda1c646668f1f098e3b7a6d4cd33156a116c56ecd5d1cd92b36763856b0ae22b3456e849513e536762b7856d1a052ad63a18751156a1b246ccd3b91ded36061ac835b062a351e11f85b0956b3c242b5856d156a351c544ca891b022b542a28ad89b0314e429f8adc9a8f15ac2b78d46956b3c243a587430ad615bc0eb81df1b02390c1f181b706620e5455a8d478d162aee2888ef6956b15b46a38abb156a0e8456c4d818ad615b41e18d4715aa150456c4d478ad614d429d8adc9a8302445b04d0f8eaa1d0c2b5856f0ada343c7848d411b0230b46cc8ccd1dbe14542608eb11cda114432a8d469b3307940eb8d3302b22ac42678d8d884239b26c0cf090ade15b42b885351822299424a8ec69a8315ac2b7856d159e14d45684d0f9a82343a6bdc56b0ada0b0c15f8f191c861c646794d6d867236126a0cd411cda357469987550e8615ac2b68d470caa18946a5c1110abd35063aa87430ade15c422d8ec70caa35046a54d698ad615bc2b88ac515a2124c5694d638eaa1d0c32b4d5d89a6132478f8d0b1dbd354603d80b50f521e7a6a5c56b0ade15c46a54d479d8e15ac2b785711a8e352e6098c35092e299a6a3cec70ade15c46a0cd410926126452c4d418ade15c460a849514d122e603088b89a7b15ac2b7856d0ae230b46178493182134be3aa87430cb9343e3aa87430cba15c42b78ac50ad62b4456984931d8d331e6638ce099f303b425f4cedaaa2223a666c56f0ada341a663c7430ea2331c0218037008232ac6298ca502a20ce436493b8998f33ac67c8ccd19d616e43a187511a1e329467693b90d661b246638339112256346554ced9a1e32942b7856d19da32ac19c810b19ee12e4689c4c719b5343e26984c919ee336c685c66d276533b62b7822104461f543d18ced194a0cec26484bb19b5341e07684b89a070fdc9bd4ccd999a33e613a8cba99e706bc2af4ccd999a16e41fd882b104a1f5c3c68cc719761ae467b8335044632aa66bccd7199533b62b7857102760544629956f00fe332c0308cd7a7ee32ba666c043008232ac1998ca4998f16e42b785712a96332c9fb931d195d32e63b0870c996b086c10c827e955b158c2a0867d0af22ab435f4a91877241aa544ca8915222a2a658c7790d9932b6a4b85f2994f09dc9b34ca186f60a6a400c065046518c611982350c621a6c4004c8382e614c262cc09918b131962ed8063081531662fe8436989f1774a684baf8bb617d2450c6af29f11f6e29193c08f2b0f6c1ba86be8b1b0f441e78da884ab1fc4183422f845e2ae400482551bd633046898d9f007e03846e387950fb60b2c2c6480b86161fc43e747db80120964734458d90161f3c111858d0b160c2c3ed823090174c7c3f88c648f2b2ae46f58009068e3822123c2471b8d09563ca822f1572002402185c7101632d465080e119720d1c12a82230f9e4c7c3f8830b0b2208d40308065189e331c20f8cdc90170f441e788a11a0e133c2698df5101637fa450c8a1175e31642678d2e98b322845d78d2f1e0a134c6cc8f1a975f316400485dd04b2171c0218d0b068e088c3e7931f175d316600482590b8e010c26784d304461f3c98f8c59036200242ee8bb51c3531661e883cf078a316438e871b05563c2a62cc3cf07a20f14788871f05563c825dac347175f0b2c11848a19b3e0f441e78d03099e134c6ed8de5101706c469e479595720cea340cd9f1b8d0dde2e3804307f50dd640f88ac86130c343fc87cc848f0b2c004422f9572355c6a58ca7045e091c1e883cf061233e42678cb086130f441e781ab078908be1178d4700120d1c1e883d3079e354419d833d061235b41fb80ed0cda12f41ba8ccd1a810dd6026800904561d340ee83d3079e0874ab180a10a5e00b40d6825b07b2045c5a1808504f90c2600483470cce039418587f3100a096c1ec8374848f08bc6a38009068e0f441e983cf0612354419d833d048e1a2c6b68baf176a13041cf8d7b035a2c02123cd511a8e0f441e9833b067a1a2c5d78ced06fa091c6a043098dea0c246b683c306ee0cdc3458cd686ef08bc6a38009068e36341a085c30cca1a0402680ed1aea228408b880b027605441bb826118b10c2626384c11b1a1c746bd422f9a8e00241a3822f02760dbc65683d3079e0f445d58d9f05163502117c6b319ae01343ca8d4700120d1c6418d8d0cca131c2668d6d1aea35ec07681ad022e054462c958b00c209846cf8d4100fe00241a3879b263e1fc4117828b0611320e6c38ced1ada13046bd81ad19e60cdc6a88afb06fa350464185971763169c3484afb87a20f4c1e78bab17620eb457d4cf38e3a35446cf82af1a8133b66c3874d0e8a0774076866d097a33b46bd852f2ac6350467983370e4d33ce1e883d3066e3544380837d176133b633680ed097a361c1e887570e8a0f4c19b8d510aa235a434885971906360432a8d410c960df45d64cd799f2132426984cf1ada36346bd8cd70e3a0cea66bc66d1a8e00241a3822b07a60f5434885971b02320c1318d4104fe0b2c59b47958d661e54aba8cf88f2b351c1e883cf19ae36342668d7b035a)))) (q (q (ReplayFast.packedGroup 6 0x1a6c062862f0bfe035c35b884508fd27fe4ff8d0f1a5a347c69d8dcd099a345a6f2c56f0ae217742ed8d011bbf4fdc68d4dcd855a34a46ef8d230a2a34842b685710836108468d8dcd18ad377e1f8809907da15bc2b6937b1a124ecc25c82170b42037c00f842126fa315c68d8d21006211c4031878b105e3192687c9ff0ad615b42b88d0f1ba633346ef8de5083610846fa8ebf1d06321423880d714ba14d452d4df593fe343c6e98ddf1bca130c766841b08423a743e38c9e9bcb33346f24de9990a10747414de59e06130c7694de39e061ae470c4de18e861d443644ddf9d7a33342618ea29bab005414d4d858ade15c42ee85db1af736849fb8e529abb15bc2b88db327ee3a1a699c56f0ae236fc9fb8e9c99f315bc2b68cf89a1f333476c8eab1a1e399c7618ef10842106c6994d0f81620fe42324cf38ade15c42ee85db192736d49fb8e8a93ff324c4ff8dd299d7182431449ff816211a46798ea71de2342c769856b0ada15c428a8ec113fe035c644841d1d0e11c460d8541093230843128c1c93ff02c42b5856d13fe33aa679c0b108d2342c2108d0f1d463aac74f8c7d19e6035c2b5856f094a14d45334d0f8842106c6858d0f1db23b0c699cc8d0f8e3a2a687c4210836342c2b5857119e6145475f8c851d06035c238853514b933ce2b5856d19e602cc4ff4cf3867202c40eb856b03be15b42b88ceb066e06e458c8b25092a35ac15f8e3699d715ac0eb81df0ada280453681b90a821c6c5394c939a1602c40eb81df0ada34b468f81b51a46145464984c11a2e34a42108c571a42035c5004c939a3e34b46858d230a2a02cc2b5856d13ff150c53645f18f1a17c23c7c3311a910ab677b878f19e639b46858edf0842106c6498ec71d220ab4784845d089e33ac75887c781ae11c468742ad99e639b43c7841b1d223b1c1568e431a163b7c3a587430a6627fc22f84531e321c9c758870108e21f1a4ffc53319e639b4763878f0842324c1568e431a163b7c2b781d703be15b467581b901ae062c4ff84a514010ab63c782ad1e12357419b8d329abb1e3c68584c51dbd0ab63c7856b0ada1c742af81af1a663bdc6798e6d055a1084649813d1c4133ce3c78d0b1dbe15ac2b68d5d098234cc7848d7b1c861c746794d7b9baa36146bd82c11e3135ee6ea8d850f1e342c76f84c11e12357469984611af633aa6eac78f1aba37526edc0650bbe102a6eac3391a651f1e2b68571184214542298eb08f1f1f1c3c78e6c9b7b15b42b884710a2a2c626a5c56f0ada12e49d9801f0b424df23c7c3f11e3e0ab42b7856d1a9634cc08284cb09a203fc76f8ef71e124dec6ea8dfb08ba106c2108f19042e113c6758ec71d22324c75883eb00c60264238878f1b5320ec62c4d4b9e3e333476f84c31e123bdc22e841b084233ac7638e911926035c6878471089e3ac2687c56f0ada15c452c84a514b51f1e6d48f1e8f5f217c3e344bf8b2e0a6a202c06d26f90ab625f84051cda16fc1568eb10bfa1ebc6878d5d1b5238846998f1f199a3b7c2528ef702a2324c01b889f1a96208c41593330f4a10e4005807e9b53134c2638da91a6510162028edf1a1e129425f8615055a3ac43aa87430ad615b42b88ef708363a44763865508e2306c60e849914b535b62fe8515086510166668d33055a3ac42b7856d09724ecc00f85a126fa3a442028dbd1ada3c7c25f82ad1d623164675845d1bb510162b6856f0972007c9d985a126fa3a446b68f1f199a34cc1f8937b1bf603843328217097e16f41568eb10bfa0fb4687883d10761f2c26884051e121174675809900721e3a6b6c7af1dee10845588421192612fc710841b1d22352c6b685c1006a549cab74d4b84da35b225fc4bf19d63c646a58edf199a342c6998f1f08c2376e2688f089a9712fc6758f1908c23c2478c84bf19d6130422f8e6c897f3c6425f8d4b1e12376c7368d0b09823b7a6edcd4b1e120ab475887af0ada15c47638d0b1dbe14542628d331dee054420d8c931d22373606b847114b5352e6e68d4b1aba34ca6a5c7190f5e15ac2b68d4a897f3c6478f84bf1e12376c6668edf08b6131c7364ddb9e3e34cc6eac4d31b9b116c73644bf9e3e373425f4dd3816211926e6cf1f199a130c76f44bf89a234ca156c2ad1dbe12fc6668d32897f15bc2b682ad1dbe15c46e68f190c0e11442268e6d0046134c25f866d1e3d37366e98dcd19d5374e22b84531e12133c73642ad855a33ac22b84531e1213047364ab586661c9a156cab51a660ab478c8dcd95760ac46f04abb8ada15c4056861108990ab62b685710c0e11340568de1055a0aa472183331b092ad62648e6d089e131478449eb8e3a157a3d7cef71a1e15b43d78edf157633ac55a8eb11b9a3a4420f8ec71926035c25289ea956b343c3d78edf1b1a2ad43aa87430ad615b422a8ec70caa1294566cacd15a9373668787af1dbe36346dec4711d8d36362b68571094a2b1a56ec0d708e227a255dc7af1dbe15ac2b68ab515761bd42af845d035a39b42648d328f5f2ad46668d330f5e33ac22e8adc8f5f15b49d985a70ae215bc25c8023089a3ac41f685a1003e4df47488ccd1a6619b478f84bb1bf6085c06f856b156a2aec37a855f02fe3bdc01c8099020e1ebc3c3806309a636346494da9999a3b7a6ccc6150e192b362498ad695772b3478c8ab50eaa) (ReplayFast.packedGroup 6 0x17e43258d0f1b0a106c73f4d0f8b160fea684c7430ad615bc3a88d038d921442680c56f0ae238349fb8d9a8d9f0844184887f000a1b3a66bc2712ab933562b7857119ad331e98f879a895715bc2b884aa996f164c003811f199a1e446b88cab08be11846ad84c11afd2eee05082988dfb047c37e8ce493ff1e9441a47918b26333408f82ad0f22326c65b86fd198a336c672845119aa334428a8bbb08e227fc6654cb78d66333422c845f08c2395c72f8e670a2a2eec22c8e571b0a16ec2b785711cb611c472993f71b4209642fa88910fae088c01a8c71083e398a5ddc56b0ada15c460d868b16b7150461047cd84d6315a3c8cc9b198e1f342c9811f055a2d6c3c8845f13fd1e462dd8ccd1b0a397c6d08e0b066237b433380e5068e0c2c3f9879126421f4c11a800104452d6e66387cd0b26333408f8bbb0ff22d6c72f4bbb8b26333408f81e50ea215b42b8845b08a2117c6728cd5066233446578ccb19b611c465b835d0a2a32ec1a38bba998f164c666811f1936331c66d845f1cbd331e2b8856f27ee326c3e68593023e15ac0eb81df0ada2d6c37e8ccb198a33942288cd519a20cdc23885150372306c2a18dbc96b715b42b8845908be395c72984611cce396c28a847116b6108c21280912771326e3e682ad18af16ec64747f9998e33123e6c26b0559164e003811f055a32946f28cfd0b76164c69b845f1a2e010c1fd88250f1a3484380c5bb04d631822f8c56d0ae2028c2264593800e0adc67e4007855a001c3808bb51bca164c685845d1a46345c2dc84611a6e115c68f85fd07de17441978d091a1a085c33380e50f9a1f2c3fc88290616227c9b9834718ae09ec6804593976a34ec5da8c9b055a16dc6f28701000e1d543a1845708c2347c69b86551a420fb42fe864b1a0622042c985f09a0715bc2b88213135a34042388dde8b27164c44b867d0c31326e2b7856d0cc619946918d031a112ed6380800708c20ce43808007035a1d2c3a1856b0ada157c1998722956b09e444f949718f11c06003811f0e0232924ffc41b19c122c60a893b88e031bf467882ad0eaa1d0c0eb93630cae19346668cdb0ade15b49e982f511611bf6663845b1989001e3a58743000e326c55a86fc8dff17745da46fd9936001c68883390dfa3c9478987011a1d1bf637e86fb0dfe27fa37ecf0f0dfa0ccc71f4d119936001c3aa87430cae0ab43a883390d92075c3a193631a2219347928e270d720bdc6074d119a2215ac2b68c410a6a3112688cf0f1e26387432686b9188d341675b85151dc5326e69680071a6e326c69d86fb0e961d0c3908d37055a1d543a181d70cae193453e82f526c6303264dc0071a6e0cd415d8d10800f047c0038ca508b2501468f82511a3637146828d3b055a1d2c3a181d703be1d4419381b71a220e5c68683e3193534161568d3b0b6e3414300821507da3794684866511021e3468686b90be9371608f8ca508b2347c68d8d050c0208541f682ad1bca0cbc19a8d091a220df46858d2308be35142dc8d169a8b039433383089a3717343a581df0c12028414d8d45072a0cbc68d4d458c12028414d87550e860ee45f64d1b8142535c304874b0e861c94a018628800f17343aa874b0e860ccc003860906721c945f6c65d0c51001e0038dc51a360ccc0ef874b072e0ab43a1875106720cb4364872508be32cc65f8cf7196e2fb465d4d1b88be3392003c333055a0fa42dc8cc71a8a1164003800506720cb468d8eab1bba33cc71f8f131bee1804332837d0611346e11084cd1a360a846f34dc58666077c3a58397055a1d0c3a88dcb1cce38c419c832d1cf21b243928ded1c162fb637f837d0d722fb26a2c2ad2952331c41294050f1a0ce41288d4519e6387478986b92735351666684cd09823baa08fc11f15760ad470d82a31a8a0ccc6e24e1b85463412709c64b01ae22c23e2c7c5118137fea4b939a9bf70ac46e548458ade15c42ee85db1089047e15a811e9aab108462d49eb9cbe108464248b18ade15b44f5411f823e0af44588d551b15373621084669aab0ae44ffc3331c9122c66e6867913fe047c666856b0ada22c415c8d55035e1c7c2af48b18e96077c3a8805306661734114832d072a19dc4588dc585720a8c6e248b18eaa07a43048297116208ec16d4df588e2376a6e6c9ff023e0ae468d86b70672355268dcd911a1f0ccc7264c498bba0184132823293d729bc2528a68917315bc2b8806300c2211674b93f71b751ade0d7856b0ada27aa318c609053512ae2ee85db049334fc9fb8d60823f347c08f8d2108e2348415687550e8615c4124411f9a3e27fc1568d1b023e18c468b84ab08b634da255c5710ade4fdc680841d18ae018413280311a96348c109809907da37942da85fd0956222463c8d2089571e1c255887e8c63346c15685b9007a0fec412878d1bca15c42b793f71a02097c2fa86b31a52107c9dc8d2118ae04ec06b88b8823f346c4228d17055a047c62b841f1a51047e01e85b90ae215bc68d93f71a02084c04c83ed1bca31242b0826500c21adc1fd8d3b10462094685931f26661e1c3c68d23046a10e408f80e50bea17cc72085ff0eca18c2422c41d18ae0ab43aa87430ada116c6908d370caa035c3258a6e8d6f16dc0308265006202641fd88231056209498f93330f4a1e3411a8233087210d403e85f50be6)) (q (ReplayFast.packedGroup 6 0x2b369dc8279027a1acc9d347c78ba2315a07fc0ff08422b3422d845d0f8e21146bc4cf399ee0b0c792484599c20b0c77e47c781fe108407d87c703ca1d0c0eb87511b6609ec19a832f02b21b3470c835907c60d9a3e3c75501fe1d0c2108acd08b61954227845d04920fac02d87510ae21b1c3e385b71d4e33847608efd08e2192c2fe8c59185219ec4d6946e8f8f36fc202c27b00ad03fe07d82490ae21014422845d089e3d0422d8d6319e603fc6558d671b161f1c6b54cf398b6314c1618c9881ff018c1f585bb04e203fcab7879d0fa220da07fc2710b76084402d813b01fe088c3e787d10f0e1e342fa86b327723a9c04c8ce0908b33cc42284c51ae2321475f85bb04e200d40318cf91a1201fa67cc79b0f4a4cc44488c6518fe11c477184511d4521166bf8c8d1d8616ec1388cf90f4a224463f884499e715bc2b685711a1612e49d980230b4e113468084d11b22327c75e8cf31d9934066bf8c8d1d863aac679c27108e2557463288330fa92b365668d0b1de213447814405849210042028426959b3bc44f5c4c51da510161248acd1a1610141fc80fb0ad615bc0eb81df1562144419a868b1a0206dc67989eb1c3a09e464649eb8ad615b42628a8913d6342609e8e1499e715ac2b780fb15621444359805b0bea223c3d18cf3098a33e2680c56b03ae077c2b6845d0366157a67cce1d18be3232679c9eb1c2a317e0199568959b03ec1248401084e16963a1856b0ade1d442d247c781ae11c43258a5e8b4b2ac4681440581f6075c0ef85710b6a16dc2d28c9f1e4a117c22d8451036a33dc7898ebd080a3b322d2cd0b0b4a211422e844f08b633c464c8ee31d6e1f1c7654845991a3b64787845f08a2339475587c71d85169668583f901f6075c0ef85710a66131476989eb1dc6117c2288ebf19b606d4751840588e2035c0c389fc849310142d28249000e33cc0038d5d01f6317c3a1856b0ade1d442b68e7f1a5e3404558813d0a2235a43648d0b108a12945668d8c99e7352c42284c91aba106c55a42498ade15c41244c558d664ee22d2c5a519e6211426484c51aba2ad420d8c5499e715bc2b6840518be00d402d84b92766007c2d0937d19e532862fd85fd0be2369a55ac56f0ae235ea2d2c11f19aa164c2dd840518be016c2b78571199a21142d293f7194233e47298cb71d2e340455a8e7e99f3047c66a8593199a21142b8856f0b7616949fb83ef080a317c138821100b60fe422f845318aa3a5c73e8d630a2a39fc2fe8d3d18f2129ca4e4ca19a66130c2638e8b08ba394a2d2c593199a21146d28ca11a66131c2d28d5c9943101462f805b1942368465b8dbb1a022ad46d54ca19b4a106c6ae4c559ca63a2c22e845b19aa0b0c74b45a588363682202cca11cfe32846d287550e86075c32e8651080a38d41f185a51ac209ec680827518a916966508d1f080b328420283351ac2016c19b8593007e332a255c1ab2949101620285a31a6612ac2d28ca1883e3572255c56f0ada198c332884526f612aa2d2cd0f1ac208446d2806b1a6616dc20285a50b4616842cf805b1a36342408f859319aa011c67c85f1108a39f41f7887f0c02373c050802d01be03ac65084aa9a13343c6848d609a371f3c2db826b0446010c68d4d0f9b4a10142ca8c5784f601241144405880a369468784ab1b3a211462b8d61000e09ec26480571ca5315e2028c571a37346c7294c579a0209bc62b4d1b88423572687c4051b4a01ac02d875503d207943a8830506b20934127825104f6358499c85bb1a3634cc68780e1007e088c3e78d0b108a199c65082b519a9328655d8e7d07da02843f8821710fe0c342fd8ca09a1f369413d8d61023e164c66a80a11a1e347e1598e349a37369413d867906820cf407d811f19aa0284687c1ab29a5342601f805b19e739fc665c5bb04d61c04a3a822298ef4ce412744ab8ade15c425547918d16157a02dc5db0bba016c6ae44ab9bde4fdc6cb405b8bba176c02d8d9d18ee12ac3c888450992361420d8cca908b15bc2b88dad27ee3a0a3c8c4ab00b60cc42c944ab8bba176c6808c7718be09e402d8d9d0b16175c69986b919e6047c003859319aa12ac3c880350276088c68787d5108a1e8c22f8d091b0a131c7414cf38e861d443648c770ad615bc07d8ab10a2131de02d8d9d0bb6107c7418cf31bca132463b4cf382a21e4263bc4211b09016e2ee85db0bae07943a8835900b6379468f8da519e600fc01984ab1a2231da679c5dd0bb6016c6f28d1f1b4a07943a883590bae346c2558cf31a2309ec9da4cf380b637946888d1f0e861d449dc86c91997176c6858e830bba317c3aa8743099213146c28cf308ba116c73f8ccb108a19547094d1f8bba175c2b7856d0ae24fdc9be841b003e361426484b91b59346e2ee85db1a0209bc2c582230fa21e343e988070faa20a43d1805b1a22379468d8c5f027a4ee435985f906f20c040414d1b8b1610841fd8d849a2307943a883590bb617742eb8ab1083e369404893b480b707943a883590bba176c680858b0bae03ec5da84ab04de1e4409d815118be00d411187d50f4634246d2807f00b60a1c1264d09a6fa016c03f4c5f8ade15c463b93f718bd1e462ee85db1a0203ec5da84ab04de34249dc86b30f2221146878043006a361420d842118ed343e2ed858b04461f543e888290f1a) (q (ReplayFast.packedGroup 6 0x89c74882a10e921d0439183df1d2e390c13a8e6d1c3e468274bc74107be3a4e17b82f905e62842748c74f0e821b241ef926723e61ae413a82271d153a3617b82e517153a2e5b482f716ad39f632891429cdb097c13a916a9cb300dc727c0611892331e663807c9c9b17747264e238ca2165c2d98e35054a43bc70f80a121c60a642ee825f0592388c88a8e4d8be62224447931f10524cbc1fd4e239c6a11742298e229c971fc41864e49a742119a721cb6b07562d5271fc03d195b32b41fd4e398bba17ca71ace3505760ae47eb4e359f8e0af48924e1f8b2e165470f4e238e921d043939121224a193415290ef014232fc14c82d121c6097c6f38b6b15d214fca1f8b649c432d641d78ae49c3f0b44125801d0531387616882969c37038433283089bdf37bc15d82a1238537be92782a5234d379e89693fb16aa379617c8a10891b01c42464d4587de35126efc74929c137760fd93b69b9f087ca4243218b5a0c82566c53515991bfe12f86fe98f316d463c4dc5807a0fea556c75d1559329e2da8ca69b7f1254a644dbd8b7255aa6ddd5092a0536d63af94fa9b5b07d4a8c4dab8ec25312461d5411185238e17188e29b4f00fc1114da5841205526d0c53d282d22de29e88b68af3158c2bc48af8ece22ba688c78126c504ce0998d10989f09946274d9b874e547a6cbc55329c936360fa946c9b0b1544a164d7b8aa6514a410c76f10412ed607d8bb487c31ddc1f04d6981b2036c79448e385be238a6aec01900364f5a6aac5b9113d34fe7b9826704ea3d5a69ec6af29850d3634d834c9a77153ca324d378142027499c4d338ee21b32696c1730a59347e103858293c70dbc1b189e29a271bac6894d1b83b207440da4d1382e612bc2a9852c9a2308f41ad4d0f84e63dca682cd0501b6036479b4d059f22035481e4d01899a134c86b491b83f2050248cc919123616c267cc5630ace30da678c4a50a7a432231ec63d0b6133462a5843d2962161c0e781d30a5e1d243f04cbf81420a6a659c0c7294932be3be937499431ba418883b918ff0e540ec8354969f4c5c0aa4acd86d652242bb483783ea063a405c1ff092a1eb23c8c1f50321129e6898cc488631d9ca7a42118422129c2188ce0894f129c22e84531a160844124856d0ae23a9c7788ed30a2a117c6b18efd1d82192c2388c1c894f08441248401084508461088791101639cc65b8211094e1e446ad803f00b6332c72d480b8422129c3c882b71ab51e4607f82491016018c25387911a1615ac2b68571023e32dc6b188371b163b2c678803508ba114c7878eb71a0a11c46328c1b183a20d424c87a500f920de08f880b094e1e4441b82b71ad520de2da824918fe22249988c6508e220dc6558cd115760aac659483788a60adc6b3480b8842342c124856d0ae2321407f811f18a6117c22e84531ac632646468c7d1902192c238851518391e4625382110f2209ac6a6479184de09e46aa8d5a8423129c3c8821101fe047c65b8cab197e0b046784791842203fc1fc8593196e1adc236428387160d62108c249042203fc2dc856b0ade001c2c98ccd1ae23854021826f044655acab286b3190a0544288421185060844124879104a203fc2dc856b0ade164c65b8d8b0086088cab587d50d661e8c288813b02a255bc64c47918506084412485b90e8615bc0eb856d01fe164c65b83370662362c71383e31bfa010c1378b4f0cce0394111956b06c6202a141c5d126e6092414183f9080209ec212478f8ece5432108c21104ea09441358d4d0ba24dca108c211094f03fc0034211849203fc2608593042215ac2b680370086316c6bf88b1035a1e42108c5b907d6016c41b8acd2662129c43f8211042e1e3a253c5b900b6129c333840d00c60cc46318d4911621accab54acd90460fea41bc5b90bf617f42f88d672ad6088c3599565116231f2141c24907d6016c07f811f000e164c6578d3f199a08442dd8dad106e366c13783311b2e199c1418da1159a32dc1118dbb0f9e328443f428381fe001c69f8db30b26047c6578ccd1b5a366c13787550e8615b4229845d08be10846d38dab0caa36d46dd82830a2a192c5b248379b7e131c26188371b41315609d8c54959b010402180071a7d20de22e8db48863047c07fc0ff049254942188d0b159a00fc2dd8837099238541379552906f10c46858acd007e16ec07f805b03ca1d446d08e5f098a399c7318e0b04de088c3e8878d1a021acc67c83590be6396c337864b106d34063e8878d0b76016c2fa4cf980d6016c2b5856f0a2202442f98e5b049a192c2d08837aae639ca218cacd044203fc07d856f0ada10c473c84cb1cbe0fdc9bd834088632b3401f85bb01fe03ec124805b0ad615bc2b6857109a649046df8f0307ee4dec25c93b31c06037c011801f0b4219842d3844d1d7a33e41858345049a0944ab586b30a2210c40488c9e886316ec10883eb00c620dc3e793310f0e21fc2188c6499f355443fb4acd81fe33e45668d011ab634262698d909a0303ec0f2856f0ea215b46808da11cbe0fdc9bd84b92766398c1ac801f0b42169413d824c9a0303ec0f2856f0ea215b426992411b7e3c0c1fb937b276616941ac85a11a212b3667c80ff0492342c72f8d711b5a16e402085d11da6315c70a80fb190a2ac45664cf981fe092426484cb1ab6368473c87c72a49) (ReplayFast.packedGroup 6 0x1d041ef9363167e0ec41de81ed077e0e6c8c783e50c8a0b644f1826704d20adc7ba49e396be28645b58b4b15d22d9c15b889b892a1f4e36c854528190b666f2874107be4d8c0e8874f167e074c2cb83b1197e0b641ac8329068a463c1eb85b307fa0bcc4f187d50fa620a440383771136193c76f489ba4023e2c44d90ae9dbf1f543e98829100e0ddc8fc8f87214a226e09e837285b30b543ab889b00260b624f1c223053e41d244ec2f305f227d244dc5970b2a226c1de935b017600740638ede91371d5c3a083e327f6074c9a080bb05aa007416c45d3a7ee01c416a440d8e82226c2e9889d13c64d8c0e88227081a3f5c13f82838b2e16543a7806b05a23874141824e881b089c2cb80450e824d6c9b1820507fa4c842ea915710d6028c01181cf07ca094475684630e3a16642d987490abe14c49d484dd22c2107c9cc8cd30bb62224447933110521034746c00107f5278e4f1889d044e3f5c7468b889dab0e2c1e24ec7815a119a4f1c89b0ba6227411389e29cfb0bdc17c8a5493c72e2413f82d11d8e39f411b85971d5a430c04883fd0baa2e2432287490e823bdc347832b13c6161c22b81b126ce3b541e249e3a1ba29844f18a529d8f444c15290ec9cfb069443580a3004607445c486450b321d3c04883fd041e118c2a5857f097a108c27b93f680d31d5c3aa8ee7008a3b1c03486450b36165c3a482d501424d049b3802d03621134a78852c913b174c44d85970e824d2c6f283e526c6074c1048b3f113a2cfca0c86451b7639f413a8b5f14322d9c24a9322913b01245a38093076222729a5c5d311361d046f2918f808a4d8c104934b10d535a63b493a48ba7226c6b493b30ba53a5e5d282e314f5174e9db8b3f059216cc2e993431fae36eca0c82731c3e3a5c62485dd263e222477b942d0d724c242e785f305f219348c7542d94360be45b445d38ba617443a7874126c6074410486c9285a505c1d88e48a85b50fca3282f1152e2da41b4942d1689519650c8a7b28a70dc44f7543f85f20bcc50d89df06d22834a16c32706b1505ea0b901305464682a0ed015057a48baa0cd5072225505e15e82a51fd14ede6f28b89050a0b441138fd69ad3226c9db93b31ad13d5617c82e5145227dc513878f145935a63a785950e824d8c1028b3f282e0b240e985971d5a3d546b482d51e9f0ec465f4d698b2e387c6b48f4f1431505e0e8804f01763b1c193801d06b209329dbcde52767089c1434b8997120bdc17c82e51445485698292170c9a4852896c07304993f5e8968fd6a74b07e4a0c5321a64244c29ccd0f3054a44d29bdcba705c629f29bbc09f1e154d9ea6981b108c54d6e65f83b326814c9e53d82f518153a5e87582bd1f8139f673e8dba967f2cfc17c82e505e6282a6f2ce9711520bdc6f25323a2860af47e75321854a43c298ec5510e413d3e7a7827722af455c8aa4f5780ea092a7a6cf4d04be3d5a920d3770105463e72c91309ad3036c6b482d11e9d45868a782a521f50dd61ba83da9faf44041518fd6a2af0a9487f4ec9818e3b227aac5970b663d548a090c321ca09dc8a4c5dd18924cac2f94d699ad2036c5dd8f4f9eb20a947a7512d857a0a947e150c3a286430c15e82d117763f3a782c76903f23c1286ec2f517ea125460250c3a2860a9487b4bc3823a046c5e150c18d362ab2856c2f5180a2fd460581ff018212543b3847f298e15f2773c1db1dce0b5259fcb3f14320b7c5154b3f85c60bc459f4f9193de0b8c5524f41980214ec6064f378dae36aa673c7bb12352e265c48ce69d2f3a5c4548a189c9f00cc7274f1f8c9a4a1278dcf1f1e353ade3a487411d6d3c86967864d25a134068568d0121bd3c7e328864f21b93c6e861864d21813c6606c8fd29e2b54fc3db4f118d36046c9aa4f0b833a02ea033c0672a3520ce3ef88331ee1379e1008de69e131404a604f05aa1654f41ed4ef78e821d3c34686c89d5b39f475691549dcf0e34054944e9dbf093416a4e7d8c9a39f276dc1f91bcd3b5604f83989d97078498b8ec981420b52763c1d3034a4d0416a4ec5a80215f275bc5570e41388e9f7935b1041379e3b79473104131fe9d2807c96ab1ae4978489b9c46226c15d9123054a0aec15e874107be165c3a4874f0ba21b248f89025235e32fc050829905a245ec12d8de716aa089c7458363168a0c4463f4b55844e2d526f3c2bb1bcd3ace11b94369d631a6c3604ad990ea1a6c56c4ead8c9e4502748c0371d213a7e06d911a9d2f0bd41788b549d2301f4736d377113d390e0b883949bcf193c926489da83a0b5244dce2324c6226c8aa8227245a0f643a083df0e921c8c15091d31c3e463c12d8de71c41226e2e891548ca7194c36088a7113521de43b889d0ca5388e2cb8e4305760a9473685d11c6a43bc050829905a209fc711911a9cdb390c15282bb0c9a165c3a0874f0d9239b471a9127220e43bc05086b904ea0a645b48e8d85a209fa736c5d3044e1d3c3a086c9054a0aec32683df1cda09d45aa8b6906c60dbc35c8b45152e46cc0958e1f06b539b615282bb057a19342cb85b323ca40048c880a11c3e0a648b082c904be3932721c74107be165c72185d1224a38d488982a104ea0f6488080a105320b4413f8e7d16a9390e3a083df0e9e1b2472191252226455c150827507b21ae48808b57181609fc1688e8c9c87))))) (q (q (q (ReplayFast.packedGroup 6 0xef41d8827f05a2023c09d85992a4e534c0118325022e0d021b8c1fb0ca601a42e4840d2a3204ec2e6859713c655041c1837106d22d121c1c76703f6158c32282c90b661d0431583832ace286451e83cb0d36189c53e847d10ea2214a0486d90a8a291c9888a0488fb046c3dd88a7129e050a1c1c1fb0ac61d9c2be887510e21ff44538953168a2d7c50c847d0796046ca7593b71d621a6c0608dbf0dea0d3462486bf11061e5c2ff86650fba146c1c186e092a707ec3b3857d10ea229c1788a3d29d6253e13b8eb088fb07ec3b3857d10e2210443a88a70ffa158c5a28b5f12a6253c50c8b6b0796046c9db8eb10d36030423e8ec5069a177435f953f110617fc70d49e38c8a18543a083df26c60e6c1d883bf077a21ec70e89e328ca0bc4ab38b4b16d61f4c57449e38e824d8c0e783df07361d24a92952708c211648c7852f1ee62d945b4878f15d1194e03485c9081a54642e6859d0b36165c2ca87490e821d3c3298647167e0a1c13f83df26c60224047839b07620ef40e781d3049e544414b88af888202bc05884610a5e3d52329c0690b9254642e689e30ca622bc13f82d11c9e0be453b83691475393e2e695631c9d22be179954a8ca7278c322840d00d2173430a87410c5645141ef839b07620efc1de956904fe08ac32984990ca2298424988af1469194e0fd82f90ca6292453f87d3140d194e1b489f91482194c35c8ef6aad350b4179836905f228328a2c9e30c8a01a42e691450932298424982f3142628d4ab49484a28b278c32282c900d2173430a862b05b209fc1688e4fa21a0a7c8cc42d983f61daca1682f32aa21b3c17c8a0d02360b649db8e4f1d89278e322840d00d217342e486150e8218aca62951907be4d8ca1683bd03da0bcc4f1954b2aa2124c367910d0d724512ab4c077050d559e1789565892a2d7aab1c651233e0a7c888555da2060a8c7ec555585e22812aa9c2f114e9554617c8a12aa970be450b554783f607dc50b542d85e650b29b5d36b281127fe031954d13fe01f2aa0cb6905e229eaa9ec3250681410682086b9208954a653782e31739549ea928fc5053e3fa2a92c2b5054643b2a8fca7505c62e7aa8dca0505c62bdaa8cc7410e9e1b22a84c2e505f228b2a81c2e505f2287aa7dc2f905ca28a2419c8331001521608d876529d653dc32887bd11563ac2206c40d1bc94ece3b08541281121de2888422881b10349d9809110ee23c64f782f5157d21de03485c90e821d3c36493b31712103403485cd264e21dca7d82f5171201dc2e688f10236531451e48f185ea52146b44877881a4ecc993807700d217343a0950327da2c445298b890c8a2fd42e688f100ee1d04a84887703ee03042b483cb0236050c3db879702ce3004a8ac54b0b0154260fb80770e921d0427e8bfd023a1a640a187b710b6138c25193d30a96161c0e7852caa07294c5c48645264e301486e94eb10ed53eea6294f986de0d845e454c7856644fe15c8fd291e30da443bc27f046e2eca37bc545075a388a206c40d1bc91b3e249865383f621da206c2f7298e01a42e487410e9e103428486c6881b2e2432294c7276601dc03485cd0c2a16cc3a0862b01220be473e8a4b13ce1d942b4862727da27ec0f786530ca25314519811b06d21034758465393f607bc52b8251298a28cc1b4869b02360f2c3b288f10ca6050c2f687b70f7a1feca9f888311560d3436b86d50da61afc52786cf0dee152c89f54e5856a40f2329c7650ca5532609884bca98f4ecc03485cd0b921d043a794c70d9239f2a63c2f905ee29445c48645149601dca63809113cd531e2498b8905f20bdca758a33298b08dc13f53b3a7663792a61c311152152ae08d834c8f171e743c5541b83ea0e8ca0d54978a5e14a40bb93a8a90b0eac3138a7ca8eb109421484fd27ed51ce51e82f5176551c66058abf180a51be3b393b689cb1a6427253b783f64edaa36c76b0af950fe3b58574a833153429753b7a8e2542a9d9c0690b9a0a1a98dcc7f19a54a1699f81389f0f1a6c1b486c090ef1dac43b857c80d316740344b4fa9560502206d35102850b6624994ea850716742cd8b4e80d30b6420682210e8201a49868f87050e09fc14182d103a2470e9b18b88a373050c9a886bea2bb036c0a15157826e0d6a034c2d904a210342cb915727660acc15b829f00d22eec8e985b3263620943c68cd3237e107c8e4515785b210348ab85972766011415982b7053e4574927935b2385457632892fd26b6474a8abd3b705b24a145c4840d053e0adc159806984a20ff4a0c82c90b664574169806922ae45f28aed15d23a639348dc541987fa09442d982d1263646e441580432b194a1620682d9056e0ff412885b3191e4a14328929aa76f0b6420693b384420a1a98dc3fd06ee46e206ed31b01b920062ef8800a74b07cc1d68762a73321a440c536782ce52b4a65534b806a01848fcd52700f9455e91f8e4d24c53e2e1c583408327064c0df81948f8b158c3e28dac9c3f387c97e924c9c3f1934328924e85b3103416c8f8b04a60adc98682b51c3e3f92861c1c5031d42be3a093889f172cfc3228de50e820f7c1f2936303da08144f1c39b1bca0ec41df89e3113a0adc15a82f9141e285c50e876b2a293e1e15982b7056a409a16cc2d908193bde2a28d8d281636d276fc5451b1a4dac0ca42d99bca) (ReplayFast.packedGroup 6 0x279c4f4936307be124c0f6820513ba0e6c1d883bf13ca1f4c4f942d98c820be417b863b0c8a0b646f28a4b1466124ca4042d983f6190417c86450e824d8c1ef820507360b641b483b1077e283216cc74107be0e6c9b1820503f6190417c82f30c8a18ac16c83b1077e2834a429481092627f4acd8a62941b28d44fc8a311482124c3e9c6170fa51906491863b0e9e1904ac58de48c83248c3a0864092a707ec3b387490e8255a45568a0514fa0f0c2ae86870e491bd63b385730c761914164862b05ea07fc86e947112a621d4ad590ac88ff1d9c31d8645059218ac17895b908fe563c5a2447f8ece559c17895b901822d1443893b7108211fa16cc63b285a1d9c32282c90c560bcc17c95510dea283424981fb05b2254c3268ad892df2d7c1788a5e922b24541b4896e9247533c31d80690e825714ae493972b96505cae682f912f60da449155cd91d20da446e54178036009c31d95c10e824d8c10280bb07be18fc03483b1077e0a6cacc9416ab97275c17c8908ab93087410d82d503a64d8cae3d5c712060bd44cd55c785ee0be447755c58c761d3ca4d889d272e5706ae0899d2b870bd448355c185ee56fe17c88f2a99f01a4a67863b1bca01a43a08019043a086c012821905aa074c1f183bd077e02ecacc8e1aa99f4e5c1f983f1277f4efc212489d843a086c10f94ce869b0d343ff87fb10f21ef445285790282134435f4383913a0e0aa16d42d2a810dc61b882f305f22872adec45f0cb156ee0858154ab7307fc24a857cab6f059c3cb50c38a9614b21c9c6350e920c641c94763820607e41d685470ec6206c40e87bb0f86430aadac11b0d362adaad9c1d109ed56c609b9576ab4705c41db95a28727568c1c995af82f20a62ad6c54508fa21d4a0455aba96e20caa40c767290156a6abb93d6ab4f1d041d895a32b4b073c1f155a38c6a1d241ca8397043e0c6414c802727ad460e2a39182ab431d043a7959f8d161b22acec103156d566e0fd85630d36046c1e587650a8a502443a88710f761ff4a9f888302820d34a8586d301fa00cc186806100fa1e8c3fb55998c0618a2acbc171076e0c441ca55958436087c1ab50c3a186050242bd51709b2215c42e559390d222caac8c1610a6119063a795908c7b190431e5591a6c60744abb558fa96e21d2ac6c319072911fe419847ea6df1d7433e86bea6a34c5c9b7491ba6a2246aa5bc8a7296e19e4a7a558b846e561aac4c04d022d561e18a8356ab0b0fdc1f984f2ab07087c1fb86750b61560636c816526a9526ea4d823710f555fe3a0874f2af3140c36654eb83a24d8aa40d3b7290253aaabbc31506b155d62a58528a96f1a7409287490e9e217c3fe94b6aad70c54a21431f863e0e52ab4c1fb020650045495563826a13e2a5bc4e3296e128c1828676aaab4bbc1359150aa5314240af55258d0a5462a64c7411a7f0efc1ef4d0f9a1e34fa8a0d14117192d96a6482f50b122d92a64d49d0b13082c2c4549d96ca0b8c5c3548d87421b64a3ac67d0e0d034606881eaa8cb154429745898a161622a1dc4f9299213ca8b0c0a505313dce7b99160a6230adc89e494f83f6046c4a7530d8f82506a8c7c6d702ce460e3839145a876063a8a0c67d171543961d5836f0ec53f5ea4695349db70dbc76d4f73853e0adc8e44f5f84d6094c7af4edf9dbe450412991829eab05947884edf84d6097c8724ec582ca046c4624e4f84ee097413490e89c3b51d41404e1ba61a3f5a5b5c4a525952da60fd8aad0cfa1ccc6d54b6594a22cee1708a2895d3278417089e695c3527466945558aaa50ca55bd57b0d7d278e1c582968e1b064ca1d870c92a71d9c2be494fa80215da457c6230cb10b7e457894f05de0b7c511494f915e282c1708a10915f0bc417a82e31675226e18893608fbb04dc1ae406980d2196431180688f8b0ef4a3d464783de1d742a2840da91a32e2034c741081a4dd40344181aaa62d9a034c6470302103403485cd0b92546456f87410c5627bc7c882f1152e53141ef83e5155e0e6c1d883bf077a2b6c1e5869b156e2b84546876702ca1b6405987c48c8f10343a093750302103403485cd0c2a16543a086f50c8e0a1c13f83df07ca4d8c044839b07620efc1de81ed049e191417c89ed13ca27cc4ee89e90db21514249940c8c8f060437a80690b921034a8c85cd0b3a166c2cb85950e921d043a783df07ca4d8c1cd83b1077a073c0e881d306b60d6470e8313298a04cc1438647011e22bc01646f585e60be44ef46e1824a138a329cec9289d060620683e503010e0eaaa8ae886e32dac1788a7c8303103403485cd0b9216742cd85970b2a1d243a0874f2a32194c0c08647167e547c74b828704fe0f7c9b18089011e0e6c1d883bd039e074c1279511052e110405780b108c214bca8d878f2a51060632980690b921034a8c85cd0e8219140c08a751846554c62181f70ad203045b394c504fe0f7c5e3822b07620ef41e5811b2a162f9459587ff02ca07320c0c6450ca601a42e4840d2a32173430a87410ac607ec1b894c5050e0f7c03b839b07620efc1de851b0796046c1c18a7b14c230a46238b310182363405981811dbd0e0e03486150ca619140fd85cd081a0dc4a62874107be0e6c1d883bf077a146c1b483828a3728f45df8bcb175a226c57f438380d2172420685cd06e25314143874107be)) (q (ReplayFast.packedGroup 6 0x4d8c52281d128d21b64abb880f14761a6c4594a0b88f60b640c0951e88f7206417182d9030201a43a0847b14161d049c481fb0e9e237c50488e127ae4d8c0e8957713f228c61b490c094174e24a8d447b90320b640c0876703f60b8c03487411416569c23d836926c6074451a8a4114621514a899468946b1d3cabb83592b2a4f5c182890b11da366c2a2951294170b8c3a08a7d0a8a50241ef887107622034a348a4692530fdca9189c890331d0469f881890b7417c152906c90330b640c080690e821d3c40c836926c60744102885b15de546c49589292b51216e3a083df07364d8c0e881cf03da01a442d8a0b16e2287c5bb87670166569c595816516d9282e31a839b0eae1d243aa87410e9e56541ac835b2762560cabb93d707ea239c29880b312c61e3c4b2485b87362e7c5d38a2b0ece02cc1d88b2b02ca2dfa40cc2d903021d0451a8a0b1032216c3e28af490b718e43e289f715de216c56d8af2941728d403487410c5607bc56b86392b4e282c5148ba3171e2dc45be875d0db215a406083cb1ea9282e0f785630ece282c1ef839b15c628bc50f8a210a8a1b641e5869b277a5022571c76703de02cc571816516562ddc56d8b94965715149b58dac95c72db45bd8adb892a5202505c76703de2b6c5058a2f2b5a287a56dc2f116822cf459b8b390a8a03041e58ec495af07bc5cf8ba7167e28ac5b987670a8a046ca04887529021eec8ae4a358e8228d440c87c515ad28d60bf8a3515af01a43a0874f2b4e11fc9b183df2b2a07441ac9577064e35749eb80270176549a51ac1ef0e822e7c5d38a2b0ece1514059940907be0ec4439930d16fd27f60ff90c090b727dc1788ae290334e2457b447b8ece11ea16cc18105b1182e15c818c8b0b0a947fb447f8c160a5a16cc6491712542416c83e529f50b663248b8929920b6223dc1fb0a8611fc0818a932ad20ae443981c50f82063216cc1fb05f20b94517864917120be4172874105b24e244fb42d98c2e1d943248b8905f20b943a083af0a8a502443983df11320ec4a9a8a20830318ec0c082d911e20b640c082f705f2279a16cc58508f6060416c863b264e20643ee4843803a032ca2748198e9e18ec6f280692b8e57049cb89fd0e82206417a876903f2155c9f68a050b020ea408184fd07b629a440d811d19cd20663a7863b1bca01a4ae395c1272e27f43a08a5303ee155c9f69435162216040e7810309fa2ff408e81410f6e216ca8b84a3268a4f4a2c2c84300d218ec23d81810e821d3c9938de52b82571c9cb89fd146a0bd453e81f921ca206444c881b114e0eac3b4867d0ec64dbca7a8a050e6629a4103870709fa14cc2c249fdab1627f251ac8430e824fb431d847b0302303403495c72b824e5c6f293270e9e2c44ac589fd15a62eca421c47b03020b6431d87dd980a0bd453a447b83020bdc17c8e7d05b2294451a874108f64fb44fd447b85ee0be4034863b2b8e57049cb87651bca1d3c0f7810308f63adc42186790cde56d4abe8a33149a08dc3ee447b85ee0be431d8de500d2571cae093970c8a11ea430d57b0d81210e1b4958b146511ee3a085570b0213f45269435039e040c525847b0ca2210c527853d094a435c68392e2908750d40e785570e921d049a294b30a5e19b425a84510e4a340497c83331c3911ee526810308f6293c29e84a5217e341c964447b8e9218ac9a294b30a5e128c25a842b08a2545c97c8861084a210c23d4a3583020bdc17c8ad705b228d45284ad9874a146c5214ad785f20bdc0c082d91cfa294452b89fb03de0ebc081867d0a8e36d445d88bd10b21f0c26c818f094605940b38a43149e152ca91418183020b6431d8ad707ca2b6a56bc18105b20be4506c3e513d9060631d82d9030228341f28c42941b0be40c082d907ca29da0c0d0af0e8234fc50682d907ca0602569c75d15a5060631d86450e8218ac0c08b2b1846311453a949b03de15a43ae80c1178e0f7c1e5869b02360ec4ac08be495a707bc081867d2b692836506949b0eca0be416c86450e8218ac1f283df14ba28ec1cd83bf076215a434d8a79148a54fc30b86d9116a19f43824acb8dae503a546c3e511fd28d63a093ec941b0bcc16c83e52a9527f61b4836f176527a6027934092df1084231495392a60aec15091a092a7464415291f29247144421348cba60e4e72454d5072a091f4e3a487410e46118439246f5856e0a7c83e451b876e146a320c327050d11feab481c508fd146e18c8e4288ff040c9ee42d98c7619143a082d908fe4c9caa08c2914f62b7c9b183df293603041028bc916620f2c08d83b1077e2fa462381650ec21514462447f85b2248c31d86450e921d0431587670c8211fc4f78aaf15960bd434d8abf26c60f7c0e7820507362a3405995b91b7e1e3c43a842b15ae217c29884a3095e1b84569447f8c820b64491863b08fe22a4a39869b06d21bd408d895288ff19043b382d9124618ec3a09363040a11fc51e8a0506d2046cab4447f8e820f7c1cd9363040a07ec3b3863b0c8a0ec41df851b06d2046c34d87670ac618ec322862b08fe520424a80db17b630ac78a94f68a372efc57f851b175a2f2cadc82a5119511fe31d864508fe25ba16cc5730c7619143a082f905b239f453089f126c60f7c0fd82050736281c1d883bf14921f4c53f42d985f20bdc322874105b2) (q (ReplayFast.packedGroup 6 0x24545544aafa192131c855483782ce14e441b4915955e0dbc48a4b0587520e745824b93ab2a36025c5d595026e455cabb8d46970f419cad7906a951722cc0fc81f315152e165c283a1075a2c125c2cbe7073e2cba580c6d902ca45143844a8f96020d8454748139b1a204ca334aa9955224925c0c09105092df633e8541297d2dee80480d51edd2dde032823496e312545fa4b6d8a8e508a5a2c75d240928b6516946696834f3c2d84b3da0de0b2c83b4b3991fe25941748998966f194432792f495f307e40f789fa95eb4b4c35c92ce81bb03742bd4af38a0a528a577c0f709792ba608893ae93bb0c444ee839495c7560ca984a3f947e556456dc36f06d228ca51fca5513e20d8451f4ad9839e161a534c2070cbd289656c8a6914492b6656c82ed05d22ff256ccb8506022e62534ca4d05d629a256bcad715b2302c1748ba495b33e9c9d64ad794f63e9c52a4ad39fc20b2c7f94a83950a0d8c5414aaf922a0d8c4884aa9933e0d844be4aa38a8a3f5a3b6c76d07b52a86021803f21512a7e3b483da953b2c3c5e883a718112a0607681169493178420c4a358c9a4932511ca230ca219347cb4a239f2a193c7d24a0d8ece1da46024a0b955e0d8c55f49fda9f231724f9cf210ca2193c97648b3840207d40fd8a84826704cca88481ba3160b2c8e4480f981a2c441d38bd28fcf5614ab14757957a07bc58746358b7e3a42305c7570e921d543a086348303027c04e81ea82bb05740c087410c1618ec9ba8de48c1705740c0874126ea0b7a1c2d0510546472a1a8c4250852141420c415d83021d049fe8069070a1d040c093752b8e2e24ae093970e9e3acc3a4815d05ea0bdc53d8a3d0fba1d9c1b1820106a2208440d881d10f215e429a8543296e29bc5028d1314d10d461d4839d140a146c523415d830201a41c2874126ea571c5c495c1272e1d3c75986450fce0be473e8a4b146629443b384930d3602440ae874126ea2934048874f1d661d049ba8a33024a191452584930ad21d243158285050e08ac1688239044a182c43a887110be1ff4271835109460c1433b8687066a4e2c52b953f1485182ea36943f03da14cc29a85892966293a0aec2f9025a14140ae815b271a07b410180fb095e51b44fd8a4f10e6150c0b387c10c16063a3f3c74f03020e143a0937517123acc32287490c56302c602947314a62fd43b3856307961a6c0ff80c12b7242b46df887510e21004215885f0c6e2ff409284e30f2e128cac893d28c6f1414a604635a762093a2c4d3172b7600b21c9c32707310e160c08589289a18d431b863b0e8206049ba80690e9e20641c289f3072655acaca85b087271d040c093750c7620644fe80690c76568c3a09375070a203c31d806911661f9c5c6839315e127f6315874103024dd431d8819070a203c3b3856311661f9c5118b8d16de2de40ff869b2a7e15044388578916727f417a8201116527f65118b8d13fa2dba042c20302224f0c0db808b010a05b40b7802d0432087c19d49f392ba0bd447348b3945e430450f480f94520bd4a4e47e785ea1cee1b18a1e870b18d431b863b00d21d3c17182e111e6527452b88ef0b6255ac519838513e627ea1c2c69b0c72292c06287670ac618dc31a88ef11e616c41e6863b0e9218ac56c95a314860a2c36c873b11661f9c40782cd070a0e241a381bf218127ce17182e100d2295c31d8393872615143b3867d152621cc32c88991b3127961888a9113bb07641ac49a18046045a4add07b20fe1ae4838485783b60e623dbc36915a50e4e31a863707360e8c1d789a313422f5c1c985b08ec71b641d28daa832b0dbc3b1418183021d040ca82d91a7e1edc0ca82e305ca27bc0c082d913e61f144ee8a0d032a1edc17189f10eba0b944f7806903020b6440895a713c920462a29469146a204415e87c328351ede0c0819505b21edc1f28aa28f6f01a44f082f9154a0b643a08d3f15521edc3e28a808f6f18e45508495016615146c688730f82506cad38a9c85b32ba417182f5153d06560c08a0b032a0f9416c447bab6e1eda16cca0b0302065423d885705c60b6474b895b0f8a281a4adca0b0302065423d885705c629fc53b876100d20b6474b895b152528d61d79469145b4c3ca9a495b90e22034a3495a71491215e0c082d91416065423d8e97145a0f940c0806917522e8442b87c515f1215e31c8b93092a02cc2a28d8d10e6569c3e0941b1701065603487490e822e2440c819505c60b8452b88f311de1d749eb895b14a2517c4fd83af03de040c2a3867d231e293c2a58587039e14b425784a310ae29324adc06905c60b844778b8911e64f5c52b874903f6256c4fd8ad90a8219f4a5f86d92b46290a4adc1fb0eba0ebc2a2940910e61f0444c81030cfa064c15e8cb8832b2e2440c8195144628bc1b783ab0e1a28a4a2f876313ed1c361b78b68832b2e2440c82f5171a1d740ca8b8728be2bc41d780b30cb218545c691410206151c3864195903218ac5c4863905ea2e0c5c6875d2b7221c443987c100d2256c4ae93d70ad21d3c0ca8af12b462de4a9f86990d362e14ad88b6e832b07dc1d780b30a8a040c0ca4a0b83025324a268b889033206451682f51715206617182e114a911ee1f294c91032060423d8a0b0c720b8c1e680690e8218ac3a78a7911fe23f452e875d27ae15a49c495a71406) (ReplayFast.packedGroup 6 0x21246db8aa90936192c65485cd1ade357c6b28c4d1aed32a67708e951d6a3bec626c52309ce12da3edcc9d098e32742928d83189a11843ed4ca390624cc441d8823086a000c1fd47db993a14946c18c4d0a66328c6db84d30fb5328e2d985690aca158c4189331109620ec411849b07f6192c00184351e391f6e2cc85690ac61f6c24d864b1dc234d477d95491d291f6e2cc85b30ad215944238849266620941fd8003086a328c3ed84571d42552473d4c4d8b3215a42b18ca90b9a33bc325849b108e4cc46db84d3098e31326c1c52519d319447744aa98ad215947004525993a14945544ca388ae3472626ccd919463324aa48cde9553324455484cd1e0d2aa62d984c71dba16642ea93c109a634c22eac5690aca148c757889f10464ccc9e184351e2e02642308ce88a4b32742cc85611b06185462685d50092133426984c71dea3c1c6988edd02a24f0454085251552068ca4747db899a3bbc76887db1d494f764128849253b193c24d4d83a53a360a747c251191d360e78b85cd1b0510262048e8e9e3b3c3467784571d6939de051802c9c5702840164d39899a134c7448d1919eb05445eb4c9d9e3a33d473b8c9c99eb15a42b18e9b1c5633d469c813d10a21e9406d827300014f3e04e80a30fc14f0e2b485650bfa10ca9d6c07d0f4a21429c5c83110963a6e06d849c9cef4e2c4239331275a39dc6db841d1d3536de2b485671b6d4e2e9c58f1ca75b33d469c80410ad2158c78e85b9273b0fec791c8251d7721247914da784de369a700c099086933d667a8f1c9b1f192c24d4cf59b1e39dc7008ebb19ea211c9c5c5690ac63c8e328849a99eb15a42b29333086610d42fe80991e46117c67a4f0181da00b2700ce0127163c025a0c3f107fa2d029c5cf231b1e39dc2b485670ac63c7432584210836126c64e8e9b108e4cc4aa6537986de2ada9b5c4fd182138066c784511ced363e7008d8f253b15a42b183771dd2209442482f909393ba62b48563253938062b485650ace158c10c805326f233d478e85b926d63274328849b108e2124998933310a620941fd8003000a222c21a8e9b1d760fcc03680a3005a03b40758ee91c02199c2565379807a15a42b180d9093a212441294a91e394dae2b4856301b6127442488251aaa3c729a9c66706154d2e3bb83de9c83177403088231c824c7ca68447f88fe55843f053278c762f32991c3c30e514c6e35186c8a61b557415a829f1ff54bee97d824ea60f1e04a0152f9871e5332973c63b26924b9c16b52f585ae4ce4065824c8ce319cc3388758a5cf031c14d529d86ee481424d5241a61e0e2290fc75d0db2519c9878706a40b212c41352038cd619a43ac51fb83e20ebc05981909c331b5c29d8702822b043408a93f49c2f386470b81ea8f13040c0a0878909c547e6350869f0b6147263be9388a31f1a8c8b4c40f268e0784247515d8efe1972272c11d09c945163b59144a2af103ca6e514583fe12642be40838d4613e2040c4b50a6100060418001010143961db94e6a1bf13e43f380b726054306303844ca17f17943ac410f821e04241ea93f503d605bca2c4eb7aa7600b49fa806b05b5340675b93df1a0142be129826722d10b7610d82dca15b14ec25292e4a15700fc1119353020d42462d685af2a6600b25d8c5c9176218a2844c3f507e216a42cd862908c5421633684b6a0ff18bc441507d85ea29ea75bceb7253941ae73e8c0a9ff31564103850b0b053f5e2ca859f0c513e9e0f883af01664d9a41fccbf107e0a6a7d2c6050c513e5610882ac8a1b082c2868bf78ef6197a5e6c7790cb920fe05481b88953018c32685b504ee4c6a008c3ef086e20fc41e801109521f2a5c2cb0b179a0e9c5fb4b3387422cca54ecb851539092e168824a9f1b1dac3b08c0c961b150c29a8b0c964f150c29a8b26838314d40e04ce78b8e339a5ebc1ad17ad2a3e3748a8e95f307dc57c4a0d8eca28327c4c6e7283134fe3bb8d3e9edf1aa4abb4f5f8d52562a7abc36929553d5631994489e9b1aa4ab5451b8dda146a2aac6e70aa93d262f48f569b2f1bbc6cb4f4587765352790c64528410c2610b83089e2b01247594ba19c3a2e82762c9bd094a271270ece1d058a0abc1608fc29c3b38747e382ab1fd538761618e1c849701ac1254c8f8b8e323a75bd2e70992437a007c00f01692a560a28a949d6717341144e598622419a727c2bf1ff1390e2dd8063177d387615882c521dd2e9627380f8960b2c145d24dbf8136556a6d5c3bf2705331e624803100c2331a6ccc06526f13606ad0815c9abb4c542124d47a10a424426390889a0f393c7af8f4c99cf16fc2dc91548b8316ec2e085c72535092e2f1824a99730964021947698bb0964a3b4c2b89de14c25f4c2651cb12f9e5f384d30992487a5f3d203099647ea5f2cbe51e8a3d242638f4a97cb2f9426984c91f392f967c684cb1f112f6e12b934a97af01345404bc997923e047a982591eb92f265e4912304ca438a5e4c25704e245ea5e3c4a5020642ea5dfc03523f12ea644f803724812bbe33a8aee974b2e945874a8ba6460adc82182b526451a3e34785d48eaf2a2c3ab4ba587462f425d1c219044a00b2547c3b9072d2a0e1b495b491672a0c547475791661d5a5d0d02723620aa48924b99a9e212e25cac3a9073a2c1a541c36f15052aa611385d4922b)))) (q (q (ReplayFast.packedGroup 6 0x152c21e8c1281eb305c33e8c188157106c24d8e6a80f310fc27e8505093a32742e1809b0ad215942b3856315aa02ac44f882314da3c8c9988079081102ae2b28563093a2b542a484ff03b2026c64e81c303961cc405580f5097a134c09f87bd1156140c61e8f871ede2f12055c49d0316152427f80ab089a076c0ec84808a9312742b485650ac607440e9857f18361524240c4811e46123a240c74f090213ea2a4c49d0ad215942b1857f1836074c273848f193a140c2b285630afe30f433e8d81187d13fe24e84ff15de14cc64e85650386072c2b184fd09a614142818ad5187a19f461f855d15222c945f08549028216ce1b49361178915262b281c70386158c3dc87c1031e4f841cd938317fd13fe04d849b1939127604d8c9d087e148c24dc4c71db910fe04d844f1cd510ee00c8029022d10ce00a89a08317110c0c544138ee6196a0c5cc9d0ad215942b1843f183613fc2ab8c1f0cfa308204dc18b0876327404d84330826330c6c7864b1c01104e15e809a8317062c20d84128877062c209841b193a026c2198e65193a026c21986fb0316104c32585b70a4a15a42b1849b10a22124427841f0fae22544478c6f19ae18646ac84d10b1e34542f9805304a208a20c5cc9d013610cc32585690ac6062c21d8e508317026c3258e01093a104c64e85690aca158c210849b108e2134998886d1b6e3a2463a8e7b0df6134475784530a9234646af8cc903160ccc719449d993a026c219864b1c0219cc04d864b0b65104e04d8413093910ee6db843b106119ce728844f1cf5127632585690ac6126c42393311b05104e64e809b0866104c730849d1dde130c768449d8136192c700844f1d4910ee425849a8827104c64e809b086639843258e011d4a4f0c2278eee8827327404d84331cc20fcc32585690ace0154076841d190e38043ed8eaf1d4a337c6bb82b101ae08646ec80ad005a105c2098a588867192c2db8cef1dd238044238849266220946db84d32702227c26684c7005e00f494e8cf507ea028c2198d771d0a349c643843b1da110ce26384cd113e10cc24e84571dad127605183f5099a227c2698457189a34ac645843b843203b4036802c8867131c7408d3918e9026e64e85b718a2026c7388efb099a134c2638f0d1a6a3b8421984e71d2a36dc998849d10463ad41fd803d1e3910ce07685670ac612e4291854b0aa2119c61c8bd70a1e19f461b409b887611846288c7b192e399422c8e55193a15a42b2809b0bf6169c2198d6f1aca20e204dcc5118f610ec64b8c9d08c239942618e5d09a2345407684591caa14942b485632716372404d8839105e21246db849b1ca219246b784e70c5219cc25c855529665292651c04f0175325e22c8461193a133475d8ea8893b15a42b28ca2887731ec6288c9d0b6e15a42b2849d08ca32a421d8c971b6e20c4998883b10460fec001803d086a333a21dcc9d0b6e131c66c85690ac61004273843b0c92126c424882507f6227c01e929c887732742db84c719b23aec64e84d30a4a10ec68e862901da154425c4cd999b24d7c7504ca9998639545548839105e21249ce8c6f083e32a264bccc926be39ea24ecc7b18a2327422a8c971cca130c72e84d11a2a03b466185690ace158c06c849d108e4cc46db8e5109ce12e421e8a58992f16dc2668ce3007a0fec4118825266221246db940f083e3a2263dcc51193a325c63d84551cc213347774c7b8b6e31ea64bc4591cc23aec7524c7b9cc2337c9af8ea498a3325c22f845118a2337c7528aa9107220bc424939d190e10746c14c519d36211c998933318f62aa46284c7b8842159c9ef8c7a9d37108474d8839105e31449ce841b1b6e31d2628c4210ace3144aa6841b19913a6e2108e9aa81f338c9ce8c8a9d373a6c9ce8aa918f53a6e2b485631d3631429efd54d083639ea9cec5690ac64e729c5c5690aca159c2b18cbf1776509499e8c1109fa306a64bcefb0ad2158c2108c9708363a549c58db6a787134469353c1909620c29cec0d709393c762158f1c9d7716dc2b48563273a15a42b28563000610d475d8838a6bf00f4554935f07f510ee26984c708754a766648c51083e337a67acccf1d523a8463d8ea519ea347221dc5a70c0e3a8473d8ea52a92347204dc5690aca026c300843a9e4715a42b285670ac630b42078c1a9d5f192c2b48563093621443eb8cd69c0315a42b193c30936212441c4d839b6e3a123edc5690ac6114c24d8ea5108e4ccc9e145b39b6e20c442585690ac6126a292c3fd0b6614946c187db08aa39523edc5cd1ab21f6c7354d838b6614942b485631ce2360c70088472539380699993c31b1f115c72a4d838a4a330c15e8e708b67149473585250b6632726b7c4c309a23974aa48d148b67398473285b3098639726b2c82f195336dc72847db8ad215942b186510936211c4279333111e10cc2c787008b67166473285b31ce217346ac84d11a2a552472885db1b6e4cc444487008b6715a42b1864b0986126c72e8847266236dc72884d11a2a55247304525993a14943ed8ca90b66010426685991e1a34ac67788471dde4cc46db8e89098e552476b45b3995216cc1fd8825109233bc2668f0c99df15a42b18d8e995317342b485631e4631361bb84cd1af91f6e2928c9d0b3216cc2b485631b061f6c01e84c707f6208c41293312666) (q (ReplayFast.packedGroup 6 0x19b406687410e7a10f421fc48909061f82204c409091d062e09f85b1089214ba066c0cd087e121c2ad8485019a062c21f848700f219e433987490b86161c45181cf04161bbca5d852d0cda4ea4014863d0b9e1a3a377c7390aca070c0e587310ace1bacace8ace8dd715942b38bf906de2b3a347c0790ba21a3a339c673090e01e42e885cf0d1f17243474673890e10fca158079019a10fc2b085670b86161c0e981d50fc2123c208865d144a480c9e394128b87121c2ab843e890f10fc9f6843f019a121c24245498ca23c5a243c43f19a201e40c5843f019a19e439b8565038e070c39885671866121c5fc93fd159e17541cd9384890f06549fe8ace890b15942b38cd1164110fe0c586b3019a01e42b285670ac630b42438485087e2c8c27f86910b9e172421e846289ff19ac3368d2c887f159c2b18c390ac2151c625843f0c72480c3398690887f159c2b18565185a1cdc0e381c3186a30e433c843d284e10fc5ef866d074e1a4437585cf1ba5121606685670ac6121c61c8565185a062c35980790cf21ce439b81c30e6214cc24286152ae61c0c330866b0cda22ec45a88a7101a13fc591843d08b61184298849b03b62f7ca0383a7287a2c046cd8c350b86132435e8ea10bde4d7a27fc66b0aca158c2b384fe890b03342b38563090e30e42b28c2d00f219e439b81c7038615242e7934f186a14cc21e855308ce2c8c05886eb07360e9c5ef817d093612ec24246eba95a4e3a2a4c53303161acc03c8487019a159c2b18c390aca30b433c86910cda10f4a14855309362e5c5918bdf074e0a2c90f44878aca158c2b380cd185a01e42a885650ac6159c61686e7087a525c336843e890b1bcc1ca418b8316159c0668563090e2c8c2428ad119f201e43458c390a8e1bac2a483ad27f22fea2a4c0cd031633e42b18567090e2c8c03c868b1872151c33c8737038e070c3988707117a1f0c2a481908dd7159c2b180790d1630e433c8737038e1cc41cd8707117a1f0c8fd8a668a93036453344878316158c066856719f226e44dd8565185a121c03c44ff9af630b2242c0cd031633e403c85670ac6121459189b91376159461684878d1a1a1431e89b9137610f46bd8489082204fa242c5670ac619e439b81c703861cc43458c39075e17520c5c0cd0aca159c242858119a2062c2ab8c32890b15942b3850919a230c2116c3ad0ba903362a481d303c2033411684850aca158c61e86a30a064d1a116c5630aca01e42a480cd090e103c0678b9b14da079c0e981db0ac21bac28293e709fe34f497d8bc52a8636c40ab822d01222d8a375c0790cf21ce42b281c303961cc42b18ad50dd62f141b480db23711bae4508aef26c119ce2e48654890f15240e9848589fa197a066c0cd087a524a066c54903c21d3c24384f90a061d3c2a481e1090e13ec25880790cda0fdc242849d019a03240ed95731b0a196c348802d0b9e119c02284248cb716742d786908bab151ca538b6c8a931524281840f02ba123a2e1c5650ace395472e8cc301ca12b442a8aa88a9301e42a494950b8619b420784fe8b871d3c207943a8a934c4c3a4854903b210f4615848a8a931d3c9a345258e821cfc8b4409b82ee00b203cc09b00f23bd2241c1db090614c227fc4f509e607843a7848e85d72fdc35195b28317057c2b3856517f21cdc398858114d214cc5328b21075a062c3e188bd0e120c0430a8659185d062e2b2856727fa2b3c0e381c316d903d63ba85570b0102ae1808c1c80f332742b485650ace158c03c80f5015630b460d933d173613fc273848909161d0431c81d31876140c61e867d05d630fc0c58bfe89ff01e407a85690aca158c0558c1b0ace30b479184bd8912122c3a7840983c213ea055c0790136327420484bd01561224245874903b614c225ec40900f213fc2448079081213fc24e8551097913fe04d8c9d0836107c7358c910b8613342ea8f06897b102407a80790a4a32742b184bd0c72159c2b18c35267a2e5c1768a66897b0fdc25785030c7a273c33e89d2893b12242458749293d10fe294852b0e9252ba204c0f5193a15a42b38563182610fc613867d0811126e0be9446887f03d403c809b0aa2158c2b4855516361b9c2b38c130a5e073c28285670ac615a46098ac90206140c612843f06de36ac5f944818aa214a207ac50909fa026c64e85650ace142c07a8c31159e19f4619855b0eea2c84081843f06de2fe4106818b877e0f8a07ac4fd00f232740c58cd10ad2159c07a418b8eea153456c8f88827f1bac37785b080f315a42b38563027e10f40c58c1300f2142460b407980f2026c783813f087a159c0c585690ac6304c4518bef193a159c2b18569182619f42688c192a422b141b7843e8317062c09f843d0ad2158c27e84098a0630920c5c13f087a01e404d8c9d09fa3c1c2b485630a0a19f426684c309a21024613413f80f204fc27e818a887f1ce40e181cb0e6221820c5c079027e141403c809b1e0e15942b1818b187a327433e84cd0986134461f84099cd63b74698845107fe4c8c540418b80f2140c09fc5670aca158c61688a317f2026c64e813f186215942b18567185a1ce40e587310cfa30cca90855b159e2c84081836f12361b0209fc5650ac6159c2848c2c80f332742b285670ac601e409f8c2d0aae30cc33e8509186104fe2b485670ac6) (ReplayFast.packedGroup 6 0x3342b38c1302ae140c351808500f21cdc0e381c30e6201545648b1b0cf21a2c61386cd0baa1df41d68bf280ab15a42b180cd0ace304c0ab85030d4610242b28c1b135626a40418415027e105c0428b1b00f219e439b81c703861cc40bd80fb048a10a402a809b0d160cc419b8c2726d210f2122c0fb163626ac4d48679008e026c366868b06620cdc3be843d184d05ee2b385630ad2033460981570a061a8c0bd809114ba2d7465882ff184505ee2b385630ad20334609850302b5055e04185670ac615a40668c13082e021458d8409135626a42b28c1b00f21ce40e181cb0e6230940bd81cf03b2026c122838705062b24046811302ad0a0e2b48563184a159c60986790e72070c0e58731020656742038d27177a0cc49b042458cf219bc336866909ee141456482452b3905ee2b48563019a30942048565183626ac4d485671826020c20a813f010a2c6c03c817b0a5a154461386910cd20a0c28284ed15921edc7b78bbc85074d5c9c68283177905ee2b48563019a10242b28c1b135626a42b38c130106105409f80790cda16c4a718079081219b434885630ad203342b285511835026e0bd809a87a3011473b40838ac603342b480851636159c60980790cf21ce40e181cb0e62020c3368669114218dc2798bbd1592140c61283692b39020e2b180cd0ad2021458d8409135626a42b38c130aca306c03c83d1070e10d4096863701061cfc34883ff27ce1d1c2d885510886187ca59852f08d23c2c39344358ad2158c2b38c131a7a2ef458d86790e72070c0e58731159210d4203959d184910d62b185690ace304c5648b1b1352159460d86a3010604c4081843f1a32109c698804b1b6e1f9c4188095088a20ec21a8d1c887f015408b440786d20d846128bf30d461df436643878ace158c2b48c130cf21ce40e181cb0e620e1a1e8c563019a15a40428b1b0812159c60980790cf21ce40e181cb0e62108c1c3c5030a0a1a446128ac902062adc1b78d3f17e509161b493611779021606685690aca158c60d855300f203342b485650ac6306c2b38c130812021439c81c303961cc44d489ab048a13fc6cb85b10d560ffc20a838709f2437c19b8d1a870f26a427f89ab1b2e16c49f38ac9048a19e42818691184a1b9c2aa83c308a206ec9c380fb26f22fca122cd9709fe114c02880b70aaa04d43488503168102160428079019a15a42b28563183611b41228bd9070e0edc0dd43878de605cc19b8331072909162b385630ad2033460989a900f2159460d84ff081226ac6cb85b10d5605cc39b8561038e070c3988245066e06e40ea820514ba2fcc1c38c270e221b9c3ac9397087d0e1e1d080d91979091630a8679036a06ec68d8203040a0e6c38d8ac917e6309c38288b5117e203440f838707b60c141b083591779021603c80cd0812091430a8463056e159c2b18569182626a42b28c1b09fe26ac6cb85b10d5602dc05c813502e6158404286f32a4612c41e8840708930cd41978394880f35f42038d5887a30f4405c80b7105a06ac9fa916129cd02162b4856317b24e840428d7d1ab2350c1578d530356101e2678cfa810b15a42b18565183605cc4d58339066a0cbc9b981b706b202141028bbd15922fcc1b0839d1c0d09162b385630ad2033460989a900f2159460d84ff081226ac0b98d970b621aac05b80b9026a101c1228339066a0cbc9b981b706b202141028bbd15922fcc1b08e251c0e11641ce942517b109162b48563017202dc2b28c1b1b2e05cc4d589a90ace304c6c48459286614aca1284b117b20a6c0168d43048a0a2c5c7440780f203342b485650ac6306c27f8173081226ac4d485671826365c05b80b90b62101c22c8555286614aca1284b105361a4401691c9048a2fcc21fc2e1171d101e0668e710bae159c2b1856918260ddc20a88231d2a4cc4203440980f2173c2e885c908123c5c7388ce91b11102632780cd00f217242b485630cb2308a141c7b71591033614180cd0a4a102221ed183072a2a72204c283090a102422480cd0e821cf403c86790e6e071c0e187310ace158c24794b1087a35ec38987e1087e2c8c3488c3903a60784ab6877d02b22fec1168ad08a931de43b98690891f0a0c20480cd00f2173c2e484290e821cf421e8d7b0fc2119c06494d2850712142048449019a1d0439e80790d8a52c421e871309121f8421f869103a6032427395490a224ea420f80170505120e2418510890b3344204c0cd08121e0c3ba8485091e1acc22480790d22152427e850b0dd5152603c85cf019a10243c18485091e15942b3852517f21bac1b68d4108511026066848f090a15942b18567185a1d0439f840f15e6102456a8aef0b65121624780cd0e7e01e433c87390aca070c0e587310ace158c2428c2d15e62b548dc80db14d912162b380cd0efe15942428c2f0c9e01e42e185c90a91170e0668775091e1acc224869100f1123e066848f0aca159c2b18c2d0ef630c2247c485019a1d0403c85650ac630f4362918e890b033427e8524889303343a0873f00f219e4337866d089212143bd87750f06120c39f87390aca070c398856718662fe4618848f0f2a159c2b28bf90dd60d8ca218bc0891f15942b3839b075a0e8459092ff17b9121e383945b153d121622480790cda03343a0873f0aca159c2b18c2d0907103c204444980f2))) (q (ReplayFast.packedGroup 6 0xacc14f82b7205a48e48db9295066e182465f8aa121520dec4378ccb01c21f3c2c88e4a90770cac15992388fb70bcc64747b984ce323a3a9c27b26291d367a4931528264d849fb4739883a107c3a9874d13e61ce432486b324fe2bd419c90bd099e4b3438c8bb08e9b107c20e87530e7227cc32892930e9a413423092e90f72133497747b986724f623a6c41f083a4a4c3a6833506661e56977876d89a643423a6c2b924ad1ce63a682670e711d4e908865124451d3689e865122991ce639c8651191e4a4a39ccc8f24fd1cde7a493070e5e53f439b94e522791cde50c80d9205a323c7e9472fa01a0ad48874713841253b4a9647058a1a024a37dd57f1491141e09686a30a0e13da377c609197d1bae1e5869b110d1636095912c88ff0e6c1598e3488f737fc6aa42eb81aa3e12162c20926690afe19793608557143c17542478a7e4d9a117c77d27f1079e14a80c908fd07560ea824703ce33746cf8dd7054a117c77c41e78546375caab82bd1df107560ea8ef92aae375c0f382a11c79079e0f3833506663bfc2698d2483cf0fe416282ab03ce0cdc11741e783ce35d2155cd751c7a0afc6ba8e3d03aa3be41ea82ab19b90b166ba8eff03ce35d40ea8ef919ba0b1471e858d099a3bb2162c1d51df20f54155d4d9054e375a0f3c1d51df2555c1548dd683bb0dbc23d41d583ba375c0ea8eff03ce35d415783351c79079e0ee82ab1bad07760ee8e3d1b3e0b1466e41e38e3a11aa0eec1d51dfe367c66e82c3066a35d20eac1d51aea07746eb8d9f058633720eec1d5055635d20eac4c71d9e364c6f984d31a4a133477686790c2a00240f1874d03ce1d140ea81dd06661c8c71e86eb19ba367c0d68dd706fa385c1a38afa8dd7134c6928333058a38f2355c56f28fd1a3e3b986250fb11a063408ac105ea27c2340c9f105f22b7c339c15d28b919be406854502ca519c1d39535056236b2278c4f1083119ae9819301040653a441f465f93fa2b7a32bc0471e0118f61e5811b0f9117c60ec83948bab015c21245cf8f020f7a2e3c6ed2b19170e1da83e28b670ef49cf45838cf21c922c0c68b0d95158635286cc8aab3eac26490028a9b2f9c6a3452b894a545a292c0e526a513fe2ed8cca89f34164254c6b920b9123e3a38394890f4a140f5448588ca4304236447b86d219f45db443f8b8e16ec8ff443da3fa486c264908a845b08b493642dd843a0b7221ac6a506b10c4e1898354882f520c0d9440d8a160bae048815a848f091c73782bd054a1a046604247848e555c634424785d638bcaab82471b8e0a8c004822b04fe2ae46f58e6900121d141e9875307aa0cd470486c91cea0d1c35c8b7485d7555c6e382eb1982501414f8d5685d7555c1518dc68507434c94a84c925bd07f60fc81fd13d909661418c8d04b235fc3aa81e90e86075c32e840d082e0bac12c8d7f00ae4dcc2cb85f108c5105e3aa87430cba09646bf8283191a01240f481d71d66103613d838785b6470a175c283191a11b42108ef0850709646bf800700660bac14182ad00b63b0c3aa87430ada15c432e865104ee036c52f8901120a01f4537879b0f4a1e1c4158891085e355465383871d5510261098d98880f035425443879cce114478742eb8ade15c40308063192509661758f95055a09641c38c8f1ccd0e1e1c3845f080d0bae1758407856a3392175c2eb056e117c78742eb9cce0bac2698f1285d70ab408f8ce505d60e1e15b8f0e85d7016c22f8e671d86010c665428381c603846fb8d9d1db109163b0840c845b4abc26392a684171e0432b41cb8a8a07d4a5f41c78a760daa0e1c53d294105ee397872d094a138c28f815790d22172066c47b028102ae1ea86430eb1020e9eb865c80f307d4a0f40558ad201e40668565010601542b3936a80f3020c02a80cd00f219e439c85690386072c39885670a96228c27e85090a162fbc60b8ac506de567455b86bf162e03ec45682071a7605cc0db881f182a0e6c3b6408586564d82041c05500f20214055854b02ae173c2c18581039e1dec6ca8082815701e404285cf00aa033439b85690aca071c0e187310ace3044055815f17e219e42ab855918422c640bd822d0cbe2fdc563873f0d2219b49c6408580aa057c06680790cf21cdc2b48565038e070c3988567010a30445f880ab041630842ac8b19075a08b48c18ac701f604b49e6420b8aae01520bdc20b158e081c1168b18815715a4066856500aa057c5f885810efe02ac52d408580aa01e4042859b0b3a17241228283039e074410582eb0b02020c39f873d0a5e05ec25884f908da10a420b83d085d7152c02a428385060152122c055048a0a0e2a58582848b01e4066856900aa0a0c214807702be2c2c2b38b170cf21ce40e181cb0e62073c1058a87048a4d5c17588b323722c7a122c56700aa0a0c0668569162e12c42a58079010a0154211842900da17242ce859b0b021cf429783d108d905ee02a815702be033403c86790e6e15a40e381c30e62159c5f78c19045a2b12042c0550506055c0af80cd00f21cdc2b481c703861cc42b3808502f62fbc1228b168507153c68f4245983219e42a3822d075a2b142868c171e9a121c1b18bb882f701e4334866d0cd6015427b81d92185021602a808502af1dd42a68580810b01e402a86910ef65452041c52d0e7a160202ac5690ac6) (q (ReplayFast.packedGroup 6 0x1a4acc430b84ea0322183c60910a1075612f8fd4828f074c16d40d3818e12fa01dc83b000a051c0468091083e488c069803b04be09ac8b38c57221d034e20f803b0452034a0a3c00510761ce420f806d028e01245a3809304a2488c8b385b90bba17cc44788290b720fec01e80412116075419c9226846318740a6c3f3082a04c40a641d5898e1334845900d24362f5c91041858b7239320a6c4f7096616c20a3c147000a20ec20f823504a2034a0a3c005083e0114024872e81a7323c88740c9808e438412f9110808f09ac857400590761ee4002400da59e38e48c04005800a003420f814704621774873821b0b221ae48a8814d20d20cc488280471ae635dc89e818507b20e6c13a87390d6601b420083f3060e0b240ae93cb068a4d84ab6914701ca0c2c3f9880506e60324016951101d2043439f87470cba0f7c1ca8bfd14a62f4c57c84e501a60dfc432811d0f910326006841f028e1ae48a8814d20d20cc488282310bba439c359873904ea06141ec8005060e0b249e583450b224d84ab6914701ca0c2c3fb882927ee057410d883b0b7201b41f9802301920fec3f0803d07a23f4a002c00d083e051c11885dd21ce17642c8858f0d7245440a69069066244140c286bb0d6a20ec2dc87e90fda1fc4414800506160d241a281d5279500160a3883b0b7200141fd41d58fd2214c3f8821b083e35cc6bb913d083a01b420083f3061a0e041bf837d110a221c87d885f102a0b3ca2281d5227202b432b9147095a4eec29041d58fda20a43f493331ae635e46bb81d507f6000c01e84371fa611d40de81ed039908c60a3841f0d7200348a8814d20d20cc40c283d904ea20ec2dc87390d6617cc44488910fe21fbc118848f068a4f2c1648306891f107c88283d9060e0b249e593612ada14948a34307a27a0e6c18180d905760a847e9815d229e43ec37780a1294a1724304884c846b01b40494231828e09d439c883b0b7217cc447882911124c7c006841f0d7245440a690690662441487383471d1a08d2006c1470d72107c0a6818507b20e6c13a883b0b721ce4359806d0432012400683390ba20cbc62b84f1210241bc2ee83470be621a441f8889012228fc98f82e3046100360a386b9083e05340c28275107616e439c90d5065a478415d92f10b9a315c8c685dd068e17cc444931f046a00341834185830a112c86a833324b5112e19c8335213106168a8911f066e41a20a6c1470d761ae435a8275107616e439c841f008205340c28d7722a2447c195910501c2112c8a793811046209441387f10f1a225c2f9858f0b22176430c830d0db254fc45a84cf0e0d112e07086b922a2010413a85b90d661c6c1fd8823105620943f887b50f1a17cc2c8830b061a0da41bd810702fe05745d8945d0789061635c841f030a0cbc193925a830b20ec02086b904ea16e439c841f030a4784070844b27020c1c978444b883e208c41287f10f1a17cc2c885dd061646341a28752860f107c8f082750b9a315c8c685dd068e17cc444931f0fe21bfc118830723960b241bd9462830b010413a85b9083e0cd42e891d718ae03848bb85dd068e17cc444888f263e1fc441486ff04620c1c9c091ab05920deca319258829b051c13a883b0e72107c03683f30736112c0a6848f008a086401681850d720cbc07b825589924b820c2c3f300da0864024802d01be010407d85b9083e0cfc2e88c57017605fc1fd8823105620943f887b50f1a041c2f983690b221774185915e829b0fcc03687391076051c13a844b091e0864024802d01be03ec2dc841f0eda17441978c57029a06149ed8fff0bba0d1c2f98889074609520a6c06d0e7220ec0a3844b091e107c3b6832f043201242e88c5709e20f6435c86b305760ae4150815d209e05347ff8ff3068e215441f8afc8edb1ae415c9050891f03ec20f833b227e087c20f806d07e6011401680f70992451a225c83b008203ec0a386b904ea16e439c841f07f620943c682b90be617740a680a108960a8487d444b88960cbc15091ca88970cfc2e88c570542456a0a6d0511fa61f1c7f041479076107c0a3914d065e0cb43ca4147883e477c41d841f028e05343b6914d25de0cd492b414da29a0ccc92b4147855a107c03683f307360f644308047112a0cf410c844b028e096c8c485e91e921d3498a824b26c24fdc24694b5015a00b4a8880e9091d051e19e8219083e3bcc20f92cf008e0ab403683f3012654b40858147029a2844016818110bb0364826444b87360cf410c8861008e1ce420f86b300da0fcc13d822702ba21741aa835703c24c642f286a908952256430841f06724532436c73f0e9e1972434c39b107e2d0a430c39b0e72107c359806d067e0cec10c80490ba2315c278885d80920f641cd9189068e20fc5d9865902ba0ae4150904d238e21549a0483b883a107c949841d083e20ec8fe48558c122134428c631052e029416d484da5fe3d145f6484788c206da41dc739083a107c359806d0d724a5c41d912b0432012419783350ba2476491c83d918ae45fc1a384f1107e2ecc32c815d0cba0ae4150902d236e1bbc97f9340907f4d2c1ef83dd273e1cf43c081cf15fe0e545d683a7179513c61f9835506ae078498c874f0bca19a4225c4f10b62112c3f0483b883a107c35c9297107e20ec8ec483f8d724a5c93f8275056a) (ReplayFast.packedGroup 6 0x4d8a256c21b018e3d3424685c905fa18ec32e8773282a0f140549359068512369cb85b10c124ce21d6cf490c2a0eb498383c1176255041b8848d0cfa555450c448d85e20dc4a63867d16ce2a5caa3854104890eb60ae8de50cba1dcc30a83ad081e10d617882f516ad0eb61d682f1298e0bd45a98b590a8207fc33e8244875b531c1d68a5113ce295c50894fd16d10eb61778a1713be1c3450e41099e9201dc20f93d1075a18ec32e875b260e00ec3408109081f29541778a1a8213096c08494fd02062baa084c2f105ea04245a943d18b9219b42a443ad9bca107420f873684b742f406c8fb6846b1cf433b41318a46157a084ca9515c9039e88f82b5204100a64078029160e0eb45f54029873e2cca002cb672aca2862001c6590ac2000c01484ad012213c413f8237000615842788659083e27cc30c80050cbd00a601d8ad680070424073841f083a13c436584ad0122023c053800304563e5421c93910ac200a432c806d07e62e2469b802d29a608d412d877107a2103c09884b101ee10d423181b1067510d633c844d0c22439419d839b0b1e0bd45378a7d14ea3cdc4f743d18bd24fdc246942908ae4214141c283056e418a12dc6cb0bd24e441f986cd0d464fdc3468f20846b1dec5344109883e13c498540e7883e13c4365823501ce0cdc71a40e7895a023c048841f0d96000c1158f950bd210e4014806d07e6039c01683d1022e02743f0819f0bb21062073c029083e1b2c9c884ad0122023c084800304563e54aa2802301d6039c098843527ee4f2c067882c846b107c20e86cb095a094464782b3056e0cdc91f410980da0fcc32b8a812a862f5c0519432814f3ab43ed86fa800700a4278841f00da0fcc053827f002e008c3828003046a4c5c101810902b108d6278827f014e005c11a4029843600a405341318262096a001c003095b1584223c6591bc910e63a787410d99000e20f86cb09e209fc1158f950bd255142b08091041e32d49c8841d07e6000c34f87710d121b34223874f0d4a1a8c24693ca800713c465a808f0122094420f93910d96107403683f3005a1bfc2fd86b30b821a2c3978c8f1d5a1ce42fc8889111e4ccc41483fb00060104256855f0a2605dc22185310872119c5eb90648e73534c6dd472f8e5e0ad415b94d3205d1cbe89882bd29a63f2237fc4f104fe17a465a841f0d960fcc342868d0b6117062e08ce7226216d489746898d061a242d8469f80461a7c0518181013e118c2af853109de38a234fc46d08ce11142af45d9aa8a34dc0c0813727951586278841f00da176413f85e926fa1bfc36593650efa074c2b086cd27961d3c351869f091a4ce434693c68df71bec3288f1e8dff17640478091083e057c278865900ee34fc01d89f314f62b7c6218e97188e07dc3b086ff077a0ec459894b5016615146148a610182037237fce9714f605741ee939f03a62cc499c80b3075e4d0481382b71f8d1bee941864f25351ad65aa92ec8c33489415b910e8bcb34dca6945d9883e01b41f985d9014e005c01180290126082498b810b02b1176620f84f100da176439f93630412179404945d980da4c5420f85d9002a1c4c04945d9883e13c42ec85e5808a4c2a2ecc06d0bd24df498a8f4904360fcc049802d2632082446481588ba307ec51842fd85fa3a2a2c8c203021e056217ec59105fe0bf452a459194f60bec60544f18cb213c46f284f10076086432c841f07e6024413d822709ee1b2c9c886850d1619e419a832f13e62e249cb82db03b6074c1ca8bf70b1e0bd44f78a75148e1d8c53e458f97a62afc6028763181913de8358e7d20f913c601d8659083a107c278827b014e008c32c858f07ba0f7c0e987410efa0b6c27b458f8cb20cd41de83b10d96534c0ae846727420b5c27bc9f31d2d13c6024806d012654b41048caf0666056459f815d03c204ac98a82da897f1cf41cb44ada0d2452c07693ba86174c4496840a7883e27cc053830b095a12fc8a782b5209e123c7b944bf8b72032420f82b7057a439c7e98e4d0596123c87d40a7814e024425f83f300da0864024802d095a0c2c064841d083e13c415e864d0b7213dc9c080410b1e39347f0906f016e045a2c7cad3016e045c59e44f78c9a20943c682a50be617748ad40a7883a0fcc0368219009200b432c80a709ee0b5459f45218bca1a8c20c44f7883a13c62478ec6897f107c25f92d089cb0cd436544bf883e462c185865107e601b410c8049005a12b42dc80c9083e17742f9888f1052371482780a110363932256c4ad083a107c94a44ad8616196420e841f00da0fcc32682b7057a0a9415d84ad26423fb48d2821900920cd401686cb23763b2474b44ad883a01b41f9821d091e3f240248ec70059123e10e806d07e60114715430b861608846dd830b00da0fcc02284ad005a087424744ad8142123e15b829f23a50c2e20e841f091e0c2c25680a125da0a948e3430b80da0fcc18582192a5d12b64f9865908ce02b42568475145512b625682a3238d12b67f182cb1fed123e1f9848f0616086402493f4891f0b6c99d806d0df6057223ac85d259d0c2e8aa806d07e60a946dd90ff008a028410e802c8193107c064425b8d4613da064c0c9231209d48b340c984b6097c91140478616032402390e8882b1de404140c984b603221c0c3b726810dfe16d93490693)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25a23f4c3f107ea0fdc93b84c725711f6e736807e8bbf177c5bb47c787e20fdc12ad3e9252e095486a47bf866a0ce40dd47b5914226fa3d6c97f11422702389c02707e2006c1fa84950a0226d431284630e26119a3b5c3cb079a255a2ecc0fd0bb11c4e2ae80ba8b1b18942c6470d8ef21b2230cc5590b2116361f883f508c513d609684f48af70fc41f984228a7315140fa87611b425224a04450187e60fd430c41098e1a14e44a040fd82121c4c28080fc8aa30ecc2c640fda60e03f42d982f91279140608485510af513c6104812b09e20d6227ac3f307ee140427a457ba60e15ea375c91d0936244a2bdc17f004e006c05d859b0b5218a41f883f508cd154669f81088a0f0fcc1fb811b023a063e4bb88a1137503f654680fd260e241a07ec5b311c207d436688f70a661dac249857b10e221cc43387c1113203f4484877d0a0e23b40c7839b07bd063e1fb83f5093623ec0b381f50a66063ca6f890b076a08bc08188dc8a0f1dac0fa853307ee05941d1818f0dd6242c2a888fb02060dac46e850711f11bae30b95348cdf23a445088f881fb03f447683c90ed614cc2d988e103ea1b3447b84930af621cc44c87c110f221c4316856905e62394a4d88e90cde1a6c48588870aa21b7c47d40fd8ed614cc2d988e103ea1b3447b84930af621e4316856901fa0bcc472949b0dd623a207ec3f707ea126c47d837b0a661b5c36e86db12161ddc1da80fd2b4a530a07ec8e90ed607d42bd8875114e1ff41f383e111ba57344a793b71f0e3d5c07e85dd0bde0c223cac7670ae91db63fe950a8e2704242d987128ea71d4c4e8876b13ad1d4e3b2876713991d364ec898f136a27244ed892712fe18b43b283c902d615a406086df03ee3c4229cc53913a91ce649688a1126914e629c89c88e5f1254409470d8e1a14fc2a289c28e1b24e429b89368df7151c2a089388a1b415c06a8fa28213042431d870c82131c3447986cd13220fc41fa850d13321254397846303fe0fc41fb86150c4a268c3b086fb10e62264084893102e6265429b86d70e064a0426392c88213151408446fb9b1a1eb437d472f8d9a2644479870d0a1a266424a81ff0a661cbc30a862513461d842bd8873113204244988739179a267a084c1ff0ec215ec43987c107ea0fdc1d791fb1f4e04240b089950da214c239cc553132a19f470c47378162119a397c72f0e1a54dc2ae89a30a1a266447981ff0d9a264424a8553132a1eb443988990dae1d844cf867d16fa0aec70c472f804e0fc400d83f50e1702ec233450d91e61dfc39587d90aae268c2a589950dae517c49881670a6600ac1f8801b0c2a11847d383af016647ec3ae87bf0f86267c43388bd0a1a147c38581170996131c7d7472ba8be1c4e01383f100360fd405d84648e1b56fc4ce454f8a9e05ca382c3f307ee04b428284f489030fd41fb86e709011bfe2a981728d9b191436646fb932a05cc49846cd87e60fd4067849083b307640e881b685cf1b3417d82e711cd1b3647282e912891b1e1f883f725b64a4426392ea854f0a9c39591528d3f0fc41fb92db2522132486742a7854e0b048e746198c7212220b9c1732975176647982e312b9170617a82e111cd1646a2f90888b1f2a4437483310e49163697f93fa8b030e5c39e9388895b080c08881b688eb18542314435a126426c28a9096875b1a941ac81d126c905b60b6810d036d0d4e1a98a1685fb080ca74425387422df20eac5c909190606902849e82bf448c12f90e2821f0e84a9a41098a8a07d4a06400d801a094c0ea400d9fc609ac7e04003801a107c001877908721972001c003001a107c2c040039bca00340848003083e0f3c3be815f167e3f5c1bf80710d461b1c08785c90c51057e00681d726c9043e30186050eb1032608d836929ed003617e81090192107c0c0800d16ce057c6f2400d8212032417e8181021e107420f83ad143211d481e927f0b7200f4676800c875b042406482fd0302286424a8b5f29722cfa0c0c109019200ec0c0435385ea2d4a125d4e50a25060650d815d28ba10d2068c18101a1043e1a9806d008a024c084800307e6057432e945d0e861dcc16f837f1d920b5ca9d81db03a60784a6986ef021e0edc125435380da011404982fd0212032400183f312a237940ae8b3f04120b6c7648ecb05ae076c0f494d30c121184087935b036d0bf63248b3f1d26042400182fd0eee057416d82d703a6170c18342fd8c920dc4324942d021252e420f8e9302be1924064800302ba0b5c30486290b920be45098a170cfa124c9694147828e0f8a125c847082d04262569315043601b41f98109011a0bf41a995108213092c25693151e9217a4001841f07e62d1c9e88109260e00ec1d686310e9a0cac365942c875b086c1a183dd067617240e98315091904266f28f490c7619743bf87790c9201b40498045168e0eb40844561875228221d6c41f1bca01b40498045168e000c7a4863b0cba1dfc3bc86490759148ea5a93f68a273c6489e424b80da4c5418882fd012601149e88b470e9a0cec12583b1076e3794324865d0ef21dfc08442fd895a4c5410d841f00da0fcc046851327e200eca88886d05f912b603685e926fa4c547a495450436000c20f83f3002a031c049858d1e2a3d34246803b0b221724365851305fa12b414694148a271c4c10484f18e7e) (ReplayFast.packedGroup 6 0xfdc31980c51182221c40a836b1382228427a897f124e07bc31e40c1817e01ec48585690aee02fc03d88ab079218b40b281f101824d5445689270327142c2bd40e587ea0fdc299853d0a86272407289d480f7151c03d40e5a97614a40e7873d0b0d01ee1d385770eba1b640bf85ad0b3602fc348837b00560fc400d83f70cfa1c1c0e588b5101a01ec08b909f078a0f5c07e83e501c901ee2d6859b017e1a442bb807b07e20e9c33e83f7213e05fc1bd819307ae0f120c9c17f0b36009c2d483f100360fd42ec95390c521c2a072d46912c901ee2d6859b017e1a440b286d90aee1d741d3867d243e1c1c45a880d1b3622f43e188bb10b203ec8c184db09b2064c9f081f101ca176403d83332a5901ee03d81510af501ee01e8097027608541f383f305523d6c89b80630f1601ea05fc481017d1d7eac9836a8ea740ac3f6903a817f02fc384c3f107ea155c4a284648e070bd447d40bf817e0fd41f8862508c615742338027003602ea05fc57707e60fd41fb8753017e27344e281c10a6a26f4450897b0e061c2407e89670c6612f44d8470986c60e74711470387e60fdc0e089bd114225ec34d86df0ac614d41e4888310e215e40ff8906817f1d4c05f89c30e06269c366896305da23ea381c56307920fcc1fb84930e0624dc0fa8165152621f417b80fd0bb2258c1f080c5123a377431e886c8e070bdc43440bf817e0be447f46e1894a1b8205fc753017e1b7c2b283c90aee0fcc1fa83f7038214d447c866f0d361c0c44188710f2a124c25e88f68e0718b431788f70d9a239a05fc16b0dbe0f240ff8499159a15dc2b28851228a21f443881ff07e60fdc381875f11061a4c27d81190f9202fc06087088ebf18b43178709917e1b3444b4703a28a21c434d88830c5a18bc381830101f91c0e1f983f507ee12f44af458d8c5a18cc4b34581a65a2eba2bbc58112d215dc17289d68b0315dc4eb82f701f915de3af89d107ea0fdc2bb849b090226344ed87610b02154c49f81f515260e9c0b2887115462cac40682b128cd16063af89d10aee12044ed876107ee0fd424d898d07e205cc49f81f5074e11d455145778a0226cc3af89d1004e0fc41fa89c70a6a15dc2c689db0ec21b5c38180fd0bb21214231861529b2160445e88792b7224222c0c75f13a21d84384839b075e0e9449f898d02e21602381c58d13b615dc3af89d1138e14d41f883f508ea253a2c6c58d0aef1d7c4e889c70a6a14044d9856307e60fdc381855d127e07d40b3857710e221f43c880fd0bb225a41f083cd018a24943da87968f231d7c4e8853502ce14044d981f50aee21cc3e086250ebe27441f883f508ce02c41d487908aef1d7c2bb89d092fb11c44c845778aee125448447378c4a0fc41fa873703191c0e3af89d1138e14044d985ad0b360fdc34889db0abe24243818495137e1294963880b0a2204444b8494f8ec20eac9f7940b2995202e1f883f724fa134c965470387e60fdc450897d0ebe274429a85011366242424a870310164b2c3af89d10a0226cc484849507e20fdc85d84d324f9202e3af89d112fa03ec0d78111124a253ca3d89148e0714044d9875f13a2202c439889910fa12540ff80c10dae1d8429a856307e20fd44ca81ad08ce185438184c7022249cc49285190c79265628089b307e20fcc1fa899509961324938499587e2258686284c721491d7e2d6859b0ebe1cac2ab854b0d22271c4ca8961137d26563af945f0056006c27a811709fa1f1a4c8c3f107e642d426390a092c31d7ca2f893f0a0226cc3bf84a512c225c408193fd124925c61f983f507ee42dc85d8471216525863af945f0efe00ac00d884c92bb134c81b81ad216d214e27a81168fdb131c822475f92ba155c42989db075e258407e8969079a25742ab89db0a96271c36b85650ebe214c29989d70fda166c2d483f107e60fd4314861708ce532c05888bd116a091c40a888303de368434989251e1226fa4b0c2f713ad25761f883f508ca42244a2c0270036156c05d493d82ba1222498c3c9079a25620b0c8750ffa21c4470893102c21e5c06080bf12661b34495416182c205ac4978a9129860c147ab892c92630f1c1e680fd125522ae1f983f70d3222aa430c3f507ee220ca9f86d710c1246e2d6859b0b52168c1f983f70d321a6c48c88a1122124161fa83f7110654fc36b89590936258a3e2c7c50bb1063e1f983f70d321a6c0c7475f8ebe1d744eb49018ace15944db48f3a8be276242ac0c1017e2152375c3f507ee1baa472c3b111930c4419f44bf8762009c2d483dd07be0a640e784be917f0fcc1fb897111422692337c3f307ee19ba3dac63d023a1ed44be48b38936263a456c3f307ee047408d87ac88631d9c1f983f70d7e10c4455c69b0f59225e1f983f712ae22844b04895927e24ac49b893d0e720f3436b907e8e730fcc1fb86990d361ce2436c9b7114225d2434c3c10bb121961e383cd01fa2592430c9c30936261a42ec62d0c5e21564d586cd12c9214618082ed10a1214e2ac893e90a303f44b0484da7fa045a41fc50113b120ee31789b0904f260c24d89b690370a7c15a8ff28d3f0fc41fb881b0d3e1314267928890370fc41fb90a9218e1304867481387960f1c1b9480f87360f64a9685d88fef1d8459547f38efa0f7a2f8c31106ae0d543a385f08fdb18bc31689b30d9a)) (q (ReplayFast.packedGroup 6 0xfc400d83f507ee071c93a927b0cfa130c265898f037e428c24d89c9094a270412988530abd094e1f983f7114225fc2ac811113aa249c07281fb115a0da4a0041c78b5a166c34883f507ee094c0e392bd098206fc2a985ad0b361a441fb83f5038e4af426081bf04a615642d6859b0d220fd40e3825307ee4af426081bf099242e40d7924b035a0fcc9508eb925820fc42338615053a203c906429d80aa15dc1f983f507ee144445084bd053a1d741be818f13860dd44d5437d8aee1d741be891112ea07ec70c940b0af10df62bb875d00aa01ec34d85d1122e1bac1bac4771596386214ec9d5124e25fc3b381fb1505071e12985ad0b361a442bb83f307ea0fdc33e867f099a1fa426384d3037e4a7c85b8559038e04444ea8dc5124e144441184dd11420394998897f10ea3dc43b642538b5a166c348802b00360fd41fb825306ea13343f484c709a606fc14e90b686eb094c2d6859b0d2200ac00d83f507ee4af496084c1099206fc85c829d82f6157a129c5ad0b361a4403d857700560fc400d83f307ea0fdc24d898f0cfa4af496084c92172083608b81f982a210920e3c3f507ee131c4ae41bf87e20fd41fb92792576131c961419187e20fd41fb9273098e4ad20bdc50b022d05ae34d83630d7d04b60b883bb0959043e14c93fe81830fcc1fb8983114225b205fc10f28164fba03dc0bf025a1864096857701821d7403d873902d617641d0817b121a0dbc0fc837526dd05ee05f85ad0b361a440bd850b0f8d05ee060816b0bb20e842bb867d0b5a166c05f869106f600ac00d8117078a142c92d416b8056006c3c1884d0b5a166c05f86910f8e142c03d85ad0b3602fc348857707e20fdc486816b125a0da42a6416b80f60f5c07e820d018215dc33e875d0db20fcc1fb88a1126a4e142b3839b114614cc2a58d110e0e225445a412d825a01ec2bb80c1127219f437d875d0db205ac1d28b7d0e0e06fc920416b80f615dc060893904a603f4145892a825b0304096817302d6270c29d81c682d704b40b98577018216b42cd80bf0d220dec01580270b520fc41fa83f70cfa150412993ab032203f4192829d23c647441be926103561192096c5330aa605ec2bb80c107e60fdc33e81c702d61a4c27d812d0ec6246a0b5c25301fa154c299838902d6258c319862f134e14044e243898ac619f43ae86d90792220c45a83a50e0d05ae12980fd07e60fd41fb816b097a0aa62c6883b12bd05ae0b582530bb2081429986d90a020aa41cd9478855319f43ae8b7d0e0e07fc45e8879102a15d4a17847311ed094e36c820104a5071e06085770cfa05ec0c886d90b5a166c05f869107920fcc0c789c312ee15940b581c7285e0aa44e6850113560e2423c847325490e263ae86d90792220c45a948d0f890aa60c7875d10ba2214453870526de0da448f41c7831e19f43ae86d90792219c40a88b5110e5234383885d0bb20e6c2e789cc82f70644060857702f626ec0c789c312ee07063708157038d05ee06085770cfa1b642d6859b017e1a442d483f10b460fdc0bd83a50ec62df448c8201022217641de909e83230fcc1fb88a1120215dc060875d0db216b42cd80bf0d220f241fa867d032226ec0c789c3038e129440a92bd2556221c23c885d135614044e64191818215dc33e83f307ee22841a2875d0db205ec4db816b074a2df43838201116a03f44069455112d05ee0608577074a070436c8b7d03fe23ea060c07b017e15dc1f983f71282030445089c10c3227540e086ff139103062bb83c9017e01ec4a080c112fe06444ea854f139205ec1bd8ff928be1d34485417b8aca22ac1f983f507ee1b34280896b13b205ec3b2888710c61b8425e89c083230aa405f807b128203042bb88ab0792158c3b38389139214d40e089c101ca21c4441839f136a1b340c8439f8c6625ac1ce80fc855302fc03d89410dfe0aa21c4c0bf00f61bfc4a042a9817e25fc03d89410aee0aa44ea89c907121d944794389871225ac0bd8565018222ac1e4888710c61b844e084fd0af50e2645586cd01fa26d41b18389102e0f6c0fc8ff9124d0e262b280c10792220c31688f2855302fc4e4856512fe01ec4a080c10aee22ac1e487670a6a07044e080e510e221f44418191103e03f41b18820832305ec4b540e58af207ec382892681830fd41fb86d10dbe320c4e4407b80f602fc1c485d90aee03044ea81f50ece0394a04887110fa207c15486d107ea0fdc36f89c90a62073c0c8839b07b9064603d80bf0aee039406089d503ea1d9ca0488730f8205940c880b312150e262bb80bf00f603044ea81f50ece0394a04887110fa207c15486d107ea0fdc36f89c90a6221cc3e0839f27d620849f0892706da03ec9e2809112a90aa640687670ac622ac0b283c9110605ec4b580fd073e20841b1838906da25fc144949912a905ee319862f107e26d2060c577079202fc03d80e502ca0fcc1fb82a901821cc43b2876913b203f42ec85010e5625ac4da854b018a27240bd89c1114213d44bf892706d222b40f78103169d05ee0bd88ad2a72249a154c3f507ee1b4436f9575139103062bb83c9017e01ec07288ab07e60fd41fb80c1136a1b342808cd112d6276425e8901139218bc3af89c0818315dc05f807b01ca22ac06089d90e56152c4e482a912d603f417a890a855315a40b283c907e6) (q (ReplayFast.packedGroup 6 0x3942d6859b0d2215dc964880b0abe094c4b8412187ee0fd44c7849b13920f9c1f988a10622270425292a309c6477420181210611064e25284e3038a50420bdc17b01ca16b42cd869100f615dc1f883f507ee064c94392cb25a6130426492d512c206543ae81bf130226ac24d8795134e157c43981ad1132119c30a8e18837f0fcc1fa83f70916122425e81db03c21d24288853102a22ba42af419587e60fd41fb898f136a126c25e89c9094a27020c9c5770cfa26d4366850112d6242c17689d882f715dc0b9861906e905ce0c9810981ca01ec2bb802b00360fd41fb81090cfa263c4e08927093618644e48117178e2502084c0e50b5a166c348802b07e2006c1fb928725961324260896125aa156408b40e58b5a166c3488577037e071c0728109053a05cc106854b02f611c41ba819300f615dc11689a7130a24dc4e486eb0d9a065425f85d8845b00ac00d81170b5a166c348807b0aee16a42d184a51382260c49a8919032a1edc2ec88e512e505ee264802b07e2006c1f983f7045a05ec85a420d838e05cc264829d021203940df85ad0b361a4403d802b07e2006c1f983f507ee157c24d898707122604238822d041a42d20b9c29d021203940df85ad0b361a4403d83f307ea0fdc9558471073e15dc0b981c707e60a742d6859b0d220fdc95581bf08e24b84072810906ea142c1fb802b0036045c86680410ae615dc3ae83f3255611c4772853300f6152c1d086d706fa147c43388b51c324f749c043a1926e040c375437d8eba01541f983f502ce1b5c499890d0e7224d424495170c56557a0b9c3f3053a16b42cd869107ee4aac0df84710212039403d857707ea263c4a0849b0abe27240b38172853b03942bb867d12820fdc1fa807b131e126c4e481670212157c0e384d3098e06fc2d6859b0d2200ac1f8801b07e605cc238897102f608b20b9c94100aa0fcc1fa8375136a2704366848b091225ac48580bd0e820f340f893fd124e22b4636410981ca071c01383f107ea0fdc14e810902e6131c26990c9294a11920b9c0e5038e16b42cd8691053a04241fb817325c9042603d83f507ee042437d88b282e7071c07281bf0b5a166c348817308e20a7403d857707ea0fdc1be8981093611ca1bec3f307ea24f214ec5ad0b361a4401583f100360fdc14e837d09821b1c0bd93aa86fb00ac00d83f725ca4b84267817b21990a762d6859b0d2200ac00d83f7099a131c26986c702f643220b9c3f307ee05cc26684c7255105ce1f983f702e5039614e859101c905ce95584c12561039614e837d074205cc0df85ad0b361a442bb83f107e60fd41fb83bb10ca270c231853b215a185497289bb01ca12f423943bb853a0df41d08173037e16b42cd86910aee0fcc1fb854125624b9423883bb08e7136c25289a687430e8414ec1c70aee14cc2ac829d0cfa131c26989d508e6249c08889710acd11ce45583f307ee07ec456857910ea1eec42f814109c60da43d6429d8ab2071c0df85ad0b361a442bb83f307ea0fdc23992e1255611c414e84770a22137425e88bf136a26ac2e8891688ef010407d83f307ee4aac238817f0b3616a41f883f50a9a11dc82484670132036405a87a7109218a4324849e88ef0fdc0d8880f24a90a760e383f30b5a166c34883f708e64aac77292e102fe154c2ac8533037e0fc41fa90cd035a41242338099007a185414e813b02a23e7406b80631aa111ce2a98559038e06fc2d6859b0d2215dc2648473093a129423b44738ab214cc1f883f307ea11c474c90b5035a119c30a80e51386125447d43c987561762072c47300aa145c25283c9115627544e08767277a03921e4c0550eba386445a88830d36063c24a866e838f071c1e485530792071c0df85ad0b361a442bb83f107e60fdc294867d139215644ea854f24d611c42b3c9b50a02242c24c89d88a9f19f429983f307ea0fdc26584a5138212f4129897d136914a62d6859b0d220fc41fb928f038e0f241fa83f324e2127425285770ab211de23b850109b511de2bb847709b726d445f89a513561744382891688ef0fcc1fa83f7097a23e423b89ba893b0fcc1fa83f7134e156428084bd138623ec23bc4991d890f260e381bf0b5a166c34883f107e60fd41fb817307424a64938928f0a2a269c1ddc50121110e862bb867d06fb164448590890e2627520e3c1bf0b5a166c348857707e20fcc1fa83f7038e0df41d083bb0cfa2504494853d251649bc2528471138212f44da43bb87e20fdc94c928f0a2a24dc2a38928874316b42cd869100f615dc1f8898f130a19f429d929886fb16b42cd869100f615dc1f883f307ea0fdc24d849d131e260433e9270838f16b42cd869100f615dc01583f100360fd41fb81c7251e4a2433e898f1282126c2af850b022e249c08190a6838f16b42cd869100f60fc41f983f507ee071c938837d073f157c24d8981130e0e2628088ed0932262a1bec3f10b5a166c34881c7252e0fd41f9927100f615dc015801b0a960dd41c484a5126e142c08b837d0dd50e261f892970b5a00ac2cd85a90b46006c49a850b022e24641bec10321610dd61f983f507ee137425e84f5117e26d449987b7122d071e0df85ad0b361a4403d85770056006c1f983f507ee19f4265898f093627242af84a5138212f427a89b5022e25f20dfc5ad0b361a4403d85770056) (ReplayFast.packedGroup 6 0x1204072807b0aee040446b8987125e2614489876703861c1439986db0dba260c26f8109032a134c1f08173106d042645388590aee0f9c0bd410190ea229c07280c50aee16b4015859b0b52168c00d83f307ee04240918767020205a648c891b022e22840b486bf122a07261da934a82d3244433c80c507721ba42bb802707e20fdc2a68363122a03f43bb83e30e46073ca6b8a8e820315dc072810902461d9c43987c110e2219c43a80c500f60fc41fb870511f2064449a81ff02ce070c39986db0dba040433c83e10bb20bec4a5816912e60d8c5f381c786021cdc4de41698772009c2d48ca11cb208dc14c410191b2229c42c80c500f615dc1f383f307ee1af435f84d909aa16e4080804107f60f8441185d90fe221fc1b1830f0bb625cc18891da824705a448f410990e2219c3f28875114e216442f80c5090203942bb83e70d32137c27181c9024a042446d8939138625dc45b81c30bfe1cb439a86db024605ee35e84d909aa176c2dc80412791048e07280c50dd2006c33c83b90622328472c89e5067a08ac144873f059a1c8c4b282371d650426062848100f6042437583e10e061762084c10910ea217c2bb869909c6071443888670a3a0654269867f0ece048c09284df09ba229c07283f107e615ec28881c70d8207e40bd41c78aee1ae407283f70a22071c0a890ca838f03142bb83f707c217641b681c71f1e00dc3ed41c7818a0ee42d48471037e23a447b83110d9a2e1a0dfc2f50bb106562bb885907e20fdc26b80fb251a05ee33c83f107ee1ae42a6417387521762084c5770d3221d4453876710be137c35e85db10e2219c27181c50a3e1b6c39a851d0bfe04940e487e510b203141f384d909aa01042dc83fb104621fc109821511aa233c16688d301fa328417d823711a1033608180cc81cb1c24062c10901ca03140b989d481cb04240ca8941018a27540bd80e50b5a166c348802b07e2006c27a8927022e040c4b08970832b0314084861913a9042608485770cfa03942d6859b0d220652084c1090aee19f43ae80c502f615a407285ad0b361a4403d83f307ea0fdc4c38865031e126c4e18e19254a22d44308479256d04261fa83f1021214cc23a412187ea0fdc47d849b11d904262bb867d01ca16b42cd8691021204840cac17309fa4b4a0c8c3f507ee209a090c5770cfa1d74062817b0ad201ec1fa83f7130e21940c7849b13861b5c38388bb116a229c430936f0c66259407e836306de0db44bb891f129a0c4411b93d4821315dc33e875d018a05ec2b480e50b5a166c34883f307ea1be42bd8121021221940c789770322247c1b4936f114a4adc952847910c106461e480c507ee0fd403d89870936270c2bb818f10ca1d740bd856907ae03f44b28633110e218c37081698e0a26ea084c57b09fa0422090c3f307ee228409081098a160422090c3f307ee22842bb867d018a03942d6859b0d2201ec1fa89871376126c5b589c2818b15cc0b48191018a03f41f983f70aee03940ca85410f2a21d445381210b5a166c348807b07e24dbc1b781bf0dae1bac2bd9287259610942648151218906fe2bb80c501fa065407285410f2a1d9c090887311320eac38340c58aee1d9c07281950a821e5443a88a7024216b42cd86910ae605a40c886bd018a0f1c43c817b00f6009c2d483f507ee06fc24d8311038e157c0b883b705320e420e3c56907e20fcc1fa83f725324ac497292c323c616e42ed8479042e35142ff8886837f0b844ac40c582d215dc07281950a821e5443a88a70ae603140c8936e818b17640b4857701ca06542a0879510ea229c09087670ae616b42cd869100f6064435e80c527e606fc1319184837f251c1d885f0818b16b42cd86910ae605a40c885d907e60fdc450802b0036094406295391a22144410281170f8d06461f983f7114201ec2bb86930d32260c2bd831128861442062c3f307ee05a445083450ae603141b9813b0a2215ea062c5770ece03940ca85410f2a21d445381210d7a05ec23782a902d20d1443888410fca21e42b485ad0b361a441fa83f71006201498f93330322126c0df8905110e0314a3e8f550dae36bc2ef82cc837f0fdc1e68ee512c6129444b419180f615dc1f388d71262262c44385ef0bda1b54369888082d315dc07281950a821e5443a88a700f605a44b6869b0ba24dbc489836301fa17644ac953905ca262a0b4c57701ca06542a0879510ea229c43c876702f615a403d816907961a6c2e8936f06c603f42ec81bf110e1b5c0c886ea837f18cc2c69539121d05a61fb83f5093615dc07281950a821e54439889902421d9c4ba86d70e0e05a41d580fc82d316b42cd8691024215dc3b3819501ca15043ca88731132386436b8871108221d442c887910fa05ec2b4802107ce168c1f983f70ed6093c4ab8633018a51f47aa8887085e10b434986990d2a1a5c4b9870509f6244408c81fb0f9214640b484d509b2461c2df804108110656090857701ca0fdc1fa807b131e126c4e485350f2a21d445384310b5a166c34883f3032a25fc4508b6b138106561b48363124e17640c8c3b12a5904862bb87670ae605ec2b480e500f60fc41f983f507ee19f433f867b131e22ac24d89c90a6a1e5443a887910be0644216812112fe0f2c37089c1032a131c28b926908f2221a0cac3f707ea01ec4c7849b02f6)))) (q (q (ReplayFast.packedGroup 6 0x4dfa14ec01b26e10a2e00d86e484c3006c98b4135803604d2016c01b0059094e00d85b0845f542474b422d845a0a7ca30422da1ee0a8c7e7421d843a4c2210fc01b07aa34dc9a894d2843b0ad415b905c8437212424f421986ce549a10ac52d090908363518503196107060fa81c0840307d43fb41fd84c239020bdc5af02f507e6373946483e316ec6d34177840207f2097c12f062502060bb808083df1dbc7c641c981424be202ac0551c1d071e00d82c9019e4fd20e1c36508f903760ff80dc83831d8455141bf96ca2e220cac7611021064631686ce831f0dbc6b4418d875e3bda0bdc6a9064105ce1388e42828307bc5a2412186c23c12012d4130ba5006610e82190032033c0a0828b21de063409082b7004900660c7817302f604840c68773003206444c9862526b906460bd818d0322265c00c812104320874312855d0a6a0a9a0c8d45f0031063e0bd8141073a23ba0c6c01902420f04ae3417b82420f0400c417385d2033a00cc01905420a7c0b940198032050610f821d0242419c06782e311d5009631291b08033087409080cf0432009400c80bb1c3a050446f82ed127605ec3128219043a393c880417b8242086410e8625174105061d181408243048406782e105c623ba0b9c0cf0432086c10e90ef0596438a090c219043e0cf4090865a82d707441f1416191c6033a090d1c9043e0864117843b0675033e090816102d605cc0678495031a240a0b5c12102d6086c10e953b119a0b543a0890303a64d8c17b88ee82d705ac0bd812104360874a9d88cd05aa1d040e98cb512920f8c10c859d004a16ac10e801927120efc05d86291c3505ae0b0817b0242063c180837b07ae06344a8816b0432086ca9d874f113a25e46f3836104fa0244490418f82420c0410f821b043a54ec46682d50e92215c4c440cf819e086c10e88cd135d05860b08121031a272c10d821d2a760b5447e874103a60c049b18996831b086c10e88cc82f7048410d821d119a0484067817b031a05cc4818495135d063610d82191dbd05ee0b089cb05fe23f20b9c1610242033c0bd817311f905ee0b08121019e126424b89a882e7124c47a416b93360e744c440cf819e191416e4161824254ec3a093ed02c1055e0ab836a82c3048410d821d119a0b540e98025003250d405d816082d31a740e041618432087470d859d0b5618a20a2c10319e1050610c821d024a04b67e382a321dd049614f82b51fd5048610c821b024209fc4a1412386ae0d5439f94ea8243086410d8046823b07d45a2410f8e8e1cfc1d895a5072904061ca83910c1e2eea07ec6c30d8a1d6203dc1d303b6113c22981b4804f1a842f540218a7a151c2a18c3e8037006c17282f905ee03f4473401b821e01ec2e0801b021e1de408080270042168c07e85d9049e0f7c13f8bcd066a5462087c9072b8603f41718966804f043c08e802700364c9c173411d804e043c00d86a528ae1702087d5c3004f006c2ec877d0d4a1b241d6832b004d042634e86e08203006c1f883f30af6143c9df40e5822e0cfa066c7712b3d03163be83df064e0eb2060d3331b7d01ee993801a80571d84a0440278fe6006e2bb810100f6006c1b780cc80370fdc1fa807b09360424080802703f615dc3b3856302760394062802b07e2006c1f980c1022e1ce449b81210af221d445386bf27d21444450892d02360582060c07b018a3d141828101004e15dc060807b018a1ba4acb83c1037e23a2060c1fb0ece1a6c08d834c80f70424080802703f615dc3b3813b01ca031403d83f307ee24bc08784810aba261429a857910ea1eec453811d028203ec34f8511078613740ec80c109f61a6c39f87470b061afa08ec101018a15dc1b78868821315dc01387670202031403d81091526120443a898510be043cab483690a560302087c10100f6046c08e80c0821315dc08080cd06de15dc013876702020fc41f994870289033606281c90bb1009e08080e5018a01ec2bb898710ca141c24089c311fe07dc42a81090bb21ddc1da8027019a0da41f18977039e530a013c10901fa01ec0728987018a009c2d4810f1271042607282f511fd03362b280cc8203031424080e500f615dc01385a907e20fcc1fa83f70202157409188d7130e2614476891302e60a6c3b3853503fe1c1495d92a9251647142bc89830c0221d4438869910be219c27181c50a3e1b6c08484d302224322091c0c50202157401385a927fe0a6407e812305ea2372091c12d01890406062848101ca0404090c1210a6a150c49b4121927214f44e14101818a12040728577020205a4432818f123e23fc49c89c310aa048c0b381f10aca04844bb86e1024a1eba090c0c500f603944c381210bb223fc0b582fb129905ae07280c500f6261c6508121046e2ce20b4c7670af22a4c0ff88e0824308240b5410182d20404062807b094a048437583e1037d05ae3bb85c282d304040b98875114e01ec0b4870502d606420b4c57701ca048c3b380c50b5a00ac2cd85a90b46006c1f983f702d105ae2bb80e502461d9c080817310e61f0443a88a7018a1c1447c893502ce05ec0c680fb07c2176417d894b01224f14a61816b12e50636072812303fe21cc3e080b3031905ee0ff80c509960f840e385d882e70314240807b130a244c25287051305040643987c110e2219c43a885f018a) (q (ReplayFast.packedGroup 6 0x9620dcc05b010e0964638827119ae1f443c68c7908c239ca0b9cd71199a33f20b1c1d703ca058c633807f1a9a07a40ef8e1702e6382c07d82ad088a16920b9c08704b2106c22e82ad1c1a384465d80d702e5058e03f8d4d18ce07a40f2856b0ade075c0ef8d0d1c2e058c288813b0422382c0dc82491c59095e01a8c9484930ab47ca825719ad0846043842d04b106e666684c71c29058e3598035055a016c1389476818712545a6407f80fe07942b5856f03ae030c0b18bb502aa144469481b91e06322401982ad0b6e378c13c93a71d0e132c6a58ed282c701fc6f040c380fe1d0c2b5856f0ea2030c6818bb51561030e0f481e503ae077c70b407f855a001c5da8445010e096468587550e8611cc03f8e151c16117422d8cbb1c2219547098e2680ff075c0f28bb502aa001c108847304ca09240198d0b027a01fc3cd931f189e0d1c061832f1be1030e1088265000e04f4124803300fe1e6c98f8c4f068e1e843d9808704b215ac2b680e3020e030c0bf85b50abe1c641978dfc8187038c1f7813d0422099412480330426016c04382590e8615ac0eb856d00fe1e6c3d087a5263e1e1c3d988071122313c62480c3020e204c2fa834b06c605fc0b186bb0abe231438e83e3157911ce0038bb5088a0844109805b010e09646858c6718e23214131844f07de116c63e8c81193216d432585fd0be60cbc444954f18c511161088d0b088a132464244458082075c0f2815500b615ac2b7824904ca111428886b32736223c3d1807f027a132470a444589923b4a21dc5c704a510c61f483eb1ca5095e4498256885f021c12c84610df9095e01a806104ae01fa216c11f08ba32ea20bc347065e37b20dcc1e903ca075c0ef81b88807016c217439d9cae2aec6e541b99c2e322409e8d28810f06e404384c50e96105c3a18533073a1c9c19b8592810f1d2c20b87430a660e7439381b91a16021c72f84cf080507f61568f9503fa3552043c1b91a16105c043874b0e8614cc1ce872708070cdc69140878372021c2168d0b13d610846428ebf0806336c2298ea308e2106c74144038ad615b40c380d7140614d4500439d810e10b40dc8d0b08060e7472f845f08a2336c7518ebf08e23a0c08f841b13d50e7620b81b90e36342c2018e3b010e14cc3a181d703be133c69183e30b1e15ac2b68b050a6a150c586839d1605100e2628cb70373105c299874b0e8615bc2b685710e4206e48608451004612e42018eeb098239e2201c4c30805105e043856b0ada008420b85350a762cba20bc56d0ad600845948541164906e604381b9082e10c4216c42d0a7a10ea20bcebd0986105a21dc56b0ada15c458c8543183510c623884310986130474e8f03083639e220bcea3199a105a218c431099a105c6668ed31d06106c72f44319dd6352c74e442d8ad615b42b88b1b0a6a2c620dcc1b91d7e3334766841789a2164a0dcc4c31d99021e20b842d1a16021c4f58d28810f14cc0ef81d7082e06d405c8161016e07940dc842d0656342c07c802d066a0ab42c98f9500b6021c359842f098a35c2217c03f18b9021e0f281d72772021c0aa442d885a14cc0ef81d7082e06d42b7856d0b26134426284cf1dd639e46ce84b71a96114c22f84211c06198474e8ebd1d9a3c9464f821707d6018c15685fd08e216d402d8374885b105c78184d11a51105e0dc80fb0356044419b84158e861d4408f86c927723382201c4cd1cbd06e620181b90e8615b42a0853508164fec17a8c02837306e471b8403082a105c1d5853b0e8615ac2b68430882b06e429981d703be06dc6668ebe8373100c29981d703be06dc66680fb037210542168e3b085e1d0c2b5856d187e0eac218d38917fd10be2b585710a76309c53c8497188a358c22f8e5f099a32dc775442d880610542b5856f0ada15c42168c1b094a304a216c40303be14cc0eb81b9036e105420b80fb0ad615b429d84c3098229b424b8c3b1ac6117c65b8e78882f15ac2b7856d1872129461f44158a6a15b42b8840b092a2d6a205c54114e5100e29981d703be06dc0dc874b0e861c9c22f8402881303ec08f44038e961d0c07d811f196e36e43fc424980c2018c12441938cc6199472f8d9d1bd904bea6282371ebe0894113812f05ce0d120b5c8bd102a22ec42f8192821f043c4ee83590e7a05aa1fbc61d0c46094a1fac4270a4234ca1f9c045291d0fc6346868504a50f9e5e6952505990f860d29340879b553413c858087971b9c98e43c98ef64fb20b0ccb502c10f1e33e81031e950f062a980b7088a11921ddc53f1f4d0a66056861105310e8618b802c873f080c9e281b2872307fc5be4389876e23220b3c16728224e649d2437d84d616ec01a837b80c6036c63f8c7286eb4f8c205437395fa2a1458794811625062e33684e70bd201d49fb90850136062a1b6c65101b600043d2889106d717e42c585f682af178485f410982ae042200dc01b08290d9600d848c83ab006c0ea434d80361a221a2c01b29790cf600d86568317006c0c5413f803604fa04dc01b01350c8600d84168107006c041431380363ada187c01b29050c2600d91f8822b006c08a430580362e4a180c01b17150bfe00d8ba28267006c09942fb80361622176c01b2a210ba600d9458837b006c0de42e780364e5a16ec01b1b9d0b3600d93d68553006c46342a78036) (ReplayFast.packedGroup 6 0xf64159815d1b463f5435c8fd90373172432e873d072a0c642a4419781ae1824a6c82b9056607145c483df26961df4314822f0b923f5435c8fd881af035c1534101803200b41278175063a040206bc47f01420a5400c80d729a601140b8810101120e8206bc2af08fe028414a8bbb0b3e0aec1598d87038a006413e8f59055a0ac416c813d20da529402681970202035c13c81b885630ac405d826102e24ebc06b82e88563004c0269335049d0ab623f80a1052a2eec2cf82bb0566361c0e781d103a604040a8906d027a0b64101934100260ab2157c47f01420a545dd859f273e0f749a094d3039e004c13e8101055b0c4412742a785be173c59f41c5838a0acc15082bb057243b488994d91f89039ea6380e684cf0714133827522450716883829f056e0ad48c891f329b24002015c6d7005621d4438885f10ce13840e2851e84f30c74149802c84e33b541a0426f99fe0d02136c9fd1416197a132d069056e434a131c13d04e62ea2095c1d32895044e1e9812b012d042e0858113038d043e18883b1021d09669e3860908cd061e146817928d64ce2007c00f213a47cc2108f8300c6493a007c00f23e5035e039806f012d018e92c82790836491419c92670b6e31cc1bd888900624cc48138c6508a611c4924400f801e10847c1400f801e1ec43ce841b24c6491413c8c5e801f00cc09e841b24c6493c922827900c6317c3cd879f26621ea43fa84712492114c227902724be035c0c3800f020d095e0008379100e1e82124c24904ae433426690a684af130426190b084932abc86d421f8c721f8499e916084271a9436441cb8db20e9c0e542118d4655e2003c007291d07f600383f282af001c0ab40fd800e03f20f8c007043d034600380d083d7001c17e41e9800e121a0f2c0070cd502ae00380aa83bf001c5cc41d7800e19c20dec007240506e600392fa835b001c9ac4193800e536a0b9c0070379058e00394f082a3001c416411f800e4ec207fc007118503ee00382a681c7001c99f4099800e1d6204bc00703d5021e15e894e80ff1d74a3a40658406346c0ac405b88e2018c9d6849e80733f7c13d8f3080230e2c1888c76800f025c08f809700220fe403f8039194a33342538ce119ee22c435982ad000e3e5402d8cb9195500e61088097007200441f4807f010e09641568593000e16e40d684610132562407580e31ace05cc6c58d491af2199c20f80651ac1038e64d80108133025c2c98011055a001c03f81e903ca075c0ef81511af2323c1378e16812f0ab404b825f01fe0ab204bc0110082025ca5482ac812f20943c6803900220ab402d85b918c100e6760801100723afc6858ccd1d9a134c690403980721acc03f82ad083e39fc00880971d9a3e5470882631b7a35ac2648006812f131c0084039802201fc45882651a41004604382590022116c01c801100fe1074043825908ba113c04b8e871dfa3384753884508e235e462c8839105e02646ed8db28133101403f40979d8200e6008842100fd00460438259002211846628039012e0ad46ad409780223c5403f40399a5e01fc3aa81e90e86075c04880391ab62d1c1c34039810e09640088461056a3312008ce5b002239e40c98e6300fe107c2188e530072395c73985bd00cb17f423887550e8615c4156865500b6192c4d687cb06ea20f400584368073021c12c8abb08aa08446e58e7305623312008c01100fe019470582ad1f2a098c731841f1ca600e4662808704b2118473982111cae1d543a185710122396c32a84710c962d7a032c011007233141088e5700fe021c12c8e0b1cc611849dc841f1ce61acc72982ad1f2a16d402d82631cb617d49968df4807300e40088e628073004404b811f0072019204bc099012e0e72032cd0b0022397c071807f083e394c7ca80651c160ab4131821307de1e1c3c987cf0fbe07c42ef84171ab5004604382591a1601fc210841d08ba116c22782ad1f2a016c1098ce1023e00e407d8e871dfa3a9c76080650bfa16d404c8471002103ee03f80771bd23a8c75f8ee31bea11c46d4883080ff06e4644807f02c6099c0dc80fb18e2323c03f40fb81f606e4043825908ba4ee46298409156103ee0dc807f010e09646f0834b0d6e03ec2178c6b058232620dcc16300fe09b464782491cb601fc0b1826d191e09240fe8e790b8a095c043825901ae06e42308cc484af2efc5ed8063156906e60b1807f04da323c1248e5b04ae06e415642579ce633141a38466849307f403f8163010e096422e845b04ae09246794257810e096422e813b027a1052124c07f02c609b401a85c504461f543d1952b04ae55bc45c82c319a907f613880fb085e01fc0b1826d04920abc15681fd0372396a157c07f02c609b41388249010e096435b84671576323c6e58e31055e39ca124c08704b200d422d845d108a0ab4124805b18aa51da138c07f010e0964138845d08b621141a5c1d703ca055403f93b9055a3e542c986b3080509c60b1807f04da323c03f81631a2e04f4124407f80fe35e403f8c5b02c6021c12c81e503ae15c41a580fb027a0554138841b08ba113c6b08cab1ace2b746b5434b80fe33f4156807f18b6058c13c805b010e096407d811f195611746ad847b03fa1ae46c84347957637ea138cd5b099235c46858d0884cb132475f8d0b09a63b32108c08708ae))) (q (ReplayFast.packedGroup 6 0x38841d483ab15d900361ea805e800b00d402e82b91f9e001479480db1faa194471a8125005e00347e481b91f8104967948fcf1faa3f2c21284511f9a11c463293c1093d003601a812d01ae017415c8fcf000a3ca406d8fd504ee19440178fc9001a11bc0c08d5482430a1c50c402f8572106c7e9400da7ee17a403a82d11f9e0fe4214835109fa140c2738fd1001a1a3ca2e8287143a0eac508400d94ea28644f78a61098e132411b81fb0ece2a0c51e4005806a017415c81211f963f547e780d7059200bc7e485b9000a3f040068801265631ca017c4211fa500160358035025a035c168805d05723f540908fcb0bb653747e786511c6a16e40a880050cba1cf40928c731112223c9988829032e3f3405690c1274211540be9523055e0e5401782dd0cea03dc1544125857204920a8c5b9003209440478c731112223c9988829032e3f3405690c127421154016817d0de6548c1ca84b1097500163288de5270a001402e82b9006a049613a8fc4824300d402e82b9083e3f4a02fc5c903aa05c4314405d806a0174871815f01ae3f1c89185dd0592446c32880d9038a44540928cc71ea5017601a80d71f8e38d40908f5300ba445401880d5224609dc88d865108a2446402d91170836447a02ecf5322460b246a98d4f2236002e2dc803101aa09dc3288dc517523a4441588250016017c02e87ab0fde1e3442480b506060dac25081f306de2a7c711881d03060732090c03502424454092c421223d048601a912301ae3f1c88d85b90592194406c8dc5105620943f7878d0242334c1b58303222e1acc1eb8003046e024451f9106824309d4883407383720be45f44067814205440cf807302e500d6033803481cf04e404b403585660adc931924f0b7609ac3e6923f01ce3e0c01a837b248a106c92c40e78842496203ec1211479019e06b80670c76197439e812501ce1bbc0f5934903b60e5422c81d30142117c324860905660b24311846104365094111828100fa45b491e8f770b76452203ec04306ee20ac3d282691f0245ec92680db00c201f2134c2af0bae1774ac18f5d22e645e48b8917501b6145450a422380320114a6980eb81d60d120f5c06701ae18ec32e877f0e7a1a3c09280e70dde1924159862308c2116422f933d043603bc0f58c8f247907aea1285bb191e48d47bb923b246600d406d837b24624fdc21484e7246e14542058a6c81df0b3c05086ef0c120064022806b005a05d41ca832301de094c11d80bb03d6024a10dc2b304a20bc41358223247a4934923800306ee490c4128471043506f600c81bc844709ac1348f80837b0dfc16d862702ba0b9c34187d281f70c2407d41718e2206f2033c0e7024a117c37782b301ae0b24033923d246a09ac2dd865102e210942148f7701b645248b6846108b248eca12933d246629bc9fb851509ce48da0b8c0e7024a117c1598067246a48f432885bb04d6035c1648459267a05c48b685dd0e022224448931f0fae4cbc11141718142117c22c923329a601b49188471273e297c17a8bf480cf0acc03381711792323a174c3dd2696074c1bf417181ce04940338e8f08be10943778de5021e4c52033c0e7024a028437780d729a605c418e8e8f00cd03ae07581b680cf534c1ea8de500ce0ba218ec0e7024a1bbc05094d302e2035c1ea806b1d1e0ba6a698de5040a0ba2036c48f083e01b402280a129a6117c30483d500320b3c2f493f7053a067ca4885c903aa19a40a640e785660ad4812831d202e0c7c798842101cd0c7e15982b5203a0df480c841b01cd0c763e690248633176c15742e98032534c0fe82e9108d0bf6acc85e304670d343e9412585660a7c8d7826b024900de030803700fa1e6c3d2931f105608cc2c5889e858719645c442c1a23211c488b42af8b7232b2096c12d05420ae47e142ada22a0a8487841b980c2177413b80370b7206e2133c45f222907162dc8e3e837345242f982e318fd04060a58153012d035e1538287054e02240478267055e035c0e2912304fe040471a81b90b9e0f7c9a5877d19d608bc2e486b9224d06e61578267054e023c044827f020238d4304829729ae02a406b9123038a2e24156827d10321ae40dc912684cf0a9c14382a70112023c157827f0202099a158c6b9205104065dd80a10b3e040414a4267856a035c13380e70842323c80b42af8562035c87782a31f8e0a9489282a704ce448c14384592232447c210841f222a445c88d80c18b7231cc23880c111110496157812485630a7c06b82b72362049413382af88be323c8d24279803619742d085a703130fc4a8c40d785420acc06b82b91f860aec88082a7031209e422c90f504a2192487f86b306d6223c41488892662083413f877925ee4fdc879828721ee2f340cb8439084243c213cc1c507b20a9c0c485cf02ba0a8415980d705723f0c15d9101050e43ec22c90f5083e43dc24490f308e2292c1718b82832f16e4238888b07f5062615382b905420acc06b8fc3057644040e28b89273e0f741ef934b03a2074c39f87410efa3f5c2308459045e43dc3f090fd21ea43fc143827f0d721944044824f21f6440c1ac841f066243cc82f847103122c7206bc0d70c120a5ca6b80a9054e065c13c82ad803a09fc5e6827d80321d2403482cd063e182a13cc1970b9e035c304829729ae02a4a6c82b9038a) (q (ReplayFast.packedGroup 6 0x8ec13d84250852069ca098def12a600941a8850304c64bf4136426385420aec8e98f6707b207520d3c04f04720064187823b04560024167804d274252d423193f7034e0a72119ca3f06de0da40dbc2e316dd03be00281b70b9a09ec027801908be10949e585e900ea03bc1f3861d07ee0574354817b06024f3c9fb40ef800a06dc13d845f084a4f2c214846129b2013c22c8615016203bc5c4938507be4e7c9a5952d07ba1fcc3ad873f0e7a02ec0f681cf03a208bc1ac852f279e0cbc19693f709ce08cc123826305c62e7457b878f173d099e06d813d2129098e50289ef0206092212fd1a7234a3d848d7907301b609762dc8262848f0be417289f7145e091c51342338542256c2a681d9046604f47c842339eca1ae47b441d985f20b944fb83af145d06de02784590b9a09ec00c823b0472049469b82ff0176117c230830f021a1094214933d036e07649fb81d309ce0d9418d80f88447400415e91f284370a8c81041f3838a0a8c0f8c039027a3eb20f5d001054646420e2cf61027a41ca0dec01908ce11b405693a1089a149ca87802c833f04f4544418ba3ce106c8f6415f8c9e28d2031c659249e3e0c93191f325fa09b4359836d06d604f4447909d1052018c6aa923e80db01b458841478d161dc4391412580d20182075ca23027a3c6a06bd22f24521344847406d875e0e8c60693a317a501860ae952505cd017e32c922513e609b2026c28f006f0064113843a806b46f48ca86b9238100be00f8312800b001402695bd00c200dc030805f01ae013446682811a0e0014377934903a651e40ed863b006a1a3c32e873d072a01b4017801908c202e4075406d824a448a030c005009a56f4030806c824300bc17782f1039901b632c804c80c3035c026800508b24cf4230861d0c7634dc02f80350032109421485e900ea4fdc1fb84e700c202e4016851b053601b2030d4a520c501761d58560809b035c002804d00c2117c229805f006a0b2402e8f53224a438c88d825d0c9e448c2da914880bb117c16482bb21d644ec994815100b901860268121006f017c01a80d7059200dc15d8f53222a438c030825d1d3e18d201bd1311eb243ac12e803701b6450a090c04d00be00d406b82c902423d4c88a90e32236036c12e80368243001423080d7009a185402f80350542057c0de81db03a60b4c09081b7050237941c18147075e1ddc1b84121837a3b2400c81152949017602e913480cf028403394a480bb106c8a7404d80be067c01a804d0576450c7ac80db22aa3ab413b8120809b01340cf805f000a00d406b83d500323d4c88d912501b60a9432790ef059e4d04033906100ba0ff4229845d267a44842688a5f098a449c88f82c10316447202ec03500be3d4c06b83d5000a067c89282a521de0b3c03390610066446c32780db059244542df938104c620ac41287ef1092128488a911b1ea6036c8918277099e388c181404d833e017c002803501ae0b2402680510172071415d8f5900ba44c20e6c9fb075e295a02ec2bb2286036c8aa8ead04ee3554502882b075201720e2cf5322364454830912501b616fc3278a0522363d4c06d9115224609dc0818ba8833f017c002803501ae0f540778d3708be067c16781cd08b202ec99e846100ce07120eac65101b6294a0e6c005009a035c22f805f006a1164230933d038b109421493f709ce418a0cfc00501ae03bc69b845f006a4ce415681db03a6067c05d81c708c206dc07681c5054243f426090f8838b4484260911c833f001401a845f055a01340cf82a1009a417c23084cf21f9067e83084cf08c24482077c01900d2057430182fc80bf001406b805f01de19640cbc045119a4d240e981db268218ec69b86ef08c2088c0c0d2ff0cb904b6a70839481df22bc32c863b1a6e011418994d308c2197439e80ef00db04b4a0a405f800a035c02f806d057600d41648181228643ac0cb8251033e44c48aa8ead0309067e20e8453226a44ec0a8c47102a1065e00280d71d92534c0c1d39f1bc9060606b800500be3b2402294d308c206f40e9816d038d057e00c910105ae01a40ae86030c8608ccacc405f80d601b415d8005008a00d406b83d50032017c0509341059e0b44016815f00ce024411d8237273e06048a18ead222609b41ec83c914a6301419d8495062e52d45fa418181ae0064304800d0685017e03682bb05420014022803501ae0064880805f047605f469b83132672534c0e9846102d905f63a7874100d205743019599069a1b220b9c041055d01b60368659006a05cc871806d224a446c06b82c92246193c2da825f0bba17cc0c28889222a4c7c20e8801222d05ce0028019006a01b489282a521de028403580d705a20b3c88d864f07aa534c033815f012208ec11b9107273e09b41a183f10c1e03f488f415f808a3794049820503e101b601a800501ae01b489141519bea20d441887991096200417882f3093d01b6092806d0c76197439e863b1a6e011418994d308c2188c0779339025b074c0b64125a2361944164815f21c60614133406da236011422c933d00da0f7c1ee939f0e82074c9a0933880db011402f9107046e024412884592232194400c826d0d660dac22f8889111e445499888290b72065c1fd9117008201b420f906108724ce408a8cb280bf01ac6f2952d012501763f78302805f) (ReplayFast.packedGroup 6 0x4cc12941839e62405c7d684c9203e060c15f8e28830740047d6813d204a09dc140836d203904ce30491a51ec237048d78dc30016469a083c2f505e202cc57240ef800a097c15190250072405c7d6825d0072036c80e4087a0023dac8f88e071c0a479400591ea80ab061c07782fe801f0014113827b00be006400786490b9e19641f386250c3a057432e873f0e7a015440c806d010e025415181071ec246bc06a86b9236646ac19c832f038a097c16c845108b6510c9e2852f01c1041e00786590c4a015400285cf00da017c324861d0032089c1f3815d0cba1cfc39e8087012a09eca6b82970152277422493cb084e109422d94b301c20bd4171914105d5038640c8a3f037e141405a82e10e7502d652b89fb149a14e452740958032001411383e70b9e20640ae865d0e7e094402f822b0072407414080db06720cbc7d68ffd027a00cc07082d9000206fca21879b0f421a4407287f10f661984170830d020e065452b4087800a09ec12881eb20023dac8f58299052e035401891e913ba016c9e591e680db00a417a82e3171a0ebc5784055801e0064002822707ce057432e86590c4a173c112827b00be08ac16482370472015403680e50546021c99c8f6103a6031c06a82fb147d021e002822b00be003c2e78019044e0f9c0ae865d059208dc02a86590c4a01b4072823904761cf4324827b04a20b3c02e8095030e52d40438f81249a03540188183147e1e7c1a8884b0f52116c25080b52966497429e840a810f003c16780050cb208ec11c805d030e52d4115805f0b9e006411383e702ba1974164823700aa189403680e5044a02b404a815d0cba1dfc39e86590c4a00142e7864904f6094402f813308b652cc043836b111e1e8c42781831ef23dfc06c84a10a86281a0c1c0d5000204ec51f40878efe192400286b9010e3e147bf833907a23d0c2628f7a810f03540188adb00021e7c3d487eb016a0c0c1b18a3b148228e42a1808682671094214846527ee157c27394fe81cb006411383e70cb2192412890250072407406d8a3f02760db400082810f361e7c19783d10fe21fac7fe901f0a4a0d8c181406d8032001411383e702ba19742e7827b05420ae41ec802900da3cac06d8ff080db08e411d877f0e7a006411383e70cb2173c167805d030e02b405494b5160a2c245c2849520820f442988b0d0abe40fa02ec18305fd0156164800f000a196431285cf0c9209ec128805f00aa01748008f6b23e238148f580d50062002c8f2845123d2016c0c5405d857240249c9802980ba0732007c00500be003c5c483dd07be073c0e8873f0e7a1df41178029119603b403680e505020af493186b924cd039615d82b909f101b6197844906b22aaa014c00f17120f7c3be873d0e7e00141ee81d3039e54b49a58225044e017c00c8ceb0c523f5c1cb85a70c0e02bc099824f003e0c945d880e4801f0014112822700be08ec11b8239001e4e149a5952d07ba0f7c0e781d30e7a1d043be933919d601349d084690abe53fc5408cff1b2a0cfa007c239046e08ec002822700be08ac004801900da232c16782d101da088c17f8187052202b4007825305760ae4014905901f61a1c25484f68447017c00280ed119608dc11d827b0456088c07793a1001f0014233826d057a498c007925884db0944812901d204e00e432681d501b628f41b1836106d9088e15d82b907b23cf482c81d5208503b611182bb0572404a036c239046e08ec1648005044e09ec128805f0456002400c817d00da008c063818706ca4ce42d38ceb274202a4006826b03f213dc076826904da0a04a5a83512a42116c14e925d24ca130c92b92530a0a12e214ec6b905d649449308651164e29d2140c2b1204909b615c83d9296a0d44a90845b160a2c3482986b920ad03b6076900103e73dac8f891f50b6e47b48f580311c0a381c005837b23ca106c8f340ed8572404479790090ca22e540ea406d803208ec002817d047208dc112827b00be08ac17f81832672076c0e981eb05f6069c036826880530f640e682f9005101b6002806d040e116c0f98005067203b413682a32052408c261901e84db46b48d984c3235109ae07d8628840f10942148503004901b615082b907b23fdc7f8865100d907ae0f582a105723fa20c1c63101df05d4026405f800a013c02f937301de22bc0c140ef80d202ec4578d37167d017e02f80ef040e4e7c1614207800a017c077804f01764d0404f80a3040d099e8d786b92365081e011801d000a089c32c8b8907be4d2ca9683dd0e7e1cf43a0877d03a20e5c3098305049e168419284330d220cfa0d3c26d05ee23c20afd1e523de133c8414063827a434a02fc0ef0cb200140278019024a34dc05d939f04720c3c0168237047609ec128822b001204340d3845308ba4cf4256816d03a6081c99c804d197e169c3078d9700be018c0af826b04d223c413386cb1efa04f4225426781fa140c25b82671f363d0a133c267027a10d4537426ba3d63dac8f780db14ea14d4537405f8cb20aec140805f07ea48941ec826a85030aec32c822b0012106c13183d904d203f4394826b84da03ac1358f411f4109b64f382f9157d09ae32c80eb027a3d0486c426984da0be451f4263a42a485c9038f752416423c01980db00b5069e0778659000a013c00c81251a6e02ec9cf8239046e))))) (q (q (q (ReplayFast.packedGroup 6 0xbe45d38af717222dfc3978b9e830f063417289e106d2287a01bc293006d03a617f950f0529027e002804f0176002c074809f268202c401393851a7e0f7c2e783dd0eb61cf40f68397030e06520cdc147031a0b941238617145d06560a38e1f031a0b8c5d38af716fe2e7c0b28200831b28145238a7514fa06545154187828e02c430a84612966091c0c082e3174e2bdc1dd8b9c830328145238a75038229f20a3c1d9028e0b8c5d383af15ed051e50283af14f9045e1cb86f1006d03be7c182bd1e6103a6027912881cb4094026901680e70a8415c8fdb1fee3cac0268fec80db0aec15c8f3d20b23f94817804d80e60b940dc402780da0b0c0368659004d00a651e836114a5009e036800b050a00e40768019025e024413480ef005252e41648089000a0894113804d01ca1a1417382db03b6002c06088cb01d21074210802724b24f1c15e901d2032054480d40e988ce18440de40e59196002c00c833f0d965464210841f05b60d1401380a5062e0c6c12c829a809b0064097806d00160a1401c80ed012209a44658005044a0ce408b86cb2a3203a4210841f004e0134724402987b200a417c80e481df051c3a380cc81cb2c441d783a3181a2f4c374814681833f7c15e917c80db0014113800b003203941428091018203bc46681eb07ce01740ae8819065e19743b9806d05020a8c133405d85b20f9c0ae88190cba0dbc1b4873f06ae0172077c00b050a039400282270032182407794d7052e02a42e38037059a0f9c32e881902fb1cfc01d85ea81df089400c863b068a4b9c18b80ee8183002c1428091011201dc0728649000a089411382510032065c22c94d32682117c04f82d900460274312861d07ce01b40ae88190cba1f8401d873f0e8a1dfc2f5820f04a6034408c818f0182561cac4817105962bc45b787b7171905c683991af234a17740b940c1a2b245b48b9917b22e203048b7409f813e02ea0b7c21b235504468ac82a31fbd03be4669349060e076c09640e5800a08940058019171202b602a809585b60d140ed805f85ae04cc183831715210156321817c80733b24a6940319ec20a8c798400b801600c401c8b3f28f60b7a01cc0390062002c9cf84468073001401880570016017c00c8eb31e2a003c00a939f1bca50543188d5d0a36090c1fb403180164e7c01882c3007200c432c4039800a089411c805f006203b4005939f04f608ac00c80390642080c0d3805503e20af484e813d1f05015615d82b91f7a04f479e403980be00c4465800504760b3c11c80552742002c00c8225061e089c11b80ed273e08ac004833902220cb4086826905fe1b2c281829103d20c2412981a30d921cf433b852f097100c6005939f00622e24312803880bb06dc51f4039801600149cf8031171209ec02f822b015a02540dd8039065e116c02e80ef03d500e602f800b037600149cf803104f603940f58039054646cc8d781c502e100e60058005273e017c11580391f5a0a0409e816e812b02b40058005273e00c45c485cd00be006419c832d00ba07ac04a82a3236646bc35c83e71031025602f8005001600c49cf8b89065a01740f58095015b002c002939f00622e2413d805f05420ae40568339065e01740f58fa91e5604f41cf82d8815b0ae4150800b000a4e7c018827b00be02b40dd80e503d63ea47958ff71ff604f40b8c6b902df0b64155881881cb09ec304845b052e10941c493ca815b0ae4150800b000a4e7c0188b890b9a094402f801902220cb416c805d03d63fdc7f38ffb042e199405686b910321de410940ad85420ae47fb8ffb0b6e2e2432493cb1fde07741f585db19a6206444487790d9221fc2fd830880bb1824a6b8297003a05bc13e81808063001413d800b00be08ac004823b046e08e401886250456002402f800b000a09ec11d8237047200c431d8019001e1974993945f282a0b249cf8251044a017402a830f015a05c4072818703360ce40c6419ba73e06cc0dd820308b628fc043418d84f6061c9cf8251022228fc0f9418781b203547bc40e581ca40020b8d4b5003200142e6800f06ca4e7c15c81710cf21efc19c866d08b60d440c383d9031a1a046038bd50ec6303a0c6c18b074a2f4455985d11755062e5db83691585061e2aa900a82e30ae4002939f02e20cb467f81b30376080c22d81870a9905c615c80230e7a1cfc9cf833f0cee04440b8845b296612e400b8187947e0f640c18bd5074a303a0c1d04101b63cec35c8f3e82e3008c1e08465084a12e4277819a8063006400285cd001e0d949cf825102fa4ce4099860902e21b8c2ae80fb03760794392832d021a09a439f805d0cee52cc25c84dd002e0ae47b591f123da035401884e713fe479a00bc4dd20223cbc80a900d0b6e139c802954d20124cc44448c72801f00640ed81d3022a06ca005c00f054e003c02f8017260e4e14164800507064d2ca9683dd07be0dc45a381cf03a61cf43a0877d075e4ce4a16813301da060c1d7800500ae0af40598f83247e3914723926304e6002c35c8a19031a285a0c1d025204e0a0432682750d7211245b381cb169504ce2e68cea802f003c6f28659001e379431d82c9000a015c02f80190b9a3acc78a801700a618940908d5d0486060c1518133067e4d8430e83f70852109432e83f10d523d3433693f70efe120a099c019062a) (ReplayFast.packedGroup 6 0x244044808f04a20014016936523920efc1d881d3267218241f88144805b0b240678055000a00b438a871f0e360f0c1dc82110d96107c28494dd041e038c99c81db018e053c9a2848481c70f5416780a50c62025c0118138805b069c16480cf00aa0f5401685c919d63e94a9380fd045a038c14f82b50f723fb2071c15f1fa6194406c8028805b069c16480cf00aa185400286cb083e1424281803d29ba00b411680ef21ba00a2021c2f516e100b61ea82cf014a004431893a1028a008c23281a901cd004616782c9019e0f5414683b7002200b410780e3068100f620f803d056a400c8089009200a010c0b6403da2123f14888910d221600f40b6c651063104b6143807701120244086827f046e04b40a4c5b30291057e87f82a31fa9052600283b1077e0f940ae82c9019e2ec40a2941326724c340e981e1018e4d8c39f814f02922984116415590363f4c15190fa8293549c01d86b909f614440a4414f867a09ba0a4c81b2299051667586310b32008c219953c825b069c134822b09ee01f4090950b0ff622943ff87bd0d36046c002936f02862be40fb83c314ad048651982f91765045e17c8a50821b0a1c04782510592033c1ea8461021a09fc02a82371a6e02ec00281ab07860edc37781110b923e9407e8117053e323c8db4117a25641a4267914a82231acc1a086cb19fe107c8318d01053e41d4a3b8c8f0bb646d2086c287011e1164002937708c202440ae8d37062602ec43581ab04fe08ac11d8237021a0ef40ae933903c213dc0d3826900fa13dc00283c32a6600ec21181110e7a1e1429784fd176212dc2a6411189ee4fb4039410d800a057469b80bb03560b2406783d50c120b3c9ad800d02c609a42a640ef85ee0be43288a510322292a076c2c9019e0f5430482d104d501f6002839b05ea0bdc03e40e993f6293c0a28a4c813f0a3404f40e5947a27bca378a74813f0b2406783d5053604d404f40dd832606840cc80e6817b0f54212820727ee0b44a5a838f013102961c680a90c61027e1c68096810f0b2406783d50e2a187c31381d704a501ce002839b00e60be46028b69181901ce52b8b6914a101b60ed81e1038e2e94038405f83a60784085815480a73604acc403785c22a6c5ba8361154d00c63bc83f1004f0c24364400f8292053c04b400ba0824022002c00f006e0014013805705be002c0368049045201a41058b3e8017003c01b8005004e015c0058eb31e2a0054018400f800a002c013803700ae003c174806d009208a403482db03a60f72007c0050016009c6f288cd269218ec0ed80a5001e012478a831304521f642cb873d2a1e4b9a007c00b004e001401b8de5119a4d2405281db0c76015c03686310b8e04b4188800e80333cbc7ee9011009a400a007c00b004e37949a4800500ae01b475980530256003c2e682c900321a3c00d812106ce021a01bc027001600140279373006e22bc59f403780d2165c00c8ec9068a0b5c14d8317268222bc2a88de4804f017c0028225044e009c9cf800b00e62e2432c8027273e002c1428005044e089402f807317121924048809f00320224187825107ce057440c865d00761cfc2f5803703d6044402e832f065a05bc1408421054605c2039c01900c20064039810d0689027e013939f00160a1405e8b8905720a84002822500320224187805f044e19641f3815d1032197401d873f0ee617ac01b8fe9022e0f6404f817c806f535c01b8306817b002c142809100be009c9cf8019297204bc05e80ed07b20ae415d90590cb2410c0d382690ca22fd401484950792301205ec019001e0b6c9a4805480bf009c9cf805f17121964013939f00160a1402f8b8901de02440728005044a089c00c846108be03a402e815e80bf03bc0028225004e0064005828501120c3c048807701ca02c4113939f29723b24092812f05b6017c18980bd03a607840b6845d0ab215742a985330cb2387c0d38197065e03e433684b70d220844281875b23da00a417a8c0517ea125406e4197804e4e7c0d3833f29220c5c07b854d04d200a4281818585ea051a077c027273e03bc16180ef0576001411280270032002c1428089061e0394113939f04a20b247648125025e0b6c18981d303c205b422e855d0aa614cc32c8197065e03e433684b70d22084497f818507b205f417c8c0d074a2f4a0c2d22d22d6480490a8184832f0244013939f067e0c5c07b82550a9a09a41ec850302fa0be40a3cc0117a62ecc0848bfc81df117c013939f00160a14002822500320224187805f01220a84072822701de0cbc0a3417d94860e9452b4147a9b22e24230805d233a464c267907081df00140058285044a009c00c8089061e017c9cf80e5044e0cfc074c2851712022405b861d005a0f9c18d815d1032094c0be808280bf089400c81971d92049402f831281cb009c086800500160a1404480b705fd00c6a6b8030818310942768428813f0bd41718b79074a2e32039c01905b60d140e994f2806301cc088803101ca0a8c8d7804d234901b6005806d01de030407282bd24c6013491f4027804e027ca969385001634fc1ef82850b9e0f7439f873d0e821df404481cf03a2074c1ad82db028e08bc01d85eb01d2232c0f583970c2a061c17182f9032b2e9c57b8b7f03822e7a074c00505120a64099849101da03a401b818705c6)) (q (ReplayFast.packedGroup 6 0xec02d80050592033c1a2802325f217941db93a1197e25bca1985a7096e137433e80fc80870b240678005005a04bc19a82250666005c1ea8285045608e4167810d0a66049c02182ab0d96069c2848503022e03c40f781fb076e0c3c0d494092742025c43a887302721ff444c802302c64be46418073010301fc17a82f7005101fe09080ed000a0e6c17c94df149d01ce002839b1c460484a8e921517f9010e002802d0592033c02184f7024e04bc19a8333002e19f4039840d04d25072039c005005a0b24067822700c2043427b81270a660a1411c823b045604bc19a8225002e0f541cd8785022e01cc0408203076e0bec9d0829104a6075c0a78873113201fc0a286d11905053e33e93ef27661e540ff8b3714a5051633e807f1b6a2f8a093c14f05ea0bdc53e407389ee069c134807d00e50206113832706660b2406783d5078a157c147828d071a0e3c12982ff0d560204064844f0a2210a2086c043000a00b414283350666005c08682ab0d96142407883b7274211a2078c2cf047208ec19a8227064e0b2406783d5078a083c147828d071a0e3c04b825306120bfc0788676821b010c002802d050a08e411d82c9019e04bc19a822700c20c9c199801707aa016c134815b081a4f14282878501920bfc14683c501af080c0da40c98046049c97c80f90132075c3584087aa161ffc3de8117028a032202dc0d7057a40547d584d1201d010e002802d050a0b3c11c823b0592033c0978335044e01841128333002e0f5469b81c905fe010c15586cb0a12140c02d934107c2069c08b83b702c64e84641808701d600a417a8121029e03b65e98bfd02d23002043c005066a0ccc0b685410a6a4854620405b83920b2406781b108ae157c1e280810219015609e836c80870014016828504720b24067822700c234dc17f81c9059e08ac0978335044a0ccc00b83d526820f8427b81b1076e0bec0b193a1034e320c03e814f04d2035c0b686171e81005e016804300aa021c00283330b9a094416480cf064e08942d983bf00c20cd41f281331fae18a47d293390b4e181c0ed81d303c204ac0e3936501f203b422d852f096e005c0a9816f00da016c54484d1032d016e0c9813d0d02016c8e682a320a505be0b784d1070905be0c9813d0d024bac35c92e882a7054c0b8802102dd05c60b88190802f005c0564197827a3cfc1518f6883273ce41518f62832341ec1518fba82fb400c151919281db3f5c076842482e3256c35c82a31f7d05be59a85411659054e7dc82a320f105268cf82a32021005e00b82a3233a13448d140ed83c2076c0e380f907ca009403684b10abe03b41c284d309a24a42076d07705463eda074d19b05464032056cfab054641c202ac02d00aa021e16480cf009209ec0564055850a08ec16480cf00aa00b400283330b9a0f541938225066a021c076826b0d964ce42d386070c0a140c0ed81e1038e03e425b852f08b6081a043c02d044a00141938285046e08ec11582c9019e015402183330b9a13dc074933903b6074c0f0812b038e069c13480f900fa054c04383c5036a116c0a4415387320ee47d240e9805a010c27b8005066a08941428239046e08ec11582c9019e015419985cd04a20f54304813304a61c3c38a871f07720f0c04386ab274253fc074815b081a045c0888153083605b402d92e321ae132c979405b8d72436c96a8fa32586143495880330ca2016a0b6d08d2456132c90e41538a9a340435c93aa82232c3417b8b2681d313dc0d3826900fa03a417c939327a6483a04ac6ad0d52094a021c02d000a0ccc16480cf009e049419380951a6e09ec11d845f01760edc21484250dde01b499c402d805a04441438043029700141d8930b1c364e846e64111850e010c16480cf022247240a54111800a0574082c3bd0bc903f68c68833255d026e09f809b0a5d022e37a885a808709fc11b80fd005a22a46dd808b050e02440d3930b083e142454594dd022e1944021802881fb0a1c045815304fe08ec01682510122069c0888045087234dc00281b1062606940d586b30592033c1ea8f73059e03f40b18283083a27cc1858265020a05b497484c525b905b61b5888911224ccc3eb886f229e44cc89c9147229611c46b64111800a0b24067802d050e022c13f823b02a606ac0d8816d076e108411b825107aa25bc088868d0d861b141f880610c1a02620b6c0fd12dd054e16480cf029704942f2408b850e00b416480cf07aa001427b816d1b76386c13f88a9046e08e416782690d72022c10e930b0842052c0a98097071a0c3c1e293a103c505b60ae82870bca09fc115823709ee01dc04881a704d201f4090869b2a161ffc3fd87bd114a032408b855b26de053e52b82f9181905262148425296a4fdc27e8072828b542c3fd88a5141a045c75881d528dd045e3ee82f7022d04b65e88c0917fe14eca1c930f29950436147825281fb18449d083f11f1503d62cb8cbe81df402415a910c81cf0c940118630805b0a1c01684210b96117c16480cf000a018413f823b01ce03b4365939126721a2c22d832b066e076c0e981b507324d941e240e7850e00b42e5845f0592033c030827f0476531421080910112052416480cf07aa001413495270c1233ac129870f0e2a0f0c1dc80f50d56083c071402d850e0434096827f046e08ec16480cf00aa) (q (ReplayFast.packedGroup 6 0x2cc06a8b15161e15047c940c9810203241b18a6b140e29fc538853914ed03264fc8a37147228ec29c8a40810f157c002839b00424e4c909908709a24862010c081005a280c53c8a6d0042059a040c0b514a101f631d82c9019e54dc2e6860906120cd4386407b87021bba03cc00128061de4000865900fa00140008287044e500c39e873f0eb60a14167823904760b24067812f066a0c9c199863b22ba0a241ea8609014a0d9433b8429084e117c22d84510a5e4cf49fb814d09de0bfc04b828d03da01e46828a3e80f300141cd807900f501f6000807d0cb101fe11382c9019e0a3c146825305fe01c433b407d800218ec8ae851100020014143822728060a1411c863b22ba08ec16480cf059e0d9439f873d064e0cd433b807105fe028414680a50c2a1d6c097833304420a241ea839b01e2139c2758425012e116c0f6807900f628fc17a812d0afa21cc3f182c701aa3e4c7a384d11f3101ee5bd803880f301e402d8a3e80f34e4c01c407189661442031ca5114662954a3789e680c3148c212405b81b2036c79f8f2709a23ce201cc01707b6205c406802d14da50e4522402d9c4600a629a840a802f29445198a5513ce174452b4001805a000402a8039002e094416480cf000a0ccc1938227044a16cc0308335025e0f0c16b9339024e08ac11d82390256016c365806d000a0cd436583330256069c0e981db0786049c1db85030a12045c0fd93b310e6226403181b500e201ec2a98029021101c608b81fb276621cc44c855301020322031c0050786049c0fd93b310e622642a083b7066606c42128453013604e4014c07f01d60bd4014405b834e13dc134807d02421a6c08d834f0ff622949b740558592033c13d812505ad00e60008017005a0b24067800506660c9c113822500c20cd409782d7267208ec0e980c7038e02ec01c83bf26ca04ac06380bb00b60f9402a405b8262018c15e82a51fe501560ed81e1038e03e4095806d0a221374258805b05460af48e991bf23aa3d9c8d085b700a9016e2af805b02a603f41528ff5033e3caa02ac6b9079900e699c812b029e4ce40ed81e101f20b5c11582c9019e0f5400280390a0601541e28087019a03ec54c828b03ae55c43094055a8820e6437984b68073069c27b826900fa02b40819215162100060028039077a0002021c3d502ae01c2000c043170200e402193750e7a1cfc3ad8209195e00141d893a107ca00b41129341066a0b240678227077e0c9c19983d7002e09441ea839b04f608ec11c82cf02b64f1417d93250522094c33b84670836077c99b852f0a66042400082bd00aa01e496c86b925ad01e606c8181166e194433e92c5256611c4531400180f2298400090430bfa40d203cc00b030613e43278a4714ea28140b280788087001401c83b1274200b411293410592005c02182851b9a119c20e810d057a462c95f92ad02a24b42086cfe1207240cc0a8903c80c71b2c35a868100c63e7a021c017005a001401c8043044a4d041d883e5077e08e411d827b2742089411382c9019e52d423484270abe4fdc09f80f129fd03f682a8fbd033e3cf2021c043047208ec016827b000a00e41d893a107ca08949a08335077e089c193833307ae005c12882c9019e0e6c20d84690abe04fca7f80f10a221acc3be86c9061217ec0848001057a015602a8a231f2e03640c0405581aa06040758256800300048228f3f20b601547df400180023cec7968f351e66288c2db82170cca0fb42ed8ae0800303f409e803306f220243d180012ade036c81840fd9f763ef47da8fb31f6216dc07e4109a83a098c15e85bd200e3cbc8089005201203f6446837a81e308e411d82270592033c25884af05fe0a4412940c981fa50742698f6d23ee48048ff90030066101a021c02d000a00e41d893a1044a4d0400b84668073005c01682c9019e0f540028333064e089c1128061066a04bc02183b907864e84064827b1dce0d1416d80390046074c0f092f901f203c40ac8421021903c66e6814e819300b40028333002e089c11282c9019e01840978043050a08ac11c82cf04760a2c07893c502b60f0c9a083b927420c9c1ea8109055614140fc84b908d21c5c064410d800a11ac38b809903ae0432084c02d000a0ccc00b8227044a0b240678061025e010c142822b04720b3c11d828b01e2056c1e1934107720cd41cd94ff0a160aac282811709ee04445068139028a042417a82f901662c42084c10905ee3742084c121149a293c0848a42828b060c00584f90c9e2814a868a6e827300141cd92151c46051a078c00507864d041dc833506660f54078814e810f1dc43ba808681e34d0400281390e2e03c404c8693028a13a40eb81632751053e365826902610516002934102721c5c29981a715f20e6ca7f8557022e021c98d814501d606140144145a42a388c5e18bfd27a61e245884087834e13dc134807d010e048209cc72100b61dc41344131a6da4032086c4e9079612da07ecfab057a423a078c1a90afe083a039c2c9019e34dc1f082fa80870b240678005005a04bc19a822700c208941938333002e0944021827b01223b9c1a282db024e078407c807301da03c436584210a1203f41db8e4881fb04c423340f189ee09a433e941c81db06c42f24073800a01cc365842108da17941db93a112dd01ce09384f704d2) (ReplayFast.packedGroup 6 0xefc1d88631018e0dfc168801d002a1bbc9d083bd014a182430a828900020b24067945d1fae33ac1c1800d06e209342e584650a66003c04982090225003e6878001000a0e6c214842500c24d8428184e7065250b43ae8087145a283a003c60900020b2406783d5000a001c1dc87150c4a1c3c313863100a600741838099023e02541264007800a01541bf80c70c620e2c16980011bca07840e9800f00060044052865d0e7e1de42f5835d000e0dfc0858de5000a031c31886230196023401840078002000c1ea800706ce012c21180470079015600782d1059e00040018011000a02941ea8055035a3794311865d00724ed42d081010846116c2a4806504e10156000800f000601ac1688005009a188c32e915d01264f4400a804b0c62108c1c583410ef214442a4889b2a0101360008de4801f343c00280a50c1200046f2863b0cba457439e8779009a116c228852f001e0dfc97381e107160d5402f836700a9003e026845b000a029400080111bca18ec32e873d08a214bc1678067007200046f2863b22ba003a01cc2c9019e090c036400f8002379431d865d0ef21cfc68783d5262a109c31b800f0072035c002839b01920bd40838b5716a62d443c78ae4807300141cd80ef272600e2033c04d000200446f2863b0cba1de439e873f22ba343c167845b000a0294228852f1bca18ec16480cf07aa0ffc02a83670486090417683f7051a3dbc18a83c503a204dc68d81df066e19da026c0011bca18ec32e87790c921824164800500ce0dfc97381e107160d54026805f06cd019e0008de50592033c2128067262a17a4036cf4d07ed019e31d865d0ef2457416480cf0852109498a85e907ee3dbc276851080ab00141cd803905ea2d5c5a980cd16b100e6508802d142d009600080391bc9004600286ef076e009431d85e5004a18ec32e87790e7e192422f8459267a004400286ef071600041648341084a01549a4835702560d9c026cd0f00ce43848889109009a3d42033c43f191e3db48ff914922c5015698a808527ed00e6214842527ee139c2f480d4804b004400286ef071633ac2e483408023001437783b701425292000c0010c7651740008659000218940008011119a08ec01280550072505403780c703c2076c16480cf000a0f1408a808f21220fda012c0010c4a009201fc333050d00960008011282a076c16480cf000a00e41e281150c820784466806f018e00fc17f80f90b9a017c11d80670c760b24067865d084e1cfc118802480cf000431d915d0592033c00888cd04764c9c03883f6807f001416480cf00020044a0a8039078a04540338001002250540e981db007e10a2033c00500720f1416480cf00020044a0a811503a6076c03381b50c82233411d845b00b201b4212406788be001401c83c500020b240678011282a045432088cd0476109405c806c8073000432c80010c76004401c88cd0476505406382c9019e023c189944107ed00be1cc83410b9200ba01fc45f08b606d201cc28700020044466823b282a076c16480cf000a17341c9802f8c0a1bb4129401180021a3c0084023802600ba008c001260e01cc0488010804328045018a0913f6007e29b894e8023000432c8005000201cc008804904f60b24067863b068a007c01c822728061cfc8ae812f066a0c9c199802325f201f41cd8307076e00fc03384230fce17ac22d84510136043401082f501b202cc1b9406780761a04033810316260bd45034067a116096c51f403f84f6107c2f5807e807301ec32c40318592033c147828d071a094c13090908023000432c80670c1201cc04780010c76457404880890592033c00294c504fe08ec167801106ca2b8c01840118b3217241a0801101cd00c613f823b298a019c3048073011e000431d915d0122022412882c9019e188c1fb940300621d6c39f873d059e001403d82890736027c28880dd076e53fca5a80e327ee07b401c825b0a260ad401f903d209a13fc8194039947e00e206ec005078a037424d84552a45037628880050736157c010825b0a260ad482584c5208d00862af8511147e008491084c52115027e002807b0c121854144839b013e0edc68993a101ba14cc22d80eb09e600ec34080f105ea07dc0968c0f27d20912078ca3f087903ae002839b007a28fc17a812d03fe5024439889901d654d4a658bce81d7062c60740dd9a36119420e84fa813f0f14107809e80cf0f54039827f059e019c11b823b000a029404780010c7645740488089066e00441e281a1035e037404b80eb09d613bc9a6820d000a0f1430a863b22ba0a2416480cf07ee344ca01875b000a0e6c0788a3f05ea04b428982b5207a412c24a853517e103c6002839b01de03c417a8177007103c600b80d9201903ae000800507aa09fc11b807301120b3c048823b011e18ec8ae833700220f1406e832901ab0b2406783f728061a9c11a407380024c1c000868f00e503360ff83910e662ab2039c00100e61962010c0c90041021e5f280db01aa1d4a03cca3314ae293452a8a4f0d3605aca6540738592033c14385cd000a000403e8079066604ac142823b06ca056c11c812f066a0894193863b22ba500c282873f0e7a19dc0398087078a01849d7845b1a35021e2518005066a0edc14682ff096a157c04380c900b7016c06690451f6a134481f40cd85ea)))) (q (q (ReplayFast.packedGroup 6 0x2e9c0ff8be316f9004e0008b3f050a08ac00183e5001a004c0c682e301b62e9c57b83c71549004e00082f9030e4852003c001000e2cfa008c2f905ca28a40cd81f513ed003e3be85e6801b003407282e3173e2dcca378aa4801b0be41728a2913c251bc50f4007884a4f2c142400397120006000800d000e0014009863b119a003c008945d000500463b9803d0e1e03fa007c6590025000e0038013119a000c1218001001a18eca0a81e10046003a001c0030002003478a8615000e004c31d915d0056505406388cd28260b2406793b50b2a168432e822d00361cf410c808d27ce0c4c0aa84210d2200443b080c703b60014085834101ee0c5c10a83c50a66154c00f801505ea02fc5074003800e004ca0a80c7001a18ec01188cd0592033c0228003048605ec1fb4003800e116400280130c76003407685e507aa0004a0a80c703b6197439e943303a607f4001845f084614143bc80450626037c457813b02fe12ac78a861522ba00ac0088761119a4ed42d08549096e006400fc00507360bbc178802900f1006612490631a0216ec8554013809a34fc003804d002600940ae4013800e0034026800505ae004c00c93e5168e0c9c2784019800a041470d40138002001c006804d2672074c00f9365285a3c5406381e100460b240678005077a17941f293632a4e1cfc1768359011a0cac010930d00321ae414f815e801b00c498380311a7e00c40038025008600041b8800702ba4ce406381e103a60004009824100620b240678005077a0e0c1f293630e7e0bb41ac83271c36343c058805100720032021c0010692004c003933903a6031c0f081db06e20904000801300624d94a1686150592033c002839b021e0ef41c183e526c61cfc39e82ed06b20ffc19383291a1e016400680b108c211643c781c10a5e2d22018c04d0062196201ec63b0592033c1ea861b0ee618843878095013100c6003804d282a078400988cd048618ec1208001001f0b24067800e80570d4c17782f114a1004e0098007005632bc0ae805f267100ae0008013000e379402f9414803f3f5c1a492f48027001c009801f004b0b24067936503a60b5499c85e30c7e062200fc0050002001c009815d05ae4ce498a806f077e0934a2e8fd7003e175470d401f800a004c1de800702ba4ce4063800105ae4c5405d80510849004e00380010592033c6f288cd282a01bc12685950b42006c00380011bca233498a836700261754a934013800237941af8658800f00ac0098007195e08240ae801f09e24d8c39f9437059e044c05480f3011a0c4a00fc0130056001c657815d000200140468025077a007a012d3e504520ec406982da800f0004009802b000e0014018803d02ba008c0ae820b05120014a168093008a01246dd83bd004a0012018c00500620ef40154023803a008a018c005000200ac009801f27ca01241d888430125007e00f80130056001c0a54025877e0f9445482750031007e00980a129a5004e0158005003e004c27883290589004e015801f195e00040ae800500260ccc02f83b11b4a0b6c094824d0b2a167c6ea82288027001c00080130061007e0158007000a007c01e815d04160014015801f004a00f63be83ad0656084a012c01f00560a240008005285a0efc1de83710706009417882f313de00f41f29552807b0504438880d021e519c523402587ca0062010c2f105e6514a00fc02b0042001c00080050cb200c402b842508524c54a5c80250efa140c00f82db018e4be4021401f80ae01a46fc801e804b4c54144800502ba50b416d80c7077e4be41b8803d0eba16cc1c1801905e20bccaa98a3d13de07ec0124019803200341b8800507360e0c0a08871101a0ec4a3394ef05f2283a018c6591b764d0c545827700610086002802b0096004c00281c9005610a4010877d26ca1a9428180ab017a21ea010c425002600140e4815d0042078416780470e7e0d6a023c3d501321abc0214021800e1964000815d000a008400981c900560f5416d83e500a60dc4687800d008e08141d9819d00c2030404b405387aa1ddc1da80990d5e0182009c02b000a004c025c051077a4d02018c65101b62862009c0010056001c01882d3041600141df83710026008468381c9084a10a401e800d008e0ecc0d8948a808f02c401c8382807b1e0c27e8042807300141cd8201014e05941d88b4a8063004c002802b0762194a00fc01f0849004e002802b00020f541678031002609342cf8f4e80634d041f083b3033a32fc04b859f2259004600882ef05e2295a015c04d000e1962010c9e926e60edc07a401f8852140c524401993be0be454b401581862842003c007000a000475980150c620ee4099863b22ba0edc1d88f15280a015c19383330cba1d6c39f8779003e0dfc1ab812b0eae0d9c00c8107081e00841778a511466279c52b89fb004b04740e18874804300441a989f50dee284200fc007000a000475980150c620ee4099863b0cba1cfc8ae83b707624be40098f1500ae0cd419385cd0c12185416480cf004a537410f942922ae10446ae840108564f1c00780390cee04643ab84a3003e0bbc1788a51149a008452b8a4f0a8a00aa00fc01106a600c4573801f15c900c6904887510e2217c43384e128622d82008cb5905ea2872007c3f71ede0932006ca1705f22d9a003c005000e) (q (ReplayFast.packedGroup 5 0x24010827f0026006c11f833706560bb40bc802e80430c9c1cc817902ea0bfa00dc001000a0e6c00995270cf200dc0c583690c8e2bf2004c005003a0574a2e83c522ba000c00082df0122006440c803b002a0b640478ddf08c211649bb852f09120e64193831104fe008400d822b0011006600e861d0c4600040ae945d1032000c16f803b22ba005404882d90cba1d1439f8ddf00ee00141cd829929b202944f18297043e45841db820f012e04640c7802311360d5c13d85110846116c29780810032092a011c00102ba517400182df01220b6403b8819000a0e6c8ae80150232063c32e875b02c2006c00494510456017200fc5db02e5007630a8001171200141de83b107ca004200bd34101420edc14a4009802a2064002839b05b23b6ca3781b700c5000e0018659003a1724000800905be005c001878102c21a14041401d8012000416f801700061e0431181610c3a009a00bc0030002002433982de80274c3400986b92a4d0026001861d0c4600243c08161000a0a1c19a80270ce5004e0af829f056a3fda004c0030c4a000c14385cd02c20f9c0ae865d0e7e45746ef8225000a0cd4142803f0c82004c0008009084a109c22d84510912005c9b094431245005e00a8819003a50cc68d8ae905b2008400b801b05c652045b7401d802a00141e29425003e141400e805b0169007617a80e10039006600c80b4803f005440c82d9003e00861b7801c801308ac00480750bd24f2c176939526c207849fb84410fc1007e02d8016803b00141cd82f50059006e00a801700330b8c24a8b82802700141438335002654640ae40138002000c0b080050c820a14143804f00260d7a00ad49d05ea2cea009c07527964d849fb92f7279e1cfc176400baa06002a003d37b05f20b945174003800600141de8003000a0efc003400f9f220be417289e0801728f41718b72800f0004002800307622cfc1f28641001e13c414380c526c2004415282bd045e0a1411f823d066a001c491800b0832193c0f3818d01b63caa007c001167e000c142800507622aac9e583e5007e094400380110c2a0af4152800f1f523fbc7958ff10b6a00cc1bd4011800a0e6c008818d05c60652008c00507360be417289f7145e28840e08a28801f003c2c29058801f0a8c15e91d2800f000c00283bd00022cfc1438ca3013a028c0028003000e000459f828707ca0a1432080c509e24d840ae87e127ee248a003c00700a200149bb8001167e02c400183bf07620ef401f82871946114c1428335003a027422e845f049e1684007822f00060f9400083cf000a0e6c009820926ea4c943ad873d292e00440c682e3173e) (ReplayFast.packedGroup 4 0x2e001800117120f941178091001e002400283bd07620034009827b064e048c0058369026210840088467057a0a9414c8fe88027000c00080091c360a5c2cf85970b4e4c2c2108258801b0004117800300762e240478091000a005c009827b066a0c9c0918003000a00045c483bd29a6028c117800f001600341b4800500022e241d883bd07ca08bc00492150022063415282e3006a46640a891968027000c00280011712023c00b83e5045e0244004827f0456003400980850a223dca009c00500022e241d883bd07ca004415b82a521fe43b435c9102801b0014001800117120ec41de83e5045e003c00480770016003408d83692a164c143ff818d0f7a07dc0a14009800a00241df8009000218945c44009803a00243bc81610c4609e2004c001003a0574a2e881900060b7c01d915d01220224047865d0e7e19240b086230c3a0064004830f0026006c00a82ed060a0c040f080af08a221da00dc25100060014a9380e9029209ec1998421015a05f402082af0bba176c8b2401585b208cc40c40138006000400e815d28ba0b7c047808902c20024187881900764574048865d0e8a001422c81a5016e117c244842301a204d428840098032000400e815d28ba000c16f809105b20224047915d002a206432e873f1bbe18540b08005078a))) (q (ReplayFast.packedGroup 2 0x28c002808f001a54a43be809104a200240b083b10866001c19a82272a321b2401387470c25001e00080070012000c04580111ee60adc15286170842107c87890ff003e43ca005c009000205740058b3f04160b7a005c15d0012002c209800b000200141df8b888017002432c800a801b4d0405083b30529) (q (ReplayFast.packedGroup 1 0x40028b89077e001c000800b00062e24a9491c90efa00240b0800502960cd411384e5004e1084233846d0886157a003c003001600045c491c929a6) (ReplayFast.packedGroup 0 0x400480030cb22cfa001c0090cb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38165 : (runProg 6 (evenMask 217) (s38165,get4 s38165 0) p38165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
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
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h44 h72 h86 h88 h90 h92 h100 h102 h104 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R Z6971 u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R Z4763 u72 72),(R Z7650 u92 92),(R u15 Z768 15)⟩,⟨Z1765,Z5744,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6447,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3767,(R Z7102 u44 44),(R Z166 u36 36)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4906,(R Z7750 u104 104),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2015,(R Z6004 u104 104),Z2015,Z2015⟩,⟨(R Z2987 u26 26),Z6579,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4037 u72 72),Z7200,(R u42 Z466 42)⟩,⟨(R u24 Z1202 24),Z5125,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2275,Z6108,Z2275,Z2275⟩,⟨Z3197,(R Z6687 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z676,Z4484,(R (R Z7378 u44 44) u104 104),Z676⟩,⟨Z1454,Z5452,Z1454,Z1454⟩,⟨(R Z2501 u104 104),(R Z6222 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3299 127),(R Z6836 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z6987 u44 44),(R u65 Z27 65)⟩,⟨Z864,(R Z4801 u72 72),(R (R Z7678 u44 44) u92 92),Z864⟩,⟨(R u100 Z1859 100),Z5831,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2790,(R (R Z6484 u92 92) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),Z3849,Z7128,(R u65 Z226 65)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4958,Z7775,(R u24 (R u22 Z1078 22) 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6030,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3049 127),Z6607,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4110,Z7244,(R u15 Z525 15)⟩,⟨Z1277,Z5178,Z1277,Z1277⟩,⟨Z2319,(R Z6144 u104 104),Z2319,Z2319⟩,⟨Z3224,Z6710,Z3224,Z3224⟩⟩,⟨⟨Z709,Z4550,(R Z7432 u92 92),Z709⟩,⟨Z1504,Z5504,Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6256,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,Z6879,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R (R Z7019 u104 104) u116 116),(R u1 Z44 1)⟩,⟨Z960,(R Z4837 u72 72),Z7696,Z960⟩,⟨(R u102 Z1901 102),Z5867,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R Z6522 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R (R Z7155 u104 104) u116 116),(R u15 Z309 15)⟩,⟨(R u22 Z1094 22),Z5010,(R Z7811 u44 44),(R u22 Z1094 22)⟩,⟨(R u42 Z2141 42),Z6062,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3096 u44 44),(R (R Z6636 u44 44) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4188,(R (R Z7275 u104 104) u116 116),(R Z588 u44 44)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5221,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u42 Z2360 42),Z6174,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3250 127),Z6731,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4692,Z7460,(R u15 Z727 15)⟩,⟨Z1542,Z5638,Z1542,Z1542⟩,⟨(R u49 Z2548 49),Z6305,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z6901,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z7042,(R u1 Z91 1)⟩,⟨Z978,(R Z4881 u72 72),Z7729,Z978⟩,⟨(R u102 Z1970 102),Z5970,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2912,(R Z6551 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R Z3980 u72 72),(R Z7176 u92 92),(R u1 Z414 1)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5055,(R Z7836 u44 44),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R Z2211 u44 44),(R Z6084 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3149,Z6667,Z3149,Z3149⟩⟩,⟨⟨Z618,Z4348,(R Z7332 u92 92),Z618⟩,⟨Z1400,Z5298,Z1400,Z1400⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z6782,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4736 u72 72),(R Z7626 u44 44),(R u79 Z751 79)⟩,⟨(R Z1655 u92 92),Z5698,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2632 113),(R Z6340 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z6927 u44 44),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R (R Z6975 u92 92) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z790 79),(R Z4767 u72 72),(R (R Z7662 u44 44) u92 92),(R u79 Z790 79)⟩,⟨(R Z1787 u36 36),Z5749,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6454 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3793,(R Z7112 u92 92),(R u100 Z177 100)⟩,⟨Z1023,Z4916,(R Z7754 u44 44),Z1023⟩,⟨(R Z2024 u104 104),(R Z6012 u44 44),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3002,Z6587,Z3002,Z3002⟩⟩,⟨⟨Z486,(R Z4044 u72 72),(R Z7228 u92 92),Z486⟩,⟨(R Z1257 u26 26),Z5136,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u100 Z2285 100),Z6120,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3201,(R Z6692 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z690,Z4502,(R (R Z7389 u44 44) u116 116),Z690⟩,⟨Z1471,Z5461,Z1471,Z1471⟩,⟨(R Z2505 u104 104),Z6227,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z6991,(R u65 Z31 65)⟩,⟨(R Z913 u86 86),(R Z4809 u72 72),(R Z7683 u92 92),(R Z913 u86 86)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5835,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2801 u86 86),(R Z6490 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R Z7132 u44 44),(R u65 Z237 65)⟩,⟨(R u22 Z1082 22),Z4965,Z7783,(R u22 Z1082 22)⟩,⟨(R u42 Z2093 42),Z6035,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u127 Z3057 127),Z6615,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4130,Z7251,(R u79 Z543 79)⟩,⟨(R u90 Z1320 90),Z5186,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2342,(R Z6152 u44 44),Z2342,Z2342⟩,⟨Z3228,Z6714,Z3228,Z3228⟩⟩,⟨⟨Z713,Z4634,Z7438,Z713⟩,⟨(R u22 Z1514 22),Z5508,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2535 113),(R Z6266 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,Z6886,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,Z7026,(R u65 Z64 65)⟩,⟨Z965,(R Z4847 u72 72),Z7710,Z965⟩,⟨Z1911,Z5882,Z1911,Z1911⟩,⟨Z2859,Z6528,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3884,Z7159,(R u79 Z341 79)⟩,⟨Z1129,Z5032,(R Z7819 u104 104),Z1129⟩,⟨(R u42 Z2145 42),Z6067,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6646 u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z595,Z4210,Z7279,Z595⟩,⟨Z1344,Z5253,Z1344,Z1344⟩,⟨(R Z2372 u38 38),Z6184,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3254 127),Z6742,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4708,(R Z7481 u44 44),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5650,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),Z6311,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,Z6907,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7048 u44 44),(R u65 Z116 65)⟩,⟨(R u24 Z982 24),(R Z4891 u72 72),(R Z7734 u104 104),(R u24 Z982 24)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5986,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2940 113),(R Z6558 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4000 u72 72),(R Z7185 u116 116),(R u65 Z437 65)⟩,⟨(R u24 Z1190 24),Z5070,(R (R Z7843 u44 44) u116 116),(R u24 Z1190 24)⟩,⟨Z2218,(R Z6091 u116 116),Z2218,Z2218⟩,⟨(R u127 Z3154 127),Z6671,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4364,(R (R Z7340 u92 92) u116 116),(R u15 Z631 15)⟩,⟨Z1404,Z5310,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6206 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),Z6792,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4743 u72 72),(R Z7635 u92 92),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5705,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6402 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3545,(R Z6934 u92 92),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R (R Z6979 u92 92) u116 116),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4773 u72 72),(R (R (R Z7668 u44 44) u92 92) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1797 100),Z5823,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),(R (R Z6468 u92 92) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3800,(R Z7117 u92 92),(R u100 Z187 100)⟩,⟨Z1065,Z4920,(R Z7759 u44 44),Z1065⟩,⟨Z2029,(R Z6019 u116 116),Z2029,Z2029⟩,⟨(R Z3012 u106 106),(R Z6592 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u90 Z497 90),Z4072,(R (R Z7235 u92 92) u116 116),(R u90 Z497 90)⟩,⟨(R u90 Z1262 90),Z5145,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2291 u106 106),Z6128,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3214,Z6698,Z3214,Z3214⟩⟩,⟨⟨Z695,Z4524,(R Z7423 u92 92),Z695⟩,⟨Z1494,Z5485,Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6232,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R Z6864 u44 44) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z7002 u104 104),(R u1 Z36 1)⟩,⟨Z939,(R Z4826 u72 72),Z7688,Z939⟩,⟨Z1887,Z5855,Z1887,Z1887⟩,⟨(R u63 Z2821 63),Z6496,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z247,Z3868,Z7136,Z247⟩,⟨(R u22 Z1086 22),Z4989,Z7793,(R u22 Z1086 22)⟩,⟨Z2122,Z6042,Z2122,Z2122⟩,⟨Z3068,(R Z6620 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4148,Z7255,(R u79 Z551 79)⟩,⟨(R u90 Z1324 90),Z5190,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,(R Z6159 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z6720,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,Z4640,Z7442,Z717⟩,⟨(R u90 Z1527 90),Z5597,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2540 113),(R Z6275 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3413,Z6892,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R Z7030 u44 44),(R u65 Z68 65)⟩,⟨Z970,(R Z4855 u72 72),(R Z7717 u104 104),Z970⟩,⟨(R u102 Z1956 102),Z5955,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u24 Z2878 24),Z6535,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z349 u72 72),Z3906,(R (R Z7164 u44 44) u116 116),(R Z349 u72 72)⟩,⟨Z1168,Z5043,(R (R Z7825 u44 44) u104 104),Z1168⟩,⟨(R u42 Z2155 42),Z6072,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3124,(R Z6655 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z606,Z4242,(R Z7286 u44 44),Z606⟩,⟨Z1367,Z5263,Z1367,Z1367⟩,⟨(R u102 Z2382 102),Z6190,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3258 127),(R Z6752 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4716,Z7485,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5659,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2576 113),Z6318,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,Z6911,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7070 u92 92),(R u65 Z127 65)⟩,⟨Z986,(R Z4896 u72 72),Z7740,Z986⟩,⟨Z1978,Z5992,Z1978,Z1978⟩,⟨(R u113 Z2952 113),Z6563,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4007 u72 72),Z7192,(R u65 Z447 65)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5091,(R Z7848 u44 44),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2235,Z6096,Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R Z6676 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4440,Z7345,(R u79 Z647 79)⟩,⟨Z1414,Z5439,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6212,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z6824 u44 44) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4749 u72 72),(R (R Z7640 u92 92) u116 116),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5727,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2668 u36 36),Z6428,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3553,(R Z6939 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z6983,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4781 u72 72),(R (R Z7672 u92 92) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,Z5827,Z1817,Z1817⟩,⟨(R Z2774 u38 38),(R (R Z6476 u44 44) u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R Z7123 u44 44),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),Z4935,Z7765,(R Z1072 u86 86)⟩,⟨Z2050,Z6024,Z2050,Z2050⟩,⟨(R u63 Z3024 63),Z6597,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4098,Z7240,Z512⟩,⟨(R u90 Z1268 90),Z5167,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2313,Z6135,Z2313,Z2313⟩,⟨Z3220,(R Z6704 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z703,Z4540,(R (R Z7427 u92 92) u104 104),Z703⟩,⟨Z1499,Z5496,Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R Z6246 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z6868 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z7011 u44 44),(R u1 Z40 1)⟩,⟨Z949,(R Z4833 u72 72),(R Z7692 u44 44),Z949⟩,⟨(R Z1896 u38 38),Z5859,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),Z6510,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3875,Z7151,(R u102 Z291 102)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z5000,(R Z7803 u44 44),(R u24 (R u22 Z1090 22) 24)⟩,⟨(R Z2131 u106 106),(R Z6054 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,Z6625,Z3086,Z3086⟩⟩,⟨⟨Z562,Z4176,(R Z7267 u44 44),Z562⟩,⟨(R u90 Z1334 90),Z5210,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2352,Z6167,Z2352,Z2352⟩,⟨(R u63 Z3242 63),Z6727,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,Z4678,Z7451,Z721⟩,⟨(R u90 Z1533 90),Z5626,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2544 49),Z6286,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,Z6897,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3710,(R Z7034 u116 116),Z87⟩,⟨Z974,(R Z4877 u72 72),(R Z7725 u44 44),Z974⟩,⟨(R u102 Z1960 102),Z5962,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6542 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u24 Z369 24),Z3950,Z7168,(R u24 Z369 24)⟩,⟨(R Z1179 u88 88),Z5050,(R Z7832 u104 104),(R Z1179 u88 88)⟩,⟨(R (R u42 Z2159 42) u44 44),Z6079,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u63 Z3128 63),Z6660,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4324,Z7296,(R Z614 u92 92)⟩,⟨(R Z1390 u92 92),Z5267,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2389 102),Z6195,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3263 127),Z6762,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4728,(R Z7592 u44 44),(R u79 Z747 79)⟩,⟨(R u24 Z1617 24),Z5683,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2595 49),(R Z6331 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z6916,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3762,Z7078,Z146⟩,⟨Z990,(R Z4900 u72 72),Z7744,Z990⟩,⟨Z1989,Z5998,Z1989,Z1989⟩,⟨Z2965,Z6568,Z2965,Z2965⟩⟩,⟨⟨Z455,(R Z4028 u72 72),Z7196,Z455⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5100,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2240,Z6102,Z2240,Z2240⟩,⟨Z3186,(R Z6682 u44 44),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z658 79),Z4458,Z7349,(R u79 Z658 79)⟩,⟨(R Z1420 u26 26),Z5443,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2477 u44 44),(R Z6216 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3295 127),(R Z6832 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4755 u72 72),(R (R Z7645 u92 92) u104 104),(R u15 Z764 15)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R Z2673 u36 36),(R Z6438 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3561,Z6944,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R Z6972 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),(R Z4764 u72 72),(R Z7651 u92 92),(R u79 Z785 79)⟩,⟨Z1782,Z5746,Z1782,Z1782⟩,⟨(R u113 Z2727 113),Z6448,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3769,(R Z7107 u92 92),(R Z167 u36 36)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4908,(R (R Z7751 u104 104) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2016,Z6006,Z2016,Z2016⟩,⟨Z2992,Z6580,Z2992,Z2992⟩⟩,⟨⟨(R u42 Z472 42),(R Z4038 u72 72),Z7201,(R u42 Z472 42)⟩,⟨(R u24 Z1207 24),Z5133,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u100 Z2276 100),Z6110,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3198,(R Z6688 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z680,Z4492,(R (R Z7380 u104 104) u116 116),Z680⟩,⟨Z1466,Z5456,Z1466,Z1466⟩,⟨(R Z2502 u104 104),(R Z6223 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3300 127),Z6837,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z6988,(R u65 Z28 65)⟩,⟨(R Z888 u26 26),(R Z4802 u72 72),(R (R (R Z7679 u44 44) u92 92) u116 116),(R Z888 u26 26)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5832,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u102 Z2791 102),(R Z6486 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,Z7129,(R u65 Z227 65)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4962,(R Z7776 u104 104),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2083,Z6031,Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z6608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4112,(R Z7245 u116 116),(R u15 Z530 15)⟩,⟨Z1280,Z5179,Z1280,Z1280⟩,⟨Z2326,Z6148,Z2326,Z2326⟩,⟨Z3225,Z6711,Z3225,Z3225⟩⟩,⟨⟨Z710,Z4552,(R Z7433 u92 92),Z710⟩,⟨(R u22 Z1508 22),Z5505,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2532 113),Z6258,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z6880,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R Z7020 u104 104),(R u1 Z45 1)⟩,⟨Z961,(R Z4838 u72 72),(R Z7702 u116 116),Z961⟩,⟨(R u102 Z1905 102),Z5869,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R Z6524 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3881,(R Z7156 u104 104),(R u15 Z314 15)⟩,⟨(R u22 Z1095 22),Z5011,Z7814,(R u22 Z1095 22)⟩,⟨(R u42 Z2142 42),Z6063,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3100,(R Z6640 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R Z590 u44 44),Z4194,(R Z7276 u104 104),(R Z590 u44 44)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5236,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u42 Z2361 42),Z6175,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3251 127),Z6737,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4696,(R Z7472 u104 104),(R u15 Z730 15)⟩,⟨(R u90 Z1545 90),Z5640,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2549 49),Z6307,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z6902,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,Z7043,(R u1 Z92 1)⟩,⟨Z979,(R Z4882 u72 72),(R Z7730 u116 116),Z979⟩,⟨(R (R u102 Z1971 102) u104 104),Z5980,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z6552 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3982 u72 72),Z7177,(R u1 Z415 1)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5058,(R Z7837 u116 116),(R u24 (R u22 Z1185 22) 24)⟩,⟨(R Z2212 u44 44),Z6087,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z6668,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4352,(R Z7333 u92 92),(R u15 Z620 15)⟩,⟨Z1401,Z5303,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6202,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z6789,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4738 u72 72),Z7629,(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),Z5699,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),Z6342,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,(R Z6929 u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3587,(R Z6976 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z791 79),(R Z4769 u72 72),(R Z7665 u92 92),(R u79 Z791 79)⟩,⟨(R Z1788 u36 36),Z5750,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6456 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z181,Z3794,(R (R Z7113 u44 44) u92 92),Z181⟩,⟨(R u22 Z1025 22),Z4917,Z7755,(R u22 Z1025 22)⟩,⟨(R Z2025 u104 104),Z6015,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3004 90),Z6588,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4048 u72 72),(R Z7229 u92 92),(R u90 Z488 90)⟩,⟨(R Z1259 u26 26),Z5140,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u100 Z2286 100),(R Z6122 u92 92),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3202,Z6694,Z3202,Z3202⟩⟩,⟨⟨Z691,Z4504,(R Z7390 u44 44),Z691⟩,⟨Z1478,Z5462,Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6228,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z6846,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z6994 u104 104),(R u65 Z32 65)⟩,⟨Z917,(R Z4810 u72 72),(R Z7684 u92 92),Z917⟩,⟨Z1871,Z5836,Z1871,Z1871⟩,⟨Z2806,(R Z6491 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3863,Z7133,(R u65 Z238 65)⟩,⟨(R u22 Z1083 22),Z4979,Z7786,(R u22 Z1083 22)⟩,⟨Z2102,Z6036,Z2102,Z2102⟩,⟨(R u127 Z3061 127),Z6616,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4132,(R Z7252 u44 44),(R u79 Z544 79)⟩,⟨(R u90 Z1321 90),Z5187,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2343,Z6155,Z2343,Z2343⟩,⟨Z3229,Z6716,Z3229,Z3229⟩⟩,⟨⟨Z714,Z4636,(R Z7439 u44 44),Z714⟩,⟨(R u22 Z1515 22),Z5587,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2536 113),(R Z6268 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z6889 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R Z7027 u44 44),(R u65 Z65 65)⟩,⟨Z966,(R Z4851 u72 72),Z7711,Z966⟩,⟨Z1913,Z5939,Z1913,Z1913⟩,⟨Z2871,Z6530,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z3885,(R Z7160 u116 116),(R u79 Z343 79)⟩,⟨(R u24 Z1130 24),Z5033,(R Z7822 u104 104),(R u24 Z1130 24)⟩,⟨(R u42 Z2146 42),Z6068,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6648 u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z600,Z4232,(R Z7283 u44 44),Z600⟩,⟨Z1349,Z5255,Z1349,Z1349⟩,⟨(R u102 Z2376 102),(R Z6186 u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3255 127),Z6747,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4710,(R Z7482 u44 44),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5651,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z6312,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,Z6908,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7049,(R u65 Z117 65)⟩,⟨(R u24 Z983 24),(R Z4892 u72 72),Z7735,(R u24 Z983 24)⟩,⟨(R u102 Z1975 102),Z5988,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2943 113),(R Z6559 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4002 u72 72),Z7186,(R u65 Z440 65)⟩,⟨(R u24 Z1191 24),Z5071,(R Z7845 u44 44),(R u24 Z1191 24)⟩,⟨Z2219,(R Z6092 u116 116),Z2219,Z2219⟩,⟨(R u127 Z3162 127),Z6672,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4368,(R Z7341 u92 92),(R u15 Z634 15)⟩,⟨Z1411,Z5311,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6208 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6818 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4746 u72 72),(R (R Z7636 u92 92) u104 104),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5706,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),Z6410,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3547,Z6935,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z6980 u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4776 u72 72),(R (R Z7669 u92 92) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1798 100),Z5824,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2750,(R Z6470 u92 92),Z2750,Z2750⟩⟩,⟨⟨(R Z188 u72 72),Z3810,Z7120,(R Z188 u72 72)⟩,⟨Z1069,Z4924,(R (R Z7760 u44 44) u116 116),Z1069⟩,⟨Z2038,(R Z6020 u116 116),Z2038,Z2038⟩,⟨Z3018,Z6594,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z499 90),Z4076,(R Z7236 u92 92),(R u90 Z499 90)⟩,⟨(R u90 Z1264 90),Z5146,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨Z3215,Z6700,Z3215,Z3215⟩⟩,⟨⟨Z696,Z4534,(R Z7424 u92 92),Z696⟩,⟨Z1495,Z5486,Z1495,Z1495⟩,⟨(R u49 Z2524 49),Z6234,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R Z6865 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7004 u44 44),(R u1 Z37 1)⟩,⟨Z940,(R Z4827 u72 72),Z7689,Z940⟩,⟨(R Z1892 u38 38),Z5856,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),Z6499,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3869,Z7139,(R u22 Z261 22)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4991,(R Z7794 u116 116),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2125,Z6044,Z2125,Z2125⟩,⟨Z3071,Z6622,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4160,(R Z7260 u44 44),(R u79 Z555 79)⟩,⟨(R u90 Z1331 90),Z5191,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2348,(R Z6160 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z6722,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,Z4644,Z7443,Z718⟩,⟨Z1529,Z5605,Z1529,Z1529⟩,⟨Z2541,(R Z6276 u44 44),Z2541,Z2541⟩,⟨Z3417,Z6893,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R Z7031 u116 116),(R u65 Z69 65)⟩,⟨(R u24 Z971 24),(R Z4856 u72 72),(R Z7720 u116 116),(R u24 Z971 24)⟩,⟨(R u102 Z1957 102),Z5956,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2880,Z6536,Z2880,Z2880⟩⟩,⟨⟨(R u24 Z363 24),Z3914,(R Z7165 u44 44),(R u24 Z363 24)⟩,⟨Z1171,Z5044,(R (R Z7826 u44 44) u104 104),Z1171⟩,⟨(R u42 Z2156 42),(R Z6074 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3125 63),(R Z6656 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z609,Z4243,Z7288,Z609⟩,⟨Z1382,Z5264,Z1382,Z1382⟩,⟨(R u102 Z2383 102),Z6191,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3259 127),Z6753,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4718,(R Z7486 u116 116),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5660,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2577 113),(R Z6322 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3493,(R Z6912 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7071,(R u65 Z128 65)⟩,⟨(R u24 Z987 24),(R Z4897 u72 72),(R Z7741 u104 104),(R u24 Z987 24)⟩,⟨Z1980,Z5994,Z1980,Z1980⟩,⟨(R u113 Z2955 113),Z6564,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4008 u72 72),Z7193,(R u65 Z449 65)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5094,(R Z7850 u116 116),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2236,Z6098,Z2236,Z2236⟩,⟨(R u127 Z3166 127),(R (R Z6678 u44 44) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4448,(R Z7346 u104 104),(R u79 Z648 79)⟩,⟨(R Z1415 u26 26),Z5440,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2454,(R Z6213 u44 44),Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R (R Z6826 u92 92) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4750 u72 72),(R Z7641 u92 92),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5728,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6430 u44 44),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3555,(R Z6941 u44 44),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z6984,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4782 u72 72),(R (R Z7673 u44 44) u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1846 100),Z5828,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2781,(R Z6478 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z213 1),Z3828,Z7124,(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),Z4953,(R Z7766 u116 116),(R Z1074 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6026,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),Z6599,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4100,(R Z7241 u104 104),(R u15 Z518 15)⟩,⟨(R u90 Z1271 90),Z5168,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2315,Z6136,Z2315,Z2315⟩,⟨Z3221,(R Z6706 u116 116),Z3221,Z3221⟩⟩,⟨⟨Z704,Z4542,(R (R Z7429 u44 44) u92 92),Z704⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u113 Z2528 113),(R Z6248 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,Z6870,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7016 u104 104),(R u1 Z41 1)⟩,⟨Z950,(R Z4834 u72 72),Z7693,Z950⟩,⟨Z1897,Z5863,Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z6512,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3876,(R Z7152 u104 104),(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5007,Z7804,(R u24 (R u22 Z1091 22) 24)⟩,⟨(R Z2133 u106 106),(R Z6056 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3089,Z6627,Z3089,Z3089⟩⟩,⟨⟨Z565,Z4178,Z7270,Z565⟩,⟨(R (R u90 Z1335 90) u92 92),Z5211,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u42 Z2354 42),Z6168,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3247 63),(R Z6728 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,Z4680,Z7452,Z722⟩,⟨Z1536,Z5627,Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6288,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R Z6898 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7035 u116 116),Z88⟩,⟨(R u24 Z975 24),(R Z4878 u72 72),(R Z7726 u44 44),(R u24 Z975 24)⟩,⟨(R u102 Z1967 102),Z5964,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6544 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z372 24),Z3958,Z7169,(R u24 Z372 24)⟩,⟨(R Z1180 u88 88),Z5051,(R Z7833 u44 44),(R Z1180 u88 88)⟩,⟨(R (R u42 Z2162 42) u44 44),Z6080,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u63 Z3136 63),(R Z6662 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z615 u92 92),Z4326,(R Z7302 u44 44),(R Z615 u92 92)⟩,⟨(R Z1392 u92 92),Z5287,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2390,Z6196,Z2390,Z2390⟩,⟨Z3264,Z6763,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),Z4732,Z7599,(R u79 Z748 79)⟩,⟨Z1629,Z5684,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6334,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z6917,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z7079 u116 116),(R Z163 u36 36)⟩,⟨Z999,(R Z4901 u72 72),Z7747,Z999⟩,⟨Z1998,Z5999,Z1998,Z1998⟩,⟨(R u42 Z2968 42),Z6571,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z459,(R Z4032 u72 72),(R Z7197 u44 44),Z459⟩,⟨(R u24 Z1199 24),Z5115,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2241,Z6103,Z2241,Z2241⟩,⟨Z3194,(R Z6683 u44 44),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R Z7350 u116 116),(R u79 Z659 79)⟩,⟨Z1447,Z5446,Z1447,Z1447⟩,⟨Z2478,Z6218,Z2478,Z2478⟩,⟨(R u127 Z3296 127),Z6833,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4757 u72 72),(R Z7646 u92 92),(R u15 Z765 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5739,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,(R Z6440 u116 116),Z2700,Z2700⟩,⟨Z3572,Z6945,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R Z6973 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R Z4765 u72 72),(R (R Z7655 u44 44) u92 92),(R u79 Z787 79)⟩,⟨Z1785,Z5747,Z1785,Z1785⟩,⟨(R u113 Z2731 113),(R Z6449 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z175,Z3773,(R Z7108 u92 92),Z175⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z4910,(R Z7752 u104 104),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2019,Z6008,Z2019,Z2019⟩,⟨(R u90 Z2995 90),(R Z6583 u44 44),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4039 u72 72),(R Z7222 u44 44),(R u42 Z474 42)⟩,⟨Z1235,Z5134,Z1235,Z1235⟩,⟨(R u100 Z2277 100),Z6112,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3199,(R Z6690 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z688,Z4496,(R Z7382 u104 104),Z688⟩,⟨Z1469,Z5458,Z1469,Z1469⟩,⟨Z2503,(R Z6224 u116 116),Z2503,Z2503⟩,⟨Z3316,Z6838,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z6989 u116 116),(R u65 Z29 65)⟩,⟨(R u90 Z904 90),(R Z4807 u72 72),(R (R Z7680 u44 44) u92 92),(R u90 Z904 90)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5833,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u102 Z2793 102),(R Z6487 u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R Z7130 u104 104),(R u65 Z232 65)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4963,(R Z7781 u104 104),(R u24 (R u22 Z1080 22) 24)⟩,⟨(R u42 Z2084 42),Z6032,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3051 127),(R Z6611 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4116,Z7246,(R u15 Z531 15)⟩,⟨Z1287,Z5183,Z1287,Z1287⟩,⟨Z2328,(R Z6150 u44 44),Z2328,Z2328⟩,⟨Z3226,Z6712,Z3226,Z3226⟩⟩,⟨⟨Z711,Z4628,Z7434,Z711⟩,⟨(R u22 Z1509 22),Z5506,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2533 113),Z6260,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z6881 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R Z7021 u104 104),(R u65 Z62 65)⟩,⟨Z962,(R Z4845 u72 72),Z7703,Z962⟩,⟨(R u102 Z1906 102),Z5870,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),Z6525,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R Z7157 u104 104),(R u15 Z320 15)⟩,⟨(R u22 Z1096 22),Z5030,(R Z7815 u116 116),(R u22 Z1096 22)⟩,⟨(R u42 Z2143 42),Z6064,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3109,(R (R Z6642 u104 104) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z591 u44 44),Z4196,(R Z7277 u104 104),(R Z591 u44 44)⟩,⟨Z1341,Z5244,Z1341,Z1341⟩,⟨Z2364,Z6176,Z2364,Z2364⟩,⟨(R u127 Z3252 127),Z6738,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4700,Z7475,(R u15 Z731 15)⟩,⟨(R Z1550 u86 86),Z5643,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2550 49),Z6308,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z6905 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,Z7045,(R u1 Z104 1)⟩,⟨Z980,(R Z4889 u72 72),(R Z7731 u116 116),Z980⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5982 u92 92),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2921 49),Z6555,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3984 u72 72),(R Z7181 u104 104),(R u1 Z426 1)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5062,Z7839,(R u24 (R u22 Z1186 22) 24)⟩,⟨(R Z2214 u44 44),Z6088,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z6669,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4356,(R Z7334 u92 92),(R u15 Z621 15)⟩,⟨Z1402,Z5304,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6203,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6790 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4739 u72 72),(R Z7633 u92 92),(R u79 Z753 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5702,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2634 113),Z6346,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,Z6930,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R (R Z6977 u44 44) u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z794 79),(R Z4771 u72 72),(R Z7666 u92 92),(R u79 Z794 79)⟩,⟨(R Z1789 u36 36),Z5751,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6460 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3795,(R Z7114 u92 92),(R u100 Z182 100)⟩,⟨Z1063,Z4918,(R Z7756 u116 116),Z1063⟩,⟨(R Z2027 u104 104),Z6016,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u90 Z3006 90),(R Z6590 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4052,(R (R Z7231 u92 92) u104 104),(R u90 Z491 90)⟩,⟨(R Z1260 u26 26),Z5143,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2287,(R Z6124 u92 92),Z2287,Z2287⟩,⟨Z3203,Z6695,Z3203,Z3203⟩⟩,⟨⟨Z693,Z4508,(R Z7391 u44 44),Z693⟩,⟨Z1481,Z5463,Z1481,Z1481⟩,⟨(R u49 Z2511 49),Z6230,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z6847,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z6996 u44 44),(R u65 Z34 65)⟩,⟨Z922,(R Z4811 u72 72),(R (R Z7685 u92 92) u116 116),Z922⟩,⟨Z1885,Z5853,Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R Z6492 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R Z7134 u116 116),(R u65 Z239 65)⟩,⟨(R u22 Z1084 22),Z4980,(R Z7789 u44 44),(R u22 Z1084 22)⟩,⟨Z2109,Z6038,Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z6618 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4140,Z7253,(R u79 Z545 79)⟩,⟨(R u90 Z1322 90),Z5188,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2344,Z6156,Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z6718,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,Z4637,Z7440,Z715⟩,⟨Z1516,Z5595,Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z6890,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,(R (R Z7028 u44 44) u116 116),(R u65 Z66 65)⟩,⟨Z967,(R Z4853 u72 72),(R (R Z7715 u104 104) u116 116),Z967⟩,⟨Z1923,(R Z5943 u116 116),Z1923,Z1923⟩,⟨(R u24 Z2872 24),Z6532,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7162,(R u79 Z344 79)⟩,⟨Z1155,Z5035,(R (R Z7823 u44 44) u104 104),Z1155⟩,⟨(R u42 Z2153 42),Z6070,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6652 u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z602,Z4240,(R (R Z7284 u44 44) u116 116),Z602⟩,⟨Z1364,Z5260,Z1364,Z1364⟩,⟨Z2377,(R Z6188 u92 92),Z2377,Z2377⟩,⟨(R u127 Z3256 127),Z6748,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4712,(R Z7483 u116 116),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5655,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),Z6314,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3467,Z6909,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,Z7051,(R u65 Z118 65)⟩,⟨Z984,(R Z4894 u72 72),(R Z7736 u44 44),Z984⟩,⟨(R (R u102 Z1976 102) u104 104),Z5990,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2946 113),(R Z6560 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4004 u72 72),(R Z7190 u92 92),(R u65 Z441 65)⟩,⟨(R u24 Z1192 24),Z5072,(R (R Z7846 u44 44) u116 116),(R u24 Z1192 24)⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨(R u127 Z3163 127),(R Z6674 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4424,Z7343,(R u79 Z645 79)⟩,⟨Z1412,Z5431,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6210,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6819 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z758,(R Z4747 u72 72),(R (R Z7638 u44 44) u92 92),Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5707,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,Z6412,Z2652,Z2652⟩,⟨Z3550,Z6936,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z6981 u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4779 u72 72),(R (R (R Z7670 u92 92) u104 104) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1799 100),Z5825,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,(R Z6472 u92 92),Z2753,Z2753⟩⟩,⟨⟨Z194,Z3811,(R Z7121 u104 104),Z194⟩,⟨(R Z1070 u86 86),Z4926,(R Z7761 u44 44),(R Z1070 u86 86)⟩,⟨Z2039,Z6022,Z2039,Z2039⟩,⟨(R u63 Z3019 63),Z6595,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4080,Z7238,(R u90 Z502 90)⟩,⟨(R u90 Z1265 90),Z5147,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨Z3218,(R Z6702 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z697,Z4536,(R Z7425 u92 92),Z697⟩,⟨Z1496,Z5487,Z1496,Z1496⟩,⟨(R u113 Z2525 113),Z6242,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R (R Z6866 u104 104) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7009 u104 104),(R u1 Z38 1)⟩,⟨Z941,(R Z4830 u72 72),(R Z7690 u104 104),Z941⟩,⟨(R Z1893 u38 38),Z5857,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),Z6500,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3873,Z7144,(R Z269 u38 38)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4997,(R Z7797 u104 104),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2128,Z6050,Z2128,Z2128⟩,⟨Z3080,Z6623,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z556 79),Z4168,Z7263,(R u79 Z556 79)⟩,⟨(R u90 Z1332 90),Z5192,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u42 Z2349 42),Z6163,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3238 63),Z6723,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,Z4648,Z7444,Z719⟩,⟨Z1530,Z5606,Z1530,Z1530⟩,⟨(R u49 Z2542 49),Z6280,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z6894 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,Z7032,(R u65 Z70 65)⟩,⟨Z972,(R Z4857 u72 72),Z7722,Z972⟩,⟨(R u102 Z1958 102),Z5958,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6539,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u24 Z365 24),Z3922,(R Z7166 u44 44),(R u24 Z365 24)⟩,⟨(R Z1176 u88 88),Z5047,(R Z7829 u104 104),(R Z1176 u88 88)⟩,⟨(R (R u42 Z2157 42) u44 44),(R Z6076 u104 104),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u63 Z3126 63),Z6658,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4252,(R Z7290 u116 116),(R Z612 u92 92)⟩,⟨(R Z1388 u92 92),Z5265,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2384,Z6192,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z6757 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4720,Z7488,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5661,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2593 u116 116),Z6326,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3495,(R Z6914 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7072,(R u65 Z130 65)⟩,⟨(R u24 Z988 24),(R Z4898 u72 72),Z7742,(R u24 Z988 24)⟩,⟨Z1981,Z5995,Z1981,Z1981⟩,⟨(R u113 Z2958 113),Z6566,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4018 u72 72),Z7194,(R u65 Z450 65)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5098,(R Z7852 u116 116),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2237,Z6099,Z2237,Z2237⟩,⟨Z3177,(R (R Z6679 u44 44) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),Z4452,Z7347,(R u79 Z656 79)⟩,⟨(R Z1416 u26 26),Z5441,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2475 u44 44),(R Z6214 u44 44),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3293 127),(R Z6827 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4751 u72 72),(R Z7642 u92 92),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5729,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),Z6434,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3559,Z6942,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R Z6985 u104 104),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4783 u72 72),(R Z7674 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1848 100),Z5829,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2782 102),(R Z6480 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,Z7126,(R u65 Z221 65)⟩,⟨Z1075,Z4954,(R Z7767 u116 116),Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),Z6027,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),Z6600,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4104,Z7242,(R u15 Z519 15)⟩,⟨Z1273,Z5169,Z1273,Z1273⟩,⟨Z2317,Z6139,Z2317,Z2317⟩,⟨Z3222,(R Z6707 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z705,Z4544,(R Z7430 u92 92),Z705⟩,⟨(R u22 Z1502 22),Z5500,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2529 113),Z6250,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z6873,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R (R Z7017 u44 44) u104 104),(R u1 Z42 1)⟩,⟨Z951,(R Z4835 u72 72),(R Z7694 u116 116),Z951⟩,⟨(R u102 Z1899 102),Z5864,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R Z6514 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3878,(R (R Z7153 u44 44) u104 104),Z300⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5008,Z7807,(R u24 (R u22 Z1092 22) 24)⟩,⟨(R Z2134 u106 106),Z6059,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u44 44),Z6628,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z579,Z4180,(R (R Z7273 u44 44) u104 104),Z579⟩,⟨(R (R u90 Z1336 90) u92 92),Z5214,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u42 Z2355 42),Z6170,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3248 127),Z6729,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,Z4684,(R Z7458 u116 116),Z723⟩,⟨(R u90 Z1538 90),Z5628,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2546 49),Z6290,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z6899,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,Z7036,(R u1 Z89 1)⟩,⟨(R u24 Z976 24),(R Z4879 u72 72),(R Z7727 u116 116),(R u24 Z976 24)⟩,⟨(R u102 Z1968 102),Z5966,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6547,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z375,(R Z3976 u72 72),(R Z7170 u116 116),Z375⟩,⟨Z1181,Z5053,(R (R Z7834 u44 44) u116 116),Z1181⟩,⟨Z2189,(R Z6082 u44 44),Z2189,Z2189⟩,⟨(R u63 Z3138 63),(R Z6663 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z616 u92 92),Z4328,Z7305,(R Z616 u92 92)⟩,⟨Z1393,Z5288,Z1393,Z1393⟩,⟨(R u102 Z2394 102),Z6198,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3265 63),Z6768,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4733 u72 72),(R Z7612 u104 104),(R u79 Z749 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5693,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2598 49),Z6336,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3501,(R Z6920 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3764,Z7080,(R Z164 u36 36)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4902 u72 72),(R Z7748 u104 104),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2001,Z6000,Z2001,Z2001⟩,⟨(R u42 Z2977 42),Z6572,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z460,(R Z4034 u72 72),Z7198,Z460⟩,⟨(R u24 Z1200 24),Z5116,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u100 Z2273 100),Z6104,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3195,(R Z6684 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),Z4464,Z7351,(R u79 Z660 79)⟩,⟨Z1452,Z5450,Z1452,Z1452⟩,⟨(R Z2479 u44 44),Z6219,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3297 127),(R Z6834 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4760 u72 72),(R (R Z7647 u44 44) u92 92),(R u15 Z766 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5740,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2706 49),Z6444,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,Z6960,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R Z6974 u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z788 79),(R Z4766 u72 72),(R Z7658 u92 92),(R u79 Z788 79)⟩,⟨(R Z1786 u36 36),Z5748,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2732 113),(R Z6451 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3774,(R (R Z7111 u92 92) u104 104),(R u100 Z176 100)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z4913,(R Z7753 u104 104),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2022,(R Z6011 u44 44),Z2022,Z2022⟩,⟨(R u90 Z2998 90),(R Z6584 u44 44),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4040 u72 72),(R Z7227 u92 92),(R Z480 u26 26)⟩,⟨(R Z1256 u26 26),Z5135,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2278,Z6118,Z2278,Z2278⟩,⟨Z3200,(R Z6691 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z689,Z4500,Z7387,Z689⟩,⟨Z1470,Z5460,Z1470,Z1470⟩,⟨(R Z2504 u104 104),Z6226,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R Z6841 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z6990,(R u65 Z30 65)⟩,⟨(R u90 Z905 90),(R Z4808 u72 72),(R (R Z7681 u44 44) u92 92),(R u90 Z905 90)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5834,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u102 Z2796 102),(R Z6488 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,Z7131,(R u65 Z233 65)⟩,⟨(R u22 Z1081 22),Z4964,(R Z7782 u44 44),(R u22 Z1081 22)⟩,⟨(R u42 Z2086 42),Z6034,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3056 127),(R Z6612 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4120,Z7247,(R u79 Z539 79)⟩,⟨(R u90 Z1319 90),Z5184,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2329,(R Z6151 u44 44),Z2329,Z2329⟩,⟨Z3227,Z6713,Z3227,Z3227⟩⟩,⟨⟨Z712,Z4632,(R Z7437 u104 104),Z712⟩,⟨Z1510,Z5507,Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6264,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,Z6884,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R Z7022 u44 44),(R u65 Z63 65)⟩,⟨Z964,(R Z4846 u72 72),(R Z7709 u116 116),Z964⟩,⟨(R u102 Z1907 102),Z5872,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2855,Z6527,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R Z7158 u44 44),(R u79 Z340 79)⟩,⟨(R u22 Z1101 22),Z5031,(R (R Z7818 u44 44) u104 104),(R u22 Z1101 22)⟩,⟨(R u42 Z2144 42),Z6066,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3118 u116 116),(R (R Z6644 u104 104) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z593,Z4208,(R Z7278 u44 44),Z593⟩,⟨Z1343,Z5245,Z1343,Z1343⟩,⟨(R u42 Z2367 42),Z6182,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3253 127),(R Z6741 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4704,(R (R Z7480 u44 44) u116 116),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5647,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6310,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z6906,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,Z7047,(R u65 Z115 65)⟩,⟨(R u24 Z981 24),(R Z4890 u72 72),Z7732,(R u24 Z981 24)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5984 u92 92),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2932 49),Z6556,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3992 u72 72),(R Z7183 u44 44),(R u65 Z434 65)⟩,⟨(R u24 Z1187 24),Z5068,(R Z7841 u116 116),(R u24 Z1187 24)⟩,⟨Z2217,(R Z6090 u116 116),Z2217,Z2217⟩,⟨(R u127 Z3153 127),Z6670,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4360,(R (R Z7338 u44 44) u92 92),(R u15 Z622 15)⟩,⟨Z1403,Z5307,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6204,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z6791,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4740 u72 72),(R Z7634 u92 92),(R u79 Z754 79)⟩,⟨Z1659,Z5704,Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6348,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,Z6933,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R Z6978 u92 92),(R u1 Z12 1)⟩,⟨(R Z810 u72 72),(R Z4772 u72 72),(R (R Z7667 u92 92) u104 104),(R Z810 u72 72)⟩,⟨(R u100 Z1796 100),Z5752,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),(R (R Z6467 u92 92) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3799,(R Z7116 u92 92),(R u100 Z183 100)⟩,⟨Z1064,Z4919,Z7758,Z1064⟩,⟨(R Z2028 u104 104),(R Z6018 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3009 90),(R Z6591 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z496,Z4064,(R (R Z7233 u44 44) u92 92),Z496⟩,⟨Z1261,Z5144,Z1261,Z1261⟩,⟨(R u100 Z2288 100),Z6126,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3212,Z6696,Z3212,Z3212⟩⟩,⟨⟨Z694,Z4512,(R Z7395 u116 116),Z694⟩,⟨Z1482,Z5484,Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z6231,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R Z6863 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z6999,Z35⟩,⟨Z938,(R Z4812 u72 72),(R Z7687 u92 92),Z938⟩,⟨Z1886,Z5854,Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6494,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3866,Z7135,Z244⟩,⟨(R u22 Z1085 22),Z4988,(R Z7790 u44 44),(R u22 Z1085 22)⟩,⟨Z2121,Z6040,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z6619 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4144,(R Z7254 u116 116),(R u79 Z550 79)⟩,⟨(R u90 Z1323 90),Z5189,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2345,(R Z6158 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R Z6719 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,Z4638,(R Z7441 u116 116),Z716⟩,⟨(R u22 Z1520 22),Z5596,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2538 113),(R Z6274 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,Z6891,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R Z7029 u44 44),(R u65 Z67 65)⟩,⟨Z969,(R Z4854 u72 72),(R Z7716 u104 104),Z969⟩,⟨(R u102 Z1955 102),Z5954,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u24 Z2875 24),Z6534,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3894 u72 72),(R Z7163 u44 44),(R u79 Z346 79)⟩,⟨Z1167,Z5042,(R (R (R Z7824 u44 44) u104 104) u116 116),Z1167⟩,⟨(R u42 Z2154 42),Z6071,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6654 u44 44),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z604,Z4241,(R Z7285 u44 44),Z604⟩,⟨Z1366,Z5262,Z1366,Z1366⟩,⟨Z2378,Z6189,Z2378,Z2378⟩,⟨(R u127 Z3257 127),Z6749,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4714,Z7484,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5658,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),Z6316,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R Z6910 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7063 u44 44),(R u65 Z126 65)⟩,⟨Z985,(R Z4895 u72 72),Z7737,Z985⟩,⟨Z1977,Z5991,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6562,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4006 u72 72),Z7191,(R u65 Z446 65)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5089,(R (R Z7847 u44 44) u116 116),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2230,Z6095,Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z6675 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4428,Z7344,(R u79 Z646 79)⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6211,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z6822 u92 92) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4748 u72 72),(R Z7639 u92 92),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5726,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,Z6416,Z2658,Z2658⟩,⟨Z3551,Z6937,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z6982,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4780 u72 72),(R (R Z7671 u92 92) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1800 100),Z5826,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u22 Z2768 22),(R (R Z6474 u44 44) u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,Z7122,(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),Z4934,(R Z7762 u44 44),(R Z1071 u86 86)⟩,⟨Z2040,Z6023,Z2040,Z2040⟩,⟨(R u63 Z3023 63),Z6596,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4092,Z7239,(R Z507 u106 106)⟩,⟨(R u90 Z1267 90),Z5166,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2312,Z6132,Z2312,Z2312⟩,⟨Z3219,(R Z6703 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z702,Z4538,(R Z7426 u92 92),Z702⟩,⟨Z1497,Z5495,Z1497,Z1497⟩,⟨(R u113 Z2526 113),Z6244,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z6867 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7010,(R u1 Z39 1)⟩,⟨Z948,(R Z4832 u72 72),Z7691,Z948⟩,⟨(R Z1894 u38 38),Z5858,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6508 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3874,Z7146,(R u102 Z282 102)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4999,(R Z7802 u104 104),(R u24 (R u22 Z1089 22) 24)⟩,⟨(R Z2130 u106 106),Z6052,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3082,Z6624,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z557 79),Z4172,Z7264,(R u79 Z557 79)⟩,⟨(R u90 Z1333 90),Z5209,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2351,Z6164,Z2351,Z2351⟩,⟨(R u63 Z3239 63),(R Z6726 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,Z4676,(R Z7448 u44 44),Z720⟩,⟨(R u90 Z1532 90),Z5607,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2543 49),(R Z6282 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z6896 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7033,(R u65 Z71 65)⟩,⟨Z973,(R Z4858 u72 72),(R (R Z7724 u44 44) u116 116),Z973⟩,⟨(R u102 Z1959 102),Z5960,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6540,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z366,Z3926,(R Z7167 u116 116),Z366⟩,⟨(R Z1177 u88 88),Z5048,(R (R Z7830 u104 104) u116 116),(R Z1177 u88 88)⟩,⟨(R (R u42 Z2158 42) u44 44),Z6078,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u63 Z3127 63),Z6659,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z613,Z4320,Z7292,Z613⟩,⟨(R Z1389 u92 92),Z5266,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2388 102),Z6194,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3261 127),(R Z6761 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4724,(R Z7583 u44 44),(R u79 Z746 79)⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨Z2594,(R Z6330 u44 44),Z2594,Z2594⟩,⟨Z3496,Z6915,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R Z7077 u44 44),Z141⟩,⟨(R u24 Z989 24),(R Z4899 u72 72),(R Z7743 u44 44),(R u24 Z989 24)⟩,⟨Z1983,Z5996,Z1983,Z1983⟩,⟨Z2961,Z6567,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),(R Z4020 u72 72),(R Z7195 u104 104),(R u65 Z452 65)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z5099,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2238,Z6100,Z2238,Z2238⟩,⟨Z3183,(R (R Z6680 u44 44) u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z657 79),Z4456,(R Z7348 u44 44),(R u79 Z657 79)⟩,⟨(R Z1418 u26 26),Z5442,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2476 u44 44),(R Z6215 u44 44),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3294 127),Z6829,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4753 u72 72),(R Z7643 u92 92),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5731,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),Z6436,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3560,(R Z6943 u116 116),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z6986,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4800 u72 72),(R Z7677 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1853 100),Z5830,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 Z2787 102),(R (R Z6482 u92 92) u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,Z7127,(R u65 Z225 65)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4955,Z7770,(R u24 (R u22 Z1077 22) 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6028,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3045 127),(R Z6604 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4108,(R Z7243 u44 44),(R u15 Z524 15)⟩,⟨Z1274,Z5170,Z1274,Z1274⟩,⟨Z2318,Z6140,Z2318,Z2318⟩,⟨Z3223,(R Z6708 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z708,Z4548,(R (R Z7431 u92 92) u116 116),Z708⟩,⟨Z1503,Z5503,Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6254,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,(R Z6876 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R Z7018 u104 104),(R u1 Z43 1)⟩,⟨Z952,(R Z4836 u72 72),Z7695,Z952⟩,⟨(R u102 Z1900 102),Z5865,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),Z6520,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R Z7154 u104 104),(R u15 Z308 15)⟩,⟨(R u22 Z1093 22),Z5009,(R Z7810 u44 44),(R u22 Z1093 22)⟩,⟨Z2135,Z6060,Z2135,Z2135⟩,⟨(R Z3094 u44 44),(R Z6632 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4184,(R Z7274 u104 104),(R Z587 u44 44)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5219,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2358,Z6172,Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z6730,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4688,Z7459,(R u15 Z726 15)⟩,⟨(R u90 Z1539 90),Z5629,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2547 49),Z6292,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z6900,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,Z7038,(R u1 Z90 1)⟩,⟨(R u24 Z977 24),(R Z4880 u72 72),Z7728,(R u24 Z977 24)⟩,⟨(R u102 Z1969 102),Z5968,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6548,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z406,(R Z3978 u72 72),(R Z7171 u116 116),Z406⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5054,(R Z7835 u44 44),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R Z2210 u44 44),(R Z6083 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6664 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4340,(R Z7327 u44 44),(R Z617 u92 92)⟩,⟨Z1399,Z5289,Z1399,Z1399⟩,⟨(R Z2397 u106 106),Z6199,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3266 63),(R Z6776 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4734 u72 72),(R (R Z7624 u44 44) u116 116),(R u79 Z750 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5694,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2610 49),(R Z6338 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z6921,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3765,Z7081,(R Z165 u36 36)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R Z4903 u72 72),(R (R Z7749 u44 44) u104 104),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2002,(R Z6002 u104 104),Z2002,Z2002⟩,⟨(R u42 Z2979 42),(R Z6576 u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4036 u72 72),(R Z7199 u116 116),(R u42 Z463 42)⟩,⟨(R u24 Z1201 24),Z5124,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2274,Z6106,Z2274,Z2274⟩,⟨Z3196,(R Z6686 u44 44),Z3196,Z3196⟩⟩,⟨⟨Z671,Z4468,(R Z7357 u44 44),Z671⟩,⟨Z1453,Z5451,Z1453,Z1453⟩,⟨Z2493,Z6220,Z2493,Z2493⟩,⟨(R u127 Z3298 127),Z6835,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4762 u72 72),(R (R Z7649 u92 92) u116 116),(R u15 Z767 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5743,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2717 49),Z6446,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3578,(R Z6966 u44 44),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38165 ok38165)
