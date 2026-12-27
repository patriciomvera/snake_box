import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s29155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 131951596797976) (lf 15100813465) (lf 15100813465)) (node (lf 16040714439) (lf 1004400584578973734) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200706664) (lf 891816085010481172) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 110511187370119) (lf 3539325) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213598867) (lf 13422362668) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769369) (lf 1099000917242314812) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 8707908131370195288106) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731940489) (lf 1597484) (lf 9731940489) (lf 9731940489)) (node (lf 138001260044443) (lf 1135017065582231596) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564941984) (lf 74772696432648) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 8560181066288524214332) (lf 1056863) (lf 1056863))) (node (node (lf 85232590957988797898440714) (lf 981902379597906006) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8486466157489772093634) (lf 882780300131205128) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860044872) (lf 8707628891700623392780) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3326229))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 9298059816646293913624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 1098989367538040852) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403029131) (lf 878301992559493136) (lf 10403029131) (lf 10403029131)) (node (lf 499733) (lf 117659958689846) (lf 499733) (lf 499733)) (node (lf 120410684874907) (lf 1004418178912763974) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315186360) (lf 882803389405626418) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 945853788618670227) (lf 16644333688) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723570745373) (lf 7896134315027861192776) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 8707691939896383438856) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 891820484265033796) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 1117015865977405536) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101532535098123534344) (lf 765688908842614796) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449960523) (lf 7748479264659274694668) (lf 7449960523) (lf 7449960523)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 113260167282716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184259268) (lf 97862910935090) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980549875) (lf 7231952430489609371686) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887652997286160605188) (lf 10939990040) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 1062960569982378058) (lf 16980353243) (lf 16980353243)) (node (lf 9298289549712696230074) (lf 8560172056890246201400) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 8265123242996786741326) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 8117459179931387346952) (lf 7852564549) (lf 7852564549)) (node (lf 2105593) (lf 1099008059235991640) (lf 2105593) (lf 2105593))) (node (node (lf 270359) (lf 117657408552976) (lf 270359) (lf 270359)) (node (lf 12175256455500754599946) (lf 990868890211549196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 846767993437601812) (lf 68727060930605) (lf 68727060930605)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 8855337961075482624028) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164807) (lf 1062972119954849848) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 7453313361573549899818) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 10940022812) (lf 11745222791) (lf 11745222791)) (node (lf 136901614297241) (lf 138553095848026) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 1062972122370768988) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 1062950674377670712) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84628054252200188107210760) (lf 927851487487967304) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1613957) (lf 14965792788) (lf 1613957) (lf 1613957)) (node (lf 16040927463) (lf 945832893064839180) (lf 16040927463) (lf 16040927463)) (lf 3211529)) (node (node (lf 1237135) (lf 9298140877041540218896) (lf 1237135) (lf 1237135)) (node (lf 1810629) (lf 108858027065364) (lf 1810629) (lf 1810629)) (node (lf 16175194319) (lf 97862440861716) (lf 16175194319) (lf 16175194319)) (lf 3195205)))) (node (node (node (node (lf 155655) (lf 3490127) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 963853888912719896) (lf 1400995) (lf 1400995)) (node (lf 1843407) (lf 882796792805621798) (lf 1843407) (lf 1843407)) (node (lf 1974511) (lf 1044938474622779412) (lf 1974511) (lf 1974511))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089973376418857106) (lf 15033172012) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12691900403601495359512) (lf 945863680263340100) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 113643749955257345633878072) (lf 7305739413381651562546) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1187977) (lf 13423108168) (lf 1187977) (lf 1187977)) (node (lf 1126003273486385306) (lf 1008926169741606956) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 876647) (lf 6936723444023752441864) (lf 876647) (lf 876647)) (node (lf 1007679) (lf 909830484728037436) (lf 1007679) (lf 1007679))) (node (node (lf 14698127515) (lf 1117010366271782998) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 909801897895477256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 6936804511016068513804) (lf 136905372803301) (lf 136905372803301)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3244381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9150512885654113337368) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 1004410480452206634) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662547) (lf 134148203937812) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 927848735286345744) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1044943972181205062) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 8707908135768241799218) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329093) (lf 102265520603180) (lf 1946329093) (lf 1946329093)) (node (lf 16980091037) (lf 8265105225299742343240) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 7453331357280361742344) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 1044942872669519940) (lf 8658067577) (lf 8658067577))) (node (node (lf 85835946946058649289785356) (lf 1135039058432458864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15638012103) (lf 828739303625916428) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 9002857861673805905932) (lf 15906726091) (lf 15906726091)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 131951865233436) (lf 59926403964941) (lf 59926403964941)) (node (lf 134155184259268) (lf 1062972119552196658) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980549861) (lf 8707691956389057855526) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537279629) (lf 900827138058944536) (lf 10537279629) (lf 10537279629)) (node (lf 828762948696850582) (lf 123159127523406) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103053766813) (lf 122609640079442) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366077) (lf 891813887195267128) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1253401) (lf 1008913531129298998) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 8855446079352376918102) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1098953083654438920) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 778267) (lf 136349106503696) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 1062972117002059788) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091627) (lf 846770192460890132) (lf 139104396091627) (lf 139104396091627)) (lf 3473719))) (node (node (node (lf 11208417415) (lf 3277175) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 8265069172313467502620) (lf 131403384938639) (lf 131403384938639)) (node (lf 999917328870719638) (lf 1004410481660166204) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 8707691958588081111082) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 900827138327379996) (lf 1187857) (lf 1187857)) (node (lf 94902964506261946789871642) (lf 136355548954736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 1099008059235991647) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 9003002001051137835064) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 828750302635278472) (lf 1080973874818842696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 56630687948871) (lf 14965997631) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 1062926485121302540) (lf 16040911047) (lf 16040911047)) (lf 3178765)) (node (node (lf 2214830105) (lf 8043483061248158040088) (lf 2214830105) (lf 2214830105)) (node (lf 1810573) (lf 115455096930324) (lf 1810573) (lf 1810573)) (node (lf 16040911055) (lf 1098976173398310932) (lf 16040911055) (lf 16040911055)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 1138821) (lf 1138821)) (node (lf 160535408902148) (lf 1134990677302935576) (lf 160535408902148) (lf 160535408902148)) (node (lf 15101190289) (lf 1004413778718703654) (lf 15101190289) (lf 15101190289)) (node (lf 17248952553) (lf 945863679390810132) (lf 17248952553) (lf 17248952553))) (node (node (lf 900803498022609028) (lf 123156241842243) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 499763) (lf 100067235512366) (lf 499763) (lf 499763)) (node (lf 67626206978123) (lf 990899676537126980) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283625) (lf 8707691962986127622194) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 4094124061) (lf 1135043453861691436) (lf 4094124061) (lf 4094124061)) (node (lf 13060808272824844976194) (lf 6789203534629336137736) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 115457138689183988937637950) (lf 1044938474623008828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 1008926176385433690) (lf 14698111115) (lf 14698111115)) (node (lf 40136939708425) (lf 122604674023432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 7748461250260765179916) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359007))) (node (node (node (lf 73733) (lf 3408225) (lf 73733) (lf 73733)) (node (lf 10994736881380184383498) (lf 9150566928849641881624) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16309215443) (lf 1062972119015325738) (lf 16309215443) (lf 16309215443)) (node (lf 16846315731) (lf 1099008059235991572) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 1008895936393117712) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 119859250413626) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 1099000917913403462) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 846777890921480248) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 123156241842220) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 9150566955237920948296) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 8707709954294892953608) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 990900775847395398) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914654638221) (lf 7895891089861657165840) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495625) (lf 891789698409218060) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 8707754992490189996044) (lf 16846250187) (lf 16846250187)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 1008892084880769052) (lf 59927477723149) (lf 59927477723149)) (node (lf 65426915254355) (lf 1004410481391730744) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147479) (lf 8707709970787567370278) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 963877532842246168) (lf 1140973579) (lf 1140973579)) (node (lf 1107986125593821334) (lf 119861129461846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980386013) (lf 1062972121699680338) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 909828285704781880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48930482233365) (lf 963877535123947578) (lf 48930482233365) (lf 48930482233365)) (node (lf 1459221259681833026) (lf 8855446081551400173658) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16443547845) (lf 9003074032256896827400) (lf 16443547845) (lf 16443547845)) (lf 3252619)) (node (node (lf 86441664369572614215221262) (lf 900799095143497744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 122606955347988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484325) (lf 1062942977795899412) (lf 16980484325) (lf 16980484325)) (lf 3391803))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 13745036271623) (lf 13745036271623)) (node (lf 1974417) (lf 9298122869240100470812) (lf 1974417) (lf 1974417)) (node (lf 53332287348809) (lf 122608163684412) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440393817) (lf 8117414162626811232298) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1224996691971784712) (lf 1008895937198424092) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399648939) (lf 900819985864507436) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 6936606350433440595976) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 7748515319844572790844) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828750302635278472) (lf 963883583041880142) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 98531217785703672605851654) (lf 74773166194696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 6936723446222775697420) (lf 15503777959) (lf 15503777959)) (lf 3375377)) (node (node (lf 6509830169) (lf 95667712540696) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 120952655151124) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 909828284765110292) (lf 1974385) (lf 1974385)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 1324114369164140550) (lf 8043681219631762702360) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1974497) (lf 1004423674323501094) (lf 1974497) (lf 1974497)) (node (lf 7852679251) (lf 909835981346619412) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033287691) (lf 10939924496) (lf 5033287691) (lf 5033287691)) (node (lf 499769) (lf 131953073193006) (lf 499769) (lf 499769)) (node (lf 104576584825608357357961242) (lf 1062972120760156228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 8117414167024857743410) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161207443) (lf 15033720928) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 7896107283534492270646) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 7231952413996934955016) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 8707854098070271393852) (lf 2105567) (lf 2105567))) (node (node (lf 15944730714125) (lf 1135026963804553306) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745221) (lf 1098953083654496264) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621449416) (lf 8707691942095406694412) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 10469343260) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832787653) (lf 1004410480989077554) (lf 14832787653) (lf 14832787653)) (node (lf 8389566579) (lf 6789203551122010554406) (lf 8389566579) (lf 8389566579))) (node (node (lf 9887580933094851559428) (lf 1116999919636250640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 138550948364346) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846489067610) (lf 122609103208522) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846315707) (lf 7305793459875714990136) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893319) (lf 900827139535339566) (lf 10268893319) (lf 10268893319)) (node (lf 1515681) (lf 9298167929425630068808) (lf 1515681) (lf 1515681)) (node (lf 860261) (lf 8117450172732132589576) (lf 860261) (lf 860261)) (node (lf 17249050849) (lf 1044946171204403274) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414157133615939724) (lf 7895909104260166680592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 945832893937762316) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613)) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 7600959364060951412764) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834326425623) (lf 101161445818424) (lf 47834326425623) (lf 47834326425623)) (node (lf 113038991888536552793096246) (lf 6936777505910978658346) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5301723147) (lf 1080971123154092056) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136281) (lf 138552827412566) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810589) (lf 129749620613208) (lf 1810589) (lf 1810589)) (node (lf 139105067245757) (lf 8117513249515194957880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31338296188937) (lf 1080966176089964602) (lf 31338296188937) (lf 31338296188937)) (node (lf 1459221259480481796) (lf 9298240000213807661152) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 846753699786293260) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 1826977) (lf 8265069165716397735952) (lf 1826977) (lf 1826977)) (node (lf 1663117) (lf 122607894986772) (lf 1663117) (lf 1663117)) (node (lf 7584210991) (lf 882803388063301652) (lf 7584210991) (lf 7584210991)) (lf 3522875))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691405331) (lf 9298275991627431346204) (lf 3691405331) (lf 3691405331)) (node (lf 48934106505241) (lf 1044957721713770556) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528305946681) (lf 8707746001783609655338) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956873) (lf 1116999920441557020) (lf 9731956873) (lf 9731956873)) (node (lf 138001394393259) (lf 981894675969933356) (lf 138001394393259) (lf 138001394393259)) (node (lf 12986944728738600517664) (lf 828737101985120264) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445872510601273245884) (lf 8707746011679214305340) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107144219) (lf 1080977171206242382) (lf 6107144219) (lf 6107144219)) (node (lf 127008023060679) (lf 828737104602660872) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 7231889365801174908940) (lf 66528037642313) (lf 66528037642313)) (lf 3490065)) (node (node (lf 1319069) (lf 113259898847256) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339913230) (lf 129749620613140) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 1044936275599491092) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162443))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 1319057) (lf 136349643374616) (lf 1319057) (lf 1319057)) (node (lf 13893165199) (lf 1004403883113906214) (lf 13893165199) (lf 13893165199)) (node (lf 132507192107241) (lf 909830483788398612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 110511187370117) (lf 3359103) (lf 110511187370117) (lf 110511187370117)) (node (lf 837769598262853778) (lf 13825065004) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426767385) (lf 891820484734795844) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950812216) (lf 9003074050948594499626) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10805715085) (lf 11678277678) (lf 10805715085) (lf 10805715085)) (node (lf 846779546229620890) (lf 1008919572671741996) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 843877) (lf 1044909887320129544) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 8707755018878469062716) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 1008923975214694486) (lf 10537361555) (lf 10537361555)) (node (lf 7896134315035445444742) (lf 1004410478170505224) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860028488) (lf 9002776796880513089548) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3424537))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 7896134288639582126104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63228026216531) (lf 1004403883382341674) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 120952453791764) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 837759150552727568) (lf 11476770955) (lf 11476770955)) (node (lf 958525) (lf 119858981978166) (lf 958525) (lf 958525)) (node (lf 138003407855771) (lf 108858027212870) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058410180968632) (lf 8707746006181656166450) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1677893651) (lf 16643981379) (lf 1677893651) (lf 1677893651)) (node (lf 12685107357) (lf 8043708267617806041160) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 9002839845076273135624) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 8117459212916736180292) (lf 2023647) (lf 2023647))) (node (node (lf 51129237020685) (lf 1135030262339436640) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490512069) (lf 1004396184787566604) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 846753701665669132) (lf 7181262891) (lf 7181262891)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 4094009387) (lf 117658213859356) (lf 4094009387) (lf 4094009387)) (node (lf 14765670596) (lf 122607492595762) (lf 14765670596) (lf 14765670596)) (node (lf 139104933028069) (lf 7305739406784581795878) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940491) (lf 13087473688) (lf 9731940491) (lf 9731940491)) (node (lf 100617327796375) (lf 131954818023496) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 1062972121162809418) (lf 14832853149) (lf 14832853149)) (node (lf 2072701) (lf 8707746009480191049784) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 900827140072210486) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 9298167932724164952142) (lf 614467) (lf 614467)) (node (lf 958565) (lf 8560181037701221892104) (lf 958565) (lf 958565)) (node (lf 2105585) (lf 9003074078436385194076) (lf 2105585) (lf 2105585))) (node (node (lf 270351) (lf 119856431841296) (lf 270351) (lf 270351)) (node (lf 12175328513094792527882) (lf 1004423672578670604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 1098969576328445972) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 9150485866255372320796) (lf 11745419407) (lf 11745419407)) (node (lf 118211661586583) (lf 1098979471933562936) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 7748461266753439596586) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 13087506460) (lf 13892706439) (lf 13892706439)) (node (lf 16711622809) (lf 131956428636256) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 1098999263142862940) (lf 778331) (lf 778331)) (node (lf 141304224719037) (lf 1098979471933505592) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 84628054252200188107194376) (lf 963880284506996808) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1630279) (lf 122606687084582) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 76971719688204) (lf 16577798375) (lf 16577798375)) (lf 3260681)) (node (node (lf 1826967) (lf 8855446040869469945872) (lf 1826967) (lf 1826967)) (node (lf 1941701) (lf 122608834625556) (lf 1941701) (lf 1941701)) (node (lf 16175194287) (lf 990889780730806292) (lf 16175194287) (lf 16175194287)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3539279) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 981868287690637336) (lf 1466531) (lf 1466531)) (node (lf 1974479) (lf 1004410480183771174) (lf 1974479) (lf 1974479)) (node (lf 16175177961) (lf 1062952873400696852) (lf 16175177961) (lf 16175177961))) (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 16107044908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987383320) (lf 1004418178778546244) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775554793) (lf 7748461271151486107698) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319057) (lf 13422362691) (lf 1319057) (lf 1319057)) (node (lf 1126002723126591642) (lf 1135026961187029036) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942183) (lf 6789167505832317108232) (lf 942183) (lf 942183)) (node (lf 974959) (lf 8560199080687033729084) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 1117010368419266646) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 1004413776705437704) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 7231952416195958210572) (lf 136904835899593) (lf 136904835899593)) (lf 3473693))) (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 8265105198911463276568) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469747699730) (lf 122606955724842) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 1098999263142838292) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 963859940119330832) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258023) (lf 138550679928886) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 1062958370959122502) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332443) (lf 7231970454783723536440) (lf 8255332443) (lf 8255332443))) (node (node (lf 10182728842672787832836) (lf 109964249595948) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138551150198940) (lf 9150548940839411433544) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 846751502642413576) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 8560280149878373056580) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 1135039060579942512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490512009) (lf 846753702135431180) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 882782498684698636) (lf 15906726059) (lf 15906726059)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 4094009357) (lf 136349911810076) (lf 4094009357) (lf 4094009357)) (node (lf 16376365252) (lf 1099000916571226162) (lf 16376365252) (lf 16376365252)) (node (lf 1135043461982863588) (lf 7231970444888118886438) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246853) (lf 927831143637172248) (lf 10537246853) (lf 10537246853)) (node (lf 1107986675685277862) (lf 131955220676686) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1843421) (lf 990907373118521426) (lf 1843421) (lf 1843421)) (node (lf 68726792364093) (lf 8560181064089500958776) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 9150593984532266614870) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 8560280116893024223240) (lf 15638241477) (lf 15638241477)) (lf 3195139)) (node (node (lf 188431) (lf 138548129792016) (lf 188431) (lf 188431)) (node (lf 15772377291) (lf 1098955282677751820) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 891806189405683732) (lf 16980484331) (lf 16980484331)) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 8043744272225569259548) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1108007568553951382) (lf 891816086688284732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 9002839863767970807850) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 927848736091652124) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550665770) (lf 138554572243056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 630578715964833800) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 8707908139066776682552) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87971199107208) (lf 1117002671837872200) (lf 87971199107208) (lf 87971199107208)) (node (lf 47834057990151) (lf 122610311200831) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 1098955282677137420) (lf 16040911015) (lf 16040911015)) (lf 3244301)) (node (node (lf 2214830097) (lf 8264843990133075312664) (lf 2214830097) (lf 2214830097)) (node (lf 1941645) (lf 122609640030228) (lf 1941645) (lf 1941645)) (node (lf 16040911023) (lf 846777889042399252) (lf 16040911023) (lf 16040911023)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7379481339386699038744) (lf 1368103) (lf 1368103)) (node (lf 1843401) (lf 1004418176765280294) (lf 1843401) (lf 1843401)) (node (lf 1974505) (lf 107758045659156) (lf 1974505) (lf 1974505))) (node (node (lf 1138699) (lf 878285499884830736) (lf 1138699) (lf 1138699)) (node (lf 417813) (lf 109962840309806) (lf 417813) (lf 417813)) (node (lf 51133398212635) (lf 1004423676336767044) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283577) (lf 9002839868166017318962) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 14362632278) (lf 5570207763) (lf 5570207763)) (node (lf 8389107771) (lf 9150485876150976970798) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 6936777487219280986120) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 1062952873400926268) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 1080983768276009050) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745223) (lf 1004423672310235144) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 828739303156154380) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380318601226) (lf 9298140881439586730008) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14430134419) (lf 1004403883919212594) (lf 14430134419) (lf 14430134419)) (node (lf 16846315699) (lf 6789167522324991524902) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 1008913528579162128) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407855638) (lf 123157785346106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 945866978798223434) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 8560136028093227171896) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 123158389325868) (lf 3691175955) (lf 3691175955)) (node (lf 1548473) (lf 9298140907827865796680) (lf 1548473) (lf 1548473)) (node (lf 7315726437) (lf 9002857859474782650376) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 1044943972181147718) (lf 8657969249) (lf 8657969249))) (node (node (lf 846764701413228684) (lf 8043465042451602014224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595131529) (lf 1004411577950584844) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 990868890010189836) (lf 16846250155) (lf 16846250155)) (lf 3326251))) (node (node (node (lf 2617368583) (lf 3260781) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 1134992876326191132) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 891813887665029176) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 9002857875967457067046) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 981891931351760920) (lf 1140973575) (lf 1140973575)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 1099000918718709842) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792886373586534460) (lf 8117477220718175928376) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759285257) (lf 981886984287633466) (lf 31337759285257) (lf 31337759285257)) (node (lf 1459205866317692932) (lf 9150593986731289870426) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892455) (lf 765688905285664780) (lf 1892455) (lf 1892455)) (lf 3260675)) (node (node (lf 1319067) (lf 1008885487811002384) (lf 1319067) (lf 1319067)) (node (lf 1663173) (lf 97862910623764) (lf 1663173) (lf 1663173)) (node (lf 1135039063399416036) (lf 1098971775351734292) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440955))) (node (node (node (lf 40133315338247) (lf 3187075) (lf 40133315338247) (lf 40133315338247)) (node (lf 16107552912) (lf 8265123215508996046876) (lf 16107552912) (lf 16107552912)) (node (lf 66526963769431) (lf 990895278490615868) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295513) (lf 8560136020396645777450) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1224996691971768328) (lf 1008913529384468508) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 103916399648923) (lf 900822184887795756) (lf 103916399648923) (lf 103916399648923)) (node (lf 70925010313305) (lf 630578720528236552) (lf 70925010313305) (lf 70925010313305)) (node (lf 9445872513900345000124) (lf 882808886963765308) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101165808427144) (lf 981897981551394894) (lf 101165808427144) (lf 101165808427144)) (node (lf 98531217821732469624815622) (lf 122604673466376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 8707610877302113878028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408145)) (node (node (lf 6509830161) (lf 100065759117336) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556295) (lf 122610311200788) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 945857082320945172) (lf 62129856946281) (lf 62129856946281)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 8265042148516679974936) (lf 100617059360903) (lf 100617059360903)) (node (lf 1843345) (lf 1044926379995160614) (lf 1843345) (lf 1843345)) (node (lf 7852679219) (lf 1044943972181000212) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033385995) (lf 13087408144) (lf 5033385995) (lf 5033385995)) (node (lf 4094107669) (lf 136351119769646) (lf 4094107669) (lf 4094107669)) (node (lf 104576584825608357357895706) (lf 1098986069003329604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 8560136024794692288562) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (node (lf 4094009373) (lf 9150485882748046737466) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 828737104132898824) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 8707908141265799938108) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069845) (lf 1080987066810892384) (lf 51129237069845) (lf 51129237069845)) (node (lf 48933166948361) (lf 76972189450252) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 9002839847275296391180) (lf 1925227) (lf 1925227)) (lf 3178789))) (node (node (node (lf 172037) (lf 3539297) (lf 172037) (lf 172037)) (node (lf 1053944579064422562) (lf 100066027552796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443482323) (lf 1004411580500721714) (lf 16443482323) (lf 16443482323)) (node (lf 8389599349) (lf 6936777503711955402790) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887652990688889487364) (lf 1134996725959720976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107957911) (lf 113263120072776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567305453124927516) (lf 990902975072010314) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846250203) (lf 7453367412465659838520) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282175639) (lf 927848737299611694) (lf 12282175639) (lf 12282175639)) (node (lf 2105529) (lf 9150666034429723279432) (lf 2105529) (lf 2105529)) (node (lf 7852630117) (lf 8560172030501967134728) (lf 7852630117) (lf 7852630117)) (node (lf 2105597) (lf 1044956066809086040) (lf 2105597) (lf 2105597))) (node (node (lf 990895282651873420) (lf 9664036880) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 58829979639883) (lf 1004418175020449804) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712109) (lf 9003074034455920082956) (lf 62129722712109) (lf 62129722712109)) (lf 3506479))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 7896107269240841109532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103366625961301253300994070) (lf 122607895248952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130803) (lf 6936804527508742930474) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723143) (lf 1116982327987077144) (lf 5301723143) (lf 5301723143)) (node (lf 8120639513) (lf 123159932829786) (lf 8120639513) (lf 8120639513)) (node (lf 16980353181) (lf 129757338239064) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 8707809059874974351416) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 48932092846089) (lf 1080971125435793466) (lf 48932092846089) (lf 48932092846089)) (node (lf 1646789) (lf 9298276029010826690656) (lf 1646789) (lf 1646789)) (node (lf 7986798663) (lf 882782497342128140) (lf 7986798663) (lf 7986798663)) (lf 3326211)) (node (node (lf 1269911) (lf 8265105194513416765456) (lf 1269911) (lf 1269911)) (node (lf 15906463941) (lf 122608163454996) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 891810587452260372) (lf 7449731119) (lf 7449731119)) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7717969971) (lf 11677319212) (lf 7717969971) (lf 7717969971)) (node (lf 66526426882073) (lf 1062952873400983612) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621024345) (lf 8707755008982864412714) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1187983) (lf 1135014318951071772) (lf 1187983) (lf 1187983)) (node (lf 102816351084699) (lf 1008916274136809516) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 846751500763037704) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056891) (lf 9002893916859104002108) (lf 1056891) (lf 1056891))) (node (node (lf 3959644179) (lf 1080977173353726030) (lf 3959644179) (lf 3959644179)) (node (lf 118210990497927) (lf 1004403881100640264) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820872) (lf 7305676342096147333132) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522833)) (node (node (lf 15100813469) (lf 117657945423896) (lf 15100813469) (lf 15100813469)) (node (lf 13893198023) (lf 129757338238996) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171752) (lf 1062950674377408532) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 1843361) (lf 138548666662936) (lf 1843361) (lf 1843361)) (node (lf 8781650092016033906830) (lf 846767993639108646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 103359999082516) (lf 16175194349) (lf 16175194349))) (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 1089973376620322978) (lf 14362001452) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12691900407449987498056) (lf 1004411581708681284) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643491687329514818043960) (lf 6936804531906789441586) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1187981) (lf 12215148598) (lf 1187981) (lf 1187981)) (node (lf 1126003273486450858) (lf 1008923970718318636) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 876645) (lf 1062924286098046984) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 9002902924058358759484) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 1008923977362178134) (lf 10537361547) (lf 10537361547)) (node (lf 8486430125394151096454) (lf 891787499385962504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 6789203536828359393292) (lf 136905372803303) (lf 136905372803303)) (lf 3490073))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 8043708241229526974488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618214931) (lf 1004406082405629994) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 127550328864788) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 900827137522073616) (lf 13624254603) (lf 13624254603)) (node (lf 958485) (lf 123157516910646) (lf 958485) (lf 958485)) (node (lf 9224371956933029675210) (lf 122608834773062) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 9002893911361545863218) (lf 2056315) (lf 2056315))) (node (node (lf 1946361877) (lf 16912769148) (lf 1946361877) (lf 1946361877)) (node (lf 16980091067) (lf 9150512912042392404040) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 7231970428395444469768) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 8560181070686570725444) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569877) (lf 1135030264486920288) (lf 51131384569877) (lf 51131384569877)) (node (lf 128106595147973) (lf 801717705861644300) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8560136003903971360780) (lf 16040960235) (lf 16040960235)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 119857237147676) (lf 3020251149) (lf 3020251149)) (node (lf 16376365266) (lf 990889780932476978) (lf 16376365266) (lf 16376365266)) (node (lf 16980582645) (lf 828753596807315494) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246859) (lf 878297595049787416) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418983) (lf 136352864600136) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 1098989367538212938) (lf 16980353243) (lf 16980353243)) (node (lf 70926889492573) (lf 9002893914660080746552) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642887) (lf 927841589735833654) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 8265123247394833252438) (lf 680003) (lf 680003)) (node (lf 827461) (lf 1044909887320686600) (lf 827461) (lf 827461)) (node (lf 2105569) (lf 9003074085033454960744) (lf 2105569) (lf 2105569))) (node (node (lf 221207) (lf 123154966773776) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 1044912086343999500) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429734148749317144620) (lf 801734195516096532) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 9298059818845317169180) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 1099000916973879352) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 828755795830571050) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 89620667007004) (lf 13892968591) (lf 13892968591)) (node (lf 136351858475160) (lf 136354475212896) (lf 136351858475160) (lf 136351858475160)) (node (lf 778327) (lf 1099000919389798492) (lf 778327) (lf 778327)) (node (lf 141304224653501) (lf 8560280143281303289912) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101715094462601) (lf 981894683016511560) (lf 101715094462601) (lf 101715094462601)) (node (lf 47834058006599) (lf 122607492390962) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 990868890009632780) (lf 15638257863) (lf 15638257863)) (lf 3293449)) (node (node (lf 1826959) (lf 85772107743256) (lf 1826959) (lf 1826959)) (node (lf 1613965) (lf 111057050353684) (lf 1613965) (lf 1613965)) (node (lf 16040943823) (lf 1044932977064558612) (lf 16040943823) (lf 16040943823)) (lf 3260741)))) (node (node (node (node (lf 9518817189505810874372) (lf 3162451) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 368645) (lf 1008889885857513496) (lf 368645) (lf 368645)) (node (lf 1695889) (lf 1004411579695415334) (lf 1695889) (lf 1695889)) (node (lf 16175177961) (lf 1098981670956531732) (lf 16175177961) (lf 16175177961))) (node (node (lf 900803497552822404) (lf 3539327) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 466995) (lf 16643981356) (lf 466995) (lf 466995)) (node (lf 1794139) (lf 107758515585092) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 828760193877082162) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 1117015860944044076) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 6936741458422261956616) (lf 843843) (lf 843843)) (node (lf 909407) (lf 8707809062073997606972) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 1135024766928781398) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964805) (lf 1004418174752014344) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803273) (lf 7305739392490930634764) (lf 136905372803273) (lf 136905372803273)) (lf 3490077))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 10994520702001000833034) (lf 9150548914451132366872) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12470512453668770955282) (lf 990885382885965866) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880275) (lf 1062977062656868372) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 981874338628845584) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258007) (lf 109963645616186) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 1062972120894373958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 7305757431078695960632) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 113260637044780) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 9298122893429356281928) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 8117414143935113560072) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 8707908145663846449220) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280076) (lf 1135043458626453624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595147913) (lf 1004406080392364044) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 8707745985290935238668) (lf 16040943819) (lf 16040943819)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3342697) (lf 1543577607) (lf 1543577607)) (node (lf 7315365933) (lf 138548935098396) (lf 7315365933) (lf 7315365933)) (node (lf 1761367) (lf 1004406083345154104) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 846767995316830246) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 927848735823216664) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1107986675685277846) (lf 136353267253326) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980386013) (lf 1004423677276291154) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 8707755016679445807160) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48929945346069) (lf 1116999922186387510) (lf 48929945346069) (lf 48929945346069)) (node (lf 1728707) (lf 9298167937122211463254) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 8707908112678497615880) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 516119) (lf 819734300642869264) (lf 516119) (lf 516119)) (node (lf 14698504331) (lf 91265840758804) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091621) (lf 945849385739436052) (lf 139104396091621) (lf 139104396091621)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 1433745) (lf 8265105201110486532124) (lf 1433745) (lf 1433745)) (node (lf 1108007568553853078) (lf 1004411581171810364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 7231970447087142141994) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 963877533110681628) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94905178124558541550665754) (lf 138555109113976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 6272523563778688778248) (lf 1827031) (lf 1827031)) (node (lf 139104127525053) (lf 9003074058645175894072) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101165808427158) (lf 1135017070347386952) (lf 101165808427158) (lf 101165808427158)) (node (lf 98531217821735768226848834) (lf 630578720997998600) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 6272640659568023879692) (lf 16577781959) (lf 16577781959)) (lf 3293453)) (node (node (lf 6509830173) (lf 9297861658262689251352) (lf 6509830173) (lf 6509830173)) (node (lf 15906611397) (lf 6376062996) (lf 15906611397) (lf 15906611397)) (node (lf 16040714415) (lf 882806686598234132) (lf 16040714415) (lf 16040714415)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 1324114369164197927) (lf 7600959361861928157208) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1974473) (lf 91265841168422) (lf 1974473) (lf 1974473)) (node (lf 2105585) (lf 1044942872669356052) (lf 2105585) (lf 2105585))) (node (node (lf 2885787659) (lf 734172510832263184) (lf 2885787659) (lf 2885787659)) (node (lf 958515) (lf 113261375242286) (lf 958515) (lf 958515)) (node (lf 50033349713947) (lf 1044942872669577284) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238713) (lf 7231970451485188653106) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 14362894422) (lf 5570453523) (lf 5570453523)) (node (lf 33539064438813) (lf 9150512897748741242926) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 8560090965708674318344) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 1098981670956761148) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 1080983770423492698) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933166964745) (lf 1044909887320743944) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117020816129425608) (lf 8117396131735627300876) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 9150593950447406153752) (lf 102816082649227) (lf 102816082649227)) (node (lf 16309248211) (lf 1004406082942500914) (lf 16309248211) (lf 16309248211)) (node (lf 16309182643) (lf 6936741474914936373286) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 1080953530431176720) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407757334) (lf 131953878499386) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 1004418179181199434) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 8707709980683172020280) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 131952334995500) (lf 5838921751) (lf 5838921751)) (node (lf 1548449) (lf 8855446071655795523656) (lf 1548449) (lf 1548449)) (node (lf 7852597349) (lf 7305793433487435923464) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 8560280150977884684358) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489084556) (lf 85771570872336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15638012041) (lf 909804096918732812) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 1044912086343942156) (lf 15772246187) (lf 15772246187)) (lf 3359023))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 7895990175650529263644) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254343) (lf 1004411580903374904) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896951) (lf 9003074048749571244070) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 1008895936929988632) (lf 3154255887) (lf 3154255887)) (node (lf 3825655833) (lf 131955757547606) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218653) (lf 122610311200856) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245805) (lf 8707773031077955321912) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48929945329673) (lf 1008908582051905594) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940559313576148996) (lf 9298167939321234718810) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 801717702841499660) (lf 7449944167) (lf 7449944167)) (lf 3285391)) (node (node (lf 1319063) (lf 7895990169053459496976) (lf 1319063) (lf 1319063)) (node (lf 1810635) (lf 122607492284436) (lf 1810635) (lf 1810635)) (node (lf 1957999) (lf 828760191729549332) (lf 1957999) (lf 1957999)) (lf 3473723))) (node (node (node (lf 40133852209159) (lf 3219847) (lf 40133852209159) (lf 40133852209159)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1004423675799896124) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077785) (lf 8707709972986590625834) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956877) (lf 1080953531236483100) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 927851479636181036) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555800609) (lf 8707493781512778776584) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513899808129212) (lf 8117450201319434911804) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 1008919577168183374) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 1004393985495842824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 6789167508031340363788) (lf 1908841) (lf 1908841)) (lf 3440913)) (node (node (lf 10805813401) (lf 102264782405656) (lf 10805813401) (lf 10805813401)) (node (lf 43435743043599) (lf 127550328922132) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926084186217) (lf 101160975794196) (lf 70926084186217) (lf 70926084186217)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 8855337958876459368472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1974417) (lf 1062972118746890278) (lf 1974417) (lf 1974417)) (node (lf 7986896979) (lf 1098987168514752532) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033517067) (lf 89619861700624) (lf 5033517067) (lf 5033517067)) (node (lf 466965) (lf 109963377180726) (lf 466965) (lf 466965)) (node (lf 138003542139091) (lf 909835982755938374) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284664) (lf 8707709977384637136946) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 16107462768) (lf 14161240211) (lf 14161240211)) (node (lf 8389107757) (lf 8265105217603160948794) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 8117396129536604045320) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 9003056046445689634876) (lf 2056431) (lf 2056431))) (node (node (lf 18143888187405) (lf 1080987068958376032) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 122604941901836) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 7231970430594467725324) (lf 7315742795) (lf 7315742795)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 102265050841116) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443400389) (lf 1004413779524010034) (lf 16443400389) (lf 16443400389)) (node (lf 139104933028083) (lf 8707664934791293583398) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652997286160605194) (lf 1135014318145765392) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 135802102669491) (lf 117661166649416) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846287716380) (lf 1004423676739420234) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846250171) (lf 7748515317645549535288) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429659287) (lf 963877534318641198) (lf 14429659287) (lf 14429659287)) (node (lf 140750106329248) (lf 9298276015816687157320) (lf 140750106329248) (lf 140750106329248)) (node (lf 7315693637) (lf 8707745983091911983112) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 1062977062656868440) (lf 17249018097) (lf 17249018097))) (node (node (lf 990895282853224588) (lf 100065222246416) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 50033081278475) (lf 76972190007308) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930661) (lf 801731996492808212) (lf 68727060930661) (lf 68727060930661)) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 8043681221830785957916) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 990893079265796152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 7231952432688632627242) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 1116999920173121560) (lf 5301985295) (lf 5301985295)) (node (lf 12416639129) (lf 131956025983066) (lf 12416639129) (lf 12416639129)) (node (lf 16980353181) (lf 134155384815704) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180221) (lf 990893079266000952) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054144109948558278664) (lf 1135009371618508858) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 13490495621) (lf 9298276037806919712880) (lf 13490495621) (lf 13490495621)) (node (lf 7986798631) (lf 891789696731086860) (lf 7986798631) (lf 7986798631)) (lf 3350935)) (node (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 13624713357) (lf 107758515421204) (lf 13624713357) (lf 13624713357)) (node (lf 16175194347) (lf 909824986230177812) (lf 16175194347) (lf 16175194347)) (lf 3547567))) (node (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959840787) (lf 12214255660) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769417) (lf 1062972120223285308) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 1062942977796276266) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88520417976457) (lf 1335340) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001260109995) (lf 1080973869248479276) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 882780298318872584) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 7453376421863937851452) (lf 1056887) (lf 1056887))) (node (node (lf 3959644171) (lf 1117005968225271886) (lf 3959644171) (lf 3959644171)) (node (lf 127008023109831) (lf 846751503112175624) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040712) (lf 765688908372852748) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178773)) (node (node (lf 10805780625) (lf 119856968712216) (lf 10805780625) (lf 10805780625)) (node (lf 16040714443) (lf 134155384815636) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723052) (lf 1098979471933243412) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244363))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 900803493190008856) (lf 1368227) (lf 1368227)) (node (lf 1695945) (lf 1004406082137194534) (lf 1695945) (lf 1695945)) (node (lf 16175194345) (lf 990895278289027092) (lf 16175194345) (lf 16175194345))) (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1089971177395601554) (lf 14630469676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12691792317210438467608) (lf 909834883244310596) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 113643749955258445145505848) (lf 7231952437086679138354) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715081) (lf 12483584058) (lf 10805715081) (lf 10805715081)) (node (lf 1126003273486450842) (lf 1117010363385823276) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942181) (lf 1098953083653881864) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 7748542341442337062972) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 1080981569252753494) (lf 12550643867) (lf 12550643867)) (node (lf 8486466154191170060422) (lf 1004411577682149384) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 6936777489418304241676) (lf 136904835915977) (lf 136904835915977)) (lf 3244315))) (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 8265069170114444247064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668972421186) (lf 882798991828877354) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846332147) (lf 129749620555796) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 927831143100301328) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950966112276) (lf 131953610063926) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8191345281055680184474) (lf 1004423676470984774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 1098976173398622258) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893637) (lf 16913031292) (lf 1677893637) (lf 1677893637)) (node (lf 139100906021021) (lf 8043744296414825070664) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 7305757404690416893960) (lf 1925315) (lf 1925315)) (node (lf 1153058960071049438) (lf 990899676335767620) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 51131384569869) (lf 1117024662070427760) (lf 51131384569869) (lf 51131384569869)) (node (lf 110514274869385) (lf 1004400582834143244) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 8707709956493916209164) (lf 16846266603) (lf 16846266603)) (lf 3162407))) (node (node (node (lf 107761535877253) (lf 3178857) (lf 107761535877253) (lf 107761535877253)) (node (lf 7315234859) (lf 123155772080156) (lf 7315234859) (lf 7315234859)) (node (lf 16376283332) (lf 1004423675128807474) (lf 16376283332) (lf 16376283332)) (node (lf 16712114405) (lf 8117396146029278461990) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940485) (lf 878301993096364056) (lf 9731940485) (lf 9731940485)) (node (lf 135801968418967) (lf 138551887888456) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832853149) (lf 115455096979538) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 7453376419664914595896) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 9150566962934502342742) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1062924286098604040) (lf 15906709733) (lf 15906709733)) (lf 3162371)) (node (node (lf 221199) (lf 131951059927056) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 1062926485121916940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590572) (lf 828755793682972692) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 8043708243428550230044) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951430) (lf 882808887433527356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 8560118005998136262698) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 837759151358033948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 138553498501216) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1062977062656868447) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 8707854095871248138296) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101715631349897) (lf 1008916280780783688) (lf 101715631349897) (lf 101715631349897)) (node (lf 56630151028807) (lf 122609640030271) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257831) (lf 1044912086343385100) (lf 15638257831) (lf 15638257831)) (lf 3326217)) (node (node (lf 999887088542466190) (lf 7379400274593406222360) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1941725) (lf 122609103093780) (lf 1941725) (lf 1941725)) (node (lf 16040943791) (lf 1062947375842476052) (lf 16040943791) (lf 16040943791)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 1106053) (lf 1106053)) (node (lf 827437) (lf 1116976278525018136) (lf 827437) (lf 827437)) (node (lf 15101190345) (lf 909818390569893926) (lf 15101190345) (lf 15101190345)) (node (lf 1974509) (lf 891820483057057812) (lf 1974509) (lf 1974509))) (node (node (lf 900803498022609030) (lf 1335363) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825623061) (lf 16912449580) (lf 3825623061) (lf 3825623061)) (node (lf 51133398278219) (lf 122608700555332) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 8560118010396182773810) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 13825761358) (lf 1812111379) (lf 1812111379)) (node (lf 4094124077) (lf 1135030259721961516) (lf 4094124077) (lf 4094124077)) (node (lf 942187) (lf 8707628889501600137224) (lf 942187) (lf 942187)) (node (lf 909375) (lf 990895278289256508) (lf 909375) (lf 909375))) (node (node (lf 12550627467) (lf 1008926174237950042) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 74773166751752) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 7453313345080875483148) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522845))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783114616842) (lf 8265123213309972791320) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14698602707) (lf 1004423674591936554) (lf 14698602707) (lf 14698602707)) (node (lf 16577880243) (lf 1099005860212703252) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 981891930814890000) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93694038668630720082395158) (lf 117660227125306) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 1098987168514957382) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 7748479288848530505784) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 119857706909740) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 8265123239698251857992) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 8560136001704948105224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 9003074065242245660740) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186381) (lf 83572547584016) (lf 103914386186381) (lf 103914386186381)) (node (lf 15638012101) (lf 882782499154460684) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 891789697939456012) (lf 16040943787) (lf 16040943787)) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 981870486713892892) (lf 7315234829) (lf 7315234829)) (node (lf 48934106587207) (lf 882806688410271800) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147507) (lf 8117414160427787976742) (lf 8121147507) (lf 8121147507))) (node (node (lf 1171471) (lf 963859940656201752) (lf 1171471) (lf 1171471)) (node (lf 1107986675685179542) (lf 138552290541646) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101304989) (lf 1062964968028889170) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 7748542339243313807416) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945346057) (lf 927843788759089210) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 9298276023513268551766) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 9003056017858387312648) (lf 15906676933) (lf 15906676933)) (lf 3227907)) (node (node (lf 778263) (lf 837748699420786704) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 122606686879764) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 93464394285076) (lf 16980517101) (lf 16980517101)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1974447) (lf 8855401011470265925660) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 1004418178241675324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 846770194340085802) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 981874339434151964) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550600218) (lf 900815587817930796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 6789032397843495747592) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 7305793462074738245692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101165338640520) (lf 963883580894396494) (lf 101165338640520) (lf 101165338640520)) (node (lf 98530627489893313900199942) (lf 1004379691844468744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 6789149493632830849036) (lf 16577781927) (lf 16577781927)) (lf 3326221)) (node (node (lf 2214797329) (lf 10200907800) (lf 2214797329) (lf 2214797329)) (node (lf 1062970471896088716) (lf 14965997588) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8855513644349823500462) (lf 891813885987192852) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1324114368627269638) (lf 7896107267041817853976) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1646737) (lf 122606687289382) (lf 1646737) (lf 1646737)) (node (lf 1990771) (lf 1098986069003108372) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 878287698908119056) (lf 5033271307) (lf 5033271307)) (node (lf 7852154901) (lf 123156980039726) (lf 7852154901) (lf 7852154901)) (node (lf 104575551798932480008470554) (lf 1062957271447494724) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185273) (lf 846774592386596914) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 14631067738) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 8265105211006091182126) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 6936804508817045258248) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 8560280145480326545468) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 1062924286098661384) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465800) (lf 8560117989505461846028) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3490079))) (node (node (node (lf 106501) (lf 3490145) (lf 106501) (lf 106501)) (node (lf 129204361715851) (lf 9298167903037351002136) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 882803389875388466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 8707628905994274553894) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 1080971122617221136) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730988573316399126) (lf 136351925076026) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057693) (lf 111057050468426) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 9002857885863061717048) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893331) (lf 138549404860460) (lf 10268893331) (lf 10268893331)) (node (lf 2105533) (lf 9150593976835685220424) (lf 2105533) (lf 2105533)) (node (lf 7047258181) (lf 882780299661443080) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 9003074066341757288518) (lf 17249050865) (lf 17249050865))) (node (node (lf 990895282853224602) (lf 7379400270195359711248) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1044945627757707400) (lf 1004413776973873164) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 1062926485121859596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408175))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 9297996768450533867548) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106488855) (lf 1004418177973239864) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 6789203553321033809962) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 1008913529116033048) (lf 5301739535) (lf 5301739535)) (node (lf 8120639543) (lf 136353804124246) (lf 8120639543) (lf 8120639543)) (node (lf 2072797) (lf 127550328922200) (lf 2072797) (lf 2072797)) (node (lf 139105067245789) (lf 9002920936257845018680) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 48932092846101) (lf 1008913531397734458) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953940559313576148996) (lf 9298276025712291807322) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 828739301008375820) (lf 7047274567) (lf 7047274567)) (lf 3293443)) (node (node (lf 1319055) (lf 7896026197850478526480) (lf 1319055) (lf 1319055)) (node (lf 1941707) (lf 101161445556244) (lf 1941707) (lf 1941707)) (node (lf 7584211023) (lf 846774590507466772) (lf 7584211023) (lf 7584211023)) (lf 3506491))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (node (lf 3959873587) (lf 9150593952646429409308) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 1044938474622804028) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077753) (lf 9002857878166480322602) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956873) (lf 1080971123422527516) (lf 9731956873) (lf 9731956873)) (node (lf 103916399583387) (lf 963880277192015916) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695256) (lf 801715503818244104) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9335178535360133824700) (lf 8560172059089269456956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 1008919579315667022) (lf 3959660571) (lf 3959660571)) (node (lf 118211393167559) (lf 1004400582565707784) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 6936741460621285212172) (lf 66528037642343) (lf 66528037642343)) (lf 3457297)) (node (node (lf 10805813393) (lf 109961363914776) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339945998) (lf 127558314950676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 990893079265738772) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 9150485864056349065240) (lf 127005338427527) (lf 127005338427527)) (node (lf 1080987069697294480) (lf 1098969576328912934) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896947) (lf 945866977925742612) (lf 7986896947) (lf 7986896947))) (node (node (lf 9597722763) (lf 819744752043212816) (lf 9597722763) (lf 9597722763)) (node (lf 958521) (lf 113261912113206) (lf 958521) (lf 958521)) (node (lf 138003542139035) (lf 1004413780866187334) (lf 138003542139035) (lf 138003542139035)) (node (lf 1121531563521933496) (lf 9002857882564526833714) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161436819) (lf 16107724912) (lf 14161436819) (lf 14161436819)) (node (lf 8389107741) (lf 9298167921729048674362) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 9003074060844199149628) (lf 2056415) (lf 2056415))) (node (node (lf 51129505521685) (lf 1117015863829921888) (lf 51129505521685) (lf 51129505521685)) (node (lf 57730333745161) (lf 1004393985764278284) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 7305757406889440149516) (lf 7315742763) (lf 7315742763)) (lf 3227941))) (node (node (node (lf 565253) (lf 3195235) (lf 565253) (lf 565253)) (node (lf 1053944578863022218) (lf 109961632350236) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482309) (lf 1004418177570586674) (lf 16443482309) (lf 16443482309)) (node (lf 16712114419) (lf 6936804525309719674918) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887652997285959254020) (lf 878287699444989976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107859607) (lf 119860189937736) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 1044946171204460618) (lf 1810651) (lf 1810651)) (node (lf 16846119099) (lf 882806687940509752) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 1008913530592428078) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 8265105228598277226574) (lf 565315) (lf 565315)) (node (lf 893029) (lf 891787498916200456) (lf 893029) (lf 893029)) (node (lf 17249018081) (lf 1099005860212703320) (lf 17249018081) (lf 17249018081))) (node (node (lf 270363) (lf 109960827043856) (lf 270363) (lf 270363)) (node (lf 12175328519692063694914) (lf 122604942458892) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722662957) (lf 828753594659684372) (lf 62129722662957) (lf 62129722662957)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 8265042150715703230492) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 1044957721445335096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 7305739408983605051434) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 1135014318682636312) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 136354072559706) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1062970465587028060) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 1044936275599753272) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210772) (lf 927851485340483656) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1876165) (lf 122604673818632) (lf 1876165) (lf 1876165)) (node (lf 6912794663) (lf 909804095509004300) (lf 6912794663) (lf 6912794663)) (lf 3178761)) (node (node (lf 1826971) (lf 9150566924451595370512) (lf 1826971) (lf 1826971)) (node (lf 15906463885) (lf 122608700391444) (lf 15906463885) (lf 15906463885)) (node (lf 16175194343) (lf 945853783786012692) (lf 16175194343) (lf 16175194343)) (lf 3178821))) (node (node (node (lf 9740205143287027277828) (lf 3473789) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7718002739) (lf 12482723884) (lf 7718002739) (lf 7718002739)) (node (lf 53332287234073) (lf 1098981670956818492) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943320) (lf 8707854088174666743850) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731940489) (lf 548908) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109979) (lf 1117002666804314156) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450662432) (lf 891787497707831304) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 891816086218522684) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 1117005970372755534) (lf 6107389979) (lf 6107389979)) (node (lf 127008023044231) (lf 1004406080123928584) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196222757368004680) (lf 8560054939110678544396) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293461)) (node (node (lf 1319065) (lf 123155503644696) (lf 1319065) (lf 1319065)) (node (lf 13893197967) (lf 1004396186532397094) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723048) (lf 882808885621522452) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p29155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116a22fc4e508bd0fe627383f887830d0c1e043c586860f121dfc343077d10b61a2842c89f7138427d44f789c213da27cc4e109f140ee104903a9ef313ac7bc5011840e40427f8c4ed1fe13f162b88fc4a09307cc7e84fc78c6a3f1a7c2c33f1f093eae0fd8faa9f630cb47d84fa786823e9a202c4ef080908e61048238847b082411e423b841208ea252c4eb09490f461a583d0844f081c1134223840e088a11fc209047d0a0e1058282850f082c1434437869a10da110c20704410e1e1a4838688df13b4237446d89da11b2235c4ed08d50a2e105828a850b082c142428984160a22120c20904810e261a48388870b0d241c2438186920e021c1c3490705119e276846688d313b4234450189d21402256c4eb095912a627584a8894f13ac25344ab89d612aa81ac349206940ce1709032a00f08248034f8389da3e0a0dec20b0379411e2a4864aa08b20cc3c1c86f0f0508962b882248f271e4c0e85043807a0d5a820c5490b2240fe28f864a8f8f21bc3e3503d830e06ca81dc25f014e08f281cc5c90b9a14ba81bc06100da0eda134c72704d2079a81ac06d0ae20e22070c0e101be00a21abc33f06ad40ce330903182760b32817c13d203140b62a38594a05707b441d81ab0f1f1f743c750298d6a0c1227fc4e109fd409e2b3859499e734ac67981a11a0140962ef85dd0a5d408e09d82c8a04320cc436c86f10d9407e2b38590a03b1c5438d86eea0370d341a38446a03313b4333837908d91ece3ed87b2a02f005c00f8086a02b403c80850138036021a808c061044d403e2b7856b0e4d05a60fa8168a01b1ad41834fad8e6e3eb2422c73b06791d9641687648abb157430f82ab0a2208643ae8844a0171ad41845009830e06e2803c5b5015a08fa802c7290c761b3a801c5370afd08b604a822ca00317ac2f3852e9e67113c2444f29812a08c2790cf331e520e5c7904639849218e27ffcf4f076d3cce1ce83911e653ff62418b289ff711ec23a8479166d3fe61ce853706ad3fde6858dc702aa39927fac71b0e261a827f9c72b0d9d3fc609e846a9fdf00e41ac4fed83a63fae0ed816a9fd318a422143598a7a0d6231cc53d0b3e0cfc04a80390c711f9e41687e69fcf074c0ed81708eff20b43bf4fe58a9a1ba432547818fb61e027f1c51d0a3e1b027a8c5711ea13f862a385670d5d3f7e38e871b043a0b440f0826a9fbb1d14102833c9fb71cec37a4fd9896227f27ebc5d90662035412c4fd590f221ec42d4fd38bb217042fe4fd189c21ccc27e4fcf8d5e1cd43934fcd869213bc27683889f971a3c34b87269f93027411741738a8614fc797416f82de07540b94fc7823e10da159c32f05651d863b087e086ab00cc1aa4225840e01b413282249f8b0ae47a847b5910a1ed27e1c8311f8321ec3c44fbf8e6613842eb83f90bfe3db67b688028d5f1ac4357852e9f7b081c1124f51840e3d427ddc5490c8a16427dcc5490d2a16427dbc1c701dd3ed635984c90de920de41c88369f6704ec0ff82dd02e13ec6356817f05d93ebe35e8fad8bba1c9a7d5c4e9099e14027d4c5870d3106f631a811f050d06ee0dd81d303793e9e2af805b06e53e96108807b0f4f1e743b0c8750ec11d2608083b501151a8e3a487a7042d1a7e35187150d3d3e8e428879e9f431b1c2e34f9f8fd61f7a1a8c33f06a13e7619f83589f37167c12485c49f3307d40b64f9585463b8a7c9c3551f23171c7c6c7e310a3219c4284f8b8be209ca07ec1b101fa0332052c0a50ea33b8c1528df4814b1d442a88ebf007e14c405282108f5f3e343d74f8983fe05b2052c0a50a9a3b8428d8515048e09347328eb1047e0bc43fcce8d052637d2052c5511d7e00fc19f85310ff20d541c580a48ff315347708f890aa23afc01f85310eb31f9c3ac87a304211d463d187590fce154475f803f1f2518e611887af0e921f7c1ac43678cd6051c16640a586ce3b4405680a51cca364c12283671da23e443f387590f4614c47c543679f2a0cfc29885130126009400c8f930fbe1f8c3a487510ff220f44288f991dbe151c2a48ee11dc63e242ce85c7078618e41f88511070a0d9c7644f99803200441ce8d1b1f2f04240454f95807a37d27c9c33f0a620d627c8c33f0a6202946c9803906b13e3e3fc8f8d90e61f7a7c5c0a51b2600e41084f89848e093c73280a31b253e1e3fc88730f353e162a0803d06b13e0e335814708d53e061a28619022610b27bfc1d1104a21ec3c94f7d8d161a443934f7b8f0a20e44384f798d6612a2048c0a30199023e048800f011d3dde2ce85c69eeb028c12e823c9ed33da43d346f989de17b420246f78dee1c4c37c47ad80d600a23aec75d0f593dce3d587f3905a1fca7b8c25d04e53dbe38885ff11063db644288589ed721cc3fc47eb8e921faa7b4c873108d3d9e43987ae902704f40f347558eaa204a424c55706e11d363a688488fdb1d343f64f658e5617fa3d4c8750f513d8e30985929ec321cc3d34f5f8ab215fa7aec0f31eb720d43bbc8610eed3d660a0814500513d5e0a1813f00513d5609c813700513d4e06a80f09ea301b41134f4f870e101c1c44f4b83ae07740dc4d3f871e0e741cc8d3e9e8f3d247a58f469e9b361c14a8da89e970a7c1468e9e9e930a647a44f479e8e3d2615182911d253d1e74282951d6d0d4e19f835299d700c401d803719d5) (ReplayFast.packedGroup 6 0x43b2877c1872019166641e90ee8b2f165c28985989f6f07ac3bc878d1f6d454e06b81eb22a3432c87ccf5b01dd1d4e39981f321f109fe09a865703a21f2c159427d84fe09f43a987550859453e87880eea29b07cc27080f10ee21ddc3ad8835029a13fa8a5c0410199414e82981a8a29315343255147809e08628a2c5b3047d450e09281e9035545060f690caa27f1a9c368513d8f0a1f2a88ad1150355418606a906110e944ee4038834a2730b243328288a26f09dc7d8513584ee0bb2899c14708d944c609e846ca25f13ec896d0150d9d011e1b08046a12b1cb484a43cd879a10bc38d84a8a2570d341a584a6a22308ac7eb911105dd223626c81db027204dc84390bb111944a632b82b2879b10bc253846b079a3d62893c82f09f944961e69123832212aa890c72b03d617047d4c0b71f5143168628804a23f04d432b8faca23b417c078511b81e21e2c0d551198f1e06b288bc4bf210944563c687d6a2273ec4888c7d10f6d420e2e090828f1312dc3c447998e9a1e62887c42f1f0544363b787e8a2170b5485f51098afe441e3a687e0a20b3f8404351038ada0e1a845c6b32115440609d816c910308f411c85b5110143fe40b8832a1fb209441850fb81ae03ba87cc5d701ae3ea287bc815105e13fa87ac183030a00a2879c189037143c63bb8790a1df21642fe50ed830e402a875c7b521c143a60c181b682c713fc8228162a1bb176406a882f106a1ed43bb885f1fae437407750e78cc61c9a872c5db07ed438e3178726a1c3176c12c50df83f2402286ec2490bf9436e3a6879ca1b300e405f50d78b66090286ac42f09521c6c23550d381aa17647d450d1a0be03ba867c0d501dd433638d8fdaa19712dc39684fca19316ac11d481389da204a288c6590a211fde3fb8834a18f08ac17750c5902e117a861c07701e143060c4908aa0d741ac2fe50bf83e601dc23f90bd89fe41140b050bb819606d2825c73320964122859c0b7216542e6359908ea16f01dc23f80f3216b3d6c27f50b381aa08ac0778fd721631ed43b850af9eae0b3a856c0dd07f142ae2e08fa8a15312dc83e50a78d7e12b283ec1ed016e412483e8835038e1ddc07750a588e20d94851c657026a117a83cc5d720f10a0635c818b05020c2a440c19309551e3e3c78880a14305fc35682eea13f35f41278e7ca13b075c0f0816aa13704ec167509980c23ef284bc3e50885425682584fca127159c7de5091831212aa847c42f094942362b88386a1170f2425550899f46171a83ec1ed20f9421e0fa81b4a103175c84083f6a1071cac8419048a0d31aa443a85d9045621643da87cf20d20962842c3c90c03064c35f84aa8bf7180437f85faa10720c441a885710be1b4438285fca1030ee41f7507f8ba21924377507da09241ee7e181aca0f3035c1fb50778eee03c283ac5490b2941ce0bb81aca0e31acc255506f8e8e1f7a836c33302d941ae83184fea0d3071c17750679fc2022a832c4fd20c720dc431506190ca03c282fc8030ee141762658500a0b7042404750598402140282bc5db04b541562b39010a0a703cc3c5c7770f1541463aa87e4a09f1a9c24c504d81ae1d6a825c6d1202b215c4184ff99eb603c27f0c05d00be079a7e9c7570f293f262a385909f6f3edc0d64f5d9eba41227d6c1d1107d3ea607785fd10cb1dec4324fa1808203347c9c019010d3dd62a3901e9e9f07d40b5488d818a00a2445c0d701e122260a3866b1f0610c4168811f0511221e3ec883a910b08a41774883823e18d4144487b867e3e4a43cc207202921d63958fd290e714ec7d0486f80663fe2434c6b11f59219e1038fe086b30cfc1ac4355867e0d52430c5a31f9121261a0884881fb010407e48398cba3ea23a4c0410e9120b61048f7484b30cc412c43c786860f1a27ec4e109f90db61a0836c86e70d041b942b5865e0ad212dc33104b50956198825487870d0c1e142b7865e0ada158c32f05610abe19782ae85d70cb417542578662095a404c3491e9d1f7601e835288570d14215436f86820dba1b8c34106e10dd61a08374884f0d142134429868a10a224bc4e3092d126e271849a87ef139c1fb47878fba1e1a3ecc7dd0fb11f363ee87cc8f7b1f743de477b8fba1dea0e8c83903a11e3641c878c8fb720e4404477990721de23c2c8390f0900363ed800c8f4b1f6c3d2476f8fb61dba3b3c7db0ecd1d5e41687568edb20b43b6485f90c2217a403c861100d1fde43087f68f7321843dc47c190de1f0240bc86f102d215e43d8878904b21ec41247d190f61f4241ec88510791d6e442875a904722144114815910a2052401c88510051f3e44287ce8f8722143e1465990ae1962415c8571055208642b88208303219c0c0482990ce20a23fec8670ff91dae433876a903f21d440f479790e61e5a3a3c8730e8d2036439880c8e2322243884843911a1c42420c8870e2120fe4458710907b220c388465990d21962288c8410a211e6641f85108f2f20f42884795908614420e8c79703a11e463ca81d08f0f1e640e8475b8f2207420c0c787030100363ad800c8eaf1d5c00647538ea600323a7c74f00191d2e3a5800c8e8f1d1c006478983da138427e883110f61e240bb81ab10f21aa4367882f110a1f3c14b82ec85d30cb417442ed865a0bb2177c32d05dd1266271849888bb139422e445b89ca)) (q (ReplayFast.packedGroup 6 0x317c527843d17be14dc01c8f9d0fbe1fa43b780bf034e47c45ed4a4f97e602c40ec81df036a2fac24784e909d6293c58481a722ee2f6c3748b0a98bf2fcc5f380b103b2077c0da87b317f6317c1258bda98bf1534374824518be2f428f8c6e9101a3dac19591f117d6123c8fa92050b462f541788bd0a3e31ba42a6871f09da077c275834d1f8e10f4314830b17be2fbc7f282090b5614dc01c8f9d073219bc29785d30fc2154c2f8874d0af51ece04b8a330a6616743d98beb087a2f7c01c8f9d0fbe1fa43f18f6b0ede21448f847b38b3a0d0c519848f23ea20043ff8f6b0f661d543ef884f240a3fbc5ea8bdf0aa249bc5e8824f0a663ddc36186cb17b649c6178832aa4df18ac51985330e321c8c1248f291eee0b9c36182850c960b7c35051f1878a093c04b91f0a027004c809526d849246ec886835894d70404043437180b6157c1b84a67891e299c535836514b949ae3a787fd242149a681086869f1f3e3c1ac526787561352932c0631f99498e3c0812aa4c3167424783bea4bf13b42778063074e0e0a439c24910e54976173832aa4b713ac27780ad0b6a0f4292cc62b0511495e00c80cc81b3036406d8746a1d70ccc0db4c7990ae1b3262fc5ab0c1e174a5fbc4ed09d648f2537c4ed09d613bc1c083830a3a00641e84a3394de0ccc5194a71807e1d663ac8f9c946731e41508bf693d727ac5388a2f096e28ca538c4b3096a28da537cc5f053a2fda52aca71017e170453749d58b3a0cfc7f787df1ed6025c1e292110fc621443f4876f0a7a00e427685f1083a47f42e1824924ae275405c81f301ae09bc8c58a5521d620ba4eac1ed016e462c417826f0f6a2754870c0dd21c1495e27484ed14da02dc4ed52558b9e107a929c4b315a1494627484ed15a5493e0f6924709f94936243881f903e1f82925c1130c323f4a924c7332092491e83185fea3031ab48c09136a48b0e2c074841ea48711dc23e8ad2969719bc27484ed09022d2a920c109010d48fe42587e706a148f61a68fc6a4772ecc81a8b9e89ab018c1c141fb8e7213540fd52398d7e064c18451fd8b3a14f48fe508d80da42324f6d0210d0527ae4f489ed13d548de39e86a0a46b14dc20f85f106a248ce883857ca3df0e6429b91eea463016c10b522f8ace483a916c25d1f7947d604b91f4a4571f441765229848a343a913c50f085948962b28384a447149411f522185e2401a90fc42b00120dca90ec6b30949455612e9154a43708f490cc51d1f79485e86d8210a42b025c05d521385e20a22908c0970b3a0f0a794c59f04923ca2907c2b9044d483635a86f0a41715648a347a98aae0e5c2bf474b8f521d2a904c2b9050d11be335846ea40f018c3a45205822a188c2165203a3a620fa900c15500f91d763ae87e8a3ff0ea42c751fd9f3a3e342e251fb89ca10aa8fcc19701994706009801b238147168e287a2a3ef093c10848738b3e21ca8fac48f07893e8e7d185c4a3e70e5c8ed51f1817e12d47bb51ef8cfa15fa8f6c5570af947ae3b48f6b0785477e2ce91dea3d300cc1ab876100f5479e3f587df06ad479601987e90fc21d9c3a6807d05b2400a8f1c7af06ad47867b38230a3bf17c42e251dd8262459c7bdcf7b02bd476e028807ca3b3149432551d7812a02ea3ccc7990afd47562d183c28f4f1e9c10851d389ce03740e851d1871a0d5a8e7c0970f461db405f51cd8aae0db28e5c063070d472604e85a30789471e04b80bea38b1f9c7ce51c38f961e140af51c1821202228dfc7bd108546f63158284a377025405f51b98ed61e7a8dbc39b06ad46d60518238a3670e5c2ab805106e546c61c78557200546be01f8352a35b188c08a842aa3570184110518388f6460a8d4c32d0d5220f28d3c03f0eb20d42871c63321c51b4635486d0a34b19043249000a25b194423b867ea1cb037487250cb827a05aa40cc4b10d4e1cb40f690cb063e44b20fbc0c903ee06e237fc0d710322054403882f07f21bfc8c351a38732400a8d0c04f006601f43b083528f5b079c08c87aca33f04c4398919d83e2466e0af8783106613fa8ccc1930d7e12a28cbc7350c8a1a72897c72d225d465639f869ca32707c403b8162899f133c39f81faa32305dc8c7c6a905d9463633482d0a3171cb425884fc83f707ec28051898e7e417287dc1f321f5461e0f984fea30b195c09a82b4a30704c4328845ca3031f44420517f940a170450046d3a02a1b4a8bec5d70bf945ee23e848108e6119c50b507b83da05e4259907b09f53ff621d84ac946b28d477586791e8928d633a867d1dd928ae5a58a35143611dc5154b4b9ff63ff45a5516b961a2bec2418a0c945b28b48b55179834a069c6b14a53a2ee2c2c2598a52a2ef12c425b8a4e969f15e45764b2d969e2cb42398b3109622cf2596ca5b096e2cb25a7c47d08e22d1c2588b4e945b11fc516517588e227ea8b9c5d7107945c62e086d288df051c23750bd83e242f24f6c4b113d945be3539094a2db07c40b0516ba2d22cac2408a16a2d311cc23a8a1e945b11f42388a2ca2cf19443414119823a04640f35165885e119a804c1b92012061411f5163876a165a8b0c73103e2120485e515f830e079a8aec189079612aa8adc1f5111a05aa8acc7330b821a9c25886d0a2af08ac8ab5129826a44a28abc2771cb144268848356a2ab16ac11e50ed864e) (ReplayFast.packedGroup 6 0x304c227848f164d32666108675182d301e38f81df00c20ae490782210a3e0a141998f5c89eb0a94150829d09ea32041998c6489eb0a741508c9909ea30341c98293053a078c38c84ed03b21c8c2ba8c07186605b43508bf718ae113c1d88a1716962caa603cc0d07260a4c150871f03be10f421f8ca50c560ccc603806105720a147e6c2211ebb09741844ca589da07640ef8c47187e113c6528c3d07ba06d45d381a30762296a652c4ed09d63292658c35b14b5329624783b1164d326614e82a118b60ccc6384c31825645a43228819144130362ba861709da13bc14e8be706660a847ae4bfb83d6068c0cd914e97a30a8430b4b878dd2174a437c2a1180d1d7e02080ff011505c62ba85530ab2155c0b88b8724ca185c2ac855702e22e1c2a98c0d05260a7464c917717cd143621b844682e3155c2ac817119320a4c8834171994a0e7c03785570ab2154c0f1871909da076439184ef0aea14345f381710d42056c14f867d143e32c4315875f206a0d6c1db475f83c61c8c60682cf1f9a006c143450d994a01bc2ab855903c61c640ec87230aea441c0aa816b0a1a32c434c867514051436883862b054215642ab8bf71862441c0898ca502aa00bc286855309da13bc8d190351f9a2fec4378c070092006c3af8bd10e8e0a2404a82f117fd468e60682b9050e006c907486f8ab2155c5fb8c31022632940aa802f0a1a154c27684ef206a3f345fd8c070092006c3af87670e8e0a243f482f110de2ffc937809d07ba487a652c5570ab2329264cc4ed09de32628bbc061241d441e2ba86169ebb31b481a8c06993330ec81a8c00986313b42778c13206a32825fdc4ed09de0e047e6838b009201f25c3c4ed09de2e1c81a8b7497cf13b42778c55206a300a5e8c4ed09de48ea5cecf610ebd1e56051823c8c9f13b427784d48c2f036c5ce861707d62fea30dc2b90509185e06d8b9d186228cc06d8b9d0c2e193c64c461797a2185c5fe861b146649fc29c83430f2a1f9c5f3835117bd2f9e06d83e51739185e5198f5d0c2e2f462ce859f17ce496c5e84f5d8c9e2f7c93e8bee8c2f036c5ce84ed09d6185c5f5834d1f8e18a421d843717aa004c010810503b2077c06681b7051a330e1998bd88c2f036c5ce8a330c2e32661f28bde8c2f185c618c3d917cd185e01f83450a7249fc1ab87df0fd21e5c3d286170c462f54618801305122d84123824d17a20bc45ed4c3187d214e493f803f06ae1f7c3f0874d0fd21e947b584eb17e6123c1e28093042215f455f824d0b82105c5ed8ae10652033230dc4ed09d6186430d8beb247a2f525dbc393071e323a5d1cba324b62eda614c1f31eb92156661848f19a117161cc91072345036e06d8a3324ea171429c925b2502215401b82110f461f9c1ab83d3193121561c58a6f195a0e4c66d464f8c9e0e3c5f145c59852036c92d9275250200dc51985390b8a065c42a45c59852036c92d9275250200dc51985390b8a21568dd876d0f4647da2e2c0db24ea30a451983d50b3e496c94080370a7213a427788550b8a171c2f88c3107a6324c10887a30eda1f9c8eb924506ad215601b853910aa1e948fb4c3189d213ac25a9177161130a606d927524b628cc1e98c31006e14e461491c5006e14e48fb5281849e0914618527587ae036a883d10706ad44367ce910d017d446e0f5911aa3cb0e741aa50f18ab2013c10b4c5f8f4a2d8629c821096630e748f24a318b5608fa4eac39906ad1ece886835681b71ecc5f380db14622f7c01c8a330a6e0e3c1ab87df068649fc1f38bfb0b3a135c26c8c5f17aa2fdc5f58039146614dc1c783570fbe3dac04b8bfb0b3a0f1424a927f0fd21dbc908834316c22cc493a8039146614dc1c783570fbe3dac90883f50fd21dbc3f5809709da137c1b989d500a2016452a81eb21e203c262fc7970c46186c5f5843b17f92cc612780ba946328cc38c8723146210fc5fe8bef0d3219d421c8c5f089e2faa518c39317dd036e3d980db07c22f7a06dcbe7007228cc29b8f9d0fc21d343ef8f6b0fce2f8c32787b3146213bc2769035179e025c1a1927f16c2137c598879507861aac2bf857d0e5e175c06d464f89da13bc1c5839d0706018c5b940db8fc21d343ef8f610afe193c41f87db07f2036c06e8216968f02dc5814a3197c628cc0f1871909d213b40ec872309d62fbc9408bdf24be05ac21f8bfd0d3219d45a98b4708ea28c2940ca3317de025c29b803907320d5c3ef8f6b078a2cc62ce83e717f51ece05881d903be1ecc5f981b51662112a93fc4ed09de15642ab8bcf206a2f8a598cbfd14661c64274872317de1a6433a8b3124fa0d6c93d527d873e0e4c5b9925f17c549ee53184b3166d2cc627484ed09d62d4c5a3847106b62cc293ccb8d24be328293bcb8b24be327a90fc4ed09de15642ab8c11206a327a284c50f0a12487a93ac42524e70dac3a350b581ae07cc85a80f0a4df13b427785590aae302c81a8c84964b018415c825d044113d6634833318a113ce27484ed09be13ac2778b25166e2cc459583f507e613d427984930922115c22a8faca46b2e440288557071e14dc27484ef246a481607491e8994b13b42778c17206a32928f8c061011932c627684ef184240d46584c5f89da0d6c5954b0b983240d46534a4f8b56174a3d9c0b1146607640ef8bf317ce06d404b87b317f6))) (q (q (ReplayFast.packedGroup 6 0x19f40438a6b02a20a4c61f415194d6065c037843b02a200848a58293188e068c5b1408783c607640b68c57010e004c0a8405587e62ffc01e8c0d176e14dc1ab87e90f020364227849708ae11cc02a4497825604340888151187e18ac143829d0572315a02acbff181a2edc29b803d06ae1f843a681710af61ccc06c80790fbe1fac275857503da14240e3805510920fd406b8497096e12cc4f0864513bd125e27e89b3105e208c24b450983da01bc26f850909fa20bc41a88230eee03c44d981790e131264384875a9367078c0ec84eb1366277c4d8c2e302d914260cb84ed09be13ac25784b308860d347e3850913be2fec1498b648a131c64274872309d61a8432282e313d50026606817109da13ac1b98489090e002402c80550cf619cc33e812b03da494c0f184ed03b213f441988350f8e1ddc15a80f11362275c22cc2dd02d9054627684eb024718a421b40d987e601e427684eb0292036431484370026018492040d9829201e45ff8c0d176e14dc01e83570fc21d343ef880d0fd63d9c1f9817101b23324089815102460db41b98429085614242eb800700aa188c6218a59177e0a846388b9f1856091411782312226096a0a8c1710af9048e06c8cc902260524221807917fe30345db8537007a0d5c3ef8f6b07e60d0452c8bbf07aa0f9c65c8cdb2422025c93940d9829201e45ff8c0d176e14dc01e83570fbe0fcc06c8151089e333452c8bbb1ed60d041ea83e7196a3344908809706d6048c3a3415181b201e45ff8c0d24a22edc29b803d06ae1f843a6806f02a21f7c3f5817106e6015422184ed090215ec39984fd106a1ddc078845909b2049452d44598886105c26c84ed024a26e206cc4af088501e603c80d9095e110c27684eb069a3f1c22c8a158526310a22cc4eb09da0d347e383bd82aa2dda06cc07901b210ec66a81551725036603c81d903c605ac60683630aea0edc5ff8bb70a6e00f41ab87e10e9a1f7c40687eb09d213b41de8155171a113c08980d916510ef691a8c0c81b307c41b1817109be1c8c8bd815508ea15ec5c68b5f06da10ac2eb87330c3a188441e912680f307640f1816b181a0d8c2ba83b717fe2edc29b803d06ae1fa43b387810fbe0fcc38c84e909da1c8c27584ef142e286450a8a1b1802302c03c810d022604446648c3f22d218ac90486a080f30dac1a084df025603643a381ed02f20ef46088b691722332403c84590166453a608c4df08ae113c5b38f7f092d302e0ec81e302d613a450d84eb143213b450b803d06ae1fa43c08637087618a421b8cd5021a30c2600c4ed09d612bc2598443025618a4086843697ff30345db836303c613a427681d909d615d4647910717fe2e0c1db816b02aa285c50c8a1b089e45a46458645087628842588c9297ff13d48834ba78c56192a5bbc29316ed2e7e12e82f12132147411d4b758a9a16ac5c34b63974e301c5b74b2b8a9a3f9437485250ba529660208a5894db0a4c1508c3494d71c7c0ef862b05720a1c142833300363f3252cc06114d50fce1f98c1694ab123c91391f489e70d6c52c43f3981a078c38c84e909da0764391857507260fcc52a8c0b14da13cc5ba816b02aa286c50b844f22d2304c21e869894db036c1f28b9e94ab15d430b803f0a6e0fcc606839316c60d040b884e909da137c27783570fbe1fa43f287eb101a1e044108a5518322cac5ff8c13089e10a45908b2906e6036402c8c01024a29b2600c39302563ccc33d817903da1d6c8934bff89da13ac1a68fc708762ffa595c4ed09d6044c0888c13247a3002536c3f3181a0e4c276857514da136452d4a6d8e3213a4391844f1ff6304c21d869894ab00fc60683930a6e0d5c3f487810fbe1fac1f9817109d213b40ec81df09d612bc52a8b2716520dcc25980090092014452d812b16ea06d406580c90292022252acc0d09da13ac2278c13069a3f1c1498c0087e730341c9836309da13ac2ba8b2b18220d6c60583b70a6e0fcc1a68fc7180200fc1ab87e90f021dbc30b8297184210ec3148c19086e004c088801b14da2e7c04b81a3017204ac0748a5494db13ac1f984ed069a3f1c6008c0d07260d6c60585370aea00fc1ab8617052e30843148437003604441b183b70042004c3f48781020229548fc812a94ab0524043480f8042004c06646ab896a29b21f9c35b181614dc606839302e2304c22783f3101e1d543f687e506e61256000835687e73034609844f06b6302c29b8575165630441c98b6302e213b426f8c99173e036c01a809713aa044c3ef87e90fc2110c21584290fd61dbc3a6861d0d5612541b9836d00b201541f984d709b210541f38c1d14aa06740e8883f0cf617d42bd4c99981a0d6c2278c0b0a6e2cac608839302e20d443ef87eb1ed60dcc2848007078a123c1f48c1897ff300414b8c2096570f542ba83d9173e036c60c925b17fe30341c983d3181614dc01e835707b21fa45cf876f034609148dd44f3981a0e4c38c84e909da07640ef872309d615d45958c1909e630441ee8b9f036a068c52d8a5f14ba11cc258927b14ca191434c4b2b981a0e4c38c84ed0e4615d421f869919322cac21c844f182513ce606839316c613b40ec81df183213cc6108ca5087a2e7c0da8c130346113c52d44f387261c6439185750c6e19d434c84f2994b0f7460884ed09d610fc60c83b1087a) (ReplayFast.packedGroup 6 0x1a2409e92cf08da409400e8384a5cf147c29285ee9ef704bc3298f7aa5cb0b3416581431f7944ce1829133060d4b8e0c7823ca5af1ca40f692d6a5c30d6c22552df896244ba96ec5a50ba54b6e26c81baa5b3081c10582caa5af0c7c96b523f83d213ec41988310f063f0491f815ea5af12dc31d9005a00a13ea96ac5610b214456652831902ee4452533c5e914cd4116822815ca5a74b3c29752d1905e4a9a8cdc12f03e20b548cd414588d6119c0a28384a59f0d341a48466961b082c1a686350a5d24ce49889330a5d2c1e9678b0d08e22c1a967c47d08ee2c12218c34d08624002966c57915151bf67ac846c8d1310c47f846858d121bf434252cb81ce079a8e9c4c50955030632980c104ee474c43581c10f86302a802c833106221b442b86830e064012964c0a70479431606e813521891e3e35381790d9e1e3c0d552c78d520baa957c63b255d43161b2865721894b1626e86f4a12313248484f7b9ef61a0a961c2f1047546062719180a5831cc427f52bf8042006c07352bd828e0b4295dc125063e450425b883310621e0c7e0815d038a142295cc7310c761b4e25b9141063e1b4a8c0c32f230140ae81584fca56f0b7c34d52b583e207bc4e252b38e622ba2958c47515ad4abe36687030d05345614a8d14a18b43141fc517b83e245ea85ec12f21794aa6241813125514ab60ed82d0a55704bc605507383da0c5483952a986ca194422f52a78e6613fa952c73309ed3c862668500821f3c8408752a3807e3e72950c65305b21a1a8bdc73322f613fa94fc11b03cd4a7623c8b06a537157c1ba5299828e0b3a351c6a30f354a5e00d8088a52b11fc8c35293864e1bd2918c55f246148d691a9232a523046c93a528f89b2421a8dcc0372372475a05ec037017a46e68dc8210a23305e488c913ea4f749ec255528d9f0e0f12945c03b04214a2621d8f82a47f07140d550a989961d1280ac4b72282405485447898e5a1e22801d23f20054a1e0348226a50b0b8c047522d814248b2941c88305a149fe4fb8125147d49f60f890c0a3530c8c8a54d3f8e62474a69bc4c50ddd27b6571847f14011d860c9830a87ef01b47de407f8ec201fa0c0cf690af9049e31d89ed09fd043e6a28d3f1a6d01c631d872901ae139c0f7868310e221ac3c287db03a246a441e815f02c20fdc087809b0d4e0494093807103021d3a93dc19303120caa93ac2f3051149be0f8926ea21704bc885526f8902194c097873124dd49ce25f842f088149be27f883324d31e0c3e3886d1816057c14b8682a4cb1ca431d8682a4af004400c808ca4a7194c0978faca4a31cc40f8848109fd49160079256a47728342398a08a46b120423d8b04a467283c5868475160d48b60d780cca44f1eac3f98fa6a43f100403683848fef1fdc27f51f988fa281a8cdc125233547de1b2845ea3df057c0e281a8a3cb19dc7a051dd823210da8e9c47d23a349a427f51c5951227bc23a8a848183194c34340bd8182000c05e51bb875a018c91251ad876a023a8d1c47f13dd464e3b08354a323408427f518390da21728bdc8350bef217c2fb51778576045c143517180c60e128b7d23306ad1d76610875d21e145a61548214a2bb006411e5133815208f22e2c5370b89444e23d91dc84ff139413f416383e2058a85bc1ef216d21ee29e887a93ab00e44ea50f780724742860c4b122dd42ee23f9192a1531cac8b8488d83aa2232834c31720d11e261898788a11714f41a848d183da23422bdc4b30af541fe07f914a81b311cc06c4ffb806e47da5c3c54d170d021e29b80869fdf15648f74fe580723e727bbc53d1eed3f3619891d29f8f136485d4f7f89ae41fa7aec321215130761248c1c996300c45b04ca58632464264cc4c722b9322e262908a9863131c8604c2b867e3fba610c53723c9307604a859f045d305e3359132982715842b187269823159c9164c0189863002605c6530565301e27e913b07f1300621784a9831212a25ffc06b07052fee2b483849723019c0f34b7785420a446f04b698ab2085a5b2d0e305112d8e10383490ae21aba468c4b309f5233e46788d10a5d122e239848a96bf20a44084989931211d44cf4a6b84ee0a9a533c5e50a5d286e2e0872b0bf9285e06b85d707f11d1610287450a01279e2f8841e93c3028c11f49df8e2e1c7437749d78e6a1a624dcc1f9067926ce2eb92488af705e424b450983da06aa27ac1f32315125e0f681ac89171cc48b3415189d213ac5978a5d096e2cca06cc73103e243dc8c14087871e410a004cc0d03b2077c004843d010e03645df8cc9087e06d42ba80db19aa068c27684eb09de0d6c1e98a6719710366004843d01b2054421f8ccc82a33034004844f087e15d430b8c0d00120e4c06c834f09ea05421f9c3e319c105460f184ed03b205ac5c9815506b6285a06ccc0d0726021c00480d9089e12bc27681d903be05440da8cb082a3113c27484ed09d60d6c59384b3165103662578c0d0726021c004843d03b2077c2ba8bbb01b6068c0da80d9010e15d4004843d1776036c1a784f481b3078c0ec816b171a05541ad89e6810f0f94004c5750012185a03cc44f235900260048a1507e601e414e8c0718b501560898111187d002606c83f300f201840378bff181a2edc29b803d06ae1f9441087e90f021f7c3f581090012113c24b80550916)) (q (ReplayFast.packedGroup 6 0x4ed62a093b4a78f1e947fd53c58ac6198c29753c384ba0fda9dcc4e709c64ee29e0c1a30ffe4efe41584ba878f139c271809d0b460f1a9dec4e709c613942708b4506ee2d029ddc4e509c22c74582831716994e769d6939d27654e2639e9388811b018c1d3808ca7731fbc3f587fd0fbe0f040018356a753139c27193a8a76f094c13953b586ae414430cc61909c613942134b5f89c6139430c93b316be109a9d9c4e309c24eca9d8c4e309ca18649d88358a7671b1c25c53b1a0a2109a9d7c8210fe14eb627384e30b3a0efa8e6c4e709ca47329d5c821090d4ea604b83c0a74f41449d053a583464e845af84baa747068c25d53a189c613940898428a73f0f049cecf6b104d4e6e3f591b2a73301441b751478b3a0f12598c559009e1f7c5988f61228d43fe95390ff08bd4e5e3308726a543120c950539580da4e526d7c5890b0a14ba6d5cdab1b5e0e3c6da53958ae20e129c9c66708d9451617c9144a723438c142538f8c6218b439346258c4e1894393538d83d60c8405b81ac9f5307ac7d4505781ba415a62dcc5b03cd4e2e32e865b0a5d4e2632f8698a70f163491b427984f20aca9c1c58727054e163999186a707162c35753818e6a1bba9bfc3ab26d14df63979187106620d4436885f0cfe1c2c2ff537b8c7a275a9bcc65f08d94dde1c0930726eb15b439353738e7e14021e8c20704d506160dc818507a14dc6803826a8247112c0918442a307019c1c1512d8af217648c1912c90371cbc40d51bf89ce0cc42ed91bf04b54dbe3f391aea6db07740db536b8a2614742e95183a30617fa9b4c063011544660f58321016e4462915c5a70ba507060e081bf24554d9e322936589b61bda996c72f26594a0e0a38c171f060fdc94153638b1216143575361a1c243943ed87baa6bf002451953398ace01841d98043202247c4045813b03fa05b2991c565075a164a97bc5470a3a169c7e58590a49f1ccc92752ab95ce12d452351b7805e46da4eac53713a943de29e90f6a5330b649554f2184023c82856c5db21593fee29f8ffaa1231acc84846898cc61a228cfc66b25310fde2b883f699331aec64c50ef864e43ba3d6c3490f5909f61a2827ca25711cc8cf43cda2560f327ffd3231ffd48ee6cb8d8d071e362a91ad339254d48ce92192f697f710045fd45618c061582822d233246a48ea27dc73109f526260f8904491b74d7c4c488daa6bf4d7c46a847b13054d7e2408473119d4cc66bb93309af3093c1238d789aef09346bb4e819d0236e26bbc24f048e35da9aec0a905f6046c0ca534b95ca2b4c23d89fea68b0ddc60b53439b4a0914739530d80c24d2a414cf9d0972128641487e2815702ac2508194a27b4d0c9a2509fa13e4c322b5c56b04454196097815f227a44a22fec73320ca17f2958d2b1140611cc4fd52b189024ac29adca0108ea2b529acc59d0b3e39829abcd99048a39a29a0c24f26814c3673e82451b6d4c2e986930aa6ab07b40f889e4a3ab02748ea53539b4609147374ced848633b29a8c8c1122611d448c534f8a723d129a6c5390a7e1514796534b8ad63ef29a4c56b04ca3ef2719ce49048e38ca2b0c561268f151c2c951a3a3462a2297bcac5158211cc55e5243a4864bda9a2cac5158212044fb5343a68611f423f8a02a68727fc2418ae4a683091c6764e81848a3a02914d22919e9427e123909ea67f39e41218ef880ff0d54019807ea67b090c7895089849e4222685c2471a154cee1238e5ca6731ccc9235337849e3baa7bdc2d91ef54cd639981f120d51f563ea87b921c14cce1278da4a663369c1228e74a65f08ac870532da54e15e4923481b8af217fa0a2c7210ad2051498347d98fb2206a284c179096614228dcc53923714cae2a291a6a6534a94831d0630bf5095e1158256a64f1ccc835532582aa37aa063ca0f08fe2bfa061c0c3018e3d5a8dcc24523714b8e81492e3201947e68b5848123f14c8e1a48347076d4c863538179096a126298fc54d174d4c763e08a6aa5a71a2496941278e62049a245c73108e64644245522ba456302a3e6c32d0ca60b5c13b88430f9a1f6498dcc0b038a0bb298cc189210d01c616d847b0ca204c40385317910611ba10cc05b043148ae91587c4909b1e0442647c98f721f2282ec20120b94c561f487449d0b37ac1498e84a3a31cc4328847323a14a6e02d929aa6270104044531183e634fa8f7c1e9024a47ba3d3c7a700f9143625f850ca53f220c2214d63806e358a93acec91dbe0e3c75f47f78e4a1c8416881e724ea1c9408b929e87431fdc1d042af825e0aba987c62b050d3e960188fa4886710cc235530da61a0e641cf8d24a61b3bdc1cd8d2ea6173c44779839d1a554c2660b8a2aa60f15a41c04a2d8e3a1c5c32086f0945728b45154b19826204bc58c46fda59e1bf2982d307260a4c242398962a60f4c1c4d0530988fa4c12983c98b08e225aa982c98508ee259a79ac53d23d13cae79a83911e554c0e050809f03cd011602280cca603003c00880e6a5ff046c1798282a5fb019c1c252fb8b5e08f297cc27722514bde572847115ad4bd605481e6a5e70a7c7a052f18886112c314864aa5df12fc25250058c761cc480252ed8b5e08ea443c1ed02ee4a9c44382e8a4d304bc3299268a43f15a490f52e986ca4ba427f52eb8ac2164a974d13b2159177e2ef85e10e42) (ReplayFast.packedGroup 6 0x268439989a6a7cb1cbc398899ca7c707cc86053e183f20ca442253d3868e0d342214ced99da33c29e7c475117d4dce2eb9326a697035c2eb9120a69304f423453398cbe4b3a996c8350eee43ea98dc47d26593c8610093728e731ce479050a58bda4c6a37fc365214a11c437f531b86920d2c07284049cff076c0ea81b69ce339fc78c82471ce139fe121824d1cfd459e11591009e470e5c7915101a1f63de685890e08df3039437c48d1a4b2220c08d8f7882870b7c33082cd0596078c0a193490e4d06ae0bb81ed0e6211cc4688833105e20c443687cf1f823ec40d5828f052e459a170c2e122014c5e0fa915ea5eb382c1528f1ea59715b433591caa58b0b7481143a18e6615e423e83a0a5832ab40e08ac6a05707b4259902aa12b12dc0f69094a57b15b432f91caa563127436043cd897e0f328b6c5a50b4e1c9a16cc481025e0b648b65267a6064b2a932c29f05323c52923d20d1401476628a91d8a433047c7c144338cbe10ca907c7210e2e1a8231ec63d0c8614ba8f2d1e51e792e4e3a08b92a41b0b6c57451e9948e292c24089e4a34f4ac49a5515d8e76483288ec5b3060d43f62408a00a1cf14dc2ac916ea1bb04f432f846aa1b707b425984fca18b02942c88edea16707cc960506f950226ec03b89eea0c719ac95e40c18af203022dac6bd0615140626687390a0116262c4938a815b02b42da823c9fd34eac3f84fbf8c26165a7dac01900223e5a7d1c29505460a946eb4e9f9f460a4c1508e9e9f4738341488de8835b05dc18c81ac9e6b1d049e74e79a62e0d9a6c0c73b06524b126bcc1ed09663f4487e8498849305dc41788310f9e3f04839824905d133967f4864a99c3147c28b859499ab13b4873428ba1c60a2a0e1c5451fc903ce12e9219105903b607681c301e5030623e873301813336197812f0f0d32f606b911d142d126e27e90fd0935329e06b8fbe99271ad47ed4c75a6d63f22623c39d23d130be11182210a3a457260cc31d21052fce831904883830c4c0e044c98e824f4a1efc189212213247da83df03712f0e11c80a725e92e4e16f8b6b8cc21a82585c47f09fd29ae2ec884d8e66491c9c247cd8e6643749c247bf83d642ca3b5c2431b011d662a285391d811d5e28e85150b210f4610483d08e9f305c1fb919e8e97198416646a3a1ea06ca2becd791cf209146d643f38e96085a0a5c3fb2375044629f8fa31ff5036e2ac857c8177176c862409b8b3e171a04cc0bb01320f9464940998132026c5c940998a8a00fc04c80db146608443d187e706ae0e2c1c7864f194d036e05d84e909de04041da90da81771a8c64980bb07a632f205dc6a3192602ec29f83f281772f0c04b814b17261a8c6498037013208443d1879f0eda214405d8111054a339205dc09709d213bc06d83b3017603a41f1841f23be3382088c79b101a1e8c92f8ca7068210f46668cd5089e2fcc08887570856012402d862326be30646238567241e4ce2351cbc3006e02642a2875882972f0c01b80990d4633942a1814b197a08443d187e707a6324c426835682971a8c67285431786025c1a1874f006e026427484ef0422026c3cd87a319261d1c3b6811101b602ec074814a8d471a8c3a7c4ed09de013c0288b0a8d472f0c3a78cbd24b630bc04a809b192610f466683450d451d3e5e18343012e026c64986a38d4604445f946a3806e026427484ef0eae1d3c3d1876b196202ec0748a330297184c1d7841e813702642a2884d234d02663df87cd19260cfc01f854514d649945c99267197a1a8c04c8bc318ea036c04b811106aa4c6c83740998d46499c65e9265172629ac3e68c930a8a00fc19f87bf16d6137c05883eb19c20d543ef87e90ece4c6c03e8f3503de2fcc088814b0e8e026c04c914ea6370124027935f18223062933d25b185e091c1228ce107be2f0a932c4ef24ca329c2769266a4cb1efc932935f146605c453587cd192615148d787df0fc23d843a692310afa094c2f8810904e549961da84e909de31d45e1810121b7184c20f4c758f7e15241278245049633846178c750dd2182c5274a6b8f9a324c1c5884d1726193c653838d19a921361c584ed09de0e741c88a330322329a3e6c3e51786093c1f946a3985e091c12286a28f7f33941528bf28eff105c2c946a397860fac6704111822604446238bf7199915562a2839b234d128e29c8cb121b61ea224fc6a304210ac6251849f0885073e50081251491070616b82770ca61aa4394863b26361efc435887714d6499434086cd0a6607043e98ca505da0bac0e4817b048e1f342f98555007608443d1879d0efe1d3409584830af9070631d86a90e5209dc16b931b10ee1b3436784af0ca621ac34085330f7e29ac932803b03821dc43e382b12532302c2ac81cb025a073c09987cd0be621343a293e0909b12dc23e812b109a15f29f0c9ff15c607fc0b5827100de03c44e241c185ae09dc0e0531b8f861f3c98d531da63a1f4a9efc4b703da44ba2fcc6cd0e0a17e29eec32520194f6e32f8466a7b3198416f86130d414f5e323863f0a5d4f562f58726832315941c0418d832206325a3cb4713b14f4e16f89b88953189c31484a8a7a3064c35f8306a79f0b8c0ff833ca79b15948e552ef85a60cf20c6c18d00510f2e1e592eea797178497553c983ba12b2853c193214d1ade35b86bb0a5d)))) (q (q (q (ReplayFast.packedGroup 6 0x17642298499214a12fc4b944999276101c49c44538bb21754387870509ca0d241a581791af2114c3ad80cf080a226c49d446f88e211d423984e51126229445c903309ae136425f88a1117a225c457832f0cae1a9c02c84071151016639985d700b1104628c85210efd103e48a933927ee103c2658411117e1204216c4d911e5104626c88f8881f0d24967872106960d3423481e1080a076c38d84ad08de0cbc32693f72672135c265840f082210b420a93e5093226844cb89ad134e4fac27086a700b3016441f449983d20d241a58405065e12044c88977133a269427181790bae1a9c92980dd08a3226c49f442d92ce12044b5441191ae237446988cd1202237c46487310d4e105486d88d922e620ba207d339081e11fc24189a0881f4fdc99c88d708fa2372013c8c7004e23b4013840f0996104426c93cf11e5104626c88f308e63cd447c431989ba23ca013c0270cde135c47d4059906e436a013c4cb118e12bc1a5834d00b2009c4c28981214e13044a8898d0d52329439683190f9e21dc80d86370d9d009e02c840f06920d3432c80270932104422782a11ab910461508d60804f10b40d0852b004e0d241a5834d0e12113c2088299050e0a242288dee8e130684295802706960d342088299050e0a246f98451a14e0b7c4cb442d88e20d241a6894d012e114401c83530fbe3dac40683c5228e143c21683e71e1910b6227842d02263802228c34706920d342284659897e2642228cef1089e3bba02cc8c7081e016422889a1130a25dc79a88d708f2101c4b3445180b2231c207845089330d241a68d9f089e3682228c45108ea11c424c9305080e25fa24ccf35119a101c46444518a5614642938521131625c479a88cf08fe101c4b1405982f2138c463840f095e14ac28c85270a42135c3c881ed113611444c5898d127a3cd4353872d23160cc42ed80dd119e20bc41d8c0708fe208c3ad883d199a126402c855b0c3a19643f8837288a311d423884510e12105498247099e6a1054464445188e211d40f68179104a201c06b84511e6a237c462872d0bb61c24603445183da05e44a089a727ca26b419885db0d4e11442298d78904b209420b9304904b3cd420b88c8900f22e479a88928e131c248934791934226143c889a483871f7c0e1445189c607443c9883f104a11423c8c6a702f2138c44d893f1e6a0cc406e88d7026207a43c98791104a201c24c844f215925361a4834b069a3bf42278f06918f103c1a4834b069a4b3c234933927ee193438a871b0e4204b40ed81d503c212b420292ef08de0acc3e588c711ba265c4bf894d11f207a40bc8fcd113625024a6d33906920d34234834b259e076c38d84ad132e4fdc46e864d025a11bc15987cb106e253426989a0929b07c426d918b1359231e2078349069a4fdc967871508d2075497788c70902253445fc4d9117d25369fb848106920d3423481e106964b3c3908405119a076c38d84ad11a61934096846f05661f2c0f681791f9a226c46248c7881e132c967864d06920d349fb871508d20754977812d08de0acc3e581e106961c8420281db0e3612b446b899112ee136447981e902f2226c7e6893e88df0d241a693f7267211bc463894d0902132c4a4440f868e0d34207933911f61bac22348fb8a5614641a3834d0c96111a2f7c6610d39103e2958519081e19bc80d86eb0c95168e73582451b35103e199852b004e14642938521081e17bc14385a31316233c3d7c1ff05c1168e295802705120bc417383490f5e23ec6e58dcd0b46363414e8d5c9b9b0d241a58e19053a3b1a6e5ce5f053a372a47dc34706923ae414e8e0e8f5f113c3d7834706960d3414e8d611c22387c6e685a3812e00dc2a282450b463e748f087de8f5f0d1c1a5834d1d9e36447318ebd012e09142d18231071a1ebc8d745ef8bde23ea495c1eb222923ee80d86eb131a18dc9fd45ef86920d34208829d1d12113c745440f922a136423c8475081e104409293f888230d241a68ddf089e376a207d01b0a561464375864b004e0a1c14482f50822049447d88f309d21cfc207939688230d341a5852b004e0a24853901b0a321bac32582870cc218dc18684af099623cc4c889a512ce07a43c793870e562672207c5d50e7e149c290889b27b217bc208840f114a24ac47489691272035489048ed89b223b29fdc4d9099612fc4768985103226029fcc4cb11e51c2641184e5089e115c38453f786920d349a453f583be1c9a9f9c24f1b250b2e33082ca9fcb3dac3ef8fe4a7e3061c181532da65a4e1277fceff071e3c42538c54514e14fbe15182a11c514fb674682951dc53e8e7d18519068e14841a493ed1ec6043a9f6cfa312194fae2ec85d712fe42944a05193a32601f287cc71b0e261a727d1c349068e0edc30984171d3f226c13942198abe08624adc1f301dd1146228849891c707cc87c84fc913709b49e9889b09b2238a493cfa31d3d247e1608226923707cc2fe49119a660a54689489ba7a6246c44d490186920d3427284e7119a4d244b8489b920209bc44d80b703d612bc852834b069a24444bd89ab01ae03bc3b98fc1271a06b40bc895b214e2652488c89b214a24449a5892692374f4c13784cd113612bc852891b120202dc48f9049106a1ddc87d89108f171e2c2bd53e98e6605e4092902aa7cf170436853e5a7ca) (ReplayFast.packedGroup 6 0x9c441e82ad0416082428d915711f9146e13882ad0a3622fe11588fc8a372414461820b040e418c41e82090a362304489847b1cdd226626e81ba907b09c418788fc8a37146c49084c91209103e399840e8ce70a446de451b8a3623f2294d3b70559146e28d82ad045609c228dc8fd0a3609c6105820904e240a4483451b91c20c54104820b1cb20a4c6e444ad8a3612dc256451b91de12c447844ad896a263a228c4b522850aae0fa81b684e323f446d851b0a52114413885d3055624942e088bf11310aae33988db0a3614a422882710ba624941058209060a1a942568793055a176439585c1117e0ab4198820b040e31ec7288e9d0556245c470883d096a21dc89f46738ce6235c48246738ce623f2462c20b040e2312339c9250a3614a422882710ba6236c2e0867311330ab410488991ce9236e22888d984e2247246bc20b040e082418283030e364ab2469c1d5067923360fc90f288a30ab4129845104e5231616f82ca9187082c10392c4913308ac483445191fa226415688c31232082c0118209002a114405880cd095a241c11591010816243a228c925041222fc22848c3855a094c20c8272917f082c10488fd06420c5c48384ad11c122f615688b984a63e2a156c8bf055a2462447c1ff10890ab6481826d111e23f448188b9117e09bc20f82ad121e226448e88c50bae07cc9c2873320d620d42dc877711862332156c2ad111f240c18688bd040e0824339888f03f2137446788a90e3a4db413548cf87d606ea447c88f12520c6c473488f861e0c4447246738ce60c4c18e89288ce724dc187895c8a5b082c10390630a5a146c294852320460b2c46d4511827a4de2156c90304de0ab448e43d18c8a1a7a156c8990e66240c45c88bf04de107c0f98523121e035c2eb88fd118a1cec15685b907d60f9c1f1917d1f52218c47087790fb60ca49f0888b142e3d2c037836307a20edc38e8fb90de50ab647e85d701ae223c39981f309c2082c0118209002a233405880cd07b203bc3a984ad1b0242443b887770ef216fc2dd89070d4a245c3e7880310c60cb4388817f1f62285c2ff855b08aa1d6c30f8673055a1442466c0d703e6082422993e111c202dc83e80ef095e1dc4401835b2101231647e85d701ae146c29489250ba6170450d90830ea6218c257835b1189232622a88aa918f0d6c1f748c581621f6c84048c3816243ea45fc41b117e134e2698744917f22644818419117223f4470891d121e175c06b9121124a13462688744917b082c1048303060a077438e83d0917303942f683d0916f1cac2e086cc91671cac9f3479383261e4a457c5e704d5205609e81ff13610fe6240900486cb0d94401881507f21c2c8fb48a986523f6a452c9c9138211cc4e248a1802e191438d938313ad226e1838303112f16cc3ca48939672297c25a8b2e90f74234420d2cb213520fe19381b6904b156429c857e900f1c8438b86988fe3010c04547cd806621ea3c9c20b04121afc18547918f2234941cb8ef68f230e441c78d2e8eff15041ab45199dc2091c732442d85c64f82207c1f321a500966858d20803f101420f4017804a0e2c00f80171f2e10b2012c40f004a007c00b851901163e8a28cc4151d3d103e207890d0a32230a207c42d02120524207470fa68248a2384c71d0de51b4633082ce8cb30c8c4dc465783fe1cec192833c8a5700cc8c945278e361bca290cd391a820e3c6a5436986d210947e941ab862212cc0d54519804a02147d144c18e5e44b2256c32327e112660f987cc88df0ccc706445386664cc2228c60f266110b60128fa28823176c974440f804a405c7d1434d8e260cf21a5c5db24050d2616993e0868f12cc0f6872d0f1d00969e983e900490c660fa81b3004f076c0b64025804a1054207834708e211d401284cb09ca11340138275260a232481984d709b212fc4a1896d11d2259419781350e5a05e40f6840b083a436c4b0831911490d1e01284cb081e11340138275068e259c982847911ae40cc26b84d9097e25244d288f3132204d40bc834909ca12bc29585190a4e1484205841d12ee22cc0f580d70f263f049c68932868f1054012c4cb081e009c1a58025068e0d341a484ad09ca113413a84af12ce4c1423c88d72066135c25f8949134a264432b872b0d4e210442b84111fe618dc171869e88230c3479a434d89960d2c0128347082e101c45989770982132c21680d7095a14ac28c85270a4244844994349866211421a3c4cb081e009c13a84af068e0d24238834d076e105c037846f03e6412441a877701e2035c06a889b09310d36399847108ea13942269305119240cc26b84d9097e250c4b688e912ca0cbc32b914103da1a9c417805908a620f21a5c4cb081e13940138275133a11cc23a8471134e23644b484d709b212fc81989ab11ee26544a58179065e04d40f68417080e450445b897b063341344174025899615d4208889b0e12216c42b83e70cb2132c49f802704ea14ac28c80250a4e1484499823d06964cc41a689a506324b8c18a8956869b0c8483488f327e2255a1a5c4af06960d3418684d7134a170489f86d11322429c4ab4709895a17fc32cc72b0983135c4d244ad8bae17644bb90a5127d10462ba840f004e09d4257841108de07cc824882f249217644d98471095a126485284d911d512b623884af249e)) (q (ReplayFast.packedGroup 6 0x209442382930fd630fc45f8c3a84ff441c4538009010a0b4c25784ed09d613bc46a87110886048c5fb810d00360e0c461803b0a720d443ef87e9052628543f58f610f0230ec5a5812b00b6086491888491f4e066c0cf80dd04fd23568838085095e110c46a8bf70732285246acbb709da13bc6478c85073e13545c14711904a212c3f391af095e110c1498710919314dc8014085810a0ccc464861691970a8463448c9895e0d6c27684eb14da48f422148c589622912461c29318710216199835b114e1a54257854919ca1c8c0f1844317ee0b4427684eb02460084392871f03ca1c640ec81df0dea0c1c2e78a3104d60b940b5808504e522fe2278fa682a313a4275889302a212cc2588a648f6f09ac139479389d613b43c9923d0f6e2faa45ecb8d091e2e2a45dc3d30fa1229e45588a6916b13b42758c3d247a32d2458c66f1f7d22b627684eb189248f466848ab97ee1e4a453c4af0889228e2bc8a4a913f0414139489d82aa055c5bd489596623082448c0d70bae42aa42acc3f089e30ea421c8350eee256a3eac7d51086496c9404843849e21523eacbc91776091c2478ba28fa332e42478cc88f7b006404547bb85c6465a3dcc1f105b6122a3dbc2a519a51e4e3c98bfd052a2f523c9c2a50526312a3c5c04f00a230323a5cae70c762b92388cbf718711ab626b86452039198e39690be8b871d04469874a8a5336ec1228e828a47172c2e8893a89eb010488244ad8362024224bc663028211a212cc2590e0a431a228c0b722a10bbe843832a84fb366c14a8d8484ab0a946ea41bf8cbe1a720bfc17908a10056294840b0029030616b80c082fb07d4013908682f71ccc2ff402d885e11a200ac8bd0029007609781310b0500560bd802d003a42a413882ad002a24c44aa88f1016e1e4c19281eb219e263c4d1877302f212b4038cfc127190056011801d002a03340bd802d0b8623840f98743055a01c40be80b7219e1dc43b9877710063f0441a914102fe253c4ae895321ca1acc1dc81bf095e12942e78279087a0fba0dfc6b304e20c3424b817523a505fe1388793064a26620bec9290f2624ba038c271061a05e40be8929064a01c449b417d83e609c418682ad016e1e2c867417b805a00748548271061a225445888a30f2622b40bc8325117601c63968819054a40aa016c02d003a42a4138830d055a225445388b1113a07b40bb822b26c243841dc87bb0f6e20dc3ed8fcd0fa242b486386fb0d4a1ab427e84ff115a12bc22b84a5085e22aa016c01d21520ab40168975126223c411581eb016e438485890ce805b007448788fd055a08ac88080b711c100761388329124a09c419185c321520ab418683310416081c0df801d12ea224449889550bb608ac87087b70fa24b1c13b894720c6230c462898311aa01c44cf401d84e20c8c0cb89070e5a07cc15680d504e20c3400e85230d5205ec496822b082a0e144af84f512de11c427f8833105e20d440b87b50f9e1ddc12c825505de4b1c07780f10e1607140bf817d005a013c13e845c89eb1cb4105820720c625140e0910b12fa1444465417b855a05ec3dd88bf21c105ee15685db0d521cb40f984e101aa0cc441b87790fb613d48c390fb11164394856802d00a20e540bd871108aa210c3de88b48e233e9c1b9855b237d05ee1a1809704e20c3415687f50fde1dbc00687fd017e05ec8e487d5218d06fe138830d055a0cc41058207114e22c444e88a309ce176c39686a9045643843dd87b70f7220dc3ed87d10e2242b496390c704ee06fc44f84ff20c6232245ad0e5215a438482b8395239220043fd87670fda476c23a8fa68b8742a445a897111ea0ab44bc85db09ce266c13883310b8626a43968323126a2564354822b21c21eec3dc88370fb61c448c384f5215a193422a899306c645944c34971916a42a44cd897912e226a413882ad064a24d44ac80b722cd25c68a980b7126925b647d816a92d7151c2e9496980d62e424b3c58b0b0e14ba4b2c4b52231258e1ad86b30c8a1cd413c883908823dfc2e584350a5d20fe0c3883e92c3084c807856726bd1f4e98e9136855f1f4c3e382ae87bf07e439d832907bd255e26b86f692a312c455f494d80c61fc24a5c17903da126a331c467182e198c1434583a44e08622c0c5830a061602017c02f240115a62b493748c7b3dcc9184017802e18f22c4c0170b11252600b93d68d6f005c35b4943802e4f120c6c01703191a8e00b86a29283005c87a493f802e4e0a49ec01726c524ee00b938a9273005c8574933802e36ba061c0170185246600b8a66922f005c8d24915802e456a489c0172001223600b888c921b005c81c4905802e4092433c01710cd240e00b8fce8d5f005c3574901802e3d5a47dc0171ea91f1600b8f588053005c014452f802e14ba3c6c313226d0ba63e587c50f1a1f440d4824505d11276318849d086d23e600b8f7d0b664f5a47bc247049e35b2479ce37048a35ca477c66f23f122ce18b88b282871d040a148ed83e22c2a13cc6b31a6d04ce0998278817711c405d48eb8d66474a474c65b26f5239e051914481c3005c12982ad01c11436286844a91cb1ca4957478f896a1e3a46fc2d724d123760f692ba882311c420846d38e5a1b4a46dc5d722f5235e190901484ff0cbc13f483d85b649ba2e1c32904e1146e29e85c284e3) (ReplayFast.packedGroup 6 0x2493348a7801245b244ec009262d21e60048bc285170024145486f80124f52434c00916c9215600493028fab00249c74625801218923e8c00926ed1eb600490668f27002497b478b80124e5a3c0c00918251c9e00490e28e4b00243d647238012457a08cc00902311c7e0048fe084d300241344719801221a2388c009201d193e00488788c2f00247e5450b8012240a279c0091ef913be0048fae89db002439341e78012079a275c009271e4772274c93b0d390f76004896907090f6e00485af11f1079600482070daa1b7c2e5900f0a5d078e29b835683bf18ac90941d980c2424a0c8c51f0a2e164a0b8c55f0f2d05463ce874d23d902660bc902a810b145c2c8400980120ccc042402f849e4caa004c1d917a205440f281d9146600bc004809918e231f40b88c6907324cac1278247175a309402080ff09b202420b8c009087e02620a8c1d903ca002404c86170542064401f81e500120264373854d03b228cc29c817102a230d46388ba7073219bc88441d987ba078c0f280090132076421f84ef005e46ec0ef803b054231bc6368c69071a22fc2a291e683c7021401781d914da0f6c43741d983ca002404c843f09de00bc8dd808503be05445f78be317d62f545ef838d007e15141ab87df0fd622fc1ed8bce805f00bc5bf82a116e500be0ec802f17a231c2017c1d914660e7c0f2878b0012026421f8617005e1d9c3f48c21119507661ee808503ca1a540f184e909da07640b591a687bb31c41508bee83cb079464082a117f9079615181e487b7018491743538062013c03e41e5854a2f6a0efc0090132108421d8792810b02140ef8c65054a2f620efc08502a230cc004809903c613b439184ef0c56077c519935f04260b3c142828700360f6c37582f11846079428985510a9a0e246288c6118aa091c1a3c38f2655079638c87230d422e9a0efc08502a230cc00480990a92077c26b8ba683bf021427584ed02a230cc91e8c5717b2077c0f281e303b2316c0b681130012026438f871909de19bc21f8c51007a0f6c1a391bb18aa113c1c683530fbe3d9c3f5880d117e10ac601850f0a1625841b99099000e094c1ee9259076a47021eec2e705e208cc61143478a8a2dec44e839b236e1f944108f3323422f9a0a8c29102a1064621f8c6882a30a4c0428cc317b50216042829d09da13bc169872303c6054416790350012026421d863709d213ac14c819117de2fac5f1844f15a62b64568834709b2290a0c8c00901321bac1ed415182a24d7c004809908760b4c0f184ed03b213bc0b68191206a415414e8bef17d62f8c5b9844f07b9064614e8bce82a30b4c004809903c61c8c10982cf010a10ec14e828d0c2e2fbc5f58bd50c560a1c21f801b17be06442a2803f17c60e348f388be810b0a7414f8bfc8013021400481e503c61c6427484ed03b2077c39184f302a20d6c350816d1456316a0a8c00902a213ce042829d0c2d137e7b5880d14a91156123809a87b70f6c5ec829917b50f6e14e82a118990ef63058596832313b427783bc810b02145fb819107b60a745ea43db851a0642042c3db01090f760ad89fa87b712bc1ad8442877b15941c44191810a00241ad815197b212bc2218bf7052630ca042c00903ca078c0ec81df010a064462d8c5502da05441ca8b7b06c304248d641518e46002427684e903be07940f181d90322316c0b68a2b232e2f6425784eb02a206d41498361186506460c8800903c607640b683bd02ae056c82d8b72877b064425781df03b213a4391800909da078c0b68a2b232e13ac4f581b5053a0a345ea8361a47a425a0c8c29d17dd01561f1844a80130154109800906c24d7c2a4869503210d8625792e100110d2e2a5844a80130154257800914660d8402a84af06be409c34a83bc8013078c0ec834b02d6015410984af0e3213a427687230aea002434c844514562fdc66e829518850d2e02a8213095e07641a5935f077b22ac222434b86960d8622585490d2a409a1a5d05506c20d7c8f882e1204d064620a901e810b13b4277819080ab01545198085114e09fe34a8fbe80ab0214453910704fe10f402a83db07260e7c1a59279077a0f4c93b43bd87c60f9424783dd0c9e32b41de8bb287bb12bc0ef81d9036a078c275816b16de068c4f4434b89d213b4275847f08f22d141a58ca1091e0f4c64f43db99920f8c1f283d319b62efc65c83bd8b3a3fec7c391f480ab229c13f9107010a12bc0ec81df09d601541ed8125077a29721edc149087a12bc27484ed03b2077c45d8a2b0c8a05441dec3e503690d2e92f8a6f0fa2055445e4055810a09fc0f181d90696015492f816b13ed0d2e2758abe80ab229c042910704fe0154315835f04161c942ba87230ae614bc2cd8275087a00ec29c800902e212bc27481d903be137c27788bb077a0f6c5b38ca100b6115422b83d3116a124424983e307ca22b45dd87d5036a068c05e8111093e297c27981f30bea0d2a1edc48f068a229c042910704fe0154315835f04161c942ba87230ae614bc2cd843d007614e40b883bd089e108c64f879707b60f743cd87d504210ef62768abc80ab10f401d800909d213b42758055077a0a4c6218c3f0e22215461d8b2716523e9c25992630fe91c460f181d909d6497c537816b187a123c50c43bd887a1c4492f83bd14291c460048a151696))) (q (q (ReplayFast.packedGroup 6 0x174a682cf3b1e4e0e3c79848a39146292217bc2f71271340e68182a105223792681ce9b0526382265ac1d5036507962e881e4929712cc4a546a384e21a8a22ac53f08a92d6601c926c8d7718cc65a45e58e5e2d621e5c6bb07950f3e2f283ce81c7038c4b048f18e7623c22e1c2df0b8525361d3894c88670eb49e64141828210ca67fc4e5223d0166271805884930c541244111849e044267ec66b25051e4e2d2879291df23bc5464b0d86ce08745864cdd85420a8c6fe4cdb80223e4a66ad239247916de20e80150b6d1ef600887bc859b0b3410382c892734b6449c4cd39d92346c0288ee11d7e346c764853f07223e92668d32b1d7d332600b869c99872a945738ae503822aca5bbcb771c0a0a4c74b47298e5218ec340490d95ce0c7c52345cd8c9224122dbc9050b6d046622181190245041e2e68737121a1abc66a40f7820e03da593cb2709d91e4639b86f48ccb1994150879097a324ec5e886d509d932d617a8284994b23e47de4bbb83122eea650cca1194a32d45064c038d6a300a65cc6b309d932d66528479160932b638e86f497774fd40c38bba994b3284238847f141132865038afb08ea2bda498c9312522408a5bdc62b120923be2408a88818f23bc063916a926f2ffc49b4b338a3a149433684ee94cb15a45bd493787ee46341c04893912624dc53284b31665327e5638ac1096e28fa480c2451a1902be0ed80af1201323e6c482451cb5062e184818b12e60c12642d3530496090c6be4c8195b2281423a8ae6933700fc4cd4c7d9cce09146cb408d8086023263dc6670ae531c6322938098df09341238e72830315640c0920a98db091c1268e3498b7316c6874c69807e439a632c247049e35fa630c247049a34323b5d33104961daa4acc9591b45316e1218d3098af4cf473e4c5582aa27aa628ce3704863942626c8fb02d9312e2d9823a989316cc276495592aa3c4a621c24b1b3130fe126824f1b1130f61278ec2977f0bec5df4c3b958227dc23a8abc8fa31cf434c93890e361f4261cc1470cd6303660681e6986b418c9ca8c169867281416d8aec984b4d5c12782471ae9308e9f98ee0982704f43364c0d86024fd2601c7370de10b3617b82cc97fb07840eb816c97ef272403b8ac497df0bc4142852513c116de2db852e97d71e042c94be7815208fa35ec6bd0d72259a5f1c54717912f7e55986a915cd1a1e397868696b31cc43948b5892bf257c2764bdb8e421c5c34e4bd9a4320d9a5eac56527252cc627684ef16612f0e38d8bc29433286443c4bd192761a625e7c6e90a9a2f2645385d285f316cc17c4bc38b6e0bda5dfc1e70ec3045c4b946bf8d7e1d825ddc8a70d812ede020922d09e92ece2ac85571c852eb62a691d90ba52e8e3a088c2973b17442e582f6972318948a44b8d937a0b544d7438980120e2217cc2f904752e2e0f883f8970704bc8e14b7f8e821e2a5bdc009070d2dce47c822096df0bdc2764a5594aa37ea5b3c3e70e892d96388822696970b042764497837a125a598c6b90a5d2c9e66a86670a5d049e32982d7024d2c2e5ce807c960f054c68281571a8d2b4651a91e494df135c1f74a6d8ad20e12332c6651c2a340c1c88e1a8ccb19941ce838f19fd199667e83971c1d0bde33486650a5d0ab612982ad046a0bdc47d81e694cf06342554a5d84a60ab42f585e71292201a2d8c5b109d926264c488ec94ab0a4c7484a458d1a1a4c2764a338b5614ba50cc2f703cd285636e86e509d91196035846493d327a450a8f1d0cf23c4250ac6770cfa3c524d1c9a31dee0e4c77749a3871a0e6478047918f22268c77749e99d6e3acc33a8eb093af028c44d823893630284066491f8ade247a285c50b0ba5054e0ad81531c4d26b668b93251d6126ae39382c5114e14ba4d4c7350de1269e18e8ac6934b07740eb81b693473c041ce8d2693433adc1528dea8a1724ec285499f91f622724cec6df0c49266e29b916e9333059c0b28854932f059c4cac16503cd264e1528da8932325040f3498f820603d40f3498d8a7214fc6dc458fa4b20a1409f858e931723ec7cc4987a26225124c2c6b70949163e36882cf0ac6163a4c1ced90346364205dca8914fa2a045418a85017629ea4c0c53f0a8638c2005cf6b101a451c00584288f8b1f14234497f8b564b0a4bed3af090925ee410848489d3252427449798b3a4a324bbc9c5137e11c44e04975854a3c524b9c727050d25c64b88db1048a39ea4b8c247049e35ea4b7c60725d525861d983e106c204243098961083d25a635b84aa84830c04120496188323c842cb495f8d6e13aa4aec8830c0248f24acc24d12ab092c6db495385c6253e3a0869c81ef03dc0f3494785260a747464945960e2bfc57b847315f524de25b84b114b9063e0c78935831600a2071c54b07664f2c02183d3081a1014071808a88cb119488149318276079a12bc5d904ad0b6616c839725410f3e1e786bb279210121e5c42f079524be21784bf233124b6178888292530804487c13d02d9241e2a292a281c30384135490384ba02b247cc06900ca079a08fc11f0c6a482247ac5351ebd23c635a83250de5238605481e691ab198495b48cb83f2061c19181b290cf151c433922a9187197c35048bd875611b2004c00912d122ee004910489eb002427a4569801215a245ac00911f122b600493909157) (ReplayFast.packedGroup 6 0xb2c7be858f0d6a2b1a499cfa3180206fc499920f1fea3adc7d789ff135e3e1c500873d246e1e2c32f89f313f63b644d74f878c6e4e14418883510ae217c7c38f55863a3d5450d4faf8c8a3b2e3a08b930d422e3432f829d1d9524ce7d18c0112663af68378d00926706fc7d1801518021b4636889ff135e07cc34586910a9215d431f8645140a1cb427f88350eee217c2fd8a010b0a24cc48288b5114e427c13780b1219e27c22fdc5c10bf51b4668086d100ee2712680c29d1a011b462a480150c7e1b4448292ea8da3184c27986a50c8a18fc16a868b0d2215242c98bc90ace1b441868faf15d6272c3998ebc9f5f15242c985670d2215d431b93df1efa2a9c52482cb0cb2163a368c33d03aa1b447d4ce9f160d3e8e60081bf0c6e3cec9078ff51d6e3e8c4ff8f8711af107450088d713ca39ac191826d13ea41a44f84fa385aa3cc43228f9985aa10740f88b9304da3a7c5538d1d15213e56418932710ae3d5638288b69e7710742a486910d164bac2768f3b1ea93e4e5008f7d1f0f19145024f7d863a170445b8fd50bf53d562a4841d0b26159c0c88ea5126a0b2c17a858e9e771a2c348841d0a924bac2768e15126a09b417c8105213d30060df89df002a300461d89f70e82197c16a86a1153a15247aa4c019efa483c7fa8f3b1d6e27fc4d7847113f6191432f8a05246e0c745008f5d210627942588c0113f93df600a8f5f13fe26bc4f78645140a11c44fd868b0a920c7430985931402159484191651fb13d7e34586910a9211e423f82d515a62a947aac63f02821d3c1b3919f043a244c92c8b310b25277e20e8f5513be3d5c7a54f59879627f27abc54d1a1e19142e94f55987627dc16a826d0e9e2a724efd1a313be3d2e79d8f4793fe11c45d189fa9e7f1d043504f3b88fe3cce16a8f3197262a924efc41d0a921a4434592eb0b26159449a84ed04da0be44ef8395020a25c24efc1050e1d06fe0df89df1e4f44f43a84f21a0de2a34540841d259a165c76f49df837e277c783cf07141e44f46a48efd135e280c4ff81f305ae27cc7478a030b2e3c0650085791e013c1e507913d083a165c6a48f01083a16e41368159140615e45004f01853e3cfa0acc2db02b248345728a9b1a3b176499349df837e32e468e913d1a923bf44fb89af140627fc0f982d713e63a3c4ef457b816e15ea747c73104de102c3a789f113f210444fd49df837e32e468e8e8f227a352477e89f7061a165c4ef4efd85b62fda6a4c29f1a9134760df8d1d141f283c5624d1d837e10742cb8e8f227a0c344efcd1d1866277c80e93e10e7613b43598e97140627fc50089e513fa15e42598f3a9d2f0b6c9068ae514964fa456f4d1d8696280c50085c115a10d2e90685c125e506fe7478bdb0d3e3a5c1a581bf1a361a7c5ed90f91d1e3b8468e841d0e7a41bc3c58247049e39946c98bef27d934760528c9f8b261d043c041bf8d3e2f6c7478e970696327c68e81bf1875347687c93811a3a3bbe4ff8471037e27ea68ec47f138a2b9c03b8d231a3a1b1c6904c9f8696327a6d0c5650b25327e6d0841d21f24e047778c3b15822b1c56185c11dce12c464f8c01157d3bbe20e90f927023bbc50289ff140217042388ee713f612c425b89fd18022792777c47908fe06fc569434b8d3e2f6c7478e9706953af603b90b7049e351a1a5d0f927023af41a592f3053a43e45ed8eb70e821a743c5865f1dde3bc64fb82d515393bbe74f8b8d1d9627fc4fd89f31db31bfc767c40b13f13b2e16a807715562a94550872d0262262274bc60d1d2d3af65ed90f90e821a743c5865f18763af4763d17513fd3af623c82d515413ade3a0878b1d4b27bc16a8a7c9d432f6c34f841d1d2e10745ed90f925e61d043c58e9f9d360b548bf4e9b954e17045554e979a1e151c2e985930ac628521a5c69f083a43e43a087810696164a747ce8f1d363a5a747ce8f1d3743e45ed8f470e821e2c4864e97a27a39f2747d13d24c93a2e3a189b89cfb3e547584e7b9baa0a22735c7411371396e6c4824f1d6924d61018741067924360de84448f1f184c34f4307921a1e3a11ac305060e08d449a4e139cb6384a731c2931d29396e1498ea09b73092c6dc4d779b6a093c79e4d0ba6663c6a4acc5251a1525564aa824f12b11dae6bb876a9cb3147480888ae8a17151c2c3850a9c870a8c1488ea4996b076c65a4e37836206bc0f34bc38e422f0a71ac513207d387e54e92c11589386e36b878096d71cfc5b54d4b8d6a1e023c7c9ff15c62b9c5238adb0e5607a43c74d419ab62522507c2db13ed28266a092748907352c241929d141d120e23b8483141138666fc82931d1d38562a688a70daa174a708c4750da62792707c3e70895377e9878dd58236045c0f34dcd85aa2aa26e5c88b10ca45f265cca8d05b627ba2d8c73b197116b62d685b09b673ee439d86d50f0136be35a873b09d936868d18a809afb21b442b88e49af7209429c92169af31e2c5b24bd191d2244c5e84d6d93f627d497c89f29ab716cc2d78a44837f1d040df478f824a1e3a6a5caf7140e11ec57f4d419a823b041c68eca9a830e4c1cc8eb8930b00fc4c24d398e6a1bca69bcdb30342388a697cad515962b8c2088a989a4f19a484c4d0f8a3a14542c94985806e00ec6ad40858a3e021221ac43513092f4639a8bd09a1b176499a4d0b8a2e)) (q (ReplayFast.packedGroup 6 0x1f4c0aa8d1085970f2c54342498cc2080c49a826d0491095e69182a519f1092684992e511f218ac94842178b1614b48cf874f06ce2f647c18b0d24b2179c35e84f2837f172c35641599ea24a1c9bc40bd8752305a03ac075037e01d405e8a8913de2a0423f81591d4a1d045c986610d3a3cec75e4159950227bc23f8d1b014a41bc03b841d02b243e464f869e82b3346c54081591dbe0e7421f8ebe82b3029497585930d161a4421f84f30aca3854669407582b244f403a8217141e3524124841d1dfa280c4ff89af05ae07cc74789f28493056410b8a0f227a01d42cb82491e02280a124c21702b244f403a80bd24ca0c34783834b18664f842628e96842f0564793807582b244f405e821700ea0294499859719c2411c2ca86111c35085e89e84af141e2b144fb8ac10e6207c447384fb157a20cc46f821682b30b2c34f857517b643e412b8159017a12bc2349265053a0c3427788c113fe1d04276878b0c9a197c4f989fb026a092420e8589135e07cc37f84f913f220cc4178831102e1f3c7e0845f08ba0d8c21083cf13fa44dc284858593ea157632c89e4849327cc50092a526523a7c192832913ea279413b824889df0b2c0ac80bd095e095c2348d490d3e49942ba8bdb21f20b5403b87410f162e3420e8ea104da2a9c1948a91147617649278aa488d32f6c87c8eef08fe0b545bf8aa48597056412b82cb017a12bc7a5846913fe1d045c986a113e6197c4fd84ef140210744d781f309f220cc40b90a306c610fc08744ef8c6e3e1c4d788d7126a1bac502446988d2107476586e70dd60fa44aa446985aa3cc45c98aa708d226f43998ecb216e1b9c37584c181622552234c2d51e6224d43758f988597095c0ac82cb1e76005436842cb8a9202f44ef80151ebe27fc23889fb08764f6c2b28f6284af05643a08ef11726198434e825702b202f431b8549121227dc56082d503e22a74165858512a21b5c2c742578e82095c3c2869c84af056405e8c3b13ee0b5410bd289153905660ac821704ae24cc34f425782b2095a10bc159014a19bc484890b13ee2b0410781f10e82095c34f920f1dbe085c5c986a1104a156454e893b108e166c58c425792de1d420acc15908d243e45ed84c113fe11c412b89fa898311fc23c825715a511a60ac80bd134e3d1c23f847915a6050431f8645087e10ec32f8ae71f0648dc1438ae31c3217041f383991d85095e32f874109d9056661d865f129e30ec32f84ef1e7d02f605e8159037f031c65c8f211a3505660df80bd0f9611a489e807580ea09bc0ac8a0313fe0b5c4f9874f13f610744d781f30e6227c42088ece82b3107477e8d0080eb18dc03a8159140627fc50082d70af24df44f9893d135d056631b82db241a3734572866b233e305c5ec836703e2487c92c92a7106220d442b885f1eaa36bc619407580ea280c4ff8a0113f615e49be84c1135e09b44f8407585b64834572892315ae07c43998131254e20bc41888350f6a215c42f8f5518661cec9f08a4b063604944c480751dfa080c19e826d064a2a6c0ac8ab70bb214fc2dd822b04ae17fc443855d072e43fa3e5c4690f9602f40df913d12672dec63e4469817a283c0df80bd227a11a476e48e793ee07c45628731014a18dc889927f128e4f845d34469958a029431b8469157a2b0456288e7153a467c60b910f17b20d9c9e18abf174e496425990ed147d239e4fb883d158111a64fb87b91581119e7c18f5108ce11a42b792868f9702f47df476591ce3b8205ec0bd150202f4499866f037e25dc9078ff50eca17c420e873d246e00543c587cb014a3b7c49d890b13ee2a7429c85810b364ad442382170ab22c663cb827b1d1a22b46fa865924fd1f2e91b87858cbe30ea3b2c977017a24cc33781bf17aa346c76f89f715822b0c0f8807b0e82085e7228ff5241e1a843c5865f153a2af458c91851af21f2c00d8785261e251c0af407b806220940278559108e212c7b08765042e126403d4bd592ee02f45d18c3a92ef02f449981bf09df184c2a485930ace4bac4b786911eae30ec5618bd5233e1d843228ac70b82295205ec93312ee02f42778d1b1dbe41bc1ce8031196203a475f87a307a60f943b68ed1242a364a277cba3194102f64bb8933037e1a4434580bd083a161400a906f1a3632844a4814109de4964688829319f102f60df868b0d2215244bb89330b2615942b38a8913de2a2c399847f1a3639147648781006201dc1c88e151d7e3b841f2853f1b2608443cd80bd1ec2466c10c4977926606fc4d38c01083a48dc32f897716f7346c76f839d0c1e3afc77083e527e525de4bb8b7b00ee3b1a600c1bf1266269c6008c7d9a363b7c1ce8ebf07ca364c125824f048a3ac47708b751cc930060df8933134e191c3228b7b073e0e6c76083e518fa365c527933696f7347c1cc8d1907ca33bc12783e31a41269e4d3896f8d161a442a4896f09e6239c770860d1c29239e1278247049a364c73288e71d61269e309854925d6164c27985650d161a442ba86370d4a269c23c847f15a619148b283070cb23f8a4d3c6371f2524f6136874e926706fc31b8c011f46005449989bf150227dc56081f305aa2a745c98549059616144a8893d0b1f2b1c4d3858e92a315242798b7b0285163e35286b712a244ba165c5490aea18dc97581910b262b0c27985670d4a) (ReplayFast.packedGroup 6 0x285c4fc410386b6105c1db89c9080e0d8c50b8acc817b040c05e8025234e01d40f4825704264f8432086490566279418d88c106b6105c1db89af06f241f429784b31eb10ace0128257017a469c03a848114960c6c09289210e660d6c1db8379013214bc1e58ade842700940f4825702062eb41098a03140a27cc18e85c103823ad44fa832325722792109c481056507a608180bd004a01d44ff8ae304264f8452381e906b6105c1db89c5080e0d8c05b8ac90597285c06b90d084272b8c31b91a715ce330c5d6831d0b823ad4191892f060d040e05e8025234e01d410982570e66040c39d93e10596120446089f313ca194c18d89e9064a27d41748a3504f227f4259918109ae17cc77242e9804a469c03a86ed0dba172c1ad84170ba211041398431164d0b2e8d38a0314960c6c092873306b649cc04c8ade8207095c165810314060ace1598aec859716e41ad841724e60f9c22081bd1e920b2c2408a0513fa4f8c4d742cb94062bb493e8ade84272b944ff8aa504264f84523831b024a07a44f48325156609dc0bb82e92531084e572874b15ce330c18e892f13d20c8c18340bd804a469c03a8213017a092215bcae505b627fa124c24914060b5c4f9424985b63732109c075004a084c8d3873b04923eec3c090190db2234a124c2490425095e87e8ae88493135c970421398ea4104109810315d22bb42e082179dda0a946fd410389022804502863b0205084e571874b15ce040e2e08eec804b01d41c5866f004a483c7fa810304263adc76f8d1b1962128c3ce8ec90e9a209410b8e44842701d420a8212842f2e4c7a84213804a1a7c32282130206009434f863700ea1d045c988c30d423a7c326821704922804502831d11ae2e349c281f31f2909260f882d5154e2a841ad8131076e0d8c87f42179e6627fa109c103004a1a7c03a8645014a483c3a08b9311861a8432e80f51dc20934123824f1d6239946c98bef0ff1040e012810317464712081c1030283105403a4103804a1a7c32281030c8e1a7c32286370e822e4c46186a11d3e4d440a08c8113f6193449d89ff140227cc18e872b09ca04d41978e110cb227d4354827720d2166445b89f10bae21f443b89f90f8e1f3c07282b705d6084c11488ae8207009434f8647004a1a7c31b920f00ea1d045c988c30d42320432e80f5020627fc50089f313f617047088659115a27d413b8e90820701d4012920f0e82230c350865d01ea3204081847505662b52081c075004a483c3a088c30d42197407a8c8105662b8a07aca4f082e0d6c1db8fff080e40d403387b6818725742204025842e009416580750696191403a82cb004a085c1a586370e8216342ba82570d16162c2c6874117923ea496c80c3053a0f3a061c68b25b2162c2c687411792161c38e81430c56259c48985af213e09cc07a8103126a092406187f6879f161c45a8b07048e373a1a5c7410b1a162c2ba90f917b649943c5834b064a22b4146829f1d4d0d2e9328e9f25e6174c2d4834b13fe28045029329095e12c493d89fc86970b545528aa711b6101c54f4217804a0b2c03a85870b1a162c3a087510d16085c5e488a70dd209c400b42178eca3b84279824f048e364c73281bf8146056613092fa804b1d0403a858b004a191434e865f26a206fc49d40258e82009416580750b1a162c2ba81590c6e1a2c5e4821704af27fc5008a050b823df436986a90b09085e2c6834b08ea3ea410b8ad504ae32021a5c58d15c62b9c12bc5c1160d05663a090f917b61a743c5865f26a2320449d831d028227fc50085fb10c6216c41b8857228245644f28c9913f9050616a8aa508ea2a82012c2570c8a01d42c6802514020d2c12b86910d160b2c2c3858b0aea19bc1c58a05179217046908141089a085c0ac8e4906a61d8c41084888283170431b89fb1efa3844354865913e9009612b8645069611d412b86910d160b2c03a85870b1a162c5e48025123a2b5431f89490282085c1ed82871fee091c52a402584ae1a2c03a858b0b1a1a445e486370596161c1e7821705662494555863f12920f6c612802502aa11742798913113d117649285870b161af435b8ab915c20c3c3e943cf8d161a445e482b319010d2e12b864500ea163457189ff04ae1a4434582cb0b162f2457382b38b8234840aa8dfa84af0b2c03a858d0b1615d487c8bdb0e821a743c5865f26a224ec12b89ff14020acc0df8a04856717ec42e88630f8e20dc6b691410ab9095e03a858b0e821a7432f9351127606fc5ed90f90e821e2c12b8155029e01d434e865f0c9a0b2c2c6857519020d2c23a8ad5154217ec42e88630f8e20dc159914104ee290c32c8aae86971d0434e865f190201d42c5864d21f22f6c3c582cb0b1a15d45718aa515a61cac2e0832f09ca17ec42e87c705664be413a8ab3080e2b242eb8f6f0d4e2b6c35f8a4f1bf50b2e03a8a8913de07c41658ea50e82198434e834b0c8a1d04330869d0c6e163454588fd0b1615d454783cf09e6050c315891314f6105c53589ba879f23f42c3858b0d4a1af435b8a7f150e0c4c96f434b842e4712165c07505960e2c995835b1d7d0b2e54489ef00ea163454588fd0b0e162c2ba91c50cbe465c0a08a8f017a29f43a0869d09d218dc987841713760d2c27985d5249212c4165434b91fa161c2c586bd0d6e29fc543831304ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2425a8a508bff17fc53b8a79096229d24a8c70925b9253e18f831b151d250e1888a7e927b1c24478873b10d124de0ac84ec8bff17fc25b84b316ad10de0fc81b70306062421b49358496323a499c5ab25c643221c4cfed076e432c1c449258b564324964849925c50a1614382850236402a133c2672591248e47e8cdd13412476040802891fb0a7414c829f1c1923be6ea828291cf4fbc4ba8e0491c301843f848df948e292c2398a428ad73d4437c856a91b7268c77f8ef291af004c94b411d823a00a2464c5591191234e6ff82a51df5234603183ab17f5231683189369187250c89848c185c6165a319c2830c660c222ffc5ff16b5210e5768ae5096e292a27bc84309ed22d6100816a913f07740eb81b28f830aec15e87c127ea079a443cb3d063e298a2b5c3f7044215ac0328404900f06f4221474b8e961122402ca0513fa12c44ff45e58bca1cb43998b5c8e131c5c38447f999aa220a145cdd50515149e38a852686fb0df463d47f78bb2175c54a47d38a8e368236dc2a10546385a318c6db0c624ac224fc559093d1e063c08fc88f973a5414a8efa8f83079c17f8e7a8f6f4cac77a479d969e2baa37fc7150dfd129e0c484a68f0b0f5c00f477b850e04dc0b547658ec205aa055c11d01551d8e7b982188ebb1d743b287628ebb0a843ae476585264cac74a4763a65637fa3aec2910ea34cac6ec474f888e1d2e0de89268dff1c6c3908b268ddb0ba47a886f88cff201c4b9892688a307cc22845098a122a02201c73123221cc433f43dd88060f72053c0a711c11b4e06580c511f51b4655282d513fd1af60db83e903651ab66308c5a8a37146c1ac463d8c7a0dc2326cc4913c102be0f080ae8c9715cc598451b9f1a146a2ffc4b516a517ee99d8ec28b2b12dc462458f8c821924297458992b643ec06a8a948b0b0e749954583958a27dc23d8abc8133305c04c455d87c21d12296c43f0e8914264df80b7147d13ee56185c1158d0096854802489df1c4465244a9a66e365a1bcd39506f112666ea828689130e7c69a4475873a00ba236c1ff0e860cf2234c59f0221119e54682d714f900960b7802488bb0cdc17c84ec88632b1416b8a9c846f08dc13543f98bda1be4072937087b7101c54143cf8f0214ba1bcd19f07022ffc2b682ce86cf013c29b839d0eba094c902827285d317b4174434b883a49142058384860f315c12682471cdd0ba6072826a859b097461742b789da15a4336421387ca084a159c5370a7a3baa153c3d90c01095e2a4859084270fa4225420f987e310c72d41e9943a170451041538b822ce20a0c7e50cea25ea081c35b145503d626b844a817b401c4634099a50e11b203dd17d1eda285a03ac5c10e562592012c14100f627bc03d8a8b0132009403d8cb900ea0e2c05e8d1b1dbe32c45468a890f361fac07a91b31d920e8c66840f58e5e04c48ce82a50f7102f6012807b11dd0266012807b197201d41c58098814b101c58140998aea2a3454481f109020294862901f0aca3914764883d23a2160a03dc02500f6491c012807b056e092405e8099140603d49f089e50636040c0f4829d02a507a639d874f0cd6467c1b38bd924b21ad413284ec82a7279450189fb1c0a0c94375828d13ea37840d588d113f9040e14e829f1c5103d661985c10c7603d45d6829d1c4d03d614e8e28813301ec1468075004a02f415b80f502a60b6c9f08a4b024a0c6c39d82491bc20264101833d064a1bac4688e2309662b7a04cc649124207c439989c9254e026424c882f15be2a6c40186b3122e040c3ab8b6e82a74f8414f82db14960c6c78a832509ae0d6c2208883051a3a9a07ac2b703e20b6c61985c101ea054c6a340f598ea040c40192d080f702f401280750426029468d838b041e01ec500835b1d7e01fc8d093851c8a20bc80f880303d101ee03d80f515d21cc412b93e11492073c18d923f09662b74887912b15a9095e57481f1014a2bac18e92d70c760fe45248ee3095e12c432584a915b903d603d80a501ea1cec12b866b0e9e467c60b826516c613b212bd3e104ae1d4431b8df5024a1ee452142578e662b5c5258131024a467207ac7510e6602948ec8ba7059a251c096919c80f701ec574883d154d01ee68d838b01ea01ec3a887f90c560a146fa832505423ac203dc73303e2029412b8edf00f60acc31d8295054a2aac5c1929880f72bb403d85c11c8a3b842338bad037a4fb207ac73303e203d49f082a70ea218dc17482a1128e26b4175c32523790ba68898f7b15410a9e3998aa92336292a07ac73303e2029407a82a705673b8c5d68ba71dc2251c7bd8e9a854f18ec14a82a51556419456c4257814a164463a90410eca39f419b878081eb029457685c11dc231d49b592dd01e9084e4ff821327c2291c0928df484272b8c3a58ae71dc617045d68ee0817b009403a91a7017a092415b93450e9e305c887825706c609b41538a0313f226bc33e8ca6817b00948d38075017a4d143a78c17221e0d8c8d3836704ea09b410982570e660a9c4fc89fd135e175c0f980d7180e12c42598a0527c22792153c73303e212045668adf1392175c06b8c07096212cc57693e11495084e57289ff15c62b242eb872f138a4ad450b80d7100a202c40187c10ef6216444580ef22fa17fc0aa82510cea0a9a0f4c35b082e0edc4d7840706c6) (ReplayFast.packedGroup 6 0x7f400a81b703763fb405081830082247231fc63f03ea0b840fe801502da05bc907869f1fea020c47d82730e821a84327865d01be252231fc1fd002a07d432d869502da05bc04188fb0b0e0b84943858b04e618fc489465b98f631f42c3858b03ea0b8482a899503fa00540fa8083189a254c32d891304e526560fe8015010602044a081f5132931f61718bfc98f70b8c0b7431983fa0054369831898eb07f400a86d298cb0ec43f84c5b929e25c41c7857c9433076c50c4c5786660092624c20306791f0639387c09887310c127824d1ae1310e728824b1ae530fe93889229787496449149138a5e244c06f42238e361c5438882228bdf1d0416f85ee8e7311b413940699fea483c6bc406584ba03cc0328069066a2862241c9450e72120a057c0af17860b3a61ec2d300492eb62a6922b25ba29145d6408980c60e9c0444c3b8d962a3a1d6c109075a4da208ec0610ebd033603082070082296407f816502ce2534066811d03cd054629c8cb1072e0542619c539072e01443d34b7386722dca617c92706663a4c14e8de8980f3d9c3cd8ffa929b266466d40e3929a038a600c333124d0f760d883dd1c6d2fee020922d0f7a03f43d64a77964e29da469d19f07ee39e21e7c6e10dae18941e746db8db6234a5f3c04f0f4d2f8e35a929297b31d8437c44a189423e7258ac037239e2d4a583c33903cd2a7e0f580b720a524ce2eb85d91629069e0d38a38924b249431689328a9f15342a78e0e933b07740c38a9e8f831f0424c460383762c1c51c45c98e6e152436a85c90c0626741e741b383b607e419981b309eb03fc27a473f8e7e41725eac06f00492f462ec9234838b1cb433181c52175073641a81cb20ed058e8b08163038b072c0e281cd22990d9606b888b06ca1dc2102c20523112c46398872d162106e626c81b88b5f16bc39992b28b5f2b8c3978ae4848321e418082410b5e44ca5e4cc3d1b1524de8a289368463167c118496b8f2625aa3d9c0390f6643625d1c33327c12e2e6a982471ad12e0e39a85230b9633225bfca711d7d2dee38b8cac96c711bc6fe486f96c6291c5738ad3085e21ba5b1cb63096e12cc56c842f15c12d8e5218a4d085e16525aecf5b01d92d6e047802496af13b415e88ac96a700dc10847a780621e9a5a7c52f1a9627825a6c4d711e12d2e1d782348117004c00d808a81cf01740734b3f87362cfa5a2c1eb1121169e22585a7088d2cfe1c68d4284470b041114b3987c608d2480cced04962402596cf5116e6076c9bc4b19a00e0fba587cf2d1e7a0e6c6a648c587ee2312586c80d085116ce2d9823c9327264c6ac4b07960e45e469b4b079c0a368c0d18f0e95a31c2c69f46b991de12640c386b913e60c22557c2b9093125a665a8879196a1c8a316c2bb0c5923ae83181470c5b0bec0f3456d91d64dac4b4446188c215b4316866c8de31c5c38e86f08e071c0c3404aa18592349c8184a9f97ce09aa54ac0a91ab608fa548d2c9223a21e253cc53f21123fea53bc569070d25964b28a4a8d0f4084343424181524fd42d9824094eb228c51f4a6b9f2230aa4f9c79513ae149424c41738a8a05ca4a1c9f3128628e2533c8f12191294e13886af1a7128861328b4a85f702a417d92231cf524c66ea8a208c5f0b74811909b0e2a18bc498833c94a30bec4774a3d8c8a255a51dca81063628fa519c933149d288624c92e712e507f60848025021207f24d4c8a113511d86846826b05d24c1a0fec1fd02d604ec199841b081a105c865841d05c609b419d8761143b48cc5bb47138e361c4c70a49fb9dca37e40d18d9691d323a4560466789aa45c43338ff0934f34546a746338c661dea4aeca8d259a2a024a7cc651d011d863bd92e70ec1224e449879d10de228a355ca5312b917fe44985ff165a11dc5a686ab168923a655f84b3147d237e2598adc914b2a3c25b8a8890df12d425b8ada8fab253c51c47cb848e360a156c25f05591a5e39684fe8d272a1c54484b1151d1a3e1238e6c892f305c24b46698a6e0d42090ce430f95033600a80290242033211ac235002a1a4c34786970faa24fc34b86950cd11f562c68be28d2725bc3ea823511d21b5434686930a9a00544538a4517a2241413947d5846a25bc34686930a9a10545e4466987ce0ccc379458f929e0c7452642b78faa0ada11ac60f06660ce419d8a1d12de27ec37387450b1e0b7436a86e70a9a08d43208a20846b183c139838b002a40bc2b483eb07ae0edc0dd88070102020c53382350232097c3ae8c85114a27cc46f80b7134e35622c7ca1d12de1b5430782730676005417286690b96163a334c66910dd288600a85cb0a5d28763078959229225ba4feca7f151e29f40e08a8c93f736cc63a49f386360c3c51e49e989c213942738b3e92db02044b649df802e24ec43749ab8cfa171235bc4ed0ae61ada275d2390606077427544e992761a842c384e8934f269c0d189aa935b269c70349ab8526361a4d3c2931d3104864a0812091231cac448463185b62e2a2f4c6ff25a5179619190de86fb17a41be45a78b4e18c211bc4f10bc9037e06f823693470c948ae42678b5e099a4d0c2091465236646c801486d30d141b44987930e031a4c4c47f13110b6639882d892f7082c4d54963898a258a4bbc32f19fd25d61698ad092df0f9c970496595be12cc572495d961e)) (q (ReplayFast.packedGroup 6 0x97417c8335066e2204277481b803a09ca3fcc7f90496093c78f47f99b7609346d447f7949202dc54547038e061b321a1c343012e49aa3d3c53722110e5e1cb87a28f3b1b5c3708710892f125c3fc470f849a090c6e8420384064cfa347c35b083d193e3ce8ac6882f08dc27e43a7882e08d21cbc039072d0d0603183a71f2d05c61a08170872f1f9c1ac4331809e311a16cc89f12d1080e126868e83d319144d4415389ae0daa00ec417003903ee976845c803b0424012815304da080c00e8741083a103407d82df126230020a9c26d040600743a0841d081a03ec16f89310666041408481fd01d21a540f48bad05b2054c3d38b7708fe106c544415383fa054c3b589690662106c1cb85c115ce11fc502439783fa10744f643319a06163c1cf8d3085b32a0427d8ac70ed60c744b4927f1c1507a6322801c82a725540858c84803b106c136841d02a62a640a9841d15d2054c20e8ae303d249444178803106621b43c181f10e62054c00e840d04da10745658d2f215a0d8c16c8c17154d07a60a981fd083a28020a9c01d02a615e4397840d04da07f43fb881b10ba218c40b886d0fb607a456489ff152e4aa495090ad15a62a941b18c1683d309b420687f7103621643da81fd01d24c6c0f893550f4e27c44fc8979265e27d20a9c01d081a0414084826d03fa1074499913d140616bc5728acd151a2a6c0f888ed1a3a48d441785b90f6a200c87090ad04520e5c387401d84da00740fe80c7130100760a9840d04da07f45608ac509c22aec54989f7066203740f89251105e1ed4401905721c242b4114822b003a2ab43ad832502ea402a0a9c41d11ca07a457d8153166907a620e88e50c9e07a4136848109f62602472c40d020a09b40fe841d11ca2cec5898b37143e2cf457f893320d207c458d85fd095e12dc2f28a6291cb07f489e8ac704da25fc0fe8a0f1356265442e885b10da215c47249ab883a2b0a4cac8751525239618e88e4930307f420e8afb140e2bf4577895d03e22f424bfc1fd083a2bec5038afd1a1a2bba4bcc1051195254e19d80249293031c32f8ca08e071bec381492b8c722d6449591d6924b010c4a449138aae0e4c2bf48fd8a5e1abc45386f491f7006c00983ab1f2d230615c930e8047008c48944b58a7e12d2440c1dd143118be0728bd88a3f07fc31744358a3e10d2432c5b31101179e0848c6482a30eac0a84089808602221b5c3251925037e2f380de82171074085436986d60da2285c58d0a1510d628b84348f4f27bc0fe89ba8ec71d8c1b8446f861e42821bcc379182d0f16053823c839b07348b0436794e2384a085c26d0216153c527410b8216135c533410b84da16ac81d836716ea15345278a330c56042c492436796ea153452786df1891069e2e886af164d02a681d9155059a02a415f8b0682f703c4432817a8323191c2c5869e80db13644d24065832201b471889531c2e01943d341919c52254c70b839b07320f12032ce2900da38c44a98e1700ca0644683839b26560934237802480cb38bc71483671bfa19f44a98e170732069c0368e310b8a4cac2ac80651b850d9e4a98e171c520e64199806d1c623834126897e834f254c01f8e1682a30fec8b8406d80da042468381a702a238ba0d3c06d021223ec683406d80da341c1f58d6b02a238bc0d38dfd169623020d3c06d187905461f58d6b12a6385c1ce836702a24cac12288fd051a374c4bc8c2e80db254c70b803f032238bc1f58d6b130238740368dc30ab20f9c0d383331bfa26ac71441a79c5635ac70681bb0496069a4c0c9531c2e0644717838f12fe09141258dd31c1a46bc3ef87e11ec21d341998dfd032238bc4a98e1723620a3416b8c2f04322e7c6e1497f92a64cac70b497984ba25fa4a9c3d31c420f8471583e31c620f946b58981096b025c7fd89790b3a093c58a84b514f1089662f880082a314e41b382251c3a0e5c0a8824b16c51e9e0178d6a8947093c538415180a200c43d382111f4a128c0a881ef0f361cbc889939a80cb091c1268dd300ca38324a4c0611f2d0f1668381911c5d08969e18dd307ee094c0368d07044a38bc1228cb10f363d9c43083d71c4101b61128e2f00da15c41e290991f2e097411380411ba635ac122860f17262572112c1910c1a219c7ba82250c2e00921e2c3c50762385a425c26f05ba46aa1e2c38b078a4dbc42543c5832238bc1a78109078a38c411a8dfd1c5219f48d88948878b0d3c4a9824f1ad6093470682471ba601946e183330789254e1c5932a92930eac70e40e38212038a0c8c1090322038c70b450da78e20020c8c61322c60ed40c88109235a022c1a789490a2214324a4c61322c604248d683b5257a254a44ac3d50df10f167148dfd1c2e00fc08483eb1c620d643f089230e9a2fec7f783b51c5d0d9e1b383c51ad616141f28e16878b0d9c0188b610f363dac29c88951c620f1423a8e16878b0f4c710859d012e2c5453c83c507c212d4715489586ce00c45b087a30fce30841f18e1686cf370c44a8d6b049e38c430783e306ce385a44acdc3112a0fac7184895849a0f9470b889516c524761468c2e91f70f8c03780250c1603d44b548c185a6182c4608b63049641ba3b0d08d05d2460c3b0465b80724432327cb3d1676170457f41e983fa10740f48a06863307d418c816c8c7f0b8c31f418383ea) (ReplayFast.packedGroup 6 0xf8427392110ffe20ac9d982a517e10f1e27384e525350e062e080b713c50a5e04b84e709c64e7c14b4051834a014464b83d31982025c0d28051192e012427384e307821ffc3aa882b0c32333c5fc82970872337a028c051034a01242a0803919b205043e48ce719820e8c655814b07022e5c667839b27690e8e0d2804909ca13841c6877f0fbe1f943f588210422121c5cb814920b50e0627384e3029615941fd8b9707020e6c1c8c42f16450146404838b034a01240288cd9192e0e8c1d78cab19ce473429a86750fd6211c489405190120e2c02484e709ca0e441e387a5075e0ec46548b9500a20dbc3f787fd24220f4c65f47a5992a0ed401282a30666319a1e3c3a3075232521c8c3c707460e421e3c04910121e9433a838b09ce139427083c71906121440e8f6b24220f4c64e43c78f4a19d41c584e509c20f1a3d2c38b191a0e8c1d88ca3171e47343fa87a5049e32c2404c34f0723139c27184e10826101c1c88b408cd310bc4f443c792fa47320d2c3c7034a0f8c1f580490a9e0f9c5ee85410f922ef45e08669178a182c44f89068cd3139427086750732121440f8668892b12541b743c7834a0f5c5f241a587c60f5c1f5804909c613840d283c71091050627284e102810f1e02483eb07ae0f8c4048535034a1f24440429789c613849d141a589ce138c2708baf176a0f9c7c28bc10fbe1f947b5882b078e0f041df84bb1742024c2cd81a5047e2eac1788297174920264048baf176a2f142a3860b07ce3e145e0889f8fbe1f947b5882b078e12e45d086c3149d202627184e11012212664383e71f0a32ec42487e490132024440c4e309c20f9c9d493c1192121260d193be901315043e4cfe52751157e7cf91cc82830e640a0877e8973138c27084b88a1b0e3c8e641c3885e129a024c04919d20f8c64d850d198a0fac5e593a91ed6070a286c04907ae33a21c8d27313d10dd629e83568093143464d804909462f2a024c0490f363dac9d683748423139c272805107220dba024c049006214fc108824d18fe019414e855e8a1b1f241f28bca872f139c286921080932e640248bcb072e326c3e4c3e107a6338c25a8cc4872f01245e5839700923fec5e5455f8666318a024c04907ca326a024c04906eb0f6466240498082040427384e309ca16741df87fb1ed61fb43ef91af07164dfc3af8caf009201841ba855f183d03ee11d80fb10f21474292813b18251c8e3918e7a8f5319f461247a7830e0c8c0db4489801e00644b6410f821e12241cc8b3e891312241ca83931a7512262448f2482c301dc0f78833106a1e0c3bb81610396127a39fc8f916c917f62e085fc8c07261c3014725a19a15cc47e46a396de25ca2c1c24f1715095612a8065052630ba12ac29504a913ee18d82a7824a03ca0d6c3c90df100265608ac7158606b44df84fb00122ab41538c1915010a9e19184af0962160c1538abe801313ec56081ad137e07cc5638237001202c43518697231613f489e8abf095e4c62351c6a9158a2b0c418885712ba0c5c31d88b68b0712bc25888cd157d13ee0d689bf15862b1c5608a751eba2a020d6cac103fa27dc0f8913d15862b1c11b895d09fe20d442f826d132900265638ac300122a4c8348a80801309b45608ac7035a29d40fc89bf083e039456081f3158e06b453a86a9158624244ae84fb062e43048258abf095e0f240c484a71f8e1be40f38009085e1c94404888d0b0603149b58db6835b12dc0f691411f8606b22c2c28d053a37946ec838f1bb51556146829d1bc9154e14f80648a97278458c449f83de430a142c285205111ee98d857915a1111605b831b23dd0d4e29c849e868f07d44c842078a9a081c315931f0a5e1b5436f87108683010c1a0433f87c2111213dc1f50d4503ce0778dff0aa6382c1f283d307c2356470184b51c0d03be0778cfb04f601842a98e0b067e093c1238d5901e6372219fc33f1c120d4c1a38e0086e314f48f18860867f03bc67d83318c26227a13dcdc10aa6382c19883531c020dc470481358abe016c01f853d067e46bc63487a726561f7c2dd82470fd63d843cb884906e648c410c90e105ae09ec09a87c918150dc66e083531c020cc40778cfb235e1f7c3f5837107e200741b083b50c263efc39f841e86a703bc67d83ab0662154c705801d26d201040178d5886630e2c3d48e09066238040778cfb003a4da40208d5923760fc42a98e0b0296380c9088f6b0fbe30aa198c38d1c0903be01985531c1614f42a58e09073a00bc2aa82471b9230843ef87e90fc21fac7b087670e9a381423d8e0127863704634833121e20d4c06a8fd703de42c407745558a961614704454b8aa6382c7028bd50a96372412385548a97184c702839b003a154c705827304be098419c833b005e356413887c1124e152434a90410c4a1d5c5a743a58a9615941d285928aa72204704853907d6356401b88e5071624cc6ff83a70c1e0d5c9958deb0fbe0914491828d1ec237242a687131bae293c31586df134207942a9493386b62392498cb4714d123961f188e507d635644408e0901d2042c8dc8dc891cb0fac6ac888111ca4b6c28445538aa637042b487a71c020b5c10c48ed87c60e9a472cdff1c121ea61cc8e0488f746cc8f9847b0f512206306889f07c62204012489f86c23cd48b148818c1a25ac6d980f489df))) (q (q (ReplayFast.packedGroup 6 0x3efc09c851102da080456941a582b60e2c0008087073232a413f803282b700040028087022a055c6298333054231aa0a5c005010e0e6c0aa8114810f0004024808707ca320a043c4b90092021c5c0805182020142043c4b9000a00cc0438c9502961a5414e8c4e829700cc30981a4828307fc865408789720e7c263800502aa139427093ab0ffd00160248439009204140438413010e00045f093bd000a101c3344087810e2dc41cd814b09c613942708b2902822cba0a5c08716e20e6c27384e5072a021c5b8839b000a139c2718409072105062178004810f00045f0804900a301049bf40058002012427184e509c22fa45f084cb00a204340a4808717ea0e640a08487000a2c3440e408780022f841d58565029610cc5f290dd007e14d48168bf880a32fa40008be109ca138429d8b71010e0e6c5fa8051075222c4242408796e214ec5f483990282021c0ad8bd6821b0eac0319312810f00cc27184e518421f7c7b0880d0852021c0868bd3261e0aa415c83a2834b15242b291fe822b1394270811482831394270848700a3138c272881d104220343f284270a0e0d5a000c051034a14ec00084b906c6043c0a087eb0fbe0d5c29b8cd717ea0e045ca4051800201445fa81a503920e3428687eb0fbe46ba0e4cbed00a3069400081c900a2335a0e4c1a500a20e3400080490a8a46bc24a87df02921fac1e38a591835069625c8c8d000232541c991cd0fde1ff42634001897201240008c8d098e1fec3f683c718122f741c081a51701000602483d9052e00043f787fd03920e3466c93ad196d07263f587df03921fbc3fe84e709c64ee428283be8393422c660400180920f642ba84e709c6139410883c703920e341b7836d000e000428183570fbe3dac1e08b89034a303a265c1050091131e02483eb07b2325c9d68c8689730f94024443987ca2f721d1d20b17990a5e1f58048839301245c78c1519ae06961da811c814b0ed421c404980920f543a280a4809301240d293a91ed61f7c4838296834b069414b804909c6138465d8be5034612ec41587e5120d069626580a589c6138405281a514e6139c5a08049081a277405b8b08814b12fc052841d034a012427384e1081624c2052c297069e00cc05283a3210a101c1e4840d07de00542a687130ada449425281dd146218a448c8405094210bc38381c909ca138458e93bb13b62d243179111162d12862a686df0b9615a429743a3814a069402484e709c229a405b801d13b1029605284e709c2103458140a5852e0d3c01984e509c2029420f83c907de2c14389908e814b139c27080a4834b00cc0d2840b07460f9c0dd84a119322e1a250c03307460f9c0dd86e9061a16e40d2840b0c6e1c3438384e30e0213845a88b550d9a21fc42f8a1b16110e8e26c81a5052e0d3c27184e107de0f2456d4397803a107a14bc049074600cc21f83d307c610f42508397052d128627184e119762f949d28cb2852f2fe4660829719bd10e62b383ad8c164d1a1d1c3a300920eb464b8c9107ae321c14b8bdc875b0e8c648804909c613841d6882b0976068c5ee43ad80921e847fd43a387460f9c64b43a380920f541cb8c86834b139c27184e11682062426381a4872b102459041a583f206d20a0d1cd02822e52024c0491735045624388210fca46ba043c623022a47ea024cbbd034a2f1c1ca8baf007a01245e0803309ca13842218629010e1f743f288211056121425c866f0d864522043c395175e00f40248087178106961ca8baf007a01245e084e509c20d643f28821177a069424380878732021c5e241a5872a2ebc01e8bbd00922f040d286cb1756055c1998ba8810f0e545d7803d07360e345b680871761078e1cc81e2872b00cc21e8bb9274220443fe83d3176a4eb41f18bc6834b138c270803d0a7a20a2043c0330a92052c5da8535120e2f1c305889e80a30e3c2af808680930f9c1ea8bc70a6a2ed2019c051072a06945e3803300920e8c5dc843917824e741e98bb4874701441ca8b9b0092138c7c088110ffa01440d28395178e00cc1e993ad17690e561f28032870313942708155072a3fa40a0c4e709ca4e62019c381074605040198049054a06940248bf109422fe21d1c04900a22ebc0d28c9707020e8a0a0c38100a206940248141175e325c1d1cc91273a0f6464341418a820e040d2814119be00fc29a83d9197505062a081a50092186401e84a1172e01040a08ce7076a33641d183ac8283012401e84a1034a050466c4619834a2fe4024803f094115061c0803f0c3112862a084a08c3301242a08051034a2f1c5e084a189424eca29dc033007a2dc224ac4e709ca13841c68487103a20843f587e509290eb61d68caa8a6b3e3c9d6438180a2069402483e907aa2f1c5d78bb5275a3dac3ef8f851735014602480510a760e0401c93b11f3a1f243f2882b276614d465983d5199514d61c0804900a214ec3e485350c320f545f24619807214ec7ce87e510564ecc3ef8f6705460a546398c45110624b41738f29185914d61528048870301241c0853507a60a945f245358702321c02880490a6a32245af83d5192114d61ea8c91276620ac42982a310e60a546338c27125a30da1c0c04900a2139c90887ff10564ecc29a8c91077202c40d284e309c229bc26c84bf09962d545398b41081610341c08b088a6b) (ReplayFast.packedGroup 6 0x53433184811049002e7b5800b24c2113422783f109aa36320ecc3e100723ba411283e31dda14fc0ec422587a63b5a082c105136107661f28d9b03b2068c58a41d99b36168c127810b1dd900e61b8803907c237b201cc37100720f9c6fd403986e2109c0ec8df908ea10a41b8845519f204240ec8df906620c341b884af0b3a095c6f783ab011e00e490883f109aa24a44f38110807300e41124257812e00e429e838f06ea1ecc3ef87e91ed61dbc8a39211242a05e41fa911a83b3184c12b81d9069e4c8c2a4829683b337d4127916306c214446f78109076a022c1a78371071a43dc3ef87eb0e820a5c0ec836d1b7e12742434331887233e41988df9092a0e646fa44959bd60944995443986e210e422ac3d51be110e66f582510a7a025c2ce84390f660c7c3e64447871e439a1b8c3711aae10a42238a711bd9111e1b88d571bee0f8c6fd84b507a637c2214c24f08aa37ea1eecf9b117230721b8c3e51bda0f741c583eb1bf610a4082803f04ae0ed422383d91be209cc7b882531b8e091c1b84429882a0f761f583e51bda37ec0828a71049a37ac5ea8bfb19f1095e5ea8cf883b300fc0848015069e0184242856703b230441298dc706e210a46f882570d220f72243c8bf1be51216132930c88b31b7c2764455848a042c6e34447875637bc1d88ded071637ec6df81351bf110e61cd8df4886f094c40d443383f21e9a214c0651bda091c01f825504ea241c3f487e30ede214422a86c71bee24ac213c3e91aad0a5e6f680650a86248c12a824f052e371c17890071be230ac04b859d0fc6196c42881970b8e1b0c61f42979bda093c03285431246167c53586c316b218e40cb925c827f0bc44f080a317de149414b8289252239ec009813f131e12b21ffc6bb25fe1cfa1eec68b0b5a00ca1e5d0cd03a2149a1e3c6d70dc213b21bfc1d112dd09660bb822b04b10d9609881ef00ee0d9211fc72b047e21b4381868110fe1c2c2fb423f8e56217443e85f8804f074c013420983fa00542f48565118505165248a41136a291c0f993728217183c2d583e30a9e174c1f3810b0dd2112a085c10b0c1e16ac2a785d30e76009413982610412211444781d320262d6c66d896f047e1c4c351900c821b07fc09d845880d7225420f405196ba42ca002c06b000a184c10983e90c122914199864700a101ae0128415083a4a14033c08f17f611b200dc10119c900161e383e50816105439e814507d204341e583dd00ce01ac20e8005248a38dc21b8442800b107420a83cb07ca102c086873d028a005432389050d1a0fa41ee806b00360dfc5989259248a00145bb43dda44a2e4c199880716ed0f2e20a840b004a46ec1ee43c7882a102c1e3410d821a10542058419083a0d8c058826f137e2b0455d8a930b12417c856410d882a102c1f483e5021a112c1e582e307bb48dc95e802487971a548dd8024821b1054205810d078f184c3e8410d87ca107408680250d2a183c20c833307824c2c12691a287830f041cd83991a990f06796839f1a79051631286290bc205121dfccf5049a33c21d4c05d08090cfe19f844681cf0ffc07343a3853a154a1cac097162a471c28291ea872307244348021052e37521b7c0a322950d461fc827285d72e8c9b242c7883a206a15ec62d1bbd082e6368c5081ef0bac1058101058e0af4315929106a20dbc07b802486a31bac192929e84171b8c31586d904160c9439082890036045c1a88333059d082e105891684d30b14134436f8dc618ac19286d906de2d5c14481171f1218ac192828906de1b8c36c8b5700264a4419a88bb00490dbe37585510c560dbc10589190e8a1a3a1c0cedd1dc2364c25a8ed086df18ac19282890036154437186d9041624145ab85e700490db62a48bea86a31c447de42118652084214bc25f0471084626d862b03f20dac874828884033d6c9c241e383fa09ca0e8c6e90dce233a0e4c26125d906be36a86df0b921e020d2cbe30c9900060008fac82b700042cc415780023dba0aac0011999052e000914e827300040e8411580021d6a087c0010f0d040637186d909d9026647c8226810f0f2c37f40518c8a1c74346841d002a1054028808703ba075c0f089a5248a102c13788aa810f183c1f28443092e1cf420e8419010e040404c82b1172609bc5b94101892e1c7439e830303a62e4c1378b2d09d5026638e80151fc6026419c895e810f1c7439e866f083a00542f886b70c964a14087808716022bec57c8af309620c4c4d64087a69a080c1a887e10e9a160468140518d1a356c6a0882d0ae501263e0892680671524312852e800b06bc1ee4001800200141d48565006615242c98613000b01240028c59000a0a745f64049810e01240028cd700a20014663810117d901460028bed000a30843ef82931ec231040de811f0552482c60a4049800a2e3c0248001800a0004651404980a20122080d3a71841021e002804907ca3232002c101000a052c043829d16f1021e0a58087020204e40198b95075209fa043c101000a021c0aa815716f20ccc1508b7c810f0014043803d09ca13841cc924d03c5040602483d902b6012409c8005010e00f4080810d029204541cc8cbf0a6a0fac673415b8272481c0244139810e00040a58b8502b60e646548361000206940ad838b02962e140248087073232a427284e10e92)) (q (ReplayFast.packedGroup 6 0x420c2eb830d159a101c21c8ac483ef07e425784b115be06244668fc7084d07be54685c120d221d455b8863030e0c8c41b81ef139207f40fb8a03095e07c47e841ef8bb2103c48d80b1095e17920b0c41d1392105422a8160838b09bc54d4161940610745fb808f158a0b4c4e481ef151a111420c8ae5227a05840e284f915da12bc13785cf065222a40ef88970d591116501841d13922a3452580b717ee106489e80ed0eea1dcc3c18fc1088911d62e782ea88ab2a34490888d08aa0c34036889d061e2ada22ac455124222340fa84d901d22a3448a816d0f7a0ccc219810d04de01b40158ab704721d2c6ef8aa922ae2a6a22cc40b15991156490888d03ea13648368182887316bc5728439216e02c496d44399402280c2bc89f6886b28044e380771585108e38f924086430c840f684b70b8217f4382909486d3108c1b4437f86fe4d92214d0ef0422300a213c8bb18ad0efe051804483bf0efc127824b1a6106960d2873b0652074429387091cfe26940ef826a834b1cec19490cd16f606ec4d281a504d503be14e829901dd1006062898a87fb190c4ef42098e820424047905d0c260424047841f04124a145ed869d17fa4af41fe84048413184c084841f1a1e023c04580e30c8e1a54975932304122ff420283d50792048a019c60700650ff61e983d508950fee39a852309d9000e1fe898519d6038c1fd803b006e261467580030cde1a7c6b3843d0a72358421f8d6507c60f4c6b48d5f091e451c3fd874d12260d046ae43fb930a33ac1d883fa87fb00ec6b143fb99d604249428cea87ef1cd4291827884b31ed43e7825887eb198449c43a98bc6178495f40fd8032003c07e80ff245a1c7a1cac2430216083a121c243126a30941f18039184a0ea41218395054a168a1cac039048a183c389854d170e1ba42d283950526395a1d4c3e71849090e61283e7184a35d41f1844b0a9a183c1f383e30e26090c6c486e925ba00e41498d85072b2e9c40384f317250a6e396829b003a0dd44dd438d8e8609bc32c88d2870309b440d429b85360b1e1c082c713750e0613689ba85371cb423f8077252a42dc46e882f106a02c451c87cf0eee127c0e381cb13120a3c14d88cb231e29fa1bac47f02c24a52189c83723150bb6354827706260bb21a2c17722690b069a18243049635fa120c3f706660cec19c82bf05820ae4120881b082a106416e82df26120c1a120c25d0482275a02ec1fd0e7100ae1ba804307623e5c1f1802b00ba0f9400e808f02ce1c7c21e834126921ef4470808b0aa210fc0dd896107a614b4138841f0c1218541c0868d068a48cc7898da3096a3c221c0c64b0d6e065202ec01d06ea00ac1d8905b0bce059c02e855d083e182430a804886eb00041b6c29d01e500ae1d8804306da0f4c015436d87c609c41af8919145a0ff41f08435081210341f285e108020f8439092db06d90dc678d8da51e1612d478b436d81c6023c8988f35068a224c2ff8f10868b48cc78740898cce022219ec109003e023a198c0f3053a3a1200fcfdd1e6a2ff40ff802710261af400f42519a1609346dc402b80563e5a00fd233003d00ae03183a8803f3cd423680250b2e0cc40ff833d0e2e3f7444781fd04e61ef48a5841f01ca007c03581ad080a1e141e988db1b563414355889304a23cf200fc1fd08da09cc7ee8f35066200940ff833d121e107c07287bd2296165c38b888f26d2472c1fd802b26d605b44aa801f12ba3c4200fc01f0b2e2ffc1f883451c4a36d479c81a107290d16451831f0c9d0cc61a2833103fa00943de85092296368a1a2c1ff1fba3cd4487923286633cd4447888703fe11b47ee8f35111e07f44878ac70c760c7c52f89b714b629d4530847326f901361cf88f48097012c026814a85df3f7420382ee835f1cec00a8547066209cc2e584d7035e161c49f89df14a506be00a81af12dd0cc642281d71fba15843e9878485df0cc4177801d002a09cc4b78917108a075c139810b04d50cc600e925485df007439d827304ca1344177896f083d0bbe31281e485471b5422c429784ba206a03cc38d00f241448d7422583fe04345fe8dde831f0204041818e83bf229c81d80a71462098460641d983be08940ec41df96fe08940ef8c22844b0f8c08583eb1cca364c1228b7e83bf3b8428c824d1d6200e409f8946821f043c40541d987c20f4c1f28380835b06b420f419d86c200920ccc13d21a905ee2c18b8b048a37420a6c4ed05ea21a2024c049124504ae15082a300c902e611b84fe812f1c4c36f86250941015e14f891c80a7203c04880e0806b07cc0bd400b91ee23ca000c3e107ca00d401c80010762042407183e31b3226346ca8d91054a07646c983d31b1e002c3cd928b041e30941498d8501ee18ac0ef82f125220bbc46b400b891e002a01ac0350071000601c8001006b10f40954001807200d405883b10212238407180b9029a10fc1e982251306068c0cc819d13f614fc1278345022631747238ed30ab24a2c2ce80970f3604443a387970bea17cc02980570c4218740004225876210fc0848225011d095e29f824f16290896058817d049e28e20a6c1d9054a00e205cc039017204ae15281d8817300e41f18edb02260ec408488e11c92038c7758035087e3b9c77083d303463b5404b848f09be1da43be8827108e02e409584bb097a) (ReplayFast.packedGroup 6 0x4f8419482e5074e05e48748b7b06fe3f6c43486490d621abc2a58fde83af42a457185af158600744e38375216e0d243fb40e185060bec47740238626452a010c95513c20c1a00bc025010608d401280830f5e005482a801717b6038200bc58d0c7e162c2c380250f5e415400a81d70042037c011930f002e189c0ff8f35018a0caa0ebc58d0c7e161c01287af20aa020404180150052075c4b3801705020cac79a41d783ae22ba11ac0250f5e1d0404081a3002a483c070c0e104d600840ebc1d71899068e82a806882cf0194071c24f0f9501967a0824501c63d14032839306823cda032c24501c608d4122804304aa416c0fe81670f5a01941368dbb07c23d0c0d18293147e0cfc61792db0c6a4a42122c24504db09540fb84271e3d09166dd8f2f1e8209b47a2839913aa4cac3f087f9048a1d3474184ef1caa3fbc1998eec84db09540ccc613041106360c6819884ab09b412a8eec84db0b4c1da823484ab0194150833325e908d61e5869f010d068629f934e8323135c2e590cc82f3135c59c836a82bb1364219410184aa0a7c080413192761a8207cc23505dd03a682d8024816b0b6c04340b3866607e40c481b680ef135c4508c7080e71d041718190801b12fc26b800c80b30354098400d950e28e45448a8f0e5a1a9c4a58a39151e00341638a8900b2454c1ed4059895e2a240f6872d09fa20bc4119321106a217c401800d058e016454280b5016610542038a8b1506285c8be83bb0b7a0da2006c2c700b22a143538a890e5a05e40f684af150211c427e849b106620bc1dc881710464c84212807713de03e427b80b501662a0454484fd106a1ddc23883b91066205c07c80f100e613dc074800d07e2104420f813184de29ea006c8ff001a200454183430786102c2d0891b151503e60e580d501ae29ec54186f906c6117c851865114fa1ebc043407783da1cb427e882f10464c8421288350eee20c442b88330f0605e4353849b08e242dc09880f9093e01dc05a80d302ba0d0c0d0913e80b32a2439681ed095e0f5427e88350eee09b402c840d080e26ec21c80f080b307b439684fd105e208c9908421106a217c3bb880302f21a9c24d88ff15060eec16380e901e210e41c58f83082a29f4545832f142e01648be89b30ab6195432985bd0f3110e6037814120dd09b621c8a8301ae03744dd826d14f510e60f6872d09fa20bc411932108421034205840713762a2c54080d514f61be41b18439010e257423e83a117e64df407586c920f510e654089bb21ba2d6c4f782d306e910a6322873509ba1a64291901c884f0a84032441b883e0f941db440f8cfa021a202c1fd002a12221fec0cf038e221413542098412165a1e7d13921350a2e0ee826712e60a2a1e5ca3512ea076210fc1b10802087c01243658e6a0ff21a5c41506950d16126933282c309c40b0431186220d12104c3b5041105fe18f817e81f311e41b240e781f2039a054c5ab015107a613881e8875303fc7d04381864e10a218ac0f7174d08460e88210821304249bf431381fe25320f7c1dd03dd07160ee81c48617007494242fb883a0ea2147c8d50cfd069e2e581a685172a440f3427d977e0a2a12cc549079d06ce0b281b2845704ec5504191832213a210fc0ff176d07de07f8bfa83df074c52841c583a60bea0a6c973058a0532080c065185e0a3c12a40c988a6309202bc33300ae09f2062c1fd002a063c04182ad0615021e0438ae5018a134c52540c5810e2b94062841915d103160438ae509a22bb4546841b081227249a58acc810f2a3406284f1010e210c5768a4b01922ba420e89c900e311448a081c700e220c2064c08715da031452583211519021e546808709e2032457480c5149607b408084af12ca1804497908507722b340e289c903fa469c9b985b906d5071605b9079034b417c87d410181922ba40628a4b003a272418d907c810f1cec26b80c514962adc54680c915d213c449081a512ca1acc7bf801d13921efc54d8101159a322c1e485ed01ca10149fa84a5010e11842038a8d018a292c4e480b709e203242d78ac5216e071416e8a02838b2d6c43d8fb28203032457480c514962a343df8a9b016e1cec27884d7034a25943598f7f02ee0cb40f6892101ae1d4c87d814b0b721dc43bb8fdb0dde200c41a8917142e4e140808457010e2b5a0d2c0c514962a3418a80c915d241f41c089c882c31bc432085cc819310744e480c514962a3405b840b159a43ec3b98fc101922b7c18d857a819310744e480c514962a3405b840b159a43ec3b880d70b9e1cdc35984c50dea0c341b58ab704b20712062ca8d018a2ba420e81610e862724137865915362adc11580c90162440422c40c9818a2ba40b093e11d160c343a18659156e07e41378a9b09b210744e481f315da06d43548a8d02ea06248638adf06261f5a062c0c515da0ca40d280c9113106960628aed0652137439d85f103f206dc44c827309ba0f2c49080cb12820694132821f09da1abc2e8864926c903160fc8a8d0b8207bc54d826d139207cc0fb80c5251e2a340c3840e818b07cc54685c1124202c406580c50da6224456680e5133e079c207cab703120c5c8608ade83ef07bc54d826d139207cc3998a8d140607dc0588891216e2b342038ac483ef07bc54d826d139207cc54685c10be213c40fb85fd17e6)))) (q (q (q (ReplayFast.packedGroup 6 0x18dc007841506660b740ff82d303fa024405d8685015621ac13a930f0f86022c07389bd2252432c4e040e7802618dc16982e3010e07fc16e8333082a003c04880bb0d0a21c441b80e721662a92073c09105c6021c169865326220b8c043865301ce21ac3e18013082a0b740ff82d303fa02ac13a930f2252022c8658ad28157105419982e3015502ee0fe9243027a432c0459369261e02ea073c2e3010e004c31b800f082a0ccc3a182dd03fe0b4c0fe87290d0a11dc0488ad315ce192409e90cb0bbe022c9b4897301774e4c83a8d028123004c20a833305c60244055cfbf1a0500b620c802c8123105416e81fd261e04dc04588b4805b004c13782dd03fe07f4016930f1bbe102c95f402d83fe004c171802d04de0b741998415001e02440fe91d902d62ddc9b489870e3644cc4fe409183c204f46ef894516ed00b620a802d05ba09bc023c40b017500b60fe84150026003c19981ff027a432c00a87bd26d21bf43e293930e42041c21d90cc8027004c20c841506661d0c16e82e303fe011c055909d012200b2055c1ff05c60b741998415001e1064023801304de1d0c0fe81650f7a022c3d681dd038202463028048808f1d3c49388e7037a25149a48341219500b64aa90cb2465004e007841504de0ccc16e81ff03fa004c011880f136202443198926802707f400a86d31e9e1eb40ee86b9124d003e19982dd008e010c3a7860f082a0b8c7df80470082010c0558a6f03fe0b8c16e87430666011c20a801104de059402080130386073c0eb860908160b8c71a801305ba4c3c02181fd00820594007801103fe4c041c2899702ea00b481e830514721c6c352913101ce2bfc5788aef13a22bdc57a8d0316ee19ec06a81eb0bb625da073c0f911b500b6312802d0cda13b415886c0805b4d24016843b03760652055c2e305ba0ccc0088013261e073c0eb81f51c6a18240ff82e305ba0ccc20a8011002609bc02381650082010c0e1874301ce05444cb83d50376416430184430e36062c05541f5808e010c020801104de0ccc97180e7132e0f540dd80ab0885075e28e85150a4a476435885b707aa1e420e7c26f0e86073a0e1c26f0e86070c307876b039f05642d9823d09da06448ec41c38c1e07063b5815905160122023c047215207fc865826f05ba004c20a833305c63fb484e89f30c6628720d4c0f91359060e43c8b33078905e616d81d882631d0409840ff81fe0dba09cc1bd1106467c66a403581ae175c01a4127876a082202bc0571e9903e62c787d481c303840398333082a10745ad40e180e607e4137800505b201cc267860f000a10549b3876b019f2a244f78a8f05362a0203bc0e1115901ce8548ae3003a271c03b8aeb00e601c4545407380e6021c06782db05ae28040868aa6819f2a2c03b8aeb063a01cc043863b21522b8c00e89c703e6033c50084810c6212c456e812709162a9c8878ad4819f01dc5758a4900e6021c26c810d08662a9c0e08ab480e72a2c03b8aeb21522b8c00e89c700e2292426c80cf038e05d407c8acb083e07e4039806f21d60092067c01d138e42a4571807715d62a2c0388a49019e03e4565841f09b207cc46c807300de24540128a0105be2a9c197812f029604e405887d70bca0bb455a407383f242a4571807715d61cb400e89c703e6236444590b50eee20d48c58add193206240398fc7079a4d6a07cc01d138e42a4571807715d62a2c0388a49080e136403b8aeb003a271c8548ae303e62b0c07c80f10eee20d48c5869715ba11c456a83c9038503e600e88d900de245421a40cf80ee2a2c00e89c721522b8c5758071149203e426c81cb01aa035c54c8acb0bda033c2588add210a0f246188407035a2ad425386a515860d8c210842f15aa4234238845b0fb20ff2067c01d138e035c56580d5153217b40678077151642a45718aeb00e2292407c84d90e5a07cc27e882f0f9e07e40bc8add031242141e48c3103ce101c0d68ab5094e1a94231908d07f905e68548ae300ee2bac396801d138e07cc27e883110ae20bc41187cf00e2292426c86a72182413c36784210c6e05e42f28ab5048e42820bcc4d907ca1122038c4b700e103e618e8aea80ef007446c80f900ee191426b88f1156a2a2c1878179085a07e419490e9086a023c49e891080ef191439a807710720d6c1d38b8282f303e432284d711e22ad4524817715160c3c8548ae3003a271c46c817909662b744b183f70f76073c21a8a9e82f300744e387f714922a2c18781f320e63edc7e087d7106217bc27e8aa70df60c4207cc01d035228040fa8183149242a42d7808715c6271c0ff84d706b605e407c8333004a01bc2038acb216a11cc4878ad481f32ad40eb801d111e03e416e8fdb0dee2a9c8de86b304ee237c74c4179864a05e4447418389b60ca40c141f58352280485485af010e2b8c00e89c7158611f48c3882f0f9e135c11a81f5107e2ad49f083df05ba2a2c56e8aa7061e44da11ac1a914020074854808715c62b0c23e89c70b5e461c41a877710623f0452481ff03ae2a2c3fb857b00a243ec56e806f15963fac64541d786362a2a0d4d20d11b200740a481d7046a271c3fb8a8b149242a4571808709020c6c0ec90a915c6236400e814903ae08d45248087039e12042d789c703e605e455a817703523f0c8c3423586b6135c13981f90e76) (ReplayFast.packedGroup 6 0x90c330874304de18243c5845d18960bf42e1423184460b7c07442239582088c51f41cd839a4942111c01d137e088c89e822302c602dc0f68231143e42cc41a8777219e09bc5094231810e494441a8777219e09bc5494163803a27440638a0715fe41bc398816284472a04007821980163eca0b4c13b00ce05a2106c4d9210e2fec48a41fba1de0c9c10886f682e3183c204878482af09341258dac81bb015c012409d8c0221946259122807b027477b803d01620db475980571e360d14538409d807a02c41b68eb300ae0f841e98370807b36941ec803d07ca3bda01ec1fb06da3acc02b8f1b041a0fa40798f171ce60db475980571e363c2c63b803d06b21f7c3f18f6b10a247548e48493092231bc7b3809d0a7a16748fe8f77046221842eb86c501ba3d940ab886310b21f6c3da87cf215a096c8c7861f02e108361a280f31a060a7415281c51d663c74315820d22ee263a106c29d1d660a9478e820d07ca3bdc10c83390579086681d825f0b3614546ad8ba70d863e2c28d41bb84ba088c0dd41fb87ca29c477b417d9786068a0b3d04503b103c6159904280cf019c20e801501e2010420040f189b205f2044c1d9184a4112033c41504d9002e00580670c26183c13a829d0431002e136828b011210743de80f100162ff4013874304de07fc07d823d10262cca044c0f104ea07ec04480670c1e059a078c78f0113019c136841d0112000c12a80f104e109563f8802703fe1c7a078c41d0452002c0458089261e184c205827f04ea161420e841900de2aec56089bf01ae09bc0f980f11ef22a4a044c41d0f7a0a2c136826f03fe022407d823d064a4762044c00b04ea10c4033860f213e184c20e825904aa10f4205808884e3019c140861304fe09c210ccd67049e38b2057c1ff01f5002e3078613050209b484d871520462104154828b00ce107400a85f1054e253c005897104323d8442382af0ec647b41f88531269a09bc28f83d3260202ba157c6130c1e0a04136884100ce107400a8c5b00860d7c1e980ae854f07fc14dc2f107210a2e236826c850301843af841d0502018412e87bd24350a0613a860f02f70a740bd427580ce090c30982750c1e12a41408001179248ec1c7824f1d990a06307828100022f22140c2750c26183c254820f09de2ecc2f8899a84ff4af491b4275883a1ef43078c25041e4514031840b0c2a29b2138c60f129e183c2f8857d12e2111c005426d883a023a12cc94f213e0e4c4b842558afa0e644a7424586760b744b94067883a019a11ac41d001e023a119c5510629082605888e283fb1484795839d1e45068e198829902df0a8401c413180ae042a06fc2e3041240cc0fe8015046610140b780430766313434f8551002a1d0409882730346037a119c1fd02da05bc02f87f084130f8410482e1121a0b846ef41a18a860682104c1fd03ba42741d880430f59080e021842283f719dc04341f59512170457341d7891a4aac2ca84b3149907462bc8086839f2dac330813d2329070e2e7805705dd06ee05181ba83830c4c83f41bb837e16cc19d84ec835f0ae48d541a7866605aa0ced079227641220ccc2e70465062e127818394aa0a741468de681531cd4054416b82d60b7c09e81510e9d05ae79a819c82a30f843a283af003a0f4c309841f10360e9437c401997fa1262008c0190022490209ec15106c204f40cc81518066009209ec033076a05ba019c6130d2a152496a86950c26410409e86950c2600cc0fe80150eae096209ec6950c26165c309869520820d6c01985490b2240bc2b192d5076a42740ff85b1023104de183879512a9041e18391b512a900ce1998695020e410434a91d91c6a00ca083c27f06b60ccc138869500ae152426b86410e762dec866836b11fa16c494f85650ace0b941688c1703aa078408c403384e200ca073c70f01e502ee13b82af0f1902a65ed869d21f20fec80e4097a48a4c4c4cc914a80af42a447680970c1e02ec00e801504e602a419d83390666098c13283eb083e1f041f183d70f0a18bc2b585710cd60afc16e82df034e039c0f3808f12b22eec0838901058229d4090831b073a142402b4107811e41bc4ae89a6812f0074307833307ce09cc1f183a7083e0ba42f683d70df20cec00a854f149e025c47885a70de503565778afb140e274458080d503e23fe434b40e785462e4205dc60d0f26007400a80bb01ce142c3e9896b0c2e1ad44338351083d039e4768596817725ac6d985470ac20e9c1f6833312a102ae0e887088067184401940a7863e0a9a048c091268e158432e8a15035d02462e5801504e61cd404885230d35024636a8364805b4f84016801306720b7c139832903f6137420f83eb07ae172c80486ec805b191417540138c8a11d2007c1ff082a024401683330be2183c00783070ed6004c0b5884b07ca082c10185590732266a009c2e3027a42a4919400f8c1e18240ff82dd082a004c05580910aea00b4007826f06661d0c17182cd014e076c09e89d712aa106491940a78c4a07f400a816b078a060c05393690a2a47643e2843b0e4902ae0fe930f1bbe022c84e40918122004c20a82dd05c60b4c0558087153a194c0fe89bf04de2a4c31b81ff158207cc398868110e21de405d9233219601bc7a940bb810e2b040fe89bf03e62a743298637080502ae17180870026)) (q (ReplayFast.packedGroup 6 0x26202ac11700ae01540de802480ab015c7c44019803201543078057004a004403180a50a4a145c4ac862b0c6a06ec26b835d0881029602a8057004a06f414480a5064a070a052c96f027a2e4c8a4406380aa015c01281bd014a12145c98063051202b498f896e815b135c0f288f080c7183c4ac873b0e4d015602b813b1f11006600a805700322dac03185010b9606bc02a81d5040e0b3a031c01500ae00645b5931f00ab015c1f183d707ce10241bc80c28033015c0e783bc802b015c012825b02e2015c00c8027002900660b880630c1e25641f3936b075a0cac00c8b2b00a9006619a860f00ae1a7c5c98b75170e00642da81dd1cb2206a031c60f072e03bc0b886dd0dca172c2e880ad0bda018c10a425b80ae03a20b8c0570679058e0b18ac6815b17b40728170813b02b404e42558c1e17c47618e5d08d2362a120c0412481049e3098126847b28845b2420d8522376200ec0d50301005600a801d041905c600e8170847700748d44097803a025a054c0150151024600e8090805b00740164239803a106a0c6c015031908d600a8428843f005410f4017803a005a118c015080108ae00e83be831f00540c74223803a0f72029c01d00a501ae00e806a835b00740d64221803a0d420a2c01d0289087600a83468433005447e4045803a011210ac01514ed022e00e808a8407007440741d7803a14220e4c01d248906f600e90128377005417b41af802a2e720d5c01d1719066600e906e832300544a04169803a4ad20b3c015122d058600a83cc805300540144143803a26d209cc01d13a504c600e89cc823f00744e74113803a26fa07dc01d138903d600e89ae81b700744e5408f803a270a00ac01d002901e60eb8ae10b2a2b6a01fcffd0955001e044800701e600fc03c808f01de036c0d140ef8c1e206a06dc4850a9a00ac21d81bd058a0874151897b0e824bc2047c1a3021604e203cc29d1d6900fe01e802b003a015c29c8ef9007e0e641ab87df0fc23d843a680791ca2156406d85f1052609cc74e825322d206f203cc057023e03ea003c0f3007a022401580ef022603d402b85391df200fc1cc83570fbe3d9c3f5880d011e04c4781855700f2113c74e8373085618ac0d78b25000e143c30d8253033239d2047c03d0056015c77c8399003a394445f8f0305260eac46888fb1d3a0914047413180ae3f1407dc2931d3903d6079829d1d6a022401583e7088503be7868057053a3aba044c0ef1a4a02241f18d30811303bc69283d31a52022467880f5096a34b207ac0ef07c23492077c08914e2077c0988900811300740a1880f07ca3494044803d0a7200fc0b083570fbe3d8408d80f501e603bc15282931a2e34cc68980fb261e1064111414387ca34941f4814282c30f94044930a828703cc07789a51cfe0a941498d171a66344c31583390e45046e20a838b003a0f9469291af0fbe3d8407780f31a2e0a941498d331a2603ec08d880f06721af207dc089007a23049878d090552156421b821481eb03cc07d80571a6219bc044803d0076050c07a8d0907ca156469285c51a55050e01d8089007a03ec02b8d310a664a2c3d187e707ca3e7469240fb86da345a044c089006634cc15280f28113345c14f808881ef10cc8da40f580ae077c0dd8c60811304f4699407782c2009403b8645083a0584044888f19b6023c42281d504de1064009860f01ea1c6c35a90d7117a1dac07b40f5883a0584044888f19b6404c42281d304de01dc39b80f520164bec11e819109d903de65c816681eb49640d1408984de01dc09e81610832004c307841d061a0c9407b86d901f6050c46981690456336c11c808901ea32e20b4c161004903ee0b0841d02d201dc322860f027a05841378335064a0c3400980fb01ea119c0ec890f00ee191420a848282c301dc137816106660ce430780130ed606ac39b81c903221c620e4d03b04761f0497141ab8bba072413382bd25c50586307833302c20ccc0078415083a41bc04780770026086451c81ab078e13344a48cf28357080c0c083330672183c137821914720dac3c886b319fa14040d5421980262262101c64500ed038e0718528835729fc0438a87151206ac54240f58192427c207894e80ef03d4007860f134607fc39b810d00ee04020b4c41516b503d607a860f12ae183c39b82791346107419a8333065200948098cdb032a080a009c4d70025008e1d480248027183c20a80130dee07dc012860f00260ccc37b4013883a105401187bd002641fa011c02500460f940b440238026107401141698c9205a20c0c00f05c905a619986130816004c137841502d24e5420e92450442199406a41698c26001439b860f16f618943c886b50816004c20a841d002a1c94922880f070649640078c3505c9004e1378415002608445d1813d08164f841f2800f046a0b9406a88c50cc9035620c8a8102d20354169821882d3007406a82d316b5058e00e89bf147e2b040388a8081ab08c406a800f02d1035606a8231003a058c0c0826f02ba33f20c0cb5b011e183c51582550666060418e830f158e0e0455641818552183c2f88f1304de184c7888533030209044aa41819e220604726425584960ccc695416382c62bea125c60f049a351a06ac231003a004c16f87af04960e34137906f19420352118c2230f5e08c2125c2df000a) (ReplayFast.packedGroup 6 0x9400985ed0bd61c840ed9315008a00541f4801d00d60e2c0818ffe80d704f410940238016061c050907f12a5002e005802500d6008c0fc831909e9008e035800b004a008c07f81ff069a0c22035c00b004a0c8c1d4823b03ee080c07f81ff013e204c02e82250d7e0d6c088400b8666029c005809f008a07040f09315039201d40848015001e04cc07283090e36084c0198e3500d600747ff83e90207113423580f910de39c43db406b87164bf4332400b80d6029c98a81c1039201d4084821300660ccc19c81e705ca0aec0a38e3500162ddc0818ffe80d7029c0e0820303fe0b740358333124e18cc0df824480d70b740ff8075021200cc71a8ddf0666029c0e08141262a072410193d111360c0c1158fff02460e1c035413384be003a053c3e9086501d60ae813305c60b7c3a08205040604dc0078339066606fc0d3825f012209f414793d10c6e029c03a84fb01f201e45268a470286420c039407580e601d44f240a79472029c5068a0b10322842053c0a7151d04de16f87410666069c181930f051d04ce3a08659004a072401180ff0ebe005c007411187d2048a03ac9eb01ea0c6c83e8a3700ea28ba084c01502a502ce0fc8189098602cc01284f50369041e0c484c321aa07547e3816081fb135c4ab90cd0c92086207bcff5027a43e2078c0d70e660672008c01100490386008905a81bf0ba400740d5a1e2013c5854065834e3efa02ec3a30023004402e838b002a01bc00c91af0fbe3d9c01c82a11d6a0a94032818301be089406a40df9b32003c19b833504a60a6c7348c250459035617381bd24b101761c5805d002201bc00c91af00720a843f188510fbe3d9c2a283b51b2e00f41118337066a386414d8e66802301bc008405d80720e2c037801905264cac12384a3054200541d5805d01aa037c09a8e5f1d1204fc756405d80de0174008824281bf03547198e3f027e38e206acd6f026a3632061c17b184902fe0fc832907be0f5408586b107b2101c0c2407f89b2110a03ecac70b8201ca025c3550fd21d9c092819f033601fc025807c81730f2400e40ad8ca642cc41987c703e60b5c0d282b5026615dc1f940a383a201ca002c00501bd01ce0028072813b001411c409b800a2a2a04ac005017101ae002806a812700140d64085800a088203bc00503c5019e002814480130014004405f800a105a02dc0050c7d01660028236808f0014042403b800a0a5a00ec005072d003e002881a801728ac5bb4005882a001400e806f0016003c20c808715020b1c544847d0e6242d42058a82803b0094002c333003a035401d80050c1e184c12880c320b600da01dc41900ee030c067401d80ee030c0078181083200143078249041e033a007c01d066600ec185800f00ee1064002860f0be203840b180cf006e094201dc1a7003b009420c905b001609bc40a87af008d001600284151f6a41fc002841520b6003c03340058c260012009c23d04d5001601283330076105400e81990832001489e826f07d210641f284150026183c1838137020e027428e843300f2058c1a581fc803b106400283e5082a00ec009860f18ae022400e805b018e016461d8d4680b7183c02d401d882a0074012405b849a0f041254059802602c454482c700b22c44471403b801e009201bc1df073e2552008c0250022019c20a803a8023009402080370022016c10f907e80b7009401b83e900320d3c120805f037a004482d907f03f226e427a8715031222f40914037835e009401b803b9f6a41fa01bc3e907b20094014907f0716005400c834f0126028c050809f007203c43ef8f6b007639a476a8037239100ee00c838b0072005407887df1ece4d6401d8e611036091c0dd403b80320e2c00a803901e21f7c7b5834f228e00de24681ff1026046200cc0190053049c01240198002009401480951d7600dc6c58041002a3b0c00c87591d82042401c8eb90076026c720805b16c20d4c3cf825310a2477c40d409b94b200e415282251d8900de0148001004a005476180190eb202c401b80bf00ba397404d80ad00bb018412e84ef2436017400840bf812a009400080151d863aec2ce80190eb239045a98257058e04443cd81eb0be23d847b5881b2422094c9188cbc812b000401283d901ee397404a80ad84aa206a04ac0151d86167c1ec8d8b012a00641298c07045d026e2cf809504a608bc7b3884f0f621db405f809b032e1b0c18f8eab06560cdc19a82f505e602b41ff40f7800200a4910816f1d5500a60008e87052600e200cc02907d60062014cec3179217ec1268041014603fc75583e9007206c407e80f70052097c6ea82931d0d06ee129822e80030004012419d833a0ee410488c6834b2134953870b0d0d045e0d28a168123045c51e80570c1e024209dc13b079d04d61c78134835f032c118404d8cea01320b8cc7501fd02ae0558b7a827300549b24117802a07a2085c015115103be00a8d8080cb01946a840dd802a07ea061c00f08d902b61618268803b001400e40a583da07ac09c40998402256a02ac337007f09940a640198216090a00ac3e707c6112c3078057027a00645c38b75066e2cac3898bcf0b522e4c32f801507c603740778e59002e07740de803f07ce048a00acb670029006600c80570345006600c8055050e0a0c987860f169a2562031d0111fce))) (q (q (ReplayFast.packedGroup 6 0x1bc44918049026607043b5403186660172015c0850169007e62b801d002a255a00ec01f066601440158015003e1bac322836b017a04f484f801d010d00ae00f8c57032e006c020800f02ce014a00fc13d00a202dc00a81970056007c01881c1111d00c618d803d0a7205240cb838b0036046c03b825301e604a406a8c05041608ac72583e90096393a00fc4fb0056065c1d480730056014409e840707b20fa43228637016e07ac012809d05a60d8c1658a271452122c511831b003e12cc85c8a24805704f402880b7002a00dc18d81490036310c128838b1b4e003c129802b03be00c406a402b875600ac09a8d9e806f00543b58955012e009400783390c8a097c01b91a6812f1cec00a805112aa1dac32283ab001e098404b8c17234d025e31281bd0c8a0a1c17281a281270d8c1db408b9e260ccc0bc4085834e00a203ac1f303e203d2032c051150201568548034808b01444f74035806a021c1c58051008a01cc51c8a89014a11ea022c087071601cc0328051058e2a2423e829f26f900d6043806507163efc02880750136003c0ae8097058e2a24049803503e611f402a808b15060e849be82d30bda0d8c31b8085008a248a02ac15d001e0e2c028809b00ca11ec0f9811f0132022c04d847b03e6047c060813105ba04ec70c805502f9026604d8fb3018204c204bc06f01273ecc0ae838b00a2026c53f8a89018229f203ac38b20b6021c0328fbf00a2031c0cc8d4480d3101c567406181f602dc448840715910146004800e807718f46d8401f80e641f407a401d802a1ea44a74013802a379c1278d54801300b40048065002600743378fbf066600f400a801f049a2c3a00fc009005a19bc7df806500260ccc1f28074803b0ccc016866f1f7e005482d808b04a20434005803a802742a407480a3004a07dc016800900ca00543378fbf1aee0cd448792428013002403e84d11582044c00e85ed00360ba439d8073005a19bc00993e1147628fc83e84af11d21acc2d88c8b0172024c90e8465038a42e416482b68027044c004807d09a22b040f9890b003a039400d82e90e7601cc2dd85bf005a094c00a82d306660ce40099385034a13044198577013201443c181cb01a2034c01880ad153a0b7447589f7157a057c06c924b0f71004e268802d0cde3efc00a801b246644f41be868901f90026016866f0012004c00f833b00c20ce4199802d0cde005416e80691476075c6d3800b012e0f641f48e1f213a05047f683e520e20462034c02d0cde134c919815d028213640348e1e803f00540748025003e07fc0fb8337184a0a6c0c14061a27a3eac26880608013004c01680730e5e005400d81130012134439d801d15820ba49c281f3045220cc417932710da1f3c38586830c6e09e45a68abf08de2ab2004c013005a01cc397866f158e0c7431d823f0012102455d917d10ba35f442d4013805a19bc00d8431141e147c072801d09a2134c00940a3803e03a203ac01504a1019633780a2806f006c47582e4805b01d401b8335010e00b4002905a805b01d4032813d006e0ccc0438741005a0054007905b1f6a022c0fb87af102a4c3c05089370ec20962050d2bd0b0a282203acc57006d01960438037066a1d0419981010536006c10280df003900de01b808706163cd40744037805a0054032803700ea077c4aa839b02ad01d60328087012201d418e830f0636002c52b4075806e021c267801d07d20f643a084c9001607e44dc800f0dda1d3c54a81b6806f0f94043802d002a00dc0b5825080cb00b400a807507ca00dc01e813d00ca1fe414f839480eb021c016816b261500ae01580151b3a093c77c403b8506340a016c03b010e02840168ac700fa0054007874104a60c7403a8659004a416c04587af0506060a03ac06506160ccc03a40a1810e058c04883330c8a00544d180250c8a416c04587af0506040203fc3a3042d01d600a801b012200f4044807d1ca220947b490f080d3006c007832920b6042c15580ab0d622672030c409002500ee10280868027075c009401b8076005400d807500c2427c33e8679014101860348337066601fc0308485010e03dc6bc40a181c604f44a7407f98ae01a601d801500361daa031c1571b3900fe123828d053a371200dc3e5007e04f4050903700fe0cdc19a8333001e0094034826514b2043403185130ade0fa400d40a180fe047462b407f80fe003c131803f06720cec1328625155e03341f2813d0142029c7a8856b01960b9407381c9123e089c71a879d0b62432c08c40cb840a032a073c4d301970edc00e40a780fe0ce4007826306760f9410d82bf144221540f380a701960642053c00b04060ac40ca407f807e068c1f2800b1106496403f8202807f003c132826300920ccc19b83350202375401f404992460cec19c804881430f5c1ec890302f601d63b5830d0191011619b814d0201008e14e828d1bc5004e51f807315762b1c5a281128017002c0c380a120fe0094199800b030e028483f80250326004c180935d0046056452289268047002c0c9818700264d7408480a120fe00940e98fed262a01140e481dd124e2ddc172833b02b200cc71a8c391ffe28aa009c00b030e028483f810900260bfc7f69315032600545bb83e90046039c3568c551ce1008e35581a88027002c0508023001e07740c381c920fe) (ReplayFast.packedGroup 6 0x18ac007810d004246f4142815d001603e4064880708260032009c0110006005c0008015071604ac36d892725ea03cc995810d001e0a9412380211ced0046199800380020044001803a800b00bc6c3400380060004008829d051a00541d1801703fe0434112816d08ce060c0098171007d000e00080290d3e0f4407b801700b6003c19581ff044a0312000c00107ca019401380308003009c00a8019124a0004146829d074600ec21f80030466060c0118d55096a0f4c6ee4003800600ac0ff8004805719bc016800107460a74146804302a2470492b808d07ea4c3c01a8dbd1bc2376c1c98d7a804f416c01b82e300a9006600a80190076083c0154019803200c47df8015002e2ff401381ff066e0894409818300720024061818b015e0be432b8a6500fa161491d40398032005c1128bfd004e07fc4098031215225141b34019802a01bc1d1807f0072006415284a31b3500c6337802d20b6049c01887410cde00b411286a100560284146829d0ea100ae037802a806301bc018403b85320db201ac5551c3100c653883a3003100ae53880188043097c0f78996803b0074079401f803e0a84731401f841a03ca00ec2931c75005e01a802b1512005c5238073003a07d4010872b0076007c059808515b62e4c18e913f154a21dc3e7878d0061007e01d802b006a005c523801f00630574559401f810e00d40158a89001e00c400d8073003a07d4010872b002a007c17383171166022c43f91a710be45f4564837707f100ee01a802b151200c4039801d03ea005c52380210e56005400f84af08662acc5ef832d062e00ec043808b080e2b242eb917d02b6216c3388c78807700d40158017148e12bc2198ab300620d6c0078073003a07d401080150716007c33787410166021456d8b9314ba2a9436888ad04ee02ec75488c91d4500ae03980210e56005c00f803502d200c401d802b14720d6c2e0840700ce29048f48dcb00f602140378092805700ac01a801d008202cc3494041804200ac25884af002a00c41c5801f00e6006c2e0831d001e01040438741010a2e4c0598a5d154610cc1ad8ab1115a09dc7548ea3119238f2020c481011500ee010802b0962005c0a180b3011d00ae0108017003e00d401d8143058e00ac03985c102d2005418e8f1909864304047402b8076008400f830d0666009431880e10056021c5c981aa8077008400b8015006201cc01d8a3909b203c41ed403b983201ca010c017003e00d40b48015006200745738a4d008200ec010815d1571008602280db00e6412441a8777107620bc01090fb00d1008619680db0042222c0344021951e036c03780eb004a055408a8aab029e0082022c175038e07e403980db0e66238c05881b88077010400b801d149a07e4257843315720cb401d8175036d010600e8031003e0ccc01283b501c202d416a8b93155500ee00e8017149a00d4573801f02d20054020803b010d010600e8073006a2b9c3998017149a007c0b4803102d613247358aab05a604bc020806f036642f464083ab26f101061ad80db00e60edc2038363159e035c0878a168077036c24082db107a07345558a8f00de00840124017803a00ec01a80db002e2a3a01dc0350076065c01a80150062007400f801715120034452878900e641244188fc114fe05fc54380f1222e2a0a01dc07301f60c841634035882600c60188051003a033a018c20500c9008600781f9060e097c3168b76803b134400a8031003a4f8419484dd027203bc06e8a8901220844358801b05ca418c010401d89a200c407d8a47003a2a22018c01502a6134400a801f00e600c419484dd01de02443588035010e120401b835b017e152c20383ef060e2a0c058932d058d00de0288a808063135c01884d1002a021c00f80b5090200dc37b803b05ca18dc0b480410916290c444801b14710106092894301e500ee00f8087090202d40ec403786660762018c0910c8a0ccc054401f81ea007c0188037003e00544f7801b00764f8419484dd01de037417286b1111200868d38020807701cc4f78a050b8200dc022801f13fe01d407a8c19100a041c20391a726e627e201bc01f13fe03d4039803713de021411a8a05183202cc402403781ea007c018c9e5002e27ba00fc9ef0826014200bc03700d600dc00b8031013a0d8c018801d00a202dc0f58073003e045c0388ace806f00c400b801d00a20e2c05b801b002a07ac007802504a60b4c19989551886077c0278037131a0944039801f0ab22da403887ab1ec22b3c3f98847059601342bf848b1f4d00de00d80150666310c027895502a2021409e817300c60e2c039801f010e12042954017802e00c62038050802f01bc028838b016e006c00a81eb00e600c41d5801720c21704448803b1ae5005e00b801d15cd00c6039801700de007405b81eb032e002c020907f020a027c0188b1f16860cb40bb80d7029604b40f381ff075100c605b80ed0ef2218c00d81971436003c2ea8052803f0184573401780de007402880b703d603b40388777106a005c02c809500be436c0cb84af010e2b84239848110de2b64502934906f6020c0c64017803a01440cb801f001e020c0ff8f3505c6005c156832a803f014403780b701da1ddc41a8071003a065c1d5807318524e1403c8c81085e4f6a00ec01d00a200540cb801f0062)) (q (ReplayFast.packedGroup 3 0x89400b400980020034003c001004a00140a880570342001c000812b011200f497a80f31326005c152824f02923cd402a8be71866394c7e28f04800b00040028017004a069c0ff82dd008e1dea002c00f00020014004802506720cec00b82dd0eca17ac2f68388800b00140038001002e3cd402a800b001b005c16e83390c561dea005d32b0db5001e199800580020092001c2951d39000600083b10022000c00b80010102020c0b28005038201b410e40058006005c00080110026002c040808304f600144a180f9031e4f72002c00300220004009800b003e2ddc09e838b00de03cc00382930009002e00b82d3002a) (q (ReplayFast.packedGroup 2 0x154008800b006604ac0908f4d00064caa005c333002e0b8c0088055001e094c005801b001900461ad8064801b005c0a48005000233ac681800701aa0022005c0050eb900260028009054219ca004c0050039001e002800101120a841488cf6800704ac00287f9049e000a002c00707ca0012003c0070012) (ReplayFast.packedGroup 1 0x54000802500060f941998005002e05241718055003e001c2a2932b0a56006c027800880070ccc002801705c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29155 : (runProg 6 (evenMask 217) (s29155,get4 s29155 0) p29155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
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
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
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
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h74 h82 h84 h86 h88 h96 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z791 79),(R (R Z4934 u20 20) u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2009 104),Z6244,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7119 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z176,Z3879,Z176,Z176⟩,⟨Z1280,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1280,Z1280⟩,⟨Z2261,Z6532,Z2261,Z2261⟩,⟨Z3093,Z7486,Z3093,Z3093⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4192 u20 20) u84 84) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1493,(R Z5381 u86 86),Z1493,Z1493⟩,⟨(R Z2503 u108 108),(R (R Z6743 u74 74) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3235 63),Z7702,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z643,Z4676,Z643,Z643⟩,⟨Z1812,Z5991,Z1812,Z1812⟩,⟨(R Z2672 u20 20),Z6944,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z5020,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R Z7151 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4000,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5241 u20 20) u84 84),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2339,Z6580,Z2339,Z2339⟩,⟨(R Z3122 u108 108),(R Z7592 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4246 u20 20) u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1520,Z5762,Z1520,Z1520⟩,⟨(R u113 Z2532 113),Z6827,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z7736 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,Z4716,Z688,Z688⟩,⟨(R Z1843 u40 40),Z6043,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2712 49),Z6986,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R (R Z5065 u20 20) u84 84),Z1075,Z1075⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6431 u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z2997 106),Z7333,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4054 u20 20) u84 84),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1376,(R (R Z5273 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u106 Z2380 106),Z6623,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3175,Z7649,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z4364,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5828,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6852,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7848 u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4778 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1893 u38 38),Z6087,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,(R Z7057 u74 74),Z2768,Z2768⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),Z5154,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2229,Z6488,Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z7426,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4122 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1430,(R (R Z5306 u20 20) u84 84),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6696,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,(R Z7680 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z590,Z4560,Z590,Z590⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5882 u74 74),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2621 113),(R Z6895 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3352⟩,⟨⟨(R u79 Z751 79),Z4897,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6135 u74 74),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2840 127),(R (R Z7102 u74 74) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4946 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6255,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7125 u74 74),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z189,Z3884,Z189,Z189⟩,⟨(R Z1286 u90 90),(R (R (R Z5204 u20 20) u84 84) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2266 u42 42),Z6547,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3097,Z7569,Z3097,Z3097⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4214 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1497 u95 95),(R Z5408 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2514 49),Z6768,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3240 63),(R Z7707 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4686,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z5999,Z1817,Z1817⟩,⟨Z2684,Z6971,Z2684,Z2684⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3745,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5034,Z1023,Z1023⟩,⟨(R Z2105 u42 42),Z6312,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2946 113),(R (R Z7166 u74 74) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4020,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z5245 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2344,Z6591,Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z7630,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4266 u86 86),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u96 Z1542 96),Z5775,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2536 113),Z6831,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z7760 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z692,Z4726,Z692,Z692⟩,⟨(R u104 Z1850 104),Z6055,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2732 113),Z6991,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z1086,(R (R Z5070 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6444,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u106 Z3008 106),Z7341,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u102 Z288 102),Z4084,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1388 u95 95),(R (R Z5288 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2384,(R Z6656 u108 108),Z2384,Z2384⟩,⟨Z3195,(R Z7655 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z565,Z4456,Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5857,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6877 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3318⟩,⟨⟨(R u15 Z734 15),(R (R Z4782 u20 20) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),Z6096,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2781,(R Z7071 u74 74),Z2781,Z2781⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,Z5168,Z1174,Z1174⟩,⟨(R Z2237 u108 108),Z6496,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),Z7432,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,⟨Z1468,(R (R Z5310 u20 20) u84 84),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6711,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,Z7684,Z3221,Z3221⟩⟩,⟨⟨(R Z612 u74 74),Z4580,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1782,(R Z5934 u108 108),Z1782,Z1782⟩,⟨(R u113 Z2632 113),(R Z6899 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3372⟩,⟨⟨(R u15 Z759 15),Z4916,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6147 u74 74),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2849 127),(R Z7106 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z4951 u86 86),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u104 Z2065 104),Z6264,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2903 88),(R Z7131 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z193 u84 84),Z3959,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5209 u20 20) u84 84),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2303,Z6555,Z2303,Z2303⟩,⟨Z3108,Z7576,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4224 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1506 26),(R Z5417 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6806,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3247 63),(R Z7724 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4696,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1822,(R Z6012 u108 108),Z1822,Z1822⟩,⟨(R Z2695 u84 84),Z6976,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3460⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3759,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1048 u17 17),Z5049,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2112 106),Z6344,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2955 113),(R Z7172 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z4034,Z247,Z247⟩,⟨Z1363,(R (R Z5253 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2351,Z6600,Z2351,Z2351⟩,⟨(R u127 Z3152 127),(R Z7638 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4298 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5781,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6837,Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R Z7787 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z711,Z4745,Z711,Z711⟩,⟨(R u104 Z1857 104),Z6067,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2743 113),Z7007,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,(R Z5084 u86 86),Z1096,Z1096⟩,⟨Z2192,Z6456,Z2192,Z2192⟩,⟨(R u63 Z3024 63),Z7351,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4100,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1393 u95 95),(R (R Z5298 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u102 Z2388 102),Z6668,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3201,(R Z7662 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z578,Z4492,Z578,Z578⟩,⟨(R (R Z1733 u38 38) u42 42),Z5863,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2575 113),Z6883,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3322⟩,⟨⟨(R u15 Z741 15),(R Z4789 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z6112 u74 74),Z1923,Z1923⟩,⟨(R u102 Z2796 102),(R Z7080 u74 74),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3591⟩⟩,⟨⟨⟨Z146,Z3863,Z146,Z146⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5182,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2247,(R Z6516 u108 108),Z2247,Z2247⟩,⟨Z3074,Z7440,Z3074,Z3074⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4174,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1478,(R Z5342 u86 86),Z1478,Z1478⟩,⟨Z2454,Z6720,Z2454,Z2454⟩,⟨Z3225,Z7691,Z3225,Z3225⟩⟩,⟨⟨(R Z616 u108 108),Z4628,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1788,(R Z5959 u74 74),Z1788,Z1788⟩,⟨(R u113 Z2636 113),Z6921,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3392⟩,⟨⟨(R u15 Z765 15),(R (R Z4922 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R Z6155 u74 74),Z1977,Z1977⟩,⟨Z2859,(R Z7110 u74 74),Z2859,Z2859⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z5016,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6280,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2920 49),(R Z7137 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3982 u20 20) u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z5219 u20 20) u84 84),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2318,Z6564,Z2318,Z2318⟩,⟨(R Z3118 u108 108),Z7584,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4238 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,Z5611,Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6819,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),Z7728,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z676,Z4706,Z676,Z676⟩,⟨Z1832,Z6027,Z1832,Z1832⟩,⟨(R Z2699 u84 84),Z6980,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2167 106),Z6412,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u26 Z2972 26),Z7320,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z269 u38 38),Z4044,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1369,(R (R Z5257 u20 20) u84 84),Z1369,Z1369⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6612 u108 108),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),Z7643,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4332,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5785,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6844,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3293 127),(R Z7809 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z721,Z4762,Z721,Z721⟩,⟨Z1871,Z6079,Z1871,Z1871⟩,⟨Z2753,Z7034,Z2753,Z2753⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),Z5149,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2204,(R Z6475 u108 108),Z2204,Z2204⟩,⟨Z3042,Z7412,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z315 15),Z4112,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1404,(R (R Z5302 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6683 u108 108),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3210,Z7674,Z3210,Z3210⟩⟩,⟨⟨Z582,Z4502,Z582,Z582⟩,⟨(R (R Z1737 u38 38) u42 42),Z5870,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),(R Z6890 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3326⟩,⟨⟨(R u79 Z746 79),Z4879,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6124 u74 74),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2815 63),(R Z7097 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3596⟩⟩,⟨⟨⟨Z163,Z3874,Z163,Z163⟩,⟨(R u26 Z1238 26),Z5192,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2251,Z6524,Z2251,Z2251⟩,⟨Z3087,Z7451,Z3087,Z3087⟩⟩,⟨⟨(R u104 Z386 104),Z4184,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1482,(R Z5377 u86 86),Z1482,Z1482⟩,⟨(R Z2476 u40 40),(R Z6736 u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3229,Z7695,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z622 15),Z4638,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1799,Z5983,Z1799,Z1799⟩,⟨Z2664,Z6936,Z2664,Z2664⟩,Z3397⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z4929 u20 20) u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2002 u40 40),(R Z6163 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2881 u24 24),(R Z7115 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4935 u20 20) u84 84),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2010 104),Z6248,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2886,(R Z7120 u74 74),Z2886,Z2886⟩⟩,⟨⟨Z182,Z3880,Z182,Z182⟩,⟨(R Z1282 u90 90),(R (R (R Z5200 u20 20) u84 84) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2262,Z6535,Z2262,Z2262⟩,⟨Z3094,Z7488,Z3094,Z3094⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4194 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1494 u95 95),(R Z5393 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2509 49),(R Z6745 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),Z7703,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4678,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1813,Z5992,Z1813,Z1813⟩,⟨(R Z2673 u20 20),Z6945,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z965 u84 84),Z5030,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2095,Z6304,Z2095,Z2095⟩,⟨(R u49 Z2932 49),(R (R Z7163 u74 74) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4002,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5242 u20 20) u84 84),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2340,(R Z6583 u108 108),Z2340,Z2340⟩,⟨(R Z3123 u108 108),Z7595,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4247 u20 20) u84 84),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u96 Z1529 96),Z5763,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2533 113),Z6828,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),Z7737,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z689,Z4718,Z689,Z689⟩,⟨(R u104 Z1845 104),Z6044,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2719 49),(R Z6987 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z1081 18),(R (R Z5067 u20 20) u84 84),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6432 u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3002,Z7334,Z3002,Z3002⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4056 u20 20) u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1381,(R (R Z5274 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u106 Z2381 106),Z6624,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3177,Z7650,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4432,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5834,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6853,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7851,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4779 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1894 u38 38),Z6088,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),(R Z7067 u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),Z5155,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2230,Z6491,Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z7428,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4124 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 Z1439 96),(R (R Z5307 u20 20) u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6699,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3216,(R Z7681 u108 108),Z3216,Z3216⟩⟩,⟨⟨Z591,Z4568,Z591,Z591⟩,⟨Z1765,Z5890,Z1765,Z1765⟩,⟨(R u113 Z2622 113),(R (R Z6896 u74 74) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3355⟩,⟨⟨(R u79 Z753 79),Z4898,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6136 u74 74),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2841 127),(R Z7103 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4947 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6256,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 Z2897 104),(R Z7126 u74 74),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z190 u84 84),Z3885,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1287,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1287,Z1287⟩,⟨(R Z2268 u42 42),Z6548,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3099,Z7572,Z3099,Z3099⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4215 u20 20) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1499 u95 95),(R Z5411 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2515 49),Z6781,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z7709,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4688,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1818,Z6000,Z1818,Z1818⟩,⟨Z2687,Z6972,Z2687,Z2687⟩,Z3455⟩⟩,⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨Z1025,Z5043,Z1025,Z1025⟩,⟨(R Z2107 u42 42),(R Z6332 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2947 113),(R Z7169 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4026,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1356,(R (R Z5246 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2345,Z6595,Z2345,Z2345⟩,⟨(R u63 Z3136 63),Z7633,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4276 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5777,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),(R Z6834 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),Z7763,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,Z4728,Z694,Z694⟩,⟨(R u104 Z1851 104),Z6059,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2733 113),(R Z6996 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1093 18),(R (R Z5071 u20 20) u84 84),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z6448,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R Z3013 u90 90),Z7343,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 Z291 102),Z4090,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1389 u95 95),(R (R Z5289 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6659,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3197,Z7657,Z3197,Z3197⟩⟩,⟨⟨Z567,Z4460,Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5858,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z6878,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3319⟩,⟨⟨(R u15 Z735 15),(R (R Z4783 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1905 102),Z6099,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),(R Z7073 u74 74),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1181 u95 95),Z5178,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2238 u108 108),Z6499,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),Z7433,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,Z4160,Z354,Z354⟩,⟨Z1469,(R (R Z5311 u20 20) u84 84),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6713 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3222,Z7685,Z3222,Z3222⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4584,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1783,Z5938,Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R Z6900 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3375⟩,⟨⟨(R u15 Z760 15),Z4917,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6148 u74 74),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2850 127),(R Z7107 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z4956,Z917,Z917⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6272,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7132 u74 74) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z194,Z3976,Z194,Z194⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5212 u20 20) u84 84),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2304,Z6556,Z2304,Z2304⟩,⟨Z3110,Z7577,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4230 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1507 26),Z5471,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2525 113),Z6807,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),(R Z7725 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4698,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1826,Z6016,Z1826,Z1826⟩,⟨(R Z2696 u84 84),(R Z6977 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u17 17),Z5050,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u106 Z2113 106),Z6404,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2956 113),Z7295,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,Z4036,Z249,Z249⟩,⟨Z1364,(R (R Z5254 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2352,Z6607,Z2352,Z2352⟩,⟨(R u127 Z3153 127),Z7640,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4300 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5782,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2542 49),Z6838,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R Z7788 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z718 u74 74),Z4746,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1860,Z6068,Z1860,Z1860⟩,⟨(R u113 Z2744 113),(R Z7027 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,(R Z5087 u86 86),Z1129,Z1129⟩,⟨Z2193,Z6459,Z2193,Z2193⟩,⟨(R u63 Z3025 63),Z7352,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4104,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1394,(R (R Z5299 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u102 Z2389 102),Z6672,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3203,Z7663,Z3203,Z3203⟩⟩,⟨⟨Z579,Z4494,Z579,Z579⟩,⟨(R (R Z1734 u38 38) u42 42),Z5864,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2594,(R Z6886 u74 74),Z2594,Z2594⟩,Z3323⟩,⟨⟨(R u79 Z742 79),(R Z4795 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6119 u74 74),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2801 u86 86),(R Z7081 u74 74),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3593⟩⟩,⟨⟨⟨Z148,Z3866,Z148,Z148⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5183,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2248,Z6519,Z2248,Z2248⟩,⟨Z3079,Z7441,Z3079,Z3079⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4176,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1479,(R Z5353 u86 86),Z1479,Z1479⟩,⟨Z2466,(R Z6726 u108 108),Z2466,Z2466⟩,⟨Z3226,(R Z7692 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4632,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1789,(R Z5960 u74 74),Z1789,Z1789⟩,⟨Z2645,Z6930,Z2645,Z2645⟩,Z3393⟩,⟨⟨(R u15 Z767 15),(R (R Z4924 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1989,(R Z6156 u74 74),Z1989,Z1989⟩,⟨Z2860,(R Z7112 u74 74),Z2860,Z2860⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z5017,Z960,Z960⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6283,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2921 49),(R Z7142 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z3984 u20 20) u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1300 26),(R (R Z5220 u20 20) u84 84),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2319,Z6567,Z2319,Z2319⟩,⟨Z3119,Z7585,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4240 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1517 26),Z5670,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2529 113),(R Z6824 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z7730,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z678,Z4710,Z678,Z678⟩,⟨Z1833,(R Z6031 u74 74),Z1833,Z1833⟩,⟨Z2700,Z6981,Z2700,Z2700⟩,Z3488⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3764,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1071 u86 86),(R (R Z5060 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2168 106),Z6416,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u26 Z2978 26),Z7321,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z270 u38 38),Z4046,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1370,(R (R Z5269 u20 20) u84 84),Z1370,Z1370⟩,⟨(R (R Z2370 u38 38) u42 42),Z6615,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),Z7644,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4340,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5786,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2546 49),Z6845,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7843 u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4768 u20 20) u84 84) u86 86),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1885,Z6080,Z1885,Z1885⟩,⟨Z2757,Z7036,Z2757,Z2757⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),Z5151,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2211,(R Z6476 u108 108),Z2211,Z2211⟩,⟨(R u127 Z3045 127),Z7423,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4114,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1410 26),(R (R Z5303 u20 20) u84 84),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u106 Z2393 106),(R Z6684 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3211,Z7676,Z3211,Z3211⟩⟩,⟨⟨Z585,Z4504,Z585,Z585⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5871,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2608 49),(R Z6891 u74 74),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3327⟩,⟨⟨(R u79 Z747 79),Z4890,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1956 102),(R Z6128 u74 74),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),(R Z7098 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3613⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3875,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1239 26),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2252,Z6527,Z2252,Z2252⟩,⟨Z3088,Z7459,Z3088,Z3088⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4188,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1490,(R Z5378 u86 86),Z1490,Z1490⟩,⟨Z2477,(R Z6737 u74 74),Z2477,Z2477⟩,⟨(R u63 Z3232 63),Z7696,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4640,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1800,Z5984,Z1800,Z1800⟩,⟨Z2668,Z6937,Z2668,Z2668⟩,Z3399⟩,⟨⟨(R u79 Z788 79),(R (R Z4931 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2004 104),(R Z6164 u74 74),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7116 u74 74),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4936 u20 20) u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2029,Z6249,Z2029,Z2029⟩,⟨(R u88 Z2889 88),(R (R Z7123 u74 74) u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z185,Z3881,Z185,Z185⟩,⟨(R Z1283 u90 90),(R (R (R Z5202 u20 20) u84 84) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2263 u42 42),Z6536,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3095,Z7567,Z3095,Z3095⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4202 u20 20) u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1495 u95 95),(R Z5404 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2510 49),(R Z6746 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),Z7704,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4680,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1814,Z5995,Z1814,Z1814⟩,⟨Z2678,Z6959,Z2678,Z2678⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),Z5031,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2096,Z6308,Z2096,Z2096⟩,⟨(R u113 Z2940 113),(R (R Z7164 u74 74) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4012,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5243 u20 20) u84 84),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2342,(R Z6584 u108 108),Z2342,Z2342⟩,⟨Z3124,Z7596,Z3124,Z3124⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4250 u20 20) u84 84),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u96 Z1530 96),Z5766,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2534 113),Z6829,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z7738,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z690,Z4720,Z690,Z690⟩,⟨Z1847,Z6051,Z1847,Z1847⟩,⟨(R u113 Z2727 113),Z6989,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z1082 18),(R (R Z5068 u20 20) u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z6435,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u106 Z3003 106),(R Z7338 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u102 Z282 102),Z4064,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1382,(R (R Z5275 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u102 Z2382 102),Z6627,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3191,Z7651,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z556 79),Z4438,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5853,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6875 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7852,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4780 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),Z6091,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2776 u38 38),(R Z7069 u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),Z5156,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2235,Z6492,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R Z7429 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4126 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5308 u20 20) u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6700,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3218,Z7682,Z3218,Z3218⟩⟩,⟨⟨Z599,Z4572,Z599,Z599⟩,⟨Z1770,Z5902,Z1770,Z1770⟩,⟨(R u113 Z2623 113),(R Z6897 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3357⟩,⟨⟨(R u79 Z755 79),(R (R Z4904 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6139 u74 74),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2846 127),(R Z7104 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3697,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u26 (R u18 Z881 18) 26),(R Z4948 u86 86),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6260,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u88 Z2898 88),(R Z7127 u74 74),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z191 u84 84),Z3886,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2295,(R Z6551 u108 108),Z2295,Z2295⟩,⟨Z3101,(R Z7573 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z406,(R (R Z4216 u20 20) u84 84),Z406,Z406⟩,⟨Z1500,(R Z5413 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2516 49),Z6782,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3244 63),Z7721,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4692,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1820,Z6008,Z1820,Z1820⟩,⟨Z2690,Z6973,Z2690,Z2690⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u17 17),Z5045,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2108 u42 42),Z6335,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2952 113),(R Z7170 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4030,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1357,(R (R Z5248 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2347,Z6596,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z7634,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R Z4282 u86 86),Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5778,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6835,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),Z7766,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z695,Z4732,Z695,Z695⟩,⟨Z1854,Z6060,Z1854,Z1854⟩,⟨(R u113 Z2738 113),Z6999,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z1094 18),(R (R Z5072 u20 20) u84 84),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2189,Z6452,Z2189,Z2189⟩,⟨Z3018,(R Z7348 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z294 u86 86),Z4092,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1390 u95 95),(R (R Z5290 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2386 106),Z6660,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3199,Z7658,Z3199,Z3199⟩⟩,⟨⟨Z569,Z4464,Z569,Z569⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5859,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6881,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3320⟩,⟨⟨(R u15 Z736 15),(R Z4786 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1906 102),(R Z6107 u74 74),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2790,(R Z7076 u74 74),Z2790,Z2790⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5179,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2240 u108 108),Z6500,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,Z7434,Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4168,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1470,(R (R Z5312 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6716,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3223,Z7687,Z3223,Z3223⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4588,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1786,Z5955,Z1786,Z1786⟩,⟨(R u113 Z2634 113),Z6917,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3378⟩,⟨⟨(R u15 Z762 15),Z4920,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1967 102),(R (R Z6151 u74 74) u108 108),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2852 127),(R Z7108 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z939 u17 17) u20 20),Z5013,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6275 u108 108),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7134 u74 74),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3978,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5214 u20 20) u84 84),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2313,Z6559,Z2313,Z2313⟩,⟨Z3112,Z7578,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4232 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1508,Z5486,Z1508,Z1508⟩,⟨(R u113 Z2526 113),Z6815,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R Z7726 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,Z4700,Z669,Z669⟩,⟨Z1827,Z6019,Z1827,Z1827⟩,⟨(R Z2697 u84 84),Z6978,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,Z5052,Z1063,Z1063⟩,⟨(R u106 Z2115 106),Z6408,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2958 113),Z7296,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,Z4038,Z258,Z258⟩,⟨Z1366,(R (R Z5255 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2358,Z6608,Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z7641,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4302 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5783,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2543 49),Z6839,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z7791,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4751 u20 20) u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u104 Z1863 104),Z6071,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2745 113),(R Z7028 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1150 u24 24),Z5096,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2197,Z6460,Z2197,Z2197⟩,⟨(R u63 Z3031 63),Z7397,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4106,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1397 26),(R (R Z5300 u20 20) u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2390,(R Z6676 u108 108),Z2390,Z2390⟩,⟨Z3208,Z7665,Z3208,Z3208⟩⟩,⟨⟨Z580,Z4498,Z580,Z580⟩,⟨(R Z1735 u38 38),Z5865,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2595 49),(R Z6888 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3324⟩,⟨⟨(R u79 Z743 79),Z4807,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6120 u74 74),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2806,(R Z7095 u74 74),Z2806,Z2806⟩,Z3594⟩⟩,⟨⟨⟨Z150,Z3868,Z150,Z150⟩,⟨Z1235,Z5185,Z1235,Z1235⟩,⟨Z2249,Z6520,Z2249,Z2249⟩,⟨Z3085,Z7442,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z382 88),Z4178,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1480,(R Z5374 u86 86),Z1480,Z1480⟩,⟨Z2467,Z6729,Z2467,Z2467⟩,⟨Z3227,Z7693,Z3227,Z3227⟩⟩,⟨⟨Z618,Z4634,Z618,Z618⟩,⟨Z1791,Z5968,Z1791,Z1791⟩,⟨Z2647,Z6934,Z2647,Z2647⟩,Z3394⟩,⟨⟨(R u79 Z785 79),(R (R Z4925 u20 20) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1990,(R Z6159 u74 74),Z1990,Z1990⟩,⟨Z2870,(R (R Z7113 u74 74) u108 108),Z2870,Z2870⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,Z5018,Z961,Z961⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6288,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2926 49),(R Z7144 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3986 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z5237 u20 20) u84 84),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2327,Z6571,Z2327,Z2327⟩,⟨(R Z3120 u108 108),Z7586,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4242 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1518 26),Z5694,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2530 113),Z6825,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z7731,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,Z4712,Z682,Z682⟩,⟨Z1834,(R Z6032 u74 74),Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6982,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),(R (R Z5061 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2170 106),Z6420,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2992,Z7330,Z2992,Z2992⟩⟩,⟨⟨(R Z271 u38 38),Z4048,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1371,(R (R Z5271 u20 20) u84 84),Z1371,Z1371⟩,⟨(R (R Z2373 u38 38) u42 42),Z6616,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),Z7646,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4348,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5788,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2547 49),Z6846,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R Z7846 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4771 u20 20) u84 84),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1886,(R Z6083 u108 108),Z1886,Z1886⟩,⟨Z2764,(R Z7055 u74 74),Z2764,Z2764⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),Z5152,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2212,Z6477,Z2212,Z2212⟩,⟨(R u127 Z3049 127),Z7424,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4116,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 Z1426 96),(R (R Z5304 u20 20) u84 84),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u102 Z2394 102),(R Z6688 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3212,(R Z7678 u108 108),Z3212,Z3212⟩⟩,⟨⟨Z587,Z4510,Z587,Z587⟩,⟨(R u102 Z1751 102),Z5872,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2609 49),(R Z6892 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3328⟩,⟨⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1957 102),(R Z6131 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2834 127),(R Z7099 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3620⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3876,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 Z1241 26),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2259,Z6528,Z2259,Z2259⟩,⟨Z3091,(R Z7481 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z390,(R (R (R Z4190 u20 20) u84 84) u86 86),Z390,Z390⟩,⟨Z1491,(R Z5379 u86 86),Z1491,Z1491⟩,⟨(R Z2478 u40 40),(R Z6738 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),Z7697,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4642,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1808,Z5987,Z1808,Z1808⟩,⟨(R Z2670 u20 20),(R Z6941 u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3412⟩,⟨⟨(R u79 Z789 79),(R (R Z4932 u20 20) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2006 104),(R Z6168 u74 74),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7117 u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4942 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6252,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u88 Z2892 88),(R Z7124 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z188 u84 84),Z3882,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1285 u90 90),(R (R (R Z5203 u20 20) u84 84) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2264 u42 42),Z6539,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3096,Z7568,Z3096,Z3096⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4206 u20 20) u84 84),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1496 u95 95),(R Z5406 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2511 49),(R Z6747 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),Z7706,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4682,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1815,Z5996,Z1815,Z1815⟩,⟨Z2681,Z6960,Z2681,Z2681⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5032,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2104 u42 42),Z6311,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2943 113),(R (R Z7165 u74 74) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4018,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1311 26),(R (R Z5244 u20 20) u84 84),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2343,Z6588,Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R Z7626 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4252 u20 20) u84 84),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1536,Z5774,Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z6830,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7759 u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z691,Z4724,Z691,Z691⟩,⟨Z1848,Z6052,Z1848,Z1848⟩,⟨(R u113 Z2731 113),Z6990,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3793,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u18 Z1083 18),(R (R Z5069 u20 20) u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z6436,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u106 Z3005 106),Z7339,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u102 Z286 102),Z4072,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1383,(R (R Z5276 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u102 Z2383 102),(R Z6655 u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3194,Z7652,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),Z4454,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5855,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),(R Z6876 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3317⟩,⟨⟨(R u15 Z732 15),(R (R Z4781 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z6095,Z1897,Z1897⟩,⟨(R Z2778 u38 38),(R Z7070 u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,Z5167,Z1171,Z1171⟩,⟨(R Z2236 u108 108),Z6495,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),Z7431,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4142,Z349,Z349⟩,⟨Z1447,(R (R Z5309 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6703,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,Z7683,Z3220,Z3220⟩⟩,⟨⟨Z608,Z4576,Z608,Z608⟩,⟨Z1771,Z5930,Z1771,Z1771⟩,⟨(R u113 Z2624 113),(R Z6898 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3359⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4911,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6140 u74 74),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2847 127),(R Z7105 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 (R u18 Z882 18) 26),(R Z4950 u86 86),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u104 Z2061 104),Z6263,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7128 u74 74),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z3907 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u26 Z1291 26),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2300,(R Z6552 u108 108),Z2300,Z2300⟩,⟨Z3106,Z7575,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4222 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1505 26),(R Z5414 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2518 49),Z6791,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3245 63),(R Z7723 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4694,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1821,(R Z6011 u108 108),Z1821,Z1821⟩,⟨Z2694,Z6974,Z2694,Z2694⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u17 17),Z5047,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2110 106),Z6336,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2953 113),(R Z7171 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,Z4032,Z244,Z244⟩,⟨Z1362,(R (R Z5252 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2348,Z6599,Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z7637,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4294 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5779,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6836,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z7768,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z705,(R (R Z4734 u20 20) u84 84),Z705,Z705⟩,⟨(R u104 Z1856 104),Z6063,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2739 113),(R Z7004 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1095 18),(R Z5083 u86 86),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2191,Z6455,Z2191,Z2191⟩,⟨(R u63 Z3019 63),Z7349,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,⟨(R Z1392 u95 95),(R (R Z5291 u20 20) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2387 106),Z6667,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3200,Z7661,Z3200,Z3200⟩⟩,⟨⟨Z574,Z4482,Z574,Z574⟩,⟨Z1712,Z5862,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6882,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3321⟩,⟨⟨(R u15 Z737 15),(R Z4787 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,(R Z6108 u74 74),Z1911,Z1911⟩,⟨(R u102 Z2793 102),(R (R Z7077 u74 74) u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5180,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨Z3071,(R Z7439 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4170,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1471,(R Z5317 u86 86),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6719,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,Z7688,Z3224,Z3224⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4626,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1787,Z5956,Z1787,Z1787⟩,⟨(R u113 Z2635 113),Z6920,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3380⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4921 u20 20) u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1975 102),(R (R Z6152 u74 74) u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2855,(R Z7109 u74 74),Z2855,Z2855⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z5015,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6276 u108 108),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2912,(R Z7136 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z3980,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1298 26),(R (R Z5218 u20 20) u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2317,Z6563,Z2317,Z2317⟩,⟨Z3115,(R Z7583 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4234 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1509,Z5495,Z1509,Z1509⟩,⟨(R u113 Z2527 113),Z6818,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),Z7727,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨Z1828,Z6023,Z1828,Z1828⟩,⟨(R Z2698 u84 84),Z6979,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3465⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3762,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1065,Z5053,Z1065,Z1065⟩,⟨Z2135,Z6411,Z2135,Z2135⟩,⟨Z2965,Z7305,Z2965,Z2965⟩⟩,⟨⟨Z261,Z4040,Z261,Z261⟩,⟨Z1367,(R (R Z5256 u20 20) u84 84),Z1367,Z1367⟩,⟨Z2364,(R Z6611 u108 108),Z2364,Z2364⟩,⟨(R u127 Z3162 127),Z7642,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4310 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5784,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2544 49),(R Z6843 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),Z7796,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z720 u74 74),Z4758,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1868 u108 108),Z6072,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2750,(R Z7029 u108 108),Z2750,Z2750⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1151 u24 24),Z5137,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2198,Z6472,Z2198,Z2198⟩,⟨(R u63 Z3037 63),Z7411,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4108,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1398 26),(R (R Z5301 u20 20) u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6679 u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3209,Z7666,Z3209,Z3209⟩⟩,⟨⟨Z581,Z4500,Z581,Z581⟩,⟨(R Z1736 u42 42),Z5868,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2597 49),(R Z6889 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3325⟩,⟨⟨(R u79 Z744 79),Z4832,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6123 u74 74),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2814 63),(R Z7096 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3595⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,⟨(R u26 Z1236 26),Z5188,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2250,Z6521,Z2250,Z2250⟩,⟨Z3086,Z7443,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z385 88),Z4180,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1481,(R Z5376 u86 86),Z1481,Z1481⟩,⟨(R Z2475 u40 40),(R Z6735 u74 74),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3228,Z7694,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z621 15),Z4636,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1796,Z5980,Z1796,Z1796⟩,⟨Z2652,Z6935,Z2652,Z2652⟩,Z3395⟩,⟨⟨(R u79 Z786 79),(R (R Z4927 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2001 u40 40),(R Z6160 u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),(R Z7114 u74 74),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z5019,Z962,Z962⟩,⟨(R u104 Z2081 104),Z6291,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2927 49),(R Z7146 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5239 u20 20) u84 84),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2331,Z6572,Z2331,Z2331⟩,⟨(R Z3121 u108 108),Z7587,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4244 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1519 26),Z5704,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2531 113),Z6826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),Z7732,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z684,Z4714,Z684,Z684⟩,⟨Z1838,Z6040,Z1838,Z1838⟩,⟨(R u49 Z2707 49),Z6983,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3767,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1074 u86 86),(R (R Z5063 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2179 106),Z6428,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2994 106),Z7332,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z272 u38 38),Z4052,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1375,(R (R Z5272 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6619,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3166 127),(R Z7647 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4356,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5824,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6851 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3296 127),(R Z7847 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4774 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1892 u38 38),(R Z6084 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2766,(R Z7056 u74 74),Z2766,Z2766⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),Z5153,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,Z6484,Z2214,Z2214⟩,⟨(R u127 Z3050 127),Z7425,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4120,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 Z1427 96),(R (R Z5305 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2401,Z6695,Z2401,Z2401⟩,⟨Z3214,(R Z7679 u108 108),Z3214,Z3214⟩⟩,⟨⟨Z588,Z4558,Z588,Z588⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5874,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2610 49),(R Z6893 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3351⟩,⟨⟨(R u79 Z750 79),Z4896,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1960 102),(R Z6132 u74 74),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2837 127),(R Z7101 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3632⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3877,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u26 Z1242 26),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2260,Z6531,Z2260,Z2260⟩,⟨Z3092,Z7484,Z3092,Z3092⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4191 u20 20) u84 84) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1492,(R Z5380 u86 86),Z1492,Z1492⟩,⟨(R Z2479 u40 40),(R Z6739 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),(R Z7700 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4644,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1811,Z5988,Z1811,Z1811⟩,⟨(R Z2671 u20 20),Z6943,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3418⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4933 u20 20) u84 84),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z2007 104),Z6236,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7118 u74 74),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29155 ok29155)
