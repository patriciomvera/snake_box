import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s14573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7748371182666264117268) (lf 90117) (lf 90117)) (lf 1466419) (lf 7986667575) (lf 92364614205456)) (node (node (lf 42334217707533) (lf 909817289648865316) (lf 42334217707533) (lf 42334217707533)) (lf 68723570860061) (lf 3326229) (lf 1134992876326813724)) (node (node (lf 1286173) (lf 1062947375842623538) (lf 1286173) (lf 1286173)) (lf 137453652033690) (lf 3162467) (lf 909804095508938760)) (node (node (lf 7046897705) (lf 1099008059235991620) (lf 7046897705) (lf 7046897705)) (lf 7315742795) (lf 756694358065217564) (lf 666609716838957068))) (node (node (node (lf 1204363) (lf 828743701471100948) (lf 1204363) (lf 1204363)) (lf 16443187365) (lf 16980599019) (lf 102259682131984)) (node (node (lf 5301723147) (lf 9002956954059747770404) (lf 5301723147) (lf 5301723147)) (lf 97926681115943859833552900) (lf 3260711) (lf 981877085260431400)) (node (node (lf 1269903) (lf 1098979471933276216) (lf 1269903) (lf 1269903)) (lf 876647) (lf 3211631) (lf 1098968476816801800)) (node (node (lf 102815948431499) (lf 1099008059235991656) (lf 102815948431499) (lf 102815948431499)) (lf 68726792233005) (lf 102265520750650) (lf 8707610877302113878028))) (node (node (node (lf 4630814725) (lf 1098959680724041748) (lf 4630814725) (lf 4630814725)) (lf 135801968418983) (lf 114852675792889672658288700) (lf 92366493253656)) (node (node (lf 14161436819) (lf 801734196724121642) (lf 14161436819) (lf 14161436819)) (lf 59928551710733) (lf 3391803) (lf 94565516886060)) (node (node (lf 1351717) (lf 129749620391996) (lf 1351717) (lf 1351717)) (lf 8929278100447367282850) (lf 3375485) (lf 101159096745992)) (node (lf 3020201997) (lf 13503521126143666995278) (lf 13086933070) (lf 828739303424589836))) (node (node (node (lf 2885787659) (lf 747687702660694052) (lf 2885787659) (lf 2885787659)) (lf 1531963) (lf 1056889) (lf 8043537106642709839900)) (node (node (lf 18143619751945) (lf 909820590197129258) (lf 18143619751945) (lf 18143619751945)) (lf 51132995624981) (lf 3293509) (lf 138546787516492)) (node (node (lf 15503532199) (lf 111055641034820) (lf 15503532199) (lf 15503532199)) (lf 7449944167) (lf 107213926793232) (lf 111057654333448)) (node (lf 129753983254668) (lf 16846315699) (lf 94560952975376) (lf 1098955282677547020)))) (node (node (node (node (lf 155659) (lf 765693305077186580) (lf 155659) (lf 155659)) (lf 12282388627) (lf 66528440393833) (lf 819749693805658128)) (node (node (lf 81000834017453136398098442) (lf 1098968476816998436) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 68723570745373) (lf 3490077) (lf 774711502937882664)) (node (node (lf 51131384569877) (lf 8707773027779420438578) (lf 51131384569877) (lf 51131384569877)) (lf 68725718605909) (lf 3342691) (lf 81368424022024)) (node (node (lf 101166412513444) (lf 945866978596896842) (lf 101166412513444) (lf 101166412513444)) (lf 16040960235) (lf 837761900606865448) (lf 6272631652368769122316))) (node (node (node (lf 1597587) (lf 81368558567444) (lf 1597587) (lf 1597587)) (lf 134152768077988) (lf 16846250171) (lf 7516815376)) (node (node (lf 1140957193) (lf 1062939679261524004) (lf 1140957193) (lf 1140957193)) (lf 58829174300683) (lf 3260715) (lf 819749695282135084)) (node (node (lf 270365) (lf 1098979471933341752) (lf 270365) (lf 270365)) (lf 1892581) (lf 3178869) (lf 1062940778772611080)) (node (lf 8633913990596238000266) (lf 110016824881924623630434348) (lf 10939383884) (lf 765688907164893196))) (node (node (node (lf 90169886736517) (lf 8707773011286746021908) (lf 90169886736517) (lf 90169886736517)) (lf 1107986675685179542) (lf 139105000128748) (lf 94563100622872)) (node (node (lf 10182981044251920580612) (lf 8707691958588081111082) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 59929625468941) (lf 3277117) (lf 100063074943030)) (node (node (lf 10773348921001831055364) (lf 111057654333500) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 7047258181) (lf 3506557) (lf 111055640952840)) (node (lf 7315234829) (lf 7584194665) (lf 13087146068) (lf 909804095509331980))) (node (node (node (lf 5033517067) (lf 765702100633337892) (lf 5033517067) (lf 5033517067)) (lf 67623924949035) (lf 3219847) (lf 774704905331245084)) (node (node (lf 1269787) (lf 1062942977796407338) (lf 1269787) (lf 1269787)) (lf 64327672045637) (lf 3440975) (lf 138546787582064)) (node (node (lf 8486322021408760414342) (lf 111056849027140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6912794663) (lf 13086867472) (lf 6980075528)) (node (lf 15973302438) (lf 68727597867123) (lf 7516389392) (lf 9002920912068589207564)))) (node (node (node (node (lf 1138821) (lf 801722101559345172) (lf 1138821) (lf 1138821)) (lf 133603213598867) (lf 13872528070710259417144) (lf 94563637493776)) (node (node (lf 95118293049477) (lf 90166933356580) (lf 95118293049477) (lf 95118293049477)) (lf 565315) (lf 3522847) (lf 837761895305265192)) (node (node (lf 86322065875085) (lf 1062947375842918450) (lf 86322065875085) (lf 86322065875085)) (lf 68725718556749) (lf 3309929) (lf 1062930883167813640)) (node (node (lf 12349415588) (lf 1098989367538286666) (lf 12349415588) (lf 12349415588)) (lf 16040943819) (lf 981877088682983464) (lf 7453223273088327909388))) (node (node (node (lf 1409359877) (lf 1062930883168141332) (lf 1409359877) (lf 1409359877)) (lf 1499191) (lf 68727732019261) (lf 119852807913488)) (node (node (lf 10134659219) (lf 8707691956389057855526) (lf 10134659219) (lf 10134659219)) (lf 119860392116362) (lf 3277107) (lf 837764096207568940)) (node (node (lf 303139) (lf 1098979471933538360) (lf 303139) (lf 303139)) (lf 1876131) (lf 3252619) (lf 93463186325512)) (node (lf 3020251149) (lf 139104127590573) (lf 119857706909772) (lf 9002776796880513089548))) (node (node (node (lf 4765048839) (lf 9002956945263654748180) (lf 4765048839) (lf 4765048839)) (lf 3825655833) (lf 14093889000144529899614) (lf 100063611633688)) (node (node (lf 85771907383428) (lf 93465468174378) (lf 85771907383428) (lf 85771907383428)) (lf 1728595) (lf 3440961) (lf 1135009369000869946)) (node (node (lf 15369314469) (lf 115455700910140) (lf 15369314469) (lf 15369314469)) (lf 7315693605) (lf 3408255) (lf 134148203708424)) (node (lf 95119232770189) (lf 7852679219) (lf 13087211606) (lf 1062926485121630220))) (node (node (node (lf 13624254603) (lf 8707664933691781955620) (lf 13624254603) (lf 13624254603)) (lf 102816283967642) (lf 3293449) (lf 837755300651417628)) (node (node (lf 10537361547) (lf 97862709379122) (lf 10537361547) (lf 10537361547)) (lf 12618104422856248672278) (lf 3359063) (lf 129749620613180)) (node (node (lf 2751782921) (lf 115454895603780) (lf 2751782921) (lf 2751782921)) (lf 66528037642343) (lf 10939662352) (lf 6051198665889813790732)) (node (lf 368681) (lf 13724918087124272316500) (lf 837755296490422288) (lf 1098955282677727244)))) (node (node (node (node (lf 1138823) (lf 9002812830075578630164) (lf 1138823) (lf 1138823)) (lf 16443187379) (lf 8389615707) (lf 1135001672419213328)) (node (node (lf 94568470126730) (lf 909817291662245924) (lf 94568470126730) (lf 94568470126730)) (lf 1663171) (lf 3260709) (lf 1134999473396219944)) (node (node (lf 10537304204) (lf 945857082320977976) (lf 10537304204) (lf 10537304204)) (lf 778331) (lf 3244397) (lf 90163980304392)) (node (node (lf 90068884532266470469812234) (lf 1098993765584699474) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 9224444023324234301610) (lf 94568939651116) (lf 8707601870102859120652))) (node (node (node (lf 2483134469) (lf 945837291111743508) (lf 2483134469) (lf 2483134469)) (lf 11437512781245968597014) (lf 68727329366077) (lf 8053981200)) (node (node (lf 12013723795) (lf 91266444918822) (lf 12013723795) (lf 12013723795)) (lf 59928551710789) (lf 3424567) (lf 94566053675052)) (node (node (lf 1351843) (lf 4698177596) (lf 1351843) (lf 1351843)) (lf 1925315) (lf 3506553) (lf 97861098684424)) (node (lf 33538124898317) (lf 138554371817644) (lf 10939727948) (lf 9002812825677532119052))) (node (node (node (lf 9740061023700435124228) (lf 1062930883168501780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8120639529) (lf 16779231470) (lf 6346436651858344083484)) (node (node (lf 12282159251) (lf 93465468239914) (lf 12282159251) (lf 12282159251)) (lf 133055068520594) (lf 3178821) (lf 1135009369001230394)) (node (node (lf 1368103) (lf 134148203970620) (lf 1368103) (lf 1368103)) (lf 16443613413) (lf 3539327) (lf 6979878920)) (node (lf 95119165653132) (lf 16846332147) (lf 1135026965952036954) (lf 76971988516876))) (node (node (node (lf 7453250302387237781643) (lf 8707691955289546227748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1126002723126591642) (lf 3326221) (lf 1134992876326453276)) (node (node (lf 14698111123) (lf 97861233049650) (lf 14698111123) (lf 14698111123)) (lf 104576584825608357357961242) (lf 3391835) (lf 738667307118723080)) (node (node (lf 2751766537) (lf 129749620588612) (lf 2751766537) (lf 2751766537)) (lf 13282196226605860028456) (lf 10939367448) (lf 666609714691473420)) (node (lf 335889) (lf 138554908754148) (lf 1134992876326060048) (lf 6272631656766815633428))))) (node (node (node (node (node (lf 155653) (lf 9002749779680795328532) (lf 155653) (lf 155653)) (lf 11289920813158002606098) (lf 16577880247) (lf 92366493253648)) (node (node (lf 42334217805837) (lf 90166127984676) (lf 42334217805837) (lf 42334217805837)) (lf 4094009373) (lf 3375385) (lf 6862963506918730334248)) (node (node (lf 33537319477269) (lf 1098976173398458418) (lf 33537319477269) (lf 33537319477269)) (lf 137453651968154) (lf 3195235) (lf 1062926485121237000)) (node (node (lf 7046766601) (lf 111056849027142) (lf 7046766601) (lf 7046766601)) (lf 7315742763) (lf 107212853313564) (lf 666609717644263436))) (node (node (node (lf 1335435) (lf 8707691946493453205524) (lf 1335435) (lf 1335435)) (lf 16443187349) (lf 16980599003) (lf 102260219002896)) (node (node (lf 5301723143) (lf 90166933553188) (lf 5301723143) (lf 5301723143)) (lf 12027736546106338197510) (lf 3309863) (lf 92367030714408)) (node (node (lf 1237135) (lf 909828284765208632) (lf 1237135) (lf 1237135)) (lf 942183) (lf 3285391) (lf 828753594659684360)) (node (lf 12550758539) (lf 110016824881924623630630988) (lf 107214866579514) (lf 6789167508031340363788))) (node (node (node (lf 10000375941) (lf 1062930883168223252) (lf 10000375941) (lf 10000375941)) (lf 828762948696850582) (lf 114852675792889672121417788) (lf 92367030124568)) (node (node (lf 1220629) (lf 8707664936990316838954) (lf 1220629) (lf 1220629)) (lf 59929625468997) (lf 3440955) (lf 981879284283686956)) (node (node (lf 10773096719422698307588) (lf 134148203774012) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1876069) (lf 3391869) (lf 101162049536008)) (node (lf 7315234853) (lf 1958123) (lf 13087146062) (lf 8707691942095406694412))) (node (node (node (lf 5033271307) (lf 7453232293481722200100) (lf 5033271307) (lf 5033271307)) (lf 33539064487979) (lf 1056881) (lf 756690506821730332)) (node (node (lf 31337759285257) (lf 8707773023381373927466) (lf 31337759285257) (lf 31337759285257)) (lf 64327135158341) (lf 3342661) (lf 119854284357716)) (node (node (lf 12282290311) (lf 6174588996) (lf 12282290311) (lf 12282290311)) (lf 7986815079) (lf 107214866432016) (lf 1062960569982205960)) (node (lf 11476983951) (lf 16309182643) (lf 100059182202896) (lf 7748542315054057996300)))) (node (node (node (node (lf 548875) (lf 765693306687799316) (lf 548875) (lf 548875)) (lf 16308953267) (lf 70926621122665) (lf 837764092583575568)) (node (node (lf 81000834017453136196747268) (lf 909817289648930852) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 11658900734477227884572) (lf 3522845) (lf 9297933724652820332584)) (node (node (lf 51131384569869) (lf 97863514947634) (lf 51131384569869) (lf 51131384569869)) (lf 51133398294557) (lf 3178857) (lf 909808493555515400)) (node (node (lf 101166412513444) (lf 1062960569982353482) (lf 101166412513444) (lf 101166412513444)) (lf 16846266603) (lf 92369916117032) (lf 738667308729532428))) (node (node (node (lf 7158066364012550996100) (lf 909808493555843092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134152768077972) (lf 16846119099) (lf 8053686288)) (node (node (lf 10035172900632860393480) (lf 1098968476817358884) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 99740291233317385855918146) (lf 3326251) (lf 819749697698054188)) (node (node (lf 2214797329) (lf 909828285973217336) (lf 2214797329) (lf 2214797329)) (lf 1925349) (lf 3228021) (lf 1098969576328445960)) (node (lf 1417261) (lf 110016824868412175078228012) (lf 13086867532) (lf 765688908641288204))) (node (node (node (lf 1006706695) (lf 9002920916466635718676) (lf 1006706695) (lf 1006706695)) (lf 1107986125593821334) (lf 16980590836) (lf 94565516541976)) (node (node (lf 10182981046450943836164) (lf 93463052255274) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 61028197556295) (lf 3350935) (lf 100063075024950)) (node (node (lf 10773348923200854310916) (lf 1062960569982206012) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7047258149) (lf 3539325) (lf 6174507016)) (node (lf 33538124849165) (lf 8657969257) (lf 13087211604) (lf 945832893065166860))) (node (node (node (lf 9597722763) (lf 765702102780821540) (lf 9597722763) (lf 9597722763)) (lf 11585104750433446215706) (lf 3285391) (lf 837755297698627612)) (node (node (lf 3959660571) (lf 1098971775352242218) (lf 3959660571) (lf 3959660571)) (lf 51132995510293) (lf 3457359) (lf 6375833608)) (node (node (lf 1384489) (lf 111057654333508) (lf 1384489) (lf 1384489)) (lf 16040911015) (lf 13086916624) (lf 134148203970568)) (node (lf 15973302414) (lf 68727597867109) (lf 8053260304) (lf 945832893736435724)))) (node (node (node (node (lf 1204357) (lf 801722102096216084) (lf 1204357) (lf 1204357)) (lf 8929061901273685835922) (lf 2056315) (lf 94563771711504)) (node (node (lf 774704907278172292) (lf 1062939679261229092) (lf 774704907278172292) (lf 774704907278172292)) (lf 581699) (lf 3178789) (lf 837761897184313384)) (node (node (lf 86321998758028) (lf 1098976173398753330) (lf 86321998758028) (lf 86321998758028)) (lf 51132995575837) (lf 3342697) (lf 1098959680723648520)) (node (node (lf 10994520700901422022666) (lf 9003074068540780544074) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 16846250187) (lf 92369916395560) (lf 7748371178268217606156))) (node (node (node (lf 2483101701) (lf 1098959680723976212) (lf 2483101701) (lf 2483101701)) (lf 11437233557518980268054) (lf 70926889558125) (lf 7516880912)) (node (node (lf 10403094675) (lf 9002839861568947552294) (lf 10403094675) (lf 10403094675)) (lf 128656485138570) (lf 3309875) (lf 837764096744439852)) (node (node (lf 319523) (lf 1062950674377801784) (lf 319523) (lf 319523)) (lf 1925351) (lf 3375481) (lf 909820588183601160)) (node (lf 7315234859) (lf 138554371817700) (lf 119859854393420) (lf 801717703512834060))) (node (node (node (lf 11208351879) (lf 81370840530964) (lf 11208351879) (lf 11208351879)) (lf 8120639543) (lf 2056439) (lf 7516815384)) (node (node (lf 3691192343) (lf 1062942977796046890) (lf 3691192343) (lf 3691192343)) (lf 50033618231379) (lf 3506497) (lf 1135009369000935482)) (node (node (lf 11611185285) (lf 1098993765584617532) (lf 11611185285) (lf 11611185285)) (lf 7852564549) (lf 3441023) (lf 111055641018376)) (node (lf 130303739125925) (lf 8255332403) (lf 138551552344150) (lf 1098955282677465100))) (node (node (node (lf 11476787339) (lf 9002812838871671652388) (lf 11476787339) (lf 11476787339)) (lf 137451504287914) (lf 3326217) (lf 9297996768450533867548)) (node (node (lf 12550643867) (lf 97863514685490) (lf 12550643867) (lf 12550643867)) (lf 12618104422856248573974) (lf 3424599) (lf 111057654505546)) (node (node (lf 7046766631) (lf 115455700910148) (lf 7046766631) (lf 7046766631)) (lf 66527500754985) (lf 13087146000) (lf 6272559594774731063308)) (node (lf 368657) (lf 13724936101522781798484) (lf 85767007469584) (lf 1062926485121990668)))) (node (node (node (node (lf 1204359) (lf 828743699323617300) (lf 1204359) (lf 1204359)) (lf 12013838485) (lf 8389615675) (lf 100060658843664)) (node (node (lf 94568470126724) (lf 8707773020082839044132) (lf 94568470126724) (lf 94568470126724)) (lf 1728707) (lf 3309861) (lf 92366493614120)) (node (node (lf 221207) (lf 101161244262456) (lf 221207) (lf 221207)) (lf 778327) (lf 3260781) (lf 90166127788040)) (node (node (lf 12550774955) (lf 1098993765584797778) (lf 12550774955) (lf 12550774955)) (lf 1941613) (lf 94565516730412) (lf 9002749775282748817420))) (node (node (node (lf 4630618117) (lf 81370035027988) (lf 4630618117) (lf 4630618117)) (lf 101717107957927) (lf 68727329235005) (lf 138546787516432)) (node (node (lf 14161207443) (lf 1062940778772791334) (lf 14161207443) (lf 14161207443)) (lf 42336231399437) (lf 3506487) (lf 1135001672419475500)) (node (node (lf 1368227) (lf 111055641018428) (lf 1368227) (lf 1368227)) (lf 1925283) (lf 3539321) (lf 97862709297160)) (node (lf 59927477723179) (lf 138554371768492) (lf 13087211596) (lf 828739301277106188))) (node (node (node (lf 9740061028098481635332) (lf 1098959680724336660) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 8120639513) (lf 8658067577) (lf 6862945485923151052828)) (node (node (lf 12282159239) (lf 1062942977796112426) (lf 12282159239) (lf 12282159239)) (lf 1089990970752647314) (lf 3195205) (lf 7516880972)) (node (node (lf 10847144904496058220550) (lf 129749620686908) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 15906676901) (lf 107212852920336) (lf 129749620391944)) (node (lf 129753983303844) (lf 16443662547) (lf 13087211632) (lf 76972793823244))) (node (node (node (lf 1155085) (lf 9002839860469435924516) (lf 1155085) (lf 1155085)) (lf 4094124077) (lf 3490065) (lf 85769423847452)) (node (node (lf 12550627467) (lf 909824986230325298) (lf 12550627467) (lf 12550627467)) (lf 104576584825608357357895706) (lf 3440987) (lf 765688905285599240)) (node (node (lf 7046766629) (lf 134148203970628) (lf 7046766629) (lf 7046766629)) (lf 1925227) (lf 13086851096) (lf 666609715228344332)) (node (lf 925737) (lf 2023543) (lf 774711497837576208) (lf 738671706776043540))))) (node (node (node (node (node (lf 286725) (lf 8707610881700160389140) (lf 286725) (lf 286725)) (lf 11289920815357025861650) (lf 16577781943) (lf 92367030124560)) (node (node (lf 80999653353768227677749252) (lf 90166933291044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 8389107757) (lf 3424537) (lf 774711499985092648)) (node (node (lf 33537050976269) (lf 1098976173398474802) (lf 33537050976269) (lf 33537050976269)) (lf 1126020317460381850) (lf 3260771) (lf 738671705165299720)) (node (node (lf 57728185999369) (lf 129749620588614) (lf 57728185999369) (lf 57728185999369)) (lf 7449960491) (lf 107212853379100) (lf 8707529812508821061644))) (node (node (node (lf 1597579) (lf 9002839851673342902292) (lf 1597579) (lf 1597579)) (lf 16443023509) (lf 16980598971) (lf 1135009369000722448)) (node (node (lf 1171595) (lf 1062939679261425700) (lf 1171595) (lf 1171595)) (lf 1663051) (lf 3162411) (lf 1134999473396514856)) (node (node (lf 10335993998) (lf 101161244327992) (lf 10335993998) (lf 10335993998)) (lf 942187) (lf 3441009) (lf 91263491948552)) (node (lf 15772115115) (lf 110016824881924623630630956) (lf 107214866874426) (lf 765688906493804556))) (node (node (node (lf 11074117765) (lf 909808494763917332) (lf 11074117765) (lf 11074117765)) (lf 1107986675685277862) (lf 139105067245805) (lf 819749693805658136)) (node (node (lf 46730922074131) (lf 9002812842170206535722) (lf 46730922074131) (lf 46730922074131)) (lf 51132458639373) (lf 3506491) (lf 94566053969964)) (node (node (lf 10773348923201055662114) (lf 129749620408380) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 7315726437) (lf 3416479) (lf 1062950674377408520)) (node (lf 4094009357) (lf 1958119) (lf 13087211598) (lf 76970377838604))) (node (node (node (lf 2885804043) (lf 747687705076613156) (lf 2885804043) (lf 2885804043)) (lf 67624059232307) (lf 3162371) (lf 9297915703657241051164)) (node (node (lf 10330428900450345598996) (lf 1062942977796309034) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 46734814781461) (lf 3162439) (lf 138546787516500)) (node (node (lf 15503646887) (lf 129749620408388) (lf 15503646887) (lf 15503646887)) (lf 7047274567) (lf 10939367440) (lf 115454895603720)) (node (lf 16040419495) (lf 9224480056519836713138) (lf 5100470288) (lf 909804096717406220)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8707628896098669903892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12550824083) (lf 66528306077753) (lf 94563100622864)) (node (node (lf 81000834017453136398098436) (lf 945846087204765732) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 499769) (lf 3440927) (lf 819747498674798632)) (node (node (lf 85837127663781805736280084) (lf 1062947375842820146) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68725718605901) (lf 3211625) (lf 945837291111350280)) (node (node (lf 11342758052) (lf 1098989367538188362) (lf 11342758052) (lf 11342758052)) (lf 15906726091) (lf 92369916166184) (lf 738667309266403340))) (node (node (node (lf 1089541) (lf 81370034962452) (lf 1089541) (lf 1089541)) (lf 134152365310100) (lf 2072701) (lf 138546787221520)) (node (node (lf 3422724115) (lf 828753594928267302) (lf 3422724115) (lf 3422724115)) (lf 99740291233316286277107722) (lf 3162419) (lf 819749698234925100)) (node (node (lf 270361) (lf 8707773031077955321912) (lf 270361) (lf 270361)) (lf 1990885) (lf 3277173) (lf 93462515236872)) (node (lf 3020251173) (lf 110016824881924623227781164) (lf 13086916684) (lf 765688909446594572))) (node (node (node (lf 2617319431) (lf 945837291782946836) (lf 2617319431) (lf 2617319431)) (lf 1515577) (lf 16980590828) (lf 94566053412888)) (node (node (lf 10537312403) (lf 945849385739583530) (lf 10537312403) (lf 10537312403)) (lf 12322920488879339945998) (lf 3375425) (lf 100063612108854)) (node (node (lf 11611218085) (lf 1098989367538040892) (lf 11611218085) (lf 11611218085)) (lf 7852630117) (lf 3359103) (lf 6979813384)) (node (lf 59926403915789) (lf 13577380161132323242088) (lf 138551552344148) (lf 76971988451340))) (node (node (node (lf 10403029131) (lf 8707628904894762926116) (lf 10403029131) (lf 10403029131)) (lf 138001260109995) (lf 3178761) (lf 837755298235498524)) (node (node (lf 6107389979) (lf 9002839868166017318962) (lf 6107389979) (lf 6107389979)) (lf 64327672045589) (lf 3490127) (lf 76972189777932)) (node (node (lf 2751782949) (lf 1062960569982206020) (lf 2751782949) (lf 2751782949)) (lf 16577781927) (lf 13086933008) (lf 129749620686856)) (node (lf 15973269646) (lf 68727597867093) (lf 756690501989793808) (lf 9002956940865608237068)))) (node (node (node (node (lf 1335429) (lf 801722103706828820) (lf 1335429) (lf 1335429)) (lf 12416606373) (lf 8389615731) (lf 94565516541968)) (node (node (lf 85771370446980) (lf 1098968476817063972) (lf 85771370446980) (lf 85771370446980)) (lf 614467) (lf 3195173) (lf 9297996775047603634216)) (node (node (lf 10537353364) (lf 9003074055346641010738) (lf 10537353364) (lf 10537353364)) (lf 68725718556701) (lf 3178861) (lf 747687700647411720)) (node (node (lf 10994736881380184383522) (lf 115455700992082) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 16846250155) (lf 92369916461096) (lf 738667310877016076))) (node (node (node (lf 4630585349) (lf 81368558632980) (lf 4630585349) (lf 4630585349)) (lf 11437512781245968695334) (lf 70926889558077) (lf 138546787287056)) (node (node (lf 12013707411) (lf 91264028999718) (lf 12013707411) (lf 12013707411)) (lf 1053962173196812426) (lf 3326259) (lf 9297996777246626889772)) (node (node (lf 352291) (lf 1098979471933636664) (lf 352291) (lf 352291)) (lf 1892515) (lf 3424633) (lf 93465468026888)) (node (lf 33538124898341) (lf 1135037413930598572) (lf 10939662412) (lf 801717704049704972))) (node (node (node (lf 11208417415) (lf 1062930883168403476) (lf 11208417415) (lf 11208417415)) (lf 66524279136281) (lf 2056431) (lf 8053751832)) (node (node (lf 5838675991) (lf 1098971775351881770) (lf 5838675991) (lf 5838675991)) (lf 133055538421954) (lf 3522881) (lf 9298140900131284402234)) (node (node (lf 15369347237) (lf 6980075580) (lf 15369347237) (lf 15369347237)) (lf 7852564517) (lf 3473791) (lf 115454224400392)) (node (lf 130303739125901) (lf 7718199347) (lf 119859854573658) (lf 909804095509397516))) (node (node (node (lf 13624369291) (lf 828752495416639524) (lf 13624369291) (lf 13624369291)) (lf 137451504287898) (lf 3244301) (lf 85767544733724)) (node (node (lf 14698127515) (lf 1062947375842558002) (lf 14698127515) (lf 14698127515)) (lf 51133398278219) (lf 3490135) (lf 1062960569982378058)) (node (node (lf 57727112241161) (lf 1098993765584617540) (lf 57727112241161) (lf 57727112241161)) (lf 66528037642341) (lf 138551552344080) (lf 6567707499954620760076)) (node (lf 925741) (lf 16980549875) (lf 85767544340496) (lf 1098955282677825548)))) (node (node (node (node (lf 1335431) (lf 828743699860488212) (lf 1335431) (lf 1335431)) (lf 16443138213) (lf 8255135803) (lf 100061195714576)) (node (node (lf 1171471) (lf 9002920925262728740900) (lf 1171471) (lf 1171471)) (lf 11953940561512599404548) (lf 3326245) (lf 92367030485032)) (node (node (lf 10551960966120767406094) (lf 101162049568824) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 778319) (lf 3309933) (lf 90166933094408)) (node (node (lf 11611234443) (lf 134148204068956) (lf 11611234443) (lf 11611234443)) (lf 62129722662989) (lf 107213927350316) (lf 747674507984289804))) (node (node (node (lf 2483200005) (lf 81370840334356) (lf 2483200005) (lf 2483200005)) (lf 101717107859607) (lf 68726792364093) (lf 819747494782369816)) (node (node (lf 12013756563) (lf 909818389160558630) (lf 12013756563) (lf 12013756563)) (lf 59929625469003) (lf 3522871) (lf 94565516820524)) (node (node (lf 1400995) (lf 6174572604) (lf 1400995) (lf 1400995)) (lf 1990851) (lf 3187075) (lf 1062947375842476040)) (node (lf 59926403964941) (lf 1957999) (lf 138551552344140) (lf 828739301813977100))) (node (node (node (lf 9740061028098951421956) (lf 9003074038853966594068) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 12416639145) (lf 1056893) (lf 756690504405811228)) (node (node (lf 100065692762246) (lf 1098971775351947306) (lf 100065692762246) (lf 100065692762246)) (lf 51132995625029) (lf 3227973) (lf 138546787287116)) (node (node (lf 12282306727) (lf 134148204068924) (lf 12282306727) (lf 12282306727)) (lf 16443547813) (lf 94560953065488) (lf 134148203773960)) (node (lf 129753983303820) (lf 16577880243) (lf 138551552344184) (lf 1062926485121695756))) (node (node (node (lf 24740957921293) (lf 90164517371940) (lf 24740957921293) (lf 24740957921293)) (lf 4094124061) (lf 3178773) (lf 1134992876326518812)) (node (node (lf 14698111115) (lf 97862709444658) (lf 14698111115) (lf 14698111115)) (lf 137453652033738) (lf 3318163) (lf 76969840574472)) (node (node (lf 57727112224777) (lf 129749620686916) (lf 57727112224777) (lf 57727112224777)) (lf 7449976939) (lf 13086867480) (lf 7453151215494289850380)) (node (lf 7583637521) (lf 8121147479) (lf 819747494782369808) (lf 738671707312914452))))) (node (node (node (node (node (lf 90119) (lf 765693304540315668) (lf 90119) (lf 90119)) (lf 12550856883) (lf 135805928259766) (lf 1134999473395925008)) (node (node (lf 81000834017446539126980612) (lf 1062939679261163556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8389107741) (lf 3490073) (lf 774711502401011752)) (node (node (lf 51129237020685) (lf 909824987438334002) (lf 51129237020685) (lf 51129237020685)) (lf 51133398294605) (lf 3309923) (lf 81367887151112)) (node (node (lf 101716168335525) (lf 134148203970630) (lf 101716168335525) (lf 101716168335525)) (lf 7181262891) (lf 1135014318951071772) (lf 9002677717688710758412))) (node (node (node (lf 1335443) (lf 81368424349716) (lf 1335443) (lf 1335443)) (lf 101167016476820) (lf 16846315707) (lf 5637767184)) (node (node (lf 1171591) (lf 1098968476817260580) (lf 1171591) (lf 1171591)) (lf 50033081294923) (lf 3244331) (lf 6863008545114027376684)) (node (node (lf 2214830105) (lf 1062950674377506872) (lf 2214830105) (lf 2214830105)) (lf 106994141370981130044981282) (lf 3482023) (lf 91266444738568)) (node (lf 129205167022219) (lf 110016382146554406048989228) (lf 1135014320964337722) (lf 765688907030675468))) (node (node (node (lf 11074183301) (lf 909808495569223700) (lf 11074183301) (lf 11074183301)) (lf 1107986675685277846) (lf 139105000128748) (lf 837764092583575576)) (node (node (lf 46731190542357) (lf 828755793951522858) (lf 46731190542357) (lf 46731190542357)) (lf 59928551661581) (lf 3178813) (lf 1135001672419770412)) (node (node (lf 88255274378863047984037892) (lf 111056849027132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7852597349) (lf 3441021) (lf 4563894280)) (node (lf 7315365933) (lf 62129856946281) (lf 119859854393428) (lf 76970512056332))) (node (node (node (lf 2885902347) (lf 8707610890496253411364) (lf 2885902347) (lf 2885902347)) (lf 32439015923739) (lf 3187075) (lf 774704902915325980)) (node (node (lf 10330428900450345598984) (lf 1098971775352143914) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 64327135158293) (lf 3162443) (lf 8053981270)) (node (node (lf 15503515783) (lf 134148203790404) (lf 15503515783) (lf 15503515783)) (lf 7047274535) (lf 13086851088) (lf 1098993765584617480)) (node (lf 11409866894) (lf 2007157) (lf 5637341200) (lf 8707773006888699510796)))) (node (node (node (node (lf 1106053) (lf 9002776801278559600660) (lf 1106053) (lf 1106053)) (lf 16308986035) (lf 13872528070710259515448) (lf 94563234840592)) (node (node (lf 95118293049483) (lf 90166128050212) (lf 95118293049483) (lf 95118293049483)) (lf 1441222253529727008) (lf 3490079) (lf 819747499211669544)) (node (node (lf 85837127663781805736280076) (lf 1098976173398655026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68725718605853) (lf 3228009) (lf 81370034634760)) (node (node (lf 12349415590) (lf 1062960569982451786) (lf 12349415590) (lf 12349415590)) (lf 15906726059) (lf 92369916182568) (lf 738667309400621068))) (node (node (node (lf 872488965) (lf 81370840268820) (lf 872488965) (lf 872488965)) (lf 134152767963284) (lf 68727732084845) (lf 5772050448)) (node (node (lf 5570453523) (lf 828753597881057318) (lf 5570453523) (lf 5570453523)) (lf 128657491845314) (lf 3227955) (lf 837764093791649836)) (node (node (lf 270353) (lf 1062950674377703480) (lf 270353) (lf 270353)) (lf 1876163) (lf 3309941) (lf 93463052107784)) (node (lf 4094009387) (lf 139104127639725) (lf 13086933068) (lf 8707628891700623392780))) (node (node (node (lf 4764803079) (lf 945837292588253204) (lf 4764803079) (lf 4764803079)) (lf 3825655849) (lf 16980541676) (lf 100063074762776)) (node (node (lf 10537312389) (lf 93464662868010) (lf 10537312389) (lf 10537312389)) (lf 12322920488879339913230) (lf 3408193) (lf 102262098198586)) (node (node (lf 11342749829) (lf 115454895603772) (lf 11342749829) (lf 11342749829)) (lf 7315693637) (lf 3383707) (lf 129749620326408)) (node (lf 59927477723149) (lf 7852679251) (lf 13087146070) (lf 76972793757708))) (node (node (node (lf 11476770955) (lf 9002776810074652622884) (lf 11476770955) (lf 11476770955)) (lf 138001260109979) (lf 3211529) (lf 837755300114546716)) (node (node (lf 10537361555) (lf 97861098766386) (lf 10537361555) (lf 10537361555)) (lf 64327135043605) (lf 3539279) (lf 6376095804)) (node (node (lf 3825541159) (lf 1098989367538040900) (lf 3825541159) (lf 3825541159)) (lf 135255904018598) (lf 119859854393360) (lf 1099008059235991560)) (node (lf 130853293572238) (lf 13724936103172250681444) (lf 774704900767711248) (lf 1062926485121892364)))) (node (node (node (node (lf 1597573) (lf 8707664924895688933396) (lf 1597573) (lf 1597573)) (lf 12416606357) (lf 8389615723) (lf 94566053412880)) (node (node (lf 94567463469188) (lf 909817290856939556) (lf 94567463469188) (lf 94567463469188)) (lf 680003) (lf 3227941) (lf 92366493548584)) (node (node (lf 10537353356) (lf 101159633649720) (lf 10537353356) (lf 10537353356)) (lf 68725718491165) (lf 3195245) (lf 828752495148040200)) (node (node (lf 10994736873683535806474) (lf 1062964968028864594) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 15772246187) (lf 94565516541987) (lf 738667311682322444))) (node (node (node (lf 1409392645) (lf 909808493555908628) (lf 1409392645) (lf 1409392645)) (lf 11437512781245968695318) (lf 68727329366109) (lf 7516897296)) (node (node (lf 14161191059) (lf 909818389160493094) (lf 14161191059) (lf 14161191059)) (lf 51132458688581) (lf 3359031) (lf 94565516804140)) (node (node (lf 417827) (lf 9003074058645175894072) (lf 417827) (lf 417827)) (lf 1990891) (lf 3449251) (lf 1062942977795899400)) (node (lf 24741897609229) (lf 130307833233580) (lf 13087146060) (lf 8707664920497642422284))) (node (node (node (lf 13745036271621) (lf 1098959680724238356) (lf 13745036271621) (lf 13745036271621)) (lf 3825541145) (lf 2023663) (lf 8053981208)) (node (node (lf 5838921751) (lf 93464662933546) (lf 5838921751) (lf 5838921751)) (lf 119860928987282) (lf 3547567) (lf 1135009369001164858)) (node (node (lf 8412490009117514285188) (lf 129749620588604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6778560549) (lf 3506559) (lf 6174572552)) (node (lf 130303739076749) (lf 16577896691) (lf 119859854639194) (lf 945832893065232396))) (node (node (node (lf 13624500363) (lf 828752498369429540) (lf 13624500363) (lf 13624500363)) (lf 137451504222362) (lf 3293453) (lf 85769423781916)) (node (node (lf 12550627475) (lf 1098976173398392882) (lf 12550627475) (lf 12550627475)) (lf 67626072629275) (lf 3359067) (lf 666609712007053320)) (node (node (lf 3825541157) (lf 6980075588) (lf 3825541157) (lf 3825541157)) (lf 13282160193960349040680) (lf 92369915805720) (lf 6789068428839538032652)) (node (lf 7583670289) (lf 16980549861) (lf 85769423388688) (lf 9003074034455920082956)))) (node (node (node (node (lf 1597575) (lf 7453313349478921994260) (lf 1597575) (lf 1597575)) (lf 12416491669) (lf 16980599027) (lf 100063611633680)) (node (node (lf 5301739535) (lf 945846087875969060) (lf 5301739535) (lf 5301739535)) (lf 11953940565910645915652) (lf 3162407) (lf 1134999473396285480)) (node (node (lf 1269911) (lf 1062950674377441336) (lf 1269911) (lf 1269911)) (lf 876645) (lf 3342701) (lf 1062939679260966920)) (node (node (lf 15772000427) (lf 1099008059235991644) (lf 15772000427) (lf 15772000427)) (lf 68727060930637) (lf 100066497495094) (lf 747674508521160716))) (node (node (node (lf 4630683653) (lf 1062930883168206868) (lf 4630683653) (lf 4630683653)) (lf 135802102669479) (lf 114852675792889672658419804) (lf 92364614205464)) (node (node (lf 14161240211) (lf 1098969576328708134) (lf 14161240211) (lf 14161240211)) (lf 51132458688525) (lf 3359035) (lf 94565516869676)) (node (node (lf 1466531) (lf 6979878972) (lf 1466531) (lf 1466531)) (lf 1990819) (lf 3219847) (lf 1098976173398310920)) (node (lf 4094009381) (lf 7584211023) (lf 13086916686) (lf 7453313345080875483148))) (node (node (node (lf 1138699) (lf 747687702123823140) (lf 1138699) (lf 1138699)) (lf 12416630952) (lf 8658034801) (lf 756690504942682140)) (node (node (lf 13745439023113) (lf 909820589391822890) (lf 13745439023113) (lf 13745439023113)) (lf 64327672045651) (lf 3260741) (lf 8053981260)) (node (node (lf 11342766215) (lf 1099008059235991612) (lf 11342766215) (lf 11342766215)) (lf 134156258156708) (lf 94568939094032) (lf 111056849027080)) (node (lf 1062944631225090188) (lf 16846315731) (lf 92361661284368) (lf 1098955282677530636))) (node (node (node (lf 42333143965709) (lf 90164651589668) (lf 42333143965709) (lf 42333143965709)) (lf 8389107771) (lf 3293461) (lf 1134992876326748188)) (node (node (lf 14698373275) (lf 97863514751026) (lf 14698373275) (lf 14698373275)) (lf 120410617757850) (lf 3514795) (lf 76970377445384)) (node (node (lf 3825541129) (lf 134148204068932) (lf 3825541129) (lf 3825541129)) (lf 8255283307) (lf 138551552344088) (lf 7748299120674179547148)) (node (lf 925713) (lf 8121147447) (lf 92364077334544) (lf 7453223277486374420500))))))
set_option maxRecDepth 524288 in
private def p14573 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x262e0778112817f1f5429b8969058e262a05dc0bf0176049251ec0f304ed28ce06b8a329477035c200811d097608da51cc0a702c607b22a6c1e70246092a25ec4bd0a9928de50681ec85ff0a6c14c82fe946b03cc08a4a33880208da245c48d09dd043e075841b0916043a281c4690a0528c60f68123049128be043847988f2138a516c46909b528ae07a8116945312242694a278ab20a7a2a5c4550a95274607589d0944b03bc078802a93a30a044e849f381e627ca511c4530899286623c851e87bb0f7422c49dd81e62772502c42904ed279e211844c93c7066c2a5812113e527860b1824908ae07ba4eec19b0a96274e22a827693a3106c13549c38a5a133a4dcc159031926ce0f381ed078606a22acc49d09c50bee20e82a705f5155e06c8248860b10ac1824555818e03922a9c0430129084621380f7042209e22a5c19b03d5122e221848b0a95154607682fa8a9f03d4181447b88f6134a247c4e1091d12ae25584908a8b0474284454386a62862273c04309cd024e02180928a7f0a444dc453d8632281229bc2c113c514c616389e08a4f00d44f3424f8c7a093a27fc29113b913f614889d0820f00fc08344ed870e274a26bc03d1365066601f89c2828704c40a14195826a06520cbc1350331056e09a8196826704cc0ad4149826205220a2c1310289064e09a8192829704c40a54205826e081214ec29105390a8614882a085470a4c15142fb86320bea166c31d0599123626b848c89ab135c26a44bd89ae12f208ec4ff0239122627f8488899713fc276447b89fe11ea243c4ff090d1276265849c88f3132c23c4473899611ca25ac4cb096911de27e847689d7149c27544f38a6e13ca296c5450a8513e62a284f88983151426045058a9e141227bc54f09ed13c62a784f0896f153c25b45238a4614b2264c523099111d62988474878314fc1e045018a7a1402006c53d001911462aa84508a9b156422845218aa21142284c55708a1141e2a984508a0b153422843c18a420f02193c505064d140e28183268a03140419344918a120c9a247c507064d0476247811c891b124408e4465891a0472006c46500190be618c82f885e30c6c17842f386360bca167c31d059d0ab614a82ac85570a5415549ff853627fa4efc38713bd273614c89cc93930a644e449b5852226d24e5c29913950ac614c82b0855f0a6415742d585360b520b4c13b02d106a609e81a885af0a6c16b4213827e084a159c29905650ad614c82b485b70a6c16d465186b619424f7c13d13dd121629b8484944300fc14f4a1f8196241c14f44f589fe13d225cc537097128760cd8270943703cc0894a1987e2285e14f8a1589c214ba509c0ad0191284623f852e81fb03f41804a0f827e109420f8212941b029c052802a853f0a4414f4a0b8846112a16cc29b05b12826094827d01d604324b8c2e712e1281e17782e712e5122e26b848a940b03b420e82d305f1280e21282728a6b14dc29a463d84b2096c129863c94030ae416387e88c87215c4bd82e513310326148803f0192241c14f42d987c60b62127c643049d1a3e078808f02250b6606082d88ca301140eb809a8957132c255464384ae0944347424f8ca2093c32149ff816e0b6a1b5c36d06d611624fec19b04e5080e09b820293f70a6c05b82d893f3109413a49f785360b624fac51108e313f423849f3884a09da4f8c0f3022d27be1cb8077035127b64f687a503661f424f6c1c7035e1eba4d6c1c5135927ae09a8061032527a60f487ef878a0f0c1a047e7826a01840cc47d58faa1f9c3ec82b90fdd1f9e3ea87e7056e1f724f3c349053d1f9e15e87d58fce1f9416187d493cb1ca40b9876c93c70afc15d897893c300ec4ee49df826a01a40cc49dd869e0a82270c4fd09c111fe27e847e820f0a441628107136a270c483c4e30903132c24047658eca1dac171875691bf241c13188de93b7117414744e7811e139c029802a93b30d3421c83aa93af12c424949d5895a11f24e9c069032d12b629e84ac88df11bc26d49d1806a0a724e7c1d1008a026a4e6c0710561055e210841f0681026e09c815681330264008809a939701c415949c980e20ad24e3c043016200aa4e2c42b08b126ee19389bb0755270e17780ad0195270602c849508df14fc23749bf89e2153c24149bd82fa051a4ddc5150a7a1402049c093022204924dcc29d075626de26e85198a621462252c9b7094911ae235852d07e526de29e84d8936b0d4c01f82ef054126ce1aa814a9347121c27f85388603108c18043ad80de024a1d4c29913450c7e1d6831f0751268e1cb8077056520ce4198221103514362148272816302cc0588124893f143424f44e78222023c09280b10276025401581111345139629e84e688cf119c272450d8a7a142a258c53d0949001600280010706065a234c4690a19129e23584b0877714f424f43b98a62129a06dc3bb06560ee206cc0db01b200aa25fc4bf0a9e15024d8c19d03d526be0e181c1035a1eba4d6c1c90362234a4d5c11f022d26a64d48925057624aa4d4c2bf058a248a4d3c121022d26964d287d1058a255a4d2c2c705861f320a3c131028d254e2d982d30b5d0bd614d8299128625344a98959056e0bd42d949a380aa0492382c18703c11bde4d186f7005e00cc3b846f793461c1401c86f6934700c401b803d0df1) (q (ReplayFast.packedGroup 6 0x1d12341c4e703f61a2c13f86828433257c48f840d03021a22064c0c904321acc0e381b30e421a9c434472182a2032238fc7c905721f12359c3c906561adc0a8835f0d661bb61fb8ace8d6721f416382b90f16272c440421981920864376835d110e06bc43686a783ca0632323c2bb0fa1086606482190dd90f2e0378096843305441f3888704ba0fdc10c8acf10e20f2c3238a470319191e0c6824d02b2079443682630d66191c3538a4107fe12dc56446ed819205441af43bb94f2032a101c98113260aec3fb40c981920eec1e484bd02e6060c10186ed038e06cc42f81e510d11bb638c871f06560fdc56584e710c20ae437688628e3f115422486c708721c8225ec32b0d0e1a5c3cc81c7036621f443482b9156a1bb444043bb81922b6c0648887068612f40d7886d03ca219c1b388930e3e04cc23683bb03ee29ca236c035009a04cc2368058897b115454984bc8ddb115454882b2897b032444384550d16196413f868304ea0864064835e840707c435b40c988aa0d742248203079203240e3872a8193080c1e4845506ba112406481b3070e05cc0c1872503ca1cb21c3c69707421a92064c3c906561adc34386c702e6060c06488b505720b1c45b89cb0f39032635b821f15a60e1c358841b0e8e0d741958343077a0ae416384bd08661d243bc86ed01921eca3a4c9cb0e9112f63e989cb1299080e22a835d089212f41018ab183ea2b62101c21f06ba0d0c4a0895f106200fc177829f09b20eec5588941043e20c401f834306ba257c177829f09be148c26c84ad0de20ef40ac8ad3070e23d41e880ad040512f622a835d089212f456e872b89ce2b4c3954add897a11541ae844915a307ec22a868b04fe1a0c32c821504e91966345827f0d0603cc32c44bd95a21a1c4a0835d12be087c418803f06860bbc14f84d915a20eec1e584bd15632ac445d44bd843e20c41ae895f12821bc41a183bd02b2079456988d3070e1a0c47a826901930f44177803f0a86102425e80c88407150c102820307e6102c1ff80c9083612f256dc1830e3d2b660f88ad7850a1a9256ac3d1015a0812569c215148d2b460c1874e959f115427386c704322b3613a828701e619a2550caa105392b2e2738219148d2afe26c83bb02651e6655f81c7038a1e6255fc78b0392221a558c1330e9d27960568ab08e5711541ae821504ea03cc32c81730306279439583c9157d196634582870cb12b26299840e945b28b45304abf88721b1a54ac455152209d407f8abe948f11540f2827289cf1b1c13f86b0870f0cb4194823b152a006c10942978276139a057c297015d0a5614a8386936329344d84a3b8fde291a18dc31b14750a8615c82a094c30d1453041cd80720732561c34914412a161a78a848fcf06ec3f342fb81da0bea23dc35708f506f60de8ac2937b00cc4de4a8d80822a32298c2910a61149e148852689db04d4276447b80820a72055c09f025e276c23d80aa958f0d2427e4ac58e2e05dc0c0871c958701841c1815a846f0ffc11b4ac180de01ac0f54abf87220ad255ec17f0e2d2aee17482ef10a52ae610b8114928f2ae416182b9128d2ae649e82bd12752ade169830b10992ad603781a8888f11542234ab3840e09d408f824295630f4410149d783aa025a278c535081d135e2788532826304c426b89d709d9038e01880e2955f00cc1a58a610386144c24e89bc955b275c4ef40c9807e0a7c26c84ad015a080c52080c89557137428c83a288db0eec2364a5f826a0d1452f40af815e0f542484aa985a61b0a099c367026526f61a589bc951f0e3c0d4448b89160b32099c04d02ea04ca1dac38f076911ae1ab8a8e814711ac26f40a18142028c0064a1194220fca553c0b705ad2a961c682ae954710ac07f827685430e041a782a087a70f4c20d820493ab27541024aa1945a0dda530c18314c101460288132953f108c17e4a9d887619f254dc38f076d2a661c682b2952f0e5c15a42a386ca013c1514a95847605a2549c3f708912a4603a807704ed2a3e020814a951b00e401986fe8343068407d8270951708140cc8a8985020fca540c461051e2a042074a878042025a542c2b907020eaa541c00904092a0626a853a896b148c28d4491840a12d424844c7895a131a53fc2870d69285e50b83f294fb0cac19b83f894f713844da4a79801a11f253bc01300420252150c2a1136e0e9a0e6c1cd028d29d602c89f506ed29ce285837694e30d941bb4a6f87b627da513c041144e051a532c035053e11bc02c44ab808229921c3c3870956277a536c333076529ae1ac83f9066e0eca534c0b50425268e4d180e494cf0e344e54a1385de284a532ca270291038e02780e300b5298e270829c94c30f241bb4a5f870614022f1c2530bc5297600c809494b70bbc14f44bb8976121c0724a5981820f8c1094a57871a0eca356c2510d5929561a283c9074d14fe1a7853e8fcf098c1c187e688eb11d424b43f187a20fc2529c41b0a09294625b84cc949f15640a34a4d827a04ec0f44a4b85a60a9c524c30713110f761f083dc8887106c22149b1805628344d84a4783d607b40cf8161068108e620080d70471291606a83fd05e1043e140810e8e2f1c5c0c1817910ed1c5e3a1817b0e2d290e06c802b0412091a4e3c06f027a271a520c25501a60ffc11c4233897208ca51fc3fd081d) (ReplayFast.packedGroup 6 0x95420840ab887a10e4498405d81fe03dc16d405b806626f402789c080b311c402c40058192016c2f0834301920f340b5805b00ba18540a0818d02b2064412686bd03ca057435580ab000a07340548493092a12c423481bd0e6a29c4398400581920f3402d805d068605040c8818d02b205740b58615049a1af40f286ab0156001437d87ad155e0d943d440ab813e0ef41198147092612542588469046a02a43b680ab06ee0184190815a846b0c743d787f309da0ddc1bc82cd06420d8c23084e909d6065425c845104d208d202ec14100ba1a9c4d7405d8282149402e839f02de0fdc1af4233806600e4381405d825e05ac0a0818d03ca14940ae861702b20644126831d06860ef454681470926126c258847108ee07fc02e88db0f5e0b14472405d80ba1c0c03089eb010a09f43a7405d84660172097c1ff0c1d02ae39b81e50e5101ee22a844c80b7016c06481ad038606fc1e68141031a07944694067808217ea02dc3cd00f605ac064814106560d0c0c8818d02b2099c30a81e502ba09dc00286b71396016c24a846906be019c39782b90e65019e1fb818d03ca0644126816b06862b3c46882cf06f1016e0a3803300821cba002c6bd013e05040c6815d0d5604bc0c8824d02d60d0c1de838306d20e940a28493093612c42388005032a056c033827f000e034c02d80aa86d3145428f84b1093a00140a34067863a13b40ad8067091509de19583690c2a1af404f86ab025e09341958343077a272c13b81470066186213bc31d09261254258846909da263c166837706f213a427784eb06420d8c23084b909aa11440ca823504ca0a3a133c141031a05ac195834303ca09dc1e482670e6a00cc0a3849b09c2272c470846f11b1099e13b83c902d605040c6815d02b2064419589cb0c2e09341a183bd06fe099c3b084ed0962124c0a380410eb1099e01981470926126c258847109da1bcc1334277828206340f2832b04ee0da64748737137a126c27089cb11c6239446d82b708f509de0b58141031a05740ac81910656272c30b824d06860ef41bf861900660da40a3898f04ee124a30cc3430ec613b42588493028e01043ad4369806626f4249849b096211c427686f504cf07fc119c4ed01a6183c02c812d000e012c0c9848b059a099c11984e880a30da4028461783fe18222fdca4f08f500f601e814682371154549410d823604322f0c1bf038607043e843cd83e20f3434381f90c2905ce2f0874302e61c8a2f0c18302e222ba2cdc64104a21a322cbc071012d143e0f9863883e307d40f8408d811a226c44982b71149139e38a81730e39127e1b38133093e0dda20ac461025a10520f8c1f303e2180a266c83d1576216a265c3ff01a6151225ec9b9148111be15c84fc882b2904528828e8743094c322437f83fe1782167c4610792165c2cd83bd025e0a3c0ae84d3099a1af435584cb063a0ffc282837f013e0f24167836514c2142c28785010a3210541d24277896213b210cc1ff0c2106ce4fa8058830307fc30b416f83fe1862064c0c904ee060410c81b3038e07241958455123a1f3c4688ab503ca22e40b781f5031e1a0c1298ab30d190866064827703020864442828d10ed086622a835d0892086436386c50742247412c81510d0d0e8621c828d1269086610c815108dd08661cf8151074106060c0835d110a071c10c835d0dda221210cc181097a139c1ae8891110a071c1fb82190f2d139e0c084bd06ba22140e388910656272c44c82b907ee1aea25ec4e7097914960ff860c89cf0d74442839f038e063422a828704fe199c34486ae897b0d74442839f038e0e820c0c18106bd0236046888f057a222a046c2b90586225a044c08d00020222150c0350541123e24789b488df07ec34543cd83fe07ec2fd43a183f61a120c0c455089205440c042a180b211bc27e4219858e1aea0c0c32b043e08640e481c703661f3c4ae893f105e234455a821504c223cc54a83d1015a252410282b90301086610f832b08aa08644ae893f105e00fc17783a1054225244e587cf058e1ada1d0c1fb0d160e7c34242778192256c1d08277051a24ca1d0c35d115109de064827702a222a21c3c3cd082214d4292427788aa1124064895b156203244ad88a908aa112410ccad10d8e139c10a8acc830329ec25940c9819208641e48277038e06cc1c3835d10ea21a40c081e5031612f21c3c219019209dc22a84490366071c1e48343070e1acc0c7816b03ca1cb446a88cb081a0de437485110742138456346b3870e06cc0e386b3118d0e1e1e4838703021966351825b0c810e1e0d981c70792231c0f288ad02e60e1a13bc3c904ee0d7432c88750e2e062c22a83f70d8e139c14381e5147a19a238bc35d0cb21c5c343465986ba0604343818b0d8a094c0ae86aa84ef0f2422a84490d8e1b1413b828d09ce10e4143887b0cd2054451e868703ca05cc4594277879209dc34381511112103443a42778302060c3a04219819208641ae827684330864064827702a21962359c1e5031d196635981af08aa11240fa8ad7030219640f288c88d67257c48f840d03020544341c1f50d450866064821904ef221c1468878843305441ae84550892086434182770cb21a1c14681ff1162249c23687448d13079451e465982e60604458427786ba086422a844903ca09dc32c81810306))) (q (ReplayFast.packedGroup 6 0x116237dc32914d91bd61ab8a268de707fc2ff45e383f6178a36bc3f514d518ee0fc863a8cdf066c0ec46398fde0d041c781ea8bd317a432046178c2e19bc14386d68c2f09f430b431b863618e2323c1fb03f218a231cc3a903d117a60fc85e88bc7177c0ff864086a30d442f18893068a224230fc64703f607e431c41818c3e07d40c046338c6607e434d46cf866e1b3a376c03f053908161e882048a0f141c0f046e984c62a0c0cb4073951e01cc0f644ab86ae12aa36cc38f03aa2ad2367c19f13d11b2e16388ff058e23e439c8689805e1a2235ec95905de24f202dc17d00b5181e0fd81ff0c0d1ace1ee82128a6f0cb41d9411b823614da357c35b0321195e11a8656891b034c246457b8806082c12541bd884e06f22bcc57b0af200aa356c2d3148911ee35180be88f30e3415a40b181620492044c479011111d61a7834906a626820a5c34908f500e601c814b08ea0212353c2570cad0cee19d833107651a8e19c832f076509d622a8274810f02a4043408b806e0414045468b87060eaa030c13500c20032344c0a902811a1e51784fc897f03d408a442b8882270c25f40ff81fe10ac13a428f94520a3a182c0ff060916661aa82df08761662341c015004e03421e1c01107851a0619983b68037006c06842ab863a0c641c082aa893b12744de467188720d341d2407780ee2a5a009c013150d199e42a883f056e2122159c0a702d102961d480a50565196e16f888c8cab0b8c44f40a5814a07aa1ecc3d907ae116221fc419061210fa178c0cd019e2832072c0c701ca26fc17844ef875e13ba327c14d032119361a9819907a22842323c60503fe1a8a322c30905a6266231bc97705c225ca308c61103fe07cc35f461f8c7207cc36246118c6607d430845f18be225fa1c9c393055d050602783c9068a060c0a0461984fe196a30bc27f0cfd178e1ab85e2839b09540e646158846153a248c1370921184e12b82590ca917ee14c85fb0635183e367827d0ced173e2e785d505a6172216bc2d70ccd17ee01187ee8a6f14dc3f742e785ce1f5a2f8c99b05ca216a2cec5f10b3a200a2f8c2e305de200204dc35b013500ce1a5804f00650436063810c8a8721f415d888081fb03f454c44e785d20b743b3417185d2150a0b6c17102da139a2acc89d09da21ba23dc353115511ae235855908f515561178555045108ee117823b0459178e1a7834911510d461a5835106ae25f208dc3b1023511b60ba846c8bc31784384870d05c61c4a2f0c5e105de0b943b345e18eba0b9c3aa459d85ca22822ccc3cf07e515ce44687fd05ce22522b8c69304fa198a019c033138205222b0c03f05de150a275c3e309d510f609c814f00550e8621e83a10c9909de063812704aa09da16bc27d05061aba05dc0bb05ad15362a6866904f619ba2afc84d05c620ea20bc45508ae105a2aec14d02a20eda033c35700cd155605a80d08a9b0a0c13e86b08a6f066c1078a0289e3066c0ed43c5878a14dc1fa84f08a8f02dc1f2453788aa112408d83f50fdd147e28f827f050e19c228fc68104fa1b6205fc7d5017e14dc16482c512d90bf617e89d08a1f05340c6450780de076a11ec191047a063227cc27f050e17c2278c38909df0ec41a044eb81820b6a274c4e904b6178a274c5eb04a2187a26ac00f14b9134e08585f889a30334089406d824e01b2263c3f5041608a225fc461051d12e605b80d089130e7c4cf4485857620fa238c2530c9d0e461fe83ff0d950c6e1c882b280db03ac18d406b80da01ac09243c3804203421cec25b05ed0bf625f8442813f027c17e83c303e617a217ec00505f90e1e00c80a71365001604f8005073a0e1c3f783f503650bf61e1809f0a1e096c0f9863b025a0bf426885350c6611841f68a3f0c6d11961f6827688c7049c2aa4447935a27b220bc3f507c90f0e0fa809e873b07d40f98570870f07d40f9857286eb04f409d813f0a990bee18e82fb083a08da086c127021a0a3a17bc0c7025a0a1c18a89db021b134426984850912043213bc0d307fe09da168c4c705150b36079820704e90a9609d813f0489043608680e4846f13e42904219806627044de40af87120eda04fc0af013e18520dec20f04e903a622d83ed081d027e057864b015e1b1435e809f000a16642ce87ef079a115c09586c101aa096c1ce86ab08c20ff418e8455077a0b4427484650a0e0b3407482f7054a0c0c361412f9296191c4a040af86fe07fc0c086130432096c097831d03fe157400283c507860e1c23183cd077a115c1ce8617076e149422383fd06ea03541f6839f081e06f429c853306e213d425b850514a6291411b8417015d111e0b783f5088d0e7612e839c85a314d416883e7147d0e760ae847086eb0dd41ce81bc8937010c068448b8942129c102447184160912228c15d04ba063a1c3c1ff070d10f612d86ac85a3100406b845508ae13cc25c82d08823107407682f885a30bc451982d104020f921c3c5610abe0d021bcc3c3000a0eda1b4cabd15890d7e13f841b07da110217ec28504b6276a0b6c17b02da1c9a0b8c18302e205e443242cf8a0629c213bc9a3081d09a6278854684cf035c178423584b60944366423382ba09740c541cd81a608da07cc30305fa03e44fb41bd88be0e1a002c00506b2036c0d9c455089505060d98a70816302c406e40c987fe) (q (ReplayFast.packedGroup 6 0xedc2128359089513460e081bf0f8a06fc0e082cb071e06ac1db83590fa61f341748610859706fc1658a67035a06ac06d82f30132004c30a82db119e184446682dd119512561a48aa0860b0c140d781c50f1112460c18349093d0d9e026836714e9123e0358096891702d401544718172037211ac23508e2195a244c0f7005511ee55184ea8347068c07d89d303d511ce48f822512be103410d88f507a2250401a817112ad014e02a8053024906161a38a5a81c720c44a289570e9e038c23984e312820bac56140e3830a038a234c353144106661778199120e009222ec45d08d22144174883888d30b7416f884088bb157c42b428f825209f41478a08879f1d7c3a982c50e0101061e78040887f12542348a70887b09642f54431837a0c621edc46914c10f561a98a12835300840d4432d87e60c944ec42f3866e0cb41db426785b60f6c20f844a80a31004519826705e60f542458050883b26e413c42678802099a1abc3d1069a10e41c183f30a5212c425686e880830d5c02082e3142d10561a982e9058610dc05184fe881f2a8c10942d385a6135a00bc0170c710ff600b871c87d7005c27743c5802e28da1dfc01707890ef600b86ce86eb005c51242f1802e0bc21afc0170aad0d0600b843c867f005c4d8433d802e28ea198c01714850cbe00b89c6863b005c3f7431b802e27a214bc017052d055e00b815681b3005c06c402b802e00aa18cc01706810c2616082c711790c0e05683d10921051e020814682970d5c0a542fb802e0074506421982fa086214ac45d06bd04d609a8294806705f401940ef81de134213cc251082903b636587b4804f0af43ab4023824607ba00ec13f004e0074011813b027a005452681e708ae0ef422a809d02420dd413c82fb06060c242a785a90b4215942da859f0b6215e42dc831d083a03b4095845f09950c2609d802306350c0e09d80230636293409d813d03ce048422a830285f70cc409d813d149a11540f38121067e17ec09f827905f60c0e19f8027027204ec18182db0d0605b40c685910b1a163c2bb8581018e2ada17dc455027204ec2a7816d031a16442c6858f0b2a162c2c48593060e0ff417d43058f1606c443442cb835a07043d242a7827e04f4501411b802e046a14dc0710aa50a661908aaa8313048408a40f58c6607fc0fd860080ff191c37940298bc617a2012c353053d007e0a68188802f005c03f83eb0b59005e153807f01ea009400b85a3084a007c2c189f113e6275c226401f80fe16b414c830b020200a400f8025002e0a6c2bc80d1018e2132153c07f0b7a0a6418287230b760fb422d840f063a0cf419783f900fe0c2420c843f054e261c2a082cb077e1412182c3050e460c2414c430586320c1419e832f07f21c8c2dd83ed054e103c4c382cb08b60c7422085410a0a0ff403f85ae863310c4391807f0b760c6414c430588320a6603f80f505320a6c2d183050b65103e03f85aa87d7103c4a943e987d60fa4247440f80fe03d414c829b060a168a153c2991319094e1ff8253081d01fe03f85c300fe0a6c14c80f50b4a0c142ea82a70b9e1c8c03f829b053203d42d283051492175219cc9a90f810c3649e82e3129d0bd6229844a80ff1c8c07a85bb067a0cbc14c829b00fe0fe435181ff05ea0c142d383ed0622122217ac33d065e0fe439185bb0e4a15d41f6848880ff01fc07a81ff0ac501fe21282f500fe27cc4f881d5089901fe0ff87310e4615bc2ad830700fe15a217cc9770fb60afc4b542f5865e0ce41db844c81eb13cc27d82f501ea0e7c2e440f589f613cc17a847b0b76116c2c280f50b8e0c3420d82f90aa213dc2a0871685f3161407a85c7054e16fa101c203140225bc16087de85eb13ec27983110b760fb419e832f05f20fe4014801705360bd407a80d10c850bd627985bb07da0cf419782f907f209fc17a44fb8b7613cc19e832f05f20fe414d84fb01ea16b42d983ed0c8a16ba27dc47b0b0513ce17c85bd05f2174c23d85870b7617342b3856b0bb214f416984fb09e629142bf456b85f211ec07a85868acf03d439242fb88be0bea23dc101067a0cbc17c83f90b76009400b809508f616f42d68567062a0fb4396447b804a005c080809508f514264a3894b12820adc4ab42f98e620be42e5841d0b7616b418cc3190052007c01280170b6e142427a85790d5a16ba03fc2a7020200a40128017053202543f280d100fe17442b542f98b960be4183872285f31c8c2e580ed083a16ec17c82d30b9e07fc2b642f985320a6c17c898909f60a9c27985c1148a15f22e8c299053625a44c482e510890436230825b0219142622f87350a120efe1fe85ae85f70efc17d45cb8baa07fc2b745c58fb21fac17187f08b77172c19e832f0b8a16ec2e885dd0bae1cc41fc85da8bbb0a6414d8a4a8bb716ec2ed85cb053617743518311073e265c4bc82e3133d11ee14c847a8e870aec4a6474187020ae41d3446f869e11ba0a3c357028d1cd61df85aa8e670d4c1718a2682d308fc0b4473185320a6c54f472d8fe202a43b5472b85ca265a394c95112aa0b7449f4727823e045217fc99505ca214a07ac0f505fd1c9618883070bb11c8e2e481ff0ad51c8607780cd0229135e1fe825b148a135c20746f38de61a5a38ec3590c710bf614082fc8e2f09fc22147158c0e1a92386c3890716) (ReplayFast.packedGroup 6 0x741d88490892b117418b867b03fe17d2248c44b08aa0152242c7c50fbe16643eb435582960d541a5897e88bb1b940ff8634872b11741ca848485bf0f7c16f82be87bf1d9422e817d07bd0a0e14188830dea24f218ac491062a0c4c34c44918cca0c4432e447b866e27ea16fc47b05be05f4242c65b112911ee235839485bf25cc16f897e88bb229c32a888e87bf26744bb82e313290c361868958857f139c3aa82df0eb909ce15f82c51275099e505826680bb2a8c275827304e20f7c02e44298d7a20b2107c01d041e09c418e845c8037003c00d43a78db607fc31342e7842e0b9c0c2439585d20b7445042e788f62962169c42905a509b623983a6835317c4503884f05c620f20d1c39504da06a4359418f831e068c17387de88db1d1c05487c488cb17d4318830f0c69095e12b8464815702ac49b843b125d07c60f8809a82a311b4538414f82a220740a7882488e726dc14e411f8246047a21ec4a513bd0e3e1c7843d058a0b1c497443d8f860b0c3e042c9934a1f144a082c912790db6239843d05860db2239c927125e0adc4964299853a0a6424a446d893a144a21ec925057a248a1c7c927124a0b243de42978c260e3a12bc2570879026e1148a69045d020e06682968103011c04d407d80fa020c04085f480fb19d403e862688cb177c12d8604848b04bc122445d824207ba223c4ed0f4e0afc46b41c38dae0d6418e83f9075e070a213c427050e09f436943398b3a15ca160c2c10fb204243bd42c18216041441d41c3888a070a049c457012506c601f8a1e835f02e40154185835e117417681b082d326a419c8465056e1efa05ec169030a0b041638836817302f405c812482ef01340bb806688071334223840288cb26a43de430986121e7a223c4cd15760bac4ce44318e1a0eca215c0ff00ed090e0cf824284b3196412c86a6884f19b413f867c880b28e419f440392fe0bb44bb41c586b207121fec3290d01090e0b2831881b3036412143e18cee0a1c3704337866e14da1eec3dd07c2223c15f878c87c30adc15d879487bb1e4444582c5112d0b4e1038272854f118416940e588b6039200bc01d002d035609380d4833300fc0cc425388c2094a08dc2a702350f1652683c4877f00741df43bd86560ef21ecc2ef0c990e660268a54867b007419e431b803a0c6a107c427041d06960e881a481ef074c07b426f87c209ba198c0350d0d039612a846481ab035407242a5854a0cc2123c247054a03620e4c1c90276090a170c4b5074906c617081b112e90e3e34e825b0c7d0de622d842a86bf0a941af436d857224aa107c20f04e50d9e1b6836686ef0ea40ec436d850e09f434a43678c3219920d7c643035e25c422e417982f2228a1a0c01d02ad01d603a82b0860b09f453f42cf819a0b2e067802a850b1c6423587468507220c3a5817d12a906d60e581b50f55047e08f807901b102c61ba80b084f709ec141866a84df09bc05e8212836f233c3e681b7110501063e287d30f9601043c5402180422a6211ac22d1436084a0fbc0d904bd05d60ba836683eb0a0c13d82850ce507ce1ec83dd045907c61f08228839304bc12341c781a612ec52041c58e1a0eda049c453073204ba00cc0190125070e09784588383177c12885fc83630bac22e41af88ba0bbc32141ad86ca0b3a0d2c0450795068e17282ef0fd9063e3bd878705c61dfa0c2c485109105a63bd878505721df20a8c15105d60bb44944151924a0bbc498414f85d22082097c40508060c6206ec2ef05da25e2039c07303d1024e01080dc80df060c24a40599422032a026c1f100de063c03781ab013e01340f4405586de055a026c1ab013e015410f814f009a01bc1e5801d13160f12026c06f031e06ac04f80550442087c0a8814f02d601bc0f483ad009a0ea409781f3012501360e381c50fe61fdc3d087030f0a0d1c099804d0062127c25181f700b1054602a814f00de00740d5809f03da0f1409081e901ee01cc10689f881ef0d6c1da406f80de07c2071c36d02d101be0d5818501ee111c02a816102be078c03789ef030e06940a881a30392070c07141a3830a1f440d681ae82a3061402a80f7030e0a340d2406f834601bc1a040f782ba01540a88187030a06ac1db838f038203da0d7c16b0f9e1f4437e87c5079200d424a83650f8d06960d881c7038a1f0a07bc1a5035e07143d1406f81ee01ba0e1c74f08e6256a0e0c23503ee13a20dfc70d063106160d58055008a06120d8c7bb0392247a097c12f035b072438f41a58f7606c446340e381c6256a037c1a5003a0544218405580aa06ac0c683cc80ab01bc0d580550086061604b809f158101560f98185035601bc04c8055097e024c4e6808c830b06ac0378099003a036c1bc82f3079a2b040b08097008606140f186d907fa10942254185831207aa049c1f50c5101be03781c500aa1e6418287970df207143c681c5071e1e3c02783650692060c0d583b705e60d643cd818506ee07dc53282ef0125061601a851109c2149c0c2809385c61dc44fd879280df0154182878b10fa1c640548885030621fc1a4804f05420ea42a140558596070c0df80551176256c4a0874f092207dc2364055838606fc16581ab03821f440d688d31282078c4ad817b00aa20c425582eb12ad0156037809300aa0cba165c1ab09a20b2c36c838f01b6)))) (q (q (ReplayFast.packedGroup 6 0x35c00b8223026203dc12e83f5088a0d6400e813b06660e2400e8359023d04ee18c836b031904c61108016825f1074325411f83e6101c0df40f7814a0f32077c1790ed1029600b80d7005a02941d7855d01dd029600b801d0386005c06b802d049e0ebc1ac809d07ea0efc0b9831b014a07540b486f281df02740c540d794d6005a067c1590a1d03064e58376816309c40d08488813b04ec1f5409b83760d5a03ec01d077901e609f848a80a3035c028406f85220fa2036c03500dd01260b786c68047082c0978249063a008a020c0c107c602c201cc1ed00e604844fc40338a4a1ada00bc017079a005c1fe80db003a026c00b80410132036c01c813114162a940b5842d05e606441e189ff0466112c10b8425151e01343088395151a052424984990962148c01986a90d72192416b841c80670e54024806d05f2111c4b08033079d01b616282bb06720c3446f860a80930e5403c85c48083007401c8233031a0bc40af80488073005c1e68017019e097412680db02d60ff400e844b0716055c2ae8343045a080406d8a0b05e60b542168aa50366112c0c2842504de068c50780b9022a004c04e86f700da03bc03e803904f60102077c1ff0d7d033e00b83fd003a036c117809b86b6127201cc3dd02921264291803900f2072c13940798802010201cc1b5036d005e01680390c9e033c327807900720074077809b06b6074c08c821b002e269c133815c813719bc04d81f108960cda03cc64f007201e4067c65103aa024411780cd010603da03cc03901de033c1ad81d302a601e410d811f075e26ac0e4411f803a0cdc058407981de28ac00e868f022611e403c40cf807208bc0ec80cf01de047c0ce814f0809047e0ec81e5080901e608f807913c200aa058c2fb063a07aa00fc0cd019e007400f80b103b1007e041801e829f115c1af40b1803e06740584039829e058c016818f02aa075c52b803902d9005e00e80168073053c0c781550766054c0e98163005a0a5c127825904ae00e416984b903fa05ea0c7c14f02c600b419b822f13f6063a0bdc31502f5063e1178555008608a40d5836903b2063c0cd836710ea245c49087331231063e14b824f062a081c0bdc3670619058e016864e8287050c315414f82c600b40bd822f007205340a7417b87620ebc00e812f0786006c2a982a502a6131c0ec8243092100e6117822b029a075c16c82970072095a0b1c02d02c605340eb8153049e053c06880b7078602cc180847902db05a403f414f829e03d20b1c02d045e08a405a8a0f0895057620b81ea81e313e4312827d0bf101b631185f50c5e179c036861c80f303c403c414b8c5a07fc370414783fe15c200bc3b30df60cdc1de82b3002d00ce0548032828b181c31d86a4828707fc36f413186aa052c44a83471121048e18d821101ed042e2f281ff0ca503de17d81e68163057c0154067830605ec38d4049819e02c201cc5e10152063a016c049005a00e40eb818d03aa079c0f4812304be15ec22b818d04be092c10b820913ee061407a4039867e0cdc07b802d06760ef41d9834306b607640ce83a90336019c51580ef05b6042c08081ab007203d2085c217019e0f1422b825f03ee092a033c16d06ce01fc03380f50c3e0fb438a40f7805a06341ad833f01ee0cdc18d4067896a250a024c33f14d500b60248359005a019a024c049005a0d6c033c33f04be08fc2184049805a097c11d804909d20762024c02d04be08ec0b1833f035609340ea819b0092030c23d810b0752019c16f83df06220c4c303867e809307540f28218805b0cfc535816102ba057c0c3816b067e0cec0d5824d00920764533833709d2101c116870d08e20b9c1d9806b068600b40488375157100b616c8a77012a103c109802d04c2051409882e509ae1174232830f028d04c62558143046a04c444742358212051e0ff867a8263235c4b4813112f5050e37a829f09b212c42ac814302122a720a1c86b13be225a024c15f03aa066c0f2804903560864085c427050612541428626809307540ae815f02d6042c1168049035d042e061819d0336075419d81ab066e27ec11a8a9900cf0e54546806702861264291810b12721ca43a3846d00b5042e28f861708be0a3c15f8485021602a427c85f880cf019c0a384990a460b2c18682e909690b2e28f861708be12ec147c339051d064e1318192846b076411a80ef033a0b2a0a2c43d0ffa202441b8aad028910f637a829f0ff210f43ff428f89f217e414786248237046c4f1433f803a0ebc1d8833f04be04bc23581c3092111ae12f801d07d6059424f433f803a05340c6816107d6127a19cc7650152171210cc33f023100e619c818f0bc202a410c800700710a16142846d015211ac3c5433f819a033c19f41af827a078c0af819d035d13b60478091005513a6041849a87d711141fa83ea893729dc24d42198352178410c833885cb0b9414144e78c2e0d9c30381fd09f1044e090811289af18c40ff86e289a307a418d81e708ae115417d80b50a8d133617d81ea856b2a8c0d082b489770b14200423581de08d2200c485056e1f8c2cc87e8817302e435942e5929e20b4172893c87230e4436684010dcd03f607e8aa480430b544fb802101f10fae1b583ea896b1d0c3e944ab8c6a0a1c2fa4417882e0c7224fc01d076212760ab844a8923) (q (ReplayFast.packedGroup 6 0x165c3888859009a060c00b868480772afc00b829c805f088410f8001023e1c443c280a90f0a20c40098855089e046421d84d2800710ec174814e8003088410f8013069a013402b8439005e0004163803b000611cc18f4003805e088410f801300ae10e4001800100ba087c1e48aba80bb0d341f98a150a61000610f821500ba1dd401782210026015c02680010ee6058c161878080030ea4000402f805e087c02e877a805f087c41e87090d1220d2001c221043e004c10a83d110260c940268221043e004c1a680570872085402e83d10eea1b2c00183aa80030174110821f0026015c21c804d069a0e6c10a80bd00020c941e883ab0eea204c001c51d0076298a000c21f0736017405e82210026015c21c804d069a00041f9852f0a56138428c83ab07021df429888368003087c1cd805d017a08840098057087200041748119089e0b0433c4001843e0e6c02e80bd000220dc423806d0e15000610f839b00ba02f4110801300ae10e4026834d07020eac28e847700021dec03180030e110006110821f0026015c21c839b00ba02f40268381000200ec29f40018442087c009834d00ae10e402683810756145427282ab00ba08543ba80010f05000e017808680030a441e8813708720d341c08a8502de26ec28a851b06c20d8c272852307e60fbc171840b06e60dc4055800100060ab41028265046e10420b1c439069a0e0c345851501b312c425683d10dd10176110805d043e015c026839b089e004c21c80170d76053434c81fb0736005c00984390736113c370405d8442087c06c821501fe015c026801308720e6c2278163030a01740b3883b1012098c3688313060e19cc25f86d482cf0ba440582630d6a053434a885303061c3a0b1c43901361b7440582c310110366110821f0026015c21c839b042a204c06c844f102a055e16186dc81b3004c174881480af088410f8013042a055c02b882b105e03644134161869a0b841f940ff83a20e5c2158ab481b31c1c40883d1026e03641bd83831392201c07f81d115690366148834d03060f2441483650a06036202bc21f0e0e20bc02b882682af087c3bc8707104e088410f8013042a20441e8802f082a20b20a7c3f3142a149a09fc7110e7a1dbc0cc875a827b0c640ab870d089904e60a6836681ef0254283809881b70d3c3a040d9869229c2028c0510471008e09f802281570d1414c4041827e0102053c255038d024e28682b480fb04f41214033809a00ca009c8410026217403e82c310ad01f6389884100262174036885a8027029408f812300fa00b400987130f0e02a403e802d049a013406d8215106605b402d8a03101e098c305407d8e2620940bf8841009a216c03e81d70f0e02a400382c510ad01f642d8713104a05fc1ad804d1082004c3c380a900fa001e1a4800680fb0aec1db838d1095001e15080070661015e15c806c80a7015c04c801d00ae044417880cd0436010c029832f02c5014e029838704ea0f1202bc14d003a087c0aa821b00ae01f40e881d700860a6c1e1809280fb010c047808301b1015e10d821f044a07440eb801d008601f407b80a709ce0514055805712be1d440bf859b0792257202bc02901620f4402b874b12ae05fc2cd839f00fd015e31e84370e9e05fc0e0805702e22502058c8f5086e23c203ec08300f901b601a806c814f02c405381508127024c12340ab8156248448d8437123d02de1a983f280fb0f340aa821f043604e403e8245049e0f340aa8225008e13440cd89cf01ee086c10f813901ea05841e280cd016e139c0a7416188ae115418e83e5097228ac55340f7844a03dc22741518a9627f207ec15104fa03f431041518be603f60ff860e80e70bbc234405b80b601cc07e87b880e7244c03983c9122a029404c800501b501ce03988731226013448281510e7d016e03988731226013439f805b120905461a5817d02a104c61a5843f007904560eb801280e701cc476828d11ed03f6054873e80e723dc10f881901fa01cc32887b9020a04540b688c5037204640bc4115805a03f2039c0fd030e053403940fd9226240c48a873f043e2064018806d0586243a036c3c9068a0134036832104d902e63f382630952132414540af8f6e0f643c2408187ee0fd419e405583c6076a002c01d000a015422783f7146a046408a844d144601ec0ab812106de05940b0816701720dd4022825f044d005e33380fd10760af441b400580aa0464052800505e6045407986d902421c9c2478045023e005c09881c5044e09040f74055810202940408055089e08940f040558102007404180a500f6113c2268a2307ee0152040c081015e048e0c883cc815f088c08f844e8103089422782f50e1a1574040407386b6048c05780728247048c023835b003a05ec0c5820f04560ed41fa831d0071062e10e801682f70d6c10a816d041d048e1ad8a9b0245004e02283cb008a0d6c00980af099901661e880ad00b105e633481ff0bdd05ce1c1819682df0d3425784a7095a1464193852907460dc41f7416d83a60d6c54d4163813e13320aec977079225e20a7c91912420b8c48b40f9884603e2077c47501de25fc1a6897c81df0d141a3898081470d4c051406780ce03ba0a4c293035904ee39e82c30e75009e3ad80270ea503f616182b91089008601080fc82630ff420381c4823f) (ReplayFast.packedGroup 6 0x1ca01ac009004a0f440068001007e0a040cc402f823e009400080dd000200940048003006a2b5425684b308fe047c11080ef008a00340138031015a00bc065805f0202025201ac00d0012047c13181a511b500be1e88031015a11f429480cb15120fcc0808ad50512016c25788db0772064a001c009004a0f440068001004e00c40568137023e0884077802f0006041401b897d007600d406588db08fa119c4b28293009e0d9415183bb0a020aa41d4896c8077047c017800101ba009201bc003020a02b417781b080070f4401880ad0fe61f74177800303620a7c01f810309b210d4087808a805f00340128439023e088407780090002087c017803b080600da01dc43907a200fc3ed402f801a009421c811f044203bc00483d1000200bc01d803f0f4e026c17687d8807710e408281cf006e02e41ec82ed11ad00be00680250872009c0048001005e04140e7811904c200ec4f7814d00b900ee017800d004a10e40048001020a0f64013804b0076061c02ec3c90152060c301404b801a009421c802f039e012c099802680970004012800d0012041408c8261004e00c410f84a3094211dc25389e50462097c0a6818702f2044c4d9805f0152021201dc30900c622f2017c00d004a047c11080ef00120004013821f005e0bb417787d8805f10e41e8803100b2053c16040258442009408f802f00020024056898101de06c4175899e805f009408f8221001a0004084899e804b009400080270062047c11080ef005e00ec0c183c9028205d43018187117d00ee4bf82c3133900be01781a5004a00340138009042a0884026860d029a17fc0c1897f11d6098c01d862101262642017c025001a009c08f8001044203bc0268031005e041402582c7011213f2025c97f0d12259a017c7f502821f82012c00d004e002408f8221015200bc3ef834f0fea01b410187e1004a0ea43d8402f834a0114013800d00020024056811f0442087c077802f12fe23ac01d899100e202540808403036100ee23784a500d100be013811f044206940068009005e237403682c311cd00be077802512ce01b41618986804b0e0c13183c903060134538850b09620652006c00d0442047c4af8943004a0b0c4ac4025801a08844ae8943023e257c0368026801b00040048027005e009449f80010012009c006802f017a00961778024805f0034004811f000225040838956801b047c01787d10de200241e88001004e00c405681371282017414882ef12b6053c293819907aa158422d84d90202038406f8409095a016c56a83d311a603ac030800d062e15141c2836100dd00be017803b02020d3400483d1004e0004012804b07060282012c3d100621054377802480971f1402d88ca804b0d341e88031004a01cc2b08433085e136402584da80770d3401d8383010e00241e880a1927e009c004813703060f240a48938810f00240cc80008077002400081990f8a0694465402f8002088410f82ed0851009e004811f00020884013876f0e9e00bc39b826315aa12cc27080730eb500be08f80270e9e000410a8221043e04fc080810500b61c0a013c221004e1d441a680090dd60004126874700e6136427184df09b61204291802e804f0024000803b07a20d3421c803f004e1bfc01b82ed0ead009e000803b00120f4421c803f004e04243ab403f807e0bbc0124027807600240008199004d01961318118804f10e41a68009023e000410a875705da026c39780ff004e028a01dc0010012088401d81090ed5016e02281d1075900ee3ae834f015a06c4175876a806f00dc082805880130854110805b023e0004227800911ea02c447882ed02ae23ba004c2150442016c08f8009087610e44864009842a000408f822100b600ec032821f001204ec39c4009868e00c404380dd121a240408482c5056e000c14f80af12120c940d884d901fe002425888c3009a056a043c08705da0af416180ed11f603fc460804d07920e0c33881610a2e0c8c1ed408791fa00c41a382ef029e0a7c1918a2c80cb047c110844f042a016c0008065121a10e436e82ef11f9019610a822100b6047c227800105da10ec36e403b921624441a688ff05860bbc37684df0a46137428c804d007500be17783d1016e10bc1f8845b095a27941ff83d501a606640938ad501d600bc148804b0e9a0284073826b090602ac52f404b83320f5409384ad15aa03ac4f283d1015a04dc01f8291014209ac1c18501001a021c1b084ca801b012c032800c81430ffc06980ad026e00fc14884c3098a130429a811d0a4203240508361078e0df41e0406181d6110c08782fd0a920184025811c82330b4456a408b895a2b52031c1cf0702018c4ec8a19011501a60dd826300d205ca017c2ef005d02f6344893881570d8452940a387b201641e8803107e61d6c3a987590a560e0428c8398810f123429d80c880bb0d341a9894080af07e40a3403b88720d341964035820a00dc05683d104c62754065402f86a602b41e88a8a804b028c0124003868e000a000c02f043e000408f871110b220c410a88170442004c41f8035035605340e8880d0306098c01d884901261a441748854807720341318013068e0f4409a8365108500d610f8001023e1c4441f8035044200bc022801310b20d1c2cb8057030e00ec4024057805e047c10f8001008a))) (q (ReplayFast.packedGroup 6 0x89c50781650045005600b844f089a108400e8001003e00640ef821d009e00541274017889e0fdc2268a2300f6000400c800500ee00cc0ce841f14ee00242a98227141e01f451840018002047c22780170031007e00c814d0322047c2278017802e0782005c00b03b9006600c844d13ce001404c8393006500660028099023e0f3400c8020803702944f34019809a11441d0400d800a0514024800d003e006400d401f829a007a006c005009205140a6800d002706340af8034801b00140f0801b14d608ba005c1db001301140eb800906ba002c002808f043a001c0a6822114fa0fe44e583d7048e093c1b6400b8012011404a800b001a00241df8ac0801b08740d084e702d6004a005c045005a001c0eb85088013053401b81d1008a014c0aa8001001603d402080290c3e003406380090351003600681fb03f217da01bc053097e053407a818509d6002a01ac721007100be00c804300a603da016c071012900ae533805c8047008c01640138272004a006c00d03fe17b2004c009006d005e1fa83f700b2047c002802b09aa0fd41fb801701c611641a0816504bd00ae0008005013200ac0c6401780f600ba001c08d002e00f4098849712c6260c0018984803b007401a403b803a017a01cc01d09d900be00e802e805b0074122402b829a020404e805480430084003402582ba0f243954021871e05a41c680a5079a1abc1db401b8002047c0f0400d80360094320869b0056198c00680390d1a187c1f683ff005a095435080210832012a01cc00d00721a4c0108259004a180c320812b0d36276c267852d052a187a01cc02b0072198a006c02504fe1a4c0158663014a00344ee84f1041a054c17d402d804a180c320812b0d36039406184be80570094320869b073a187a012c6410d361a9400286630c3e0f3401280a5021a279c18586a0804b04041e686030236015a010c0210d2d006e026800f8d7e00941e6825d0d8a0074325825b005a05e417b80c70d8e00dc1e1801b001e12e401f802b07f602cc03086c0805b1b14012825b025a001436383ed005a0b34358803b08360de418886b6805b1b1400286c707da096c096809f08a6104c35b831106f200ec4e286c1054e1b0a012c063000a05e40948051049a1aac362846100ca109432580d30d7e09dc0638463014e0f9c241848702b2112425b8539005a0092032c063000a153402886ab079a000409786c480c7014432586c70d7e093435583cd00021b141ff80e90a6612dc25e40518c961aac128805102f21afc0638037001e12e406880b305ee1b041c886c700c303541808aa880a31aac36286bf07fe192c128812d000a1b1c03080e507da03a40628a810a7214cc13f84f5096e0144360403b8a9a1ac4002827f0d8d0086010800501ea0c440a2402180420c5432f83170d3d008601083130c0207fc34d40218cbe0c1c330842313ce282c1fa802101f10066029801d0086006404780830a1e07dc01d4019812e00641e64015866a0052030c16b0799011e0238853107a0b7442740478c6e0bac17f403981e6081c50e402d813e003c1e280b500710056194833302ca0912008c3a90065003e023800f00860784052800f879a011c0c68159079a019412e818100c2013400a8011001e030c1678063005a029a032c0470245018602680610c11018e026837f0c9501860ff86aa80930134024404b88b609a4220401980d608f400c403b822203340254037806e1ddc4108007058a207201bc821103a00dc40e882114ce00ec40f4037806e208a02fc01301f606f418c81a7140901761d481db0b2d016e1b6800680b3007418e404f871e001a025c2fb024900fe03c824680770adc00340378586001a019c0bf000d00c64e58016805f288c1b7813c805b04a40bc401383ea004a013caa313ce28ac009c30502f1001e019800700fe004c085812d0286009c0a6825d006e290405384b7018614cc12983e7031a00b4005870503b602440d7402782b2143c03f4025839a094c10083e70015001e012811b01fa01fc0a680a503c2141c2a98031000d009601d814b004a01fc08580270c3618ac14380cf04f1009e03f810b029a00ec01781ff07c2009a018c031004900ee009825d00fd00de017861a806b0fd41fb83188063042c06383a6805f07fc3644027883a1b7a009c0130065009633b81ff0be5004e03f8191029a01fa005c00b0459001e4138707000e20c4417806d058620b2003c827023e004c40d81770ff6013408a87790e0e05fc0548007105d004e0098827105a0adc533882a80271de441382c5105900360cd827102420542005c0010455002620680128007146406d4001801200941e8800d0002009c0188003005e0d3421c803b006a00fc005803700b2040402d88d6801710e41a683d10376098c1c18ad501b212bc28a852907720e941f7817306e2002c1814037800200dc0638027005e00d4025814d0792060c320404b806e040404c8002806f00dc0008025004e00241e8800d005e10e401f80310076235c21c81bb00c900de0d28002806b00dc01a403b88720d34176810900b100de0068025005e10e400483d1007e000201ac00d004a00bc0018009000200d456a84af077210e402681190202016c46c8383032900d6001800d0012098c0d288d8805f00940048001005e00d456a84b309c2) (q (ReplayFast.packedGroup 3 0x13400280110015001600080d70002001c05f82c90752009c157807505620ccc19581170075000e000804d0026035c00a800d002e29f439089cb14de00140238007062200c4012800f00120d440338002800b088c1128191000a016a00bc00101ae001c00b804300a600bc0158191000a0db200bc189097e02ec0c240158002035c04c800903b6067c060819b009a001c284801503fe03c200ac00f0336185a009c00101ae001c0098099002a00240ed83a90a11004e3088009002603d200ac099084e0024278400584b207fc12b40018032006c00c80a500020064002844f089a10841fb801d002e005453b80090936) (ReplayFast.packedGroup 0 0x80d70006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14573 : (runProg 6 (evenMask 217) (s14573,get4 s14573 0) p14573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s14573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7047,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1235,(R u63 Z3037 63),(R (R Z4777 u72 72) u106 106)⟩,⟨⟨Z263,(R Z7240 u94 94),Z263,Z263⟩,Z1510,Z3420,(R Z5192 u124 124)⟩,⟨⟨Z671,(R Z7595 u98 98),Z671,Z671⟩,(R (R Z2344 u110 110) u111 111),Z3765,(R Z6723 u68 68)⟩,⟨⟨(R u24 Z988 24),(R Z7768 u98 98),(R u24 Z988 24),(R u24 Z988 24)⟩,(R u49 Z2706 49),Z4122,(R Z6897 u110 110)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z7114 u110 110),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u90 Z1329 90),(R u127 Z3152 127),(R (R Z4840 u72 72) u102 102)⟩,⟨⟨(R u15 Z315 15),Z7282,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1737,Z3503,(R Z5304 u120 120)⟩,⟨⟨(R u79 Z748 79),(R Z7642 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u49 Z2514 49),Z3820,(R Z6763 u68 68)⟩,⟨⟨Z1057,(R Z7852 u116 116),Z1057,Z1057⟩,Z2773,(R Z4478 u102 102),Z6930⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7136 u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1382,Z3200,(R (R Z4934 u76 76) u120 120)⟩,⟨⟨(R u65 Z452 65),(R Z7413 u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1934,Z3591,(R (R Z5405 u107 107) u120 120)⟩,⟨⟨Z864,(R (R Z7695 u94 94) u98 98),Z864,Z864⟩,(R u113 Z2540 113),Z3873,(R (R Z6818 u68 68) u94 94)⟩,⟨(R u24 Z1088 24),(R Z2829 u23 23),(R (R Z4628 u103 103) u107 107),(R Z6978 u110 110)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7178 u98 98),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1447,(R u63 (R u32 Z3271 32) 63),Z5068⟩,⟨⟨Z576,(R Z7465 u116 116),Z576,Z576⟩,Z2143,Z3639,(R (R Z5815 u102 102) u120 120)⟩,⟨⟨(R u87 Z950 87),(R (R Z7733 u98 98) u99 99),(R u87 Z950 87),(R u87 Z950 87)⟩,(R u49 Z2595 49),(R Z3988 u72 72),(R (R Z6860 u68 68) u116 116)⟩,⟨(R (R Z1128 u88 88) u94 94),(R u113 Z2956 113),(R (R Z4735 u72 72) u76 76),(R Z7008 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7072 u98 98),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u90 Z1264 90),Z3073,(R Z4786 u72 72)⟩,⟨⟨Z271,(R Z7247 u94 94),Z271,Z271⟩,Z1520,Z3456,(R Z5206 u124 124)⟩,⟨⟨Z690,Z7610,Z690,Z690⟩,Z2354,Z3774,(R (R Z6738 u68 68) u98 98)⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R Z7804 u110 110),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,(R u113 Z2727 113),Z4206,Z6902⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7119 u94 94) u99 99),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u90 Z1336 90) u94 94),(R u127 Z3165 127),(R (R (R Z4873 u72 72) u102 102) u120 120)⟩,⟨⟨(R u24 Z365 24),(R Z7290 u116 116),(R u24 Z365 24),(R u24 Z365 24)⟩,Z1887,Z3522,(R Z5343 u102 102)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z7651 u98 98),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,(R u113 Z2525 113),Z3842,(R Z6777 u68 68)⟩,⟨Z1074,Z2777,(R (R Z4590 u102 102) u103 103),(R Z6937 u99 99)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z7150,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,(R Z1392 u95 95),(R (R Z3225 u94 94) u128 128),(R (R Z4943 u76 76) u102 102)⟩,⟨⟨(R Z483 u26 26),Z7432,(R Z483 u26 26),(R Z483 u26 26)⟩,Z1944,Z3602,(R (R Z5622 u102 102) u120 120)⟩,⟨⟨(R Z888 u26 26),(R (R Z7709 u94 94) u116 116),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u49 Z2544 49),Z3878,(R (R Z6831 u68 68) u94 94)⟩,⟨(R u24 Z1092 24),(R u24 Z2872 24),(R (R Z4664 u106 106) u120 120),(R Z6984 u94 94)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7191 u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1465,Z3320,(R Z5085 u120 120)⟩,⟨⟨Z618,(R Z7486 u116 116),Z618,Z618⟩,Z2153,Z3683,(R (R Z5872 u120 120) u124 124)⟩,⟨⟨Z967,(R (R Z7744 u98 98) u110 110),Z967,Z967⟩,(R u49 Z2610 49),(R (R Z4020 u72 72) u103 103),(R (R (R Z6878 u68 68) u110 110) u116 116)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z2966,(R (R (R Z4748 u72 72) u76 76) u120 120),Z7015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7096 u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1280,(R Z3096 u44 44),(R (R Z4792 u72 72) u106 106)⟩,⟨⟨Z290,(R (R Z7254 u98 98) u116 116),Z290,Z290⟩,(R u49 (R u1 Z1669 1) 49),Z3467,(R Z5251 u106 106)⟩,⟨⟨Z702,(R Z7630 u116 116),Z702,Z702⟩,Z2365,Z3799,(R Z6746 u68 68)⟩,⟨⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z7816 u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,(R u113 Z2738 113),Z4234,Z6909⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7126 u94 94),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1341,Z3186,(R (R Z4884 u72 72) u106 106)⟩,⟨⟨(R u65 Z434 65),Z7341,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1919 u102 102) u103 103),Z3559,(R Z5360 u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7684 u110 110),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u113 Z2529 113),Z3854,(R (R Z6784 u68 68) u99 99)⟩,⟨(R u24 Z1079 24),Z2797,(R Z4602 u102 102),Z6945⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7162,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1400 32),(R u63 (R Z3247 u31 31) 63),(R (R Z4989 u76 76) u124 124)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z7441 u94 94) u116 116),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z2083,Z3616,(R Z5679 u102 102)⟩,⟨⟨(R u90 Z905 90),(R (R Z7720 u94 94) u116 116),(R u90 Z905 90),(R u90 Z905 90)⟩,(R u49 Z2548 49),Z3882,(R (R Z6838 u68 68) u94 94)⟩,⟨Z1108,(R u49 Z2921 49),(R (R Z4688 u107 107) u124 124),(R Z6990 u94 94)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7225,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1494 u94 94) u95 95),Z3357,(R Z5136 u124 124)⟩,⟨⟨(R u79 Z646 79),(R (R Z7584 u94 94) u110 110),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2212 u44 44),Z3716,(R Z6527 u94 94)⟩,⟨⟨(R u24 Z976 24),(R (R Z7755 u98 98) u110 110),(R u24 Z976 24),(R u24 Z976 24)⟩,Z2652,(R (R Z4038 u72 72) u120 120),Z6884⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z2989 u26 26),(R Z4756 u72 72),(R Z7033 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7106,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u90 Z1318 90),(R u63 Z3127 63),(R Z4798 u72 72)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z7269 u116 116),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u113 (R u65 Z1704 65) 113),Z3493,(R Z5284 u102 102)⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),(R Z7637 u94 94),(R (R (R Z723 u80 80) u94 94) u110 110),(R (R (R Z723 u80 80) u94 94) u110 110)⟩,(R u63 (R u15 Z2417 15) 63),Z3813,(R (R Z6753 u68 68) u94 94)⟩,⟨⟨Z1048,(R Z7839 u110 110),Z1048,Z1048⟩,Z2750,(R Z4302 u120 120),Z6915⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7131 u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1366 u31 31),Z3195,(R (R (R Z4901 u72 72) u120 120) u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z7350 u94 94) u116 116),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1930,Z3575,(R (R Z5388 u102 102) u124 124)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z7688 u94 94) u98 98) u99 99),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u113 Z2535 113),Z3863,(R (R Z6808 u68 68) u98 98)⟩,⟨Z1084,(R (R Z2803 u102 102) u120 120),(R (R Z4614 u102 102) u124 124),Z6970⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z7170 u116 116),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u32 Z1412 32),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),Z5057⟩,⟨⟨(R u79 Z550 79),(R (R Z7450 u98 98) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z2133 u106 106) u107 107),Z3632,(R Z5707 u124 124)⟩,⟨⟨Z917,(R (R Z7729 u94 94) u110 110),Z917,Z917⟩,(R u113 Z2572 113),Z3886,(R (R (R Z6845 u68 68) u98 98) u116 116)⟩,⟨(R (R Z1123 u88 88) u94 94),(R u113 Z2943 113),Z4708,(R (R Z6997 u98 98) u110 110)⟩⟩,⟨⟨⟨Z244,Z7236,Z244,Z244⟩,(R Z1499 u95 95),Z3380,(R Z5164 u102 102)⟩,⟨⟨(R u79 Z657 79),(R (R Z7588 u98 98) u99 99),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2318,Z3735,(R Z6714 u68 68)⟩,⟨⟨(R u24 Z982 24),(R (R Z7764 u98 98) u110 110),(R u24 Z982 24),(R u24 Z982 24)⟩,(R Z2673 u36 36),(R (R Z4086 u76 76) u102 102),(R Z6890 u94 94)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z3012 u106 106) u124 124),(R Z4767 u72 72),Z7038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7052,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1259 u26 26),(R u127 Z3057 127),(R (R Z4781 u72 72) u120 120)⟩,⟨⟨Z267,(R (R Z7244 u94 94) u110 110),Z267,Z267⟩,(R u32 Z1514 32),Z3432,Z5196⟩,⟨⟨Z683,(R Z7596 u98 98),Z683,Z683⟩,(R (R Z2345 u110 110) u111 111),Z3767,(R Z6729 u68 68)⟩,⟨⟨(R u24 Z989 24),(R (R Z7772 u99 99) u110 110),(R u24 Z989 24),(R u24 Z989 24)⟩,(R u49 Z2707 49),(R Z4156 u102 102),(R Z6898 u116 116)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z7116,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u90 Z1330 90),(R u127 Z3153 127),(R (R Z4842 u72 72) u106 106)⟩,⟨⟨(R u15 Z318 15),(R (R Z7287 u110 110) u116 116),(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1788 u36 36),Z3505,(R (R Z5310 u120 120) u124 124)⟩,⟨⟨(R u79 Z751 79),(R Z7644 u98 98),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u49 Z2515 49),Z3823,(R Z6767 u68 68)⟩,⟨(R u87 Z1063 87),Z2774,(R Z4480 u102 102),Z6934⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7143 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1388 u95 95),Z3201,(R (R Z4935 u76 76) u124 124)⟩,⟨⟨Z459,Z7421,Z459,Z459⟩,Z1941,Z3593,(R Z5409 u120 120)⟩,⟨⟨(R Z885 u26 26),(R (R Z7696 u94 94) u98 98),(R Z885 u26 26),(R Z885 u26 26)⟩,Z2541,Z3874,(R (R Z6826 u68 68) u116 116)⟩,⟨(R u24 Z1089 24),(R u127 (R u87 Z2847 87) 127),(R (R Z4640 u103 103) u120 120),Z6980⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7180,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1452,(R u63 (R u32 Z3273 32) 63),(R Z5070 u120 120)⟩,⟨⟨Z579,Z7466,Z579,Z579⟩,Z2144,Z3641,(R (R Z5844 u106 106) u120 120)⟩,⟨⟨(R u87 Z960 87),(R (R (R Z7737 u98 98) u99 99) u110 110),(R u87 Z960 87),(R u87 Z960 87)⟩,(R u49 Z2596 49),(R Z4004 u72 72),(R Z6861 u68 68)⟩,⟨(R u87 Z1167 87),(R u113 Z2958 113),(R (R Z4738 u72 72) u76 76),Z7010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z7078 u110 110),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u90 Z1265 90),Z3082,(R Z4787 u72 72)⟩,⟨⟨Z272,(R Z7249 u98 98),Z272,Z272⟩,(R Z1525 u26 26),Z3458,Z5207⟩,⟨⟨Z691,(R (R Z7627 u110 110) u116 116),Z691,Z691⟩,Z2355,Z3793,(R Z6740 u68 68)⟩,⟨⟨(R (R Z1018 u88 88) u116 116),(R Z7813 u110 110),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,(R u113 Z2731 113),(R Z4222 u103 103),(R Z6906 u94 94)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7120 u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R u90 Z1337 90) u94 94),(R u127 Z3166 127),(R (R (R Z4874 u72 72) u102 102) u124 124)⟩,⟨⟨(R Z375 u40 40),(R Z7291 u116 116),(R Z375 u40 40),(R Z375 u40 40)⟩,Z1892,Z3525,(R Z5349 u120 120)⟩,⟨⟨(R u15 Z763 15),(R Z7663 u110 110),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u113 Z2526 113),Z3845,(R Z6778 u68 68)⟩,⟨Z1076,Z2778,(R (R Z4592 u102 102) u103 103),(R Z6942 u110 110)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7151,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1393 u95 95),(R (R (R Z3226 u94 94) u110 110) u128 128),(R (R Z4949 u76 76) u120 120)⟩,⟨⟨(R Z484 u26 26),(R (R Z7434 u94 94) u98 98),(R Z484 u26 26),(R Z484 u26 26)⟩,Z1989,Z3613,(R (R Z5640 u107 107) u120 120)⟩,⟨⟨(R Z889 u26 26),(R Z7710 u94 94),(R Z889 u26 26),(R Z889 u26 26)⟩,(R u49 Z2545 49),Z3879,(R (R (R Z6835 u68 68) u94 94) u110 110)⟩,⟨Z1093,(R u24 Z2877 24),(R (R Z4668 u106 106) u124 124),(R Z6986 u94 94)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7198 u110 110),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1471 u31 31),Z3324,(R Z5129 u102 102)⟩,⟨⟨(R u15 Z621 15),(R Z7487 u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2154,Z3684,(R (R Z5987 u68 68) u94 94)⟩,⟨⟨Z970,(R (R Z7745 u98 98) u116 116),Z970,Z970⟩,(R u113 Z2633 113),(R (R Z4024 u72 72) u106 106),(R (R Z6880 u68 68) u110 110)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z2976,(R (R (R Z4749 u72 72) u76 76) u124 124),(R Z7023 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7097 u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1287,Z3124,(R (R Z4793 u72 72) u107 107)⟩,⟨⟨(R Z294 u72 72),(R Z7255 u98 98),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u49 (R u1 Z1675 1) 49),Z3488,(R Z5255 u120 120)⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z7631 u116 116),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z2366,Z3800,(R Z6747 u68 68)⟩,⟨⟨(R Z1044 u23 23),Z7817,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u113 Z2743 113),(R Z4242 u120 120),Z6911⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7127 u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1362 u31 31),Z3188,(R (R (R Z4886 u72 72) u106 106) u120 120)⟩,⟨⟨(R u65 Z437 65),Z7342,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1920 u102 102) u103 103),Z3560,(R Z5361 u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7685 u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u113 Z2530 113),Z3858,(R Z6785 u68 68)⟩,⟨(R u24 Z1080 24),(R (R Z2800 u102 102) u120 120),(R Z4604 u102 102),(R Z6960 u94 94)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7167 u110 110) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1401 32),(R u127 Z3253 127),(R (R (R Z5026 u76 76) u102 102) u120 120)⟩,⟨⟨(R u15 Z518 15),(R Z7442 u94 94),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2084,Z3618,(R Z5692 u106 106)⟩,⟨⟨(R u90 Z907 90),(R Z7722 u94 94),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u49 Z2549 49),Z3883,(R (R Z6840 u68 68) u98 98)⟩,⟨Z1109,(R u49 Z2930 49),(R Z4692 u107 107),(R Z6991 u94 94)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7226,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1495 u94 94) u95 95),Z3359,Z5137⟩,⟨⟨(R u79 Z647 79),(R (R Z7585 u94 94) u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2214 u44 44),Z3719,(R Z6619 u116 116)⟩,⟨⟨(R u24 Z977 24),(R (R Z7756 u98 98) u116 116),(R u24 Z977 24),(R u24 Z977 24)⟩,Z2656,(R (R Z4040 u72 72) u120 120),Z6886⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z2990 u26 26),(R (R Z4759 u72 72) u102 102),(R Z7034 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7107 u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 Z1322 90),(R u63 Z3128 63),(R (R Z4829 u72 72) u102 102)⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z7270,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,(R u113 (R u65 Z1705 65) 113),Z3495,(R (R Z5295 u106 106) u120 120)⟩,⟨⟨(R u15 Z731 15),(R (R Z7639 u94 94) u110 110),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u63 (R u15 Z2420 15) 63),Z3814,(R (R Z6760 u68 68) u110 110)⟩,⟨⟨(R u87 Z1051 87),(R Z7841 u116 116),(R u87 Z1051 87),(R u87 Z1051 87)⟩,Z2753,(R Z4303 u120 120),Z6916⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7133 u98 98) u110 110),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1369,Z3196,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨(R u65 Z447 65),(R Z7351 u94 94),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1931,Z3578,(R Z5389 u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7689 u94 94) u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u113 Z2536 113),Z3864,(R (R Z6814 u68 68) u110 110)⟩,⟨Z1085,(R (R Z2805 u102 102) u120 120),(R (R Z4616 u102 102) u124 124),(R Z6971 u94 94)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z7171 u116 116),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u32 Z1413 32),(R u63 Z3265 63),Z5061⟩,⟨⟨(R u79 Z555 79),(R Z7451 u98 98),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2134 u106 106),Z3633,(R (R (R Z5799 u102 102) u106 106) u120 120)⟩,⟨⟨(R Z940 u23 23),(R (R Z7730 u94 94) u116 116),(R Z940 u23 23),(R Z940 u23 23)⟩,(R u113 Z2574 113),(R Z3980 u72 72),(R (R Z6846 u68 68) u98 98)⟩,⟨(R (R Z1124 u88 88) u94 94),(R u113 Z2946 113),(R (R Z4724 u120 120) u124 124),(R (R Z6998 u98 98) u116 116)⟩⟩,⟨⟨⟨Z247,Z7237,Z247,Z247⟩,(R u32 Z1502 32),Z3397,(R (R Z5175 u106 106) u120 120)⟩,⟨⟨(R u79 Z658 79),(R Z7589 u98 98),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2319,Z3737,(R Z6716 u68 68)⟩,⟨⟨(R u24 Z983 24),(R (R Z7765 u98 98) u110 110),(R u24 Z983 24),(R u24 Z983 24)⟩,Z2700,(R (R Z4088 u76 76) u102 102),(R Z6891 u98 98)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z3018,(R Z4768 u72 72),(R Z7042 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7066,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1260 u26 26),(R u127 Z3062 127),(R (R Z4782 u72 72) u124 124)⟩,⟨⟨Z268,(R (R Z7245 u94 94) u116 116),Z268,Z268⟩,(R u32 Z1515 32),Z3434,(R Z5199 u102 102)⟩,⟨⟨Z688,(R Z7604 u99 99),Z688,Z688⟩,(R Z2347 u111 111),Z3771,(R Z6731 u68 68)⟩,⟨⟨Z990,(R (R Z7792 u99 99) u110 110),Z990,Z990⟩,(R u49 Z2713 49),(R Z4164 u106 106),Z6899⟩⟩,⟨⟨⟨(R u65 Z30 65),Z7117,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u90 Z1334 90),(R u127 Z3154 127),(R Z4848 u72 72)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z7288 u110 110),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,Z1871,Z3517,(R Z5311 u120 120)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R Z7648 u98 98) u110 110),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,(R u49 Z2518 49),Z3828,(R (R Z6768 u68 68) u94 94)⟩,⟨(R u87 Z1064 87),Z2775,(R Z4504 u120 120),(R Z6935 u94 94)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7148 u110 110),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1389 u95 95),Z3208,(R Z4939 u76 76)⟩,⟨⟨Z463,Z7422,Z463,Z463⟩,Z1942,Z3595,(R (R Z5415 u120 120) u124 124)⟩,⟨⟨(R Z886 u26 26),(R (R Z7703 u94 94) u99 99),(R Z886 u26 26),(R Z886 u26 26)⟩,(R u49 Z2542 49),Z3875,(R Z6827 u68 68)⟩,⟨(R u24 Z1090 24),(R u127 (R u87 Z2850 87) 127),(R (R Z4644 u103 103) u124 124),(R (R Z6982 u94 94) u98 98)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7185 u116 116),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1454,Z3317,Z5072⟩,⟨⟨(R Z588 u44 44),(R Z7484 u110 110),(R Z588 u44 44),(R Z588 u44 44)⟩,Z2145,Z3642,(R (R Z5851 u106 106) u120 120)⟩,⟨⟨(R u87 Z961 87),(R (R Z7739 u98 98) u99 99),(R u87 Z961 87),(R u87 Z961 87)⟩,(R u49 Z2597 49),(R (R Z4014 u72 72) u102 102),(R (R Z6870 u68 68) u110 110)⟩,⟨(R u87 Z1168 87),Z2961,(R (R (R Z4742 u72 72) u76 76) u102 102),(R Z7012 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7080,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u90 Z1267 90),Z3086,(R (R Z4790 u72 72) u102 102)⟩,⟨⟨Z273,(R Z7251 u98 98),Z273,Z273⟩,(R u32 (R u24 Z1617 24) 32),Z3463,(R Z5244 u120 120)⟩,⟨⟨Z694,(R Z7628 u110 110),Z694,Z694⟩,Z2356,Z3794,(R Z6742 u68 68)⟩,⟨⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z7814 u110 110),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,(R u113 Z2732 113),(R Z4226 u106 106),(R Z6907 u98 98)⟩⟩,⟨⟨⟨Z35,(R (R Z7124 u94 94) u110 110),Z35,Z35⟩,(R (R u90 Z1339 90) u94 94),Z3177,(R (R Z4875 u72 72) u102 102)⟩,⟨⟨(R u1 Z414 1),(R Z7332 u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1896,Z3553,(R Z5350 u124 124)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z7665,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,(R u113 Z2527 113),Z3847,(R (R Z6782 u68 68) u94 94)⟩,⟨(R u24 Z1077 24),Z2779,(R (R Z4596 u102 102) u106 106),(R Z6943 u116 116)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7159 u110 110),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1394,(R (R (R Z3227 u94 94) u110 110) u128 128),(R (R Z4950 u76 76) u124 124)⟩,⟨⟨(R u90 Z491 90),(R Z7438 u94 94),(R u90 Z491 90),(R u90 Z491 90)⟩,(R Z2001 u40 40),Z3614,(R (R Z5650 u120 120) u124 124)⟩,⟨⟨(R u90 Z901 90),(R Z7711 u94 94),(R u90 Z901 90),(R u90 Z901 90)⟩,(R u49 Z2546 49),Z3880,(R (R (R Z6836 u68 68) u94 94) u116 116)⟩,⟨Z1095,(R Z2880 u40 40),(R Z4672 u106 106),(R (R Z6988 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7200,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1491,Z3351,(R Z5131 u106 106)⟩,⟨⟨(R u15 Z634 15),Z7577,(R u15 Z634 15),(R u15 Z634 15)⟩,Z2155,Z3686,(R Z6059 u94 94)⟩,⟨⟨(R u24 Z971 24),(R Z7746 u98 98),(R u24 Z971 24),(R u24 Z971 24)⟩,(R u113 Z2635 113),(R (R Z4028 u72 72) u107 107),(R (R Z6881 u68 68) u116 116)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z2977,(R Z4751 u72 72),Z7026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7103 u110 110),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u90 Z1316 90),(R u63 Z3125 63),(R (R Z4796 u72 72) u120 120)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z7256 u98 98),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u49 (R u1 Z1678 1) 49),Z3489,Z5257⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),Z7632,(R (R (R Z720 u80 80) u94 94) u110 110),(R (R (R Z720 u80 80) u94 94) u110 110)⟩,Z2367,Z3810,(R Z6748 u68 68)⟩,⟨⟨(R Z1045 u23 23),(R (R Z7837 u110 110) u116 116),(R Z1045 u23 23),(R Z1045 u23 23)⟩,(R u113 Z2744 113),(R Z4246 u124 124),(R Z6913 u110 110)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7128 u98 98) u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1363 u31 31),Z3190,(R (R Z4888 u72 72) u106 106)⟩,⟨⟨(R u65 Z440 65),(R (R Z7343 u94 94) u98 98),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1922 u102 102),Z3561,Z5362⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7686 u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u113 Z2533 113),Z3860,(R (R Z6790 u68 68) u116 116)⟩,⟨Z1081,(R Z2801 u120 120),(R (R Z4610 u102 102) u120 120),(R Z6961 u98 98)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7168 u110 110),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1404,(R u127 Z3254 127),(R (R (R Z5040 u76 76) u106 106) u124 124)⟩,⟨⟨(R u15 Z519 15),(R Z7443 u94 94),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z2130 u106 106) u107 107),Z3619,Z5701⟩,⟨⟨(R u90 Z908 90),(R (R (R Z7727 u94 94) u110 110) u116 116),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u49 Z2550 49),Z3884,(R (R Z6842 u68 68) u98 98)⟩,⟨Z1112,(R u49 Z2932 49),(R Z4700 u120 120),(R Z6993 u98 98)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7227 u94 94),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1496 u94 94) u95 95),Z3375,(R (R Z5158 u102 102) u106 106)⟩,⟨⟨(R u79 Z648 79),(R Z7586 u94 94),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2300,Z3722,Z6623⟩,⟨⟨Z980,(R Z7758 u98 98),Z980,Z980⟩,Z2658,(R Z4048 u72 72),Z6888⟩,⟨(R u32 (R u24 Z1197 24) 32),(R u90 Z2998 90),(R (R Z4761 u72 72) u106 106),(R Z7035 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7108 u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u90 Z1323 90),(R u63 Z3140 63),(R (R Z4831 u72 72) u106 106)⟩,⟨⟨Z300,Z7271,Z300,Z300⟩,(R Z1735 u36 36),Z3496,(R (R Z5296 u106 106) u124 124)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z7640 u94 94) u116 116),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,(R u63 (R u15 Z2421 15) 63),Z3816,(R (R Z6761 u68 68) u116 116)⟩,⟨⟨(R u87 Z1052 87),(R (R Z7850 u110 110) u116 116),(R u87 Z1052 87),(R u87 Z1052 87)⟩,Z2765,(R Z4304 u120 120),(R Z6921 u94 94)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7134 u98 98) u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1375,Z3197,(R Z4924 u76 76)⟩,⟨⟨(R u65 Z449 65),(R Z7354 u98 98),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1932,Z3579,(R (R Z5394 u103 103) u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z7693 u94 94) u98 98) u110 110),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2537 113),Z3866,(R Z6816 u68 68)⟩,⟨Z1086,Z2806,(R Z4620 u102 102),(R Z6972 u98 98)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z7172,(R Z167 u36 36),(R Z167 u36 36)⟩,(R u90 Z1422 90),(R u63 (R u32 Z3268 32) 63),(R Z5064 u102 102)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z7452 u98 98),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,Z2141,Z3635,(R (R Z5801 u102 102) u106 106)⟩,⟨⟨(R u87 Z948 87),(R (R Z7731 u94 94) u116 116),(R u87 Z948 87),(R u87 Z948 87)⟩,(R u113 Z2576 113),(R Z3985 u72 72),(R (R Z6847 u68 68) u98 98)⟩,⟨(R (R Z1126 u88 88) u94 94),(R u113 Z2953 113),(R Z4732 u124 124),(R Z6999 u98 98)⟩⟩,⟨⟨⟨Z261,(R (R Z7238 u94 94) u98 98),Z261,Z261⟩,(R u32 Z1503 32),Z3412,(R Z5177 u106 106)⟩,⟨⟨(R u79 Z659 79),(R (R Z7593 u98 98) u110 110),(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z2342 u110 110) u111 111),Z3756,(R (R Z6720 u68 68) u94 94)⟩,⟨⟨Z986,(R (R Z7766 u98 98) u116 116),Z986,Z986⟩,(R u49 Z2701 49),(R (R Z4092 u76 76) u103 103),Z6893⟩,⟨(R u24 Z1201 24),(R u63 Z3024 63),(R Z4771 u72 72),(R Z7043 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7071 u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u90 Z1262 90),(R (R Z3068 u107 107) u124 124),(R Z4783 u72 72)⟩,⟨⟨Z270,(R Z7246 u94 94),Z270,Z270⟩,(R u32 Z1516 32),Z3437,(R Z5205 u120 120)⟩,⟨⟨Z689,(R Z7608 u110 110),Z689,Z689⟩,Z2353,Z3773,(R (R Z6737 u68 68) u94 94)⟩,⟨⟨Z998,(R (R Z7793 u99 99) u110 110),Z998,Z998⟩,(R u49 Z2719 49),Z4188,Z6900⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7118 u94 94) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u90 Z1335 90) u94 94),(R u127 Z3163 127),(R (R (R Z4869 u72 72) u102 102) u106 106)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z7289 u110 110),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,Z1873,Z3521,Z5340⟩,⟨⟨(R u15 Z759 15),(R Z7650 u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u49 Z2524 49),Z3830,(R (R Z6776 u68 68) u116 116)⟩,⟨Z1069,Z2776,Z4512,(R Z6936 u98 98)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7149 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1390 u95 95),(R (R Z3224 u110 110) u128 128),(R Z4940 u76 76)⟩,⟨⟨Z472,(R Z7423 u94 94),Z472,Z472⟩,Z1943,Z3598,(R Z5416 u120 120)⟩,⟨⟨Z887,(R (R Z7708 u94 94) u110 110),Z887,Z887⟩,(R u49 Z2543 49),Z3876,(R (R (R Z6829 u68 68) u94 94) u98 98)⟩,⟨(R u24 Z1091 24),Z2860,(R Z4656 u106 106),(R (R Z6983 u94 94) u99 99)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z7186,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1464,Z3318,(R Z5079 u102 102)⟩,⟨⟨(R Z590 u44 44),(R Z7485 u110 110),(R Z590 u44 44),(R Z590 u44 44)⟩,Z2146,Z3661,(R (R (R Z5860 u107 107) u120 120) u124 124)⟩,⟨⟨(R u87 Z962 87),(R (R Z7740 u98 98) u99 99),(R u87 Z962 87),(R u87 Z962 87)⟩,(R u49 Z2598 49),(R (R Z4016 u72 72) u102 102),(R Z6873 u68 68)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z2965,(R (R (R Z4744 u72 72) u76 76) u106 106),Z7014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7081,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z1268 90),(R Z3094 u44 44),(R (R Z4791 u72 72) u103 103)⟩,⟨⟨Z281,(R (R Z7253 u98 98) u110 110),Z281,Z281⟩,(R u32 (R Z1629 u31 31) 32),Z3465,(R Z5245 u124 124)⟩,⟨⟨Z695,(R Z7629 u110 110),Z695,Z695⟩,Z2358,Z3795,(R (R Z6744 u68 68) u110 110)⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z7815 u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,(R u113 Z2733 113),(R Z4230 u107 107),(R Z6908 u99 99)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7125 u94 94) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u90 Z1340 90) u94 94),Z3182,(R (R (R Z4883 u72 72) u106 106) u107 107)⟩,⟨⟨(R u1 Z426 1),(R Z7340 u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1918 u102 102) u103 103),Z3557,(R Z5354 u102 102)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z7683 u110 110),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,(R u113 Z2528 113),Z3848,(R (R Z6783 u68 68) u98 98)⟩,⟨(R u24 Z1078 24),Z2788,(R (R Z4600 u102 102) u107 107),Z6944⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7160 u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1399 32),(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R Z4988 u76 76) u120 120)⟩,⟨⟨(R u90 Z502 90),(R (R Z7440 u94 94) u110 110),(R u90 Z502 90),(R u90 Z502 90)⟩,(R Z2002 u40 40),Z3615,(R (R Z5677 u102 102) u120 120)⟩,⟨⟨(R u90 Z904 90),(R (R Z7719 u94 94) u110 110),(R u90 Z904 90),(R u90 Z904 90)⟩,(R u49 Z2547 49),Z3881,(R (R Z6837 u68 68) u94 94)⟩,⟨Z1096,(R u49 Z2920 49),(R (R Z4684 u107 107) u120 120),(R (R Z6989 u94 94) u116 116)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7201,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1492,Z3352,(R Z5135 u120 120)⟩,⟨⟨(R u79 Z645 79),(R (R Z7578 u94 94) u98 98),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2156,Z3688,(R (R Z6519 u94 94) u110 110)⟩,⟨⟨(R u24 Z975 24),(R Z7747 u98 98),(R u24 Z975 24),(R u24 Z975 24)⟩,(R (R Z2645 u99 99) u116 116),(R Z4032 u72 72),(R Z6883 u68 68)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z2987 u26 26),(R Z4752 u72 72),(R Z7032 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7105,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 Z1317 90),(R u63 Z3126 63),(R (R Z4797 u72 72) u124 124)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z7268 u110 110),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u49 (R u1 Z1679 1) 49),Z3491,(R (R Z5282 u102 102) u120 120)⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R (R Z7633 u94 94) u98 98),(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,Z2368,Z3811,(R Z6752 u68 68)⟩,⟨⟨(R Z1046 u23 23),(R Z7838 u110 110),(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u113 Z2745 113),(R Z4301 u120 120),(R Z6914 u116 116)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7129 u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1364 u31 31),Z3194,(R (R (R Z4891 u72 72) u107 107) u120 120)⟩,⟨⟨(R u65 Z441 65),(R Z7345 u94 94),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1929,Z3572,(R (R Z5387 u102 102) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7687,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u113 Z2534 113),Z3861,(R Z6791 u68 68)⟩,⟨Z1082,(R (R Z2802 u102 102) u120 120),(R (R Z4612 u102 102) u120 120),Z6969⟩⟩,⟨⟨⟨Z152,(R Z7169 u110 110),Z152,Z152⟩,(R u32 Z1411 32),(R u127 Z3257 127),(R (R (R Z5054 u76 76) u120 120) u124 124)⟩,⟨⟨(R u15 Z531 15),(R (R Z7449 u98 98) u110 110),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z2131 u106 106) u107 107),Z3620,(R Z5706 u120 120)⟩,⟨⟨Z913,(R (R Z7728 u94 94) u110 110),Z913,Z913⟩,(R u49 Z2551 49),Z3885,(R (R (R Z6844 u68 68) u98 98) u110 110)⟩,⟨Z1121,(R u113 Z2940 113),(R Z4704 u124 124),(R Z6995 u98 98)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7235 u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1497 u94 94) u95 95),Z3378,(R (R Z5162 u102 102) u120 120)⟩,⟨⟨(R u79 Z656 79),(R Z7587 u94 94),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2315,Z3733,(R Z6713 u68 68)⟩,⟨⟨(R u24 Z981 24),(R (R (R Z7763 u98 98) u110 110) u116 116),(R u24 Z981 24),(R u24 Z981 24)⟩,(R Z2670 u36 36),(R Z4054 u76 76),Z6889⟩,⟨(R u24 Z1198 24),(R u90 Z3009 90),(R (R Z4765 u72 72) u120 120),Z7036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7110,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u90 Z1328 90),(R u127 Z3151 127),(R (R Z4836 u72 72) u124 124)⟩,⟨⟨(R u15 Z309 15),(R Z7279 u110 110),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1736 u36 36),Z3498,(R Z5297 u106 106)⟩,⟨⟨(R u79 Z747 79),(R Z7641 u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u49 Z2510 49),Z3817,(R Z6762 u68 68)⟩,⟨⟨(R u87 Z1053 87),(R Z7851 u110 110),(R u87 Z1053 87),(R u87 Z1053 87)⟩,Z2767,(R Z4434 u102 102),(R Z6922 u98 98)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7135 u98 98),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1376,Z3198,(R (R Z4930 u76 76) u106 106)⟩,⟨⟨(R u65 Z450 65),(R Z7369 u99 99),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1933,Z3589,(R (R Z5400 u106 106) u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2538 113),Z3868,(R Z6817 u68 68)⟩,⟨(R u24 Z1087 24),(R u63 Z2814 63),(R (R Z4624 u103 103) u106 106),Z6974⟩⟩,⟨⟨⟨Z194,(R Z7177 u94 94),Z194,Z194⟩,(R (R (R Z1445 u76 76) u96 96) u124 124),(R u63 Z3269 63),(R Z5066 u106 106)⟩,⟨⟨Z567,(R Z7464 u110 110),Z567,Z567⟩,Z2142,Z3637,(R (R (R Z5814 u102 102) u120 120) u124 124)⟩,⟨⟨(R u87 Z949 87),(R Z7732 u94 94),(R u87 Z949 87),(R u87 Z949 87)⟩,(R (R Z2593 u98 98) u116 116),(R Z3986 u72 72),(R (R Z6859 u68 68) u110 110)⟩,⟨(R Z1127 u94 94),(R u113 Z2955 113),(R (R Z4734 u72 72) u76 76),(R Z7000 u98 98)⟩⟩,⟨⟨⟨Z262,(R (R Z7239 u94 94) u99 99),Z262,Z262⟩,(R u32 Z1504 32),Z3418,(R Z5191 u120 120)⟩,⟨⟨(R u79 Z660 79),(R (R Z7594 u98 98) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z2343 u110 110) u111 111),Z3763,(R (R Z6721 u68 68) u98 98)⟩,⟨⟨(R u24 Z987 24),(R (R Z7767 u98 98) u116 116),(R u24 Z987 24),(R u24 Z987 24)⟩,(R u49 Z2705 49),(R Z4120 u76 76),Z6895⟩,⟨(R u32 (R u24 Z1202 24) 32),(R u63 Z3025 63),(R (R Z4775 u72 72) u102 102),Z7045⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14573 ok14573)
