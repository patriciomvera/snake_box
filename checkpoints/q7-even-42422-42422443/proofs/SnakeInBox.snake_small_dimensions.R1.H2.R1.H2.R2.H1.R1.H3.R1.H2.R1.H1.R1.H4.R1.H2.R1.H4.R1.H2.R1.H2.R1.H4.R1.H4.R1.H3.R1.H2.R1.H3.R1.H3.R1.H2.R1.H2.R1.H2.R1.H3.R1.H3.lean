import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s31910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 8707664934791293583398) (lf 57349)) (node (lf 1466531) (lf 927847081589604396) (lf 1466531) (lf 1466531)) (node (lf 47834460741651) (lf 108864469516296) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028069) (lf 990882084149297160) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 123151745122339) (lf 891810589734125618) (lf 11476885643)) (node (lf 16040452263) (lf 8855401021365870575662) (lf 16040452263) (lf 16040452263)) (node (lf 16711885015) (lf 1004411578487455764) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 7231790286609372577804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1243008891726479364) (lf 8043645186436697161744) (lf 8707809066472044118084) (lf 1243008891726479364)) (node (lf 67624059232307) (lf 9298239979323086733370) (lf 67624059232307) (lf 67624059232307)) (node (lf 942187) (lf 1004411579963850794) (lf 942187) (lf 942187)) (node (lf 9482761497348356702400) (lf 891789699013197836) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 88521223348365) (lf 837755298235498524) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940565910645915652) (lf 1117005965339295822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 1004421477447696454) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 8117540251321749930004) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335435) (lf 3309929) (lf 9002857875967457067046) (lf 1335435)) (node (lf 11745419399) (lf 1008919572671741996) (lf 11745419399) (lf 11745419399)) (node (lf 48933972369429) (lf 134155384815624) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 1098971775351734280) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720901) (lf 900805697044971536) (lf 972885277557686328) (lf 86321394720901)) (node (lf 11289920815357227327522) (lf 981894682144096310) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9224371956933029675162) (lf 122606552809508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 738667311682322444) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838921751) (lf 8265069165716397735952) (lf 990910672257384536) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 9298086860234290741312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 1098983324385181746) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 738671706507608084) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 1008916278163537948) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 981902372551442516) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 1099000918718709842) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 8117333094534983532580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 972870983906426922) (lf 13221601413)) (node (lf 102816082649227) (lf 1135026961187029036) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 891789698409218060) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 882808885621522440) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892706439) (lf 963849490866208784) (lf 1062970465587003448) (lf 13892706439)) (node (lf 12013838485) (lf 9298140897932261146678) (lf 12013838485) (lf 12013838485)) (node (lf 15101305051) (lf 105014367158308) (lf 15101305051) (lf 15101305051)) (node (lf 2105567) (lf 7305676342096147333132) (lf 2105567) (lf 2105567))) (node (node (lf 14496825494) (lf 9298140877041540218896) (lf 14496825494) (lf 14496825494)) (node (lf 16980091067) (lf 113263120121934) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 1004410481660166204) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 8117333085738890510356) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 8265105201110486532124) (lf 1269903) (lf 1269903)) (node (lf 1695883) (lf 9298140915524447191126) (lf 1695883) (lf 1695883)) (node (lf 7584194665) (lf 134155384815720) (lf 7584194665) (lf 7584194665)) (node (lf 3178833) (lf 7969840206738331500580) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 990885383489945642) (lf 13355901063)) (node (lf 59927477723173) (lf 900825490267832366) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798002144061571222) (lf 1099000914021089292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 990907372917112840) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 900819990696345616) (lf 8117540273311982485564) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 1008916280176803898) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 1004411579695415334) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 76972793724940) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 1080949679992438812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 1117010368754810966) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621361844068098148) (lf 1004418178778546244) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162411) (lf 8117414150532183326740) (lf 3162411) (lf 3162411))) (node (node (lf 1319069) (lf 864791188308672556) (lf 1319069) (lf 1319069)) (node (lf 129757137633420) (lf 122604941836296) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577880243) (lf 738671705165299720) (lf 16577880243) (lf 16577880243)) (node (lf 3424599) (lf 9002956954059747770404) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90119) (lf 3440993) (lf 972868784883171366) (lf 90119)) (node (lf 10773348923200854310916) (lf 1080969471201902636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 133605361377491) (lf 118753631862792) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 765703198936973320) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 24740152582155) (lf 131954818023459) (lf 1062947375842918450) (lf 24740152582155)) (node (lf 1581231) (lf 9150666020136072118318) (lf 1581231) (lf 1581231)) (node (lf 16711885001) (lf 1004423673115541524) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 8707529812508821061644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182981046450943836164) (lf 9298023783451228373008) (lf 9002983993249698086980) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 963880284305670208) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 1004423674591936554) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 9002956940865608237068) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 9297996768450533867548) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 9150548944137946316878) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314358828) (lf 1062958370959122502) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522871) (lf 9003001981259928535060) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3244397) (lf 9002893904764476096550) (lf 872488965)) (node (lf 15503515783) (lf 117653516222508) (lf 15503515783) (lf 15503515783)) (node (lf 64327135158341) (lf 738667311078342668) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 97863514603528) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 702640716170477700) (lf 8043483056850111528976) (lf 1098986069003108408) (lf 702640716170477700)) (node (lf 12282388627) (lf 1135017069474971702) (lf 12282388627) (lf 12282388627)) (node (lf 53332555816989) (lf 882795693293994020) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 747674507715854348) (lf 1056891) (lf 1056891))) (node (node (lf 1761431) (lf 981863889644453904) (lf 1062970465587101788) (lf 1761431)) (node (lf 68723839311931) (lf 1080969471202066496) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 107764957872184) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 7969732111551181389844) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 927827290783072284) (lf 221199) (lf 221199)) (node (lf 1035941177416278150) (lf 1080983764853276756) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194347) (lf 1098997064119607384) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 8117369123332002562084) (lf 3522881) (lf 3522881)))) (node (node (node (lf 882795696851353733) (lf 3408249) (lf 1098971775351849002) (lf 882795696851353733)) (node (lf 837765199679471754) (lf 1117024657037197356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 972854491702034444) (lf 1761367) (lf 1761367)) (node (lf 136905708437720) (lf 103361072824328) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1140973581) (lf 1116971880478507024) (lf 1099008059235991608) (lf 1140973581)) (node (lf 16443220133) (lf 9298239977124063477814) (lf 16443220133) (lf 16443220133)) (node (lf 16980386013) (lf 1062954526426628132) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 9002776796880513089548) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 9150666003643397701648) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 1080977173689270350) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 1004423675799896124) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 6936777493816350752788) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 9298140883638609985564) (lf 1564823) (lf 1564823)) (node (lf 15772377227) (lf 9150666042126304673878) (lf 15772377227) (lf 15772377227)) (node (lf 16175194349) (lf 738667307118723080) (lf 16175194349) (lf 16175194349)) (node (lf 3293521) (lf 9002857874867945439268) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188959098322862084) (lf 3441023) (lf 9003074050948594499626) (lf 1188959098322862084)) (node (lf 11068532865973856059428) (lf 1008916279371497518) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 53332287348821) (lf 860278798225293332) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250171) (lf 118754235842568) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 9297978747454954586128) (lf 990895279094595644) (lf 10403094675)) (node (lf 135801968418983) (lf 8265069188806141919290) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095537184) (lf 105014501376038) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969217) (lf 7748479264659274694668) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 900815593455075356) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 1117012567778066522) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 107764958167108) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 7748515297854340235284) (lf 3457325) (lf 3457325))) (node (node (lf 1319057) (lf 1008906378532012076) (lf 1319057) (lf 1319057)) (node (lf 1071978770998018190) (lf 122606552645640) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 846758097832804360) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211609) (lf 9002983975657512042532) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 1098969576328593446) (lf 77978150488493595035746308)) (node (lf 1876133) (lf 13422460972) (lf 1876133) (lf 1876133)) (node (lf 133055538446547) (lf 12818645000) (lf 133055538446547) (lf 133055538446547)) (node (lf 7986667575) (lf 1062940778772611080) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887580933094851559428) (lf 1008919572671742019) (lf 945859281344233528) (lf 9887580933094851559428)) (node (lf 1974465) (lf 8043618185729653817398) (lf 1974465) (lf 1974465)) (node (lf 12765570287955625000986) (lf 1062972117538930708) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 141304224719069) (lf 6567779557548658819084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312403) (lf 981894679593959440) (lf 1062957271447568452) (lf 10537312403)) (node (lf 138001394393259) (lf 1117002671636545600) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 1062972119015325738) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 9002983962463372509196) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 8265006121918684200988) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736550504384708614) (lf 9150566958536455831630) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091621) (lf 990907373118521426) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309881) (lf 6936723459416915230756) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 9002983976757023670310) (lf 1409392645)) (node (lf 1400875) (lf 138546787287084) (lf 1400875) (lf 1400875)) (node (lf 64327672078421) (lf 1004396184787566604) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306077753) (lf 107756703383560) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154239495) (lf 9297861653864642740240) (lf 115455700910136) (lf 3154239495)) (node (lf 16308920467) (lf 9298086854736732602422) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057749) (lf 1004411579561197604) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 7969741114352389636108) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 1134986279256752144) (lf 14429642887) (lf 14429642887)) (node (lf 35738221912093) (lf 8265123235300205346880) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676933) (lf 115455096930360) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 9002749779680795328532) (lf 3195157) (lf 3195157))) (node (node (lf 778255) (lf 8855364982673246896156) (lf 778255) (lf 778255)) (node (lf 118760746303684) (lf 1117015860944044116) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943791) (lf 1062972122370768988) (lf 16040943791) (lf 16040943791)) (node (lf 3227973) (lf 891802890870915108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 8707709972986590625834) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 7084369475098456277038) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038389123694614) (lf 76972793782284) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615731) (lf 945863679390810120) (lf 8389615731) (lf 8389615731))) (node (node (lf 2214731785) (lf 7600842263873569800208) (lf 882808888037507132) (lf 2214731785)) (node (lf 134153036513444) (lf 864793388674187322) (lf 134153036513444) (lf 134153036513444)) (node (lf 1135030266232520860) (lf 1098968476817285156) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 801717706465624076) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 837755296490553372) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 119860189937748) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 1098983325056270396) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 945837291111645204) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627507527822) (lf 9150666010240467468316) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613965) (lf 9298276025712291807322) (lf 1613965) (lf 1613965)) (node (lf 7852679251) (lf 76969572139016) (lf 7852679251) (lf 7852679251)) (node (lf 3227987) (lf 882795693897973796) (lf 3227987) (lf 3227987)))) (node (node (node (lf 145136608681988) (lf 79169333854224) (lf 7969840214434912895026) (lf 145136608681988)) (node (lf 11142112669538808283150) (lf 927837186387722286) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12691900407449987498068) (lf 1004400583371014164) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727732084845) (lf 134148204068872) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161207443) (lf 8264979093723850162192) (lf 1098981670956892220) (lf 14161207443)) (node (lf 1107989974220161174) (lf 1135009369000935482) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9445746397716005191840) (lf 1099000915765919782) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050849) (lf 8707709956493916209164) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 900819991501651996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 1135030264822464608) (lf 565315) (lf 565315)) (node (lf 1958123) (lf 1062957277017636932) (lf 1958123) (lf 1958123)) (node (lf 3440943) (lf 8707745989688981749780) (lf 3440943) (lf 3440943))) (node (node (lf 15101075617) (lf 109963645501484) (lf 15101075617) (lf 15101075617)) (node (lf 7584096273) (lf 122607492284424) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867093) (lf 1062930883167813640) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359067) (lf 1062939679261524004) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 7969840207837843128358) (lf 1138823)) (node (lf 56628540203047) (lf 131954818023468) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089990970954113170) (lf 129749620613128) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130743) (lf 882798990016725000) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887652997286160605188) (lf 702640709660016656) (lf 1062952873400696888) (lf 9887652997286160605188)) (node (lf 1466419) (lf 8265006136212335362102) (lf 1466419) (lf 1466419)) (node (lf 16846135515) (lf 860280998322323492) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527037) (lf 7305649320498383061004) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537312389) (lf 1135017066924834832) (lf 9002984000946279481426) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 8043708263219759530048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 1004410480989077554) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1062926485121990668) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 927851484870721564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023060679) (lf 9298167932724164952142) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135039063399416036) (lf 1062964968028889170) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 7231889378995314442276) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 9002812842170206535722) (lf 4630683653)) (node (lf 58827831877675) (lf 1135024762163740716) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327403610133) (lf 882810539720867852) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950943320) (lf 120952453529608) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13892722831) (lf 864770297587662864) (lf 118754235842616) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 1116992771199762486) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861204) (lf 972867685841567780) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138689183988937637950) (lf 9002758782482003574796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10738647188) (lf 9298122862643030704144) (lf 10738647188) (lf 10738647188)) (node (lf 12953559227) (lf 9298167925027583557696) (lf 12953559227) (lf 12953559227)) (node (lf 15369543845) (lf 129757338239032) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 7748380189865518874644) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 1080949679992766492) (lf 1319055) (lf 1319055)) (node (lf 14497161414) (lf 1135043453861691476) (lf 14497161414) (lf 14497161414)) (node (lf 8855513644349823500462) (lf 129749620686943) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162439) (lf 1062939679261130788) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 8707746001783609655338) (lf 4765048839)) (node (lf 33538124898317) (lf 900822191732899886) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804250415303) (lf 1062954524816015372) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 1062957271447273480) (lf 8255135803) (lf 8255135803))) (node (node (lf 87970662170764) (lf 8264925050528321617936) (lf 8707755018878469062716) (lf 87970662170764)) (node (lf 1499191) (lf 9150449853951027707962) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 122606687027238) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 882782497342423052) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 85767544471580) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 138551887888468) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 891820484734795844) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 1098959680723943444) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 837765192095219756) (lf 6509830173) (lf 6509830173)) (node (lf 15906611397) (lf 9298276037806919712880) (lf 15906611397) (lf 15906611397)) (node (lf 16846332147) (lf 972854491231649800) (lf 16846332147) (lf 16846332147)) (node (lf 3391829) (lf 891802893152731172) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10403029131) (lf 1134986279256350736) (lf 9002857882564526833714) (lf 10403029131)) (node (lf 11745452199) (lf 1008901980485746734) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930391) (lf 882810540257738772) (lf 136904298930391) (lf 136904298930391)) (node (lf 68726792364093) (lf 6272559594774731063308) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7748434236364146507923) (lf 900825488254566416) (lf 8707755023276515573828) (lf 7748434236364146507923)) (node (lf 171531867521081) (lf 8855446063959214129210) (lf 171531867521081) (lf 171531867521081)) (node (lf 876645) (lf 882810541734133802) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 8117450174931155845132) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 9297978754052024352796) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221260487139394) (lf 963883575726997582) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925291) (lf 1098986069003329604) (lf 1925291) (lf 1925291)) (node (lf 3162419) (lf 7969939277134040809492) (lf 3162419) (lf 3162419))) (node (node (lf 417827) (lf 1080966172666970156) (lf 417827) (lf 417827)) (node (lf 184725470445584) (lf 122608163454984) (lf 184725470445584) (lf 184725470445584)) (node (lf 13724936101522781798484) (lf 90163711868936) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3539291) (lf 6936741474914936373286) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 9002812839971183280166) (lf 90117)) (node (lf 1351717) (lf 105558753935404) (lf 1351717) (lf 1351717)) (node (lf 102158438020456222141603906) (lf 108858027065352) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582645) (lf 90166933094408) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269899) (lf 131948911886371) (lf 9002902918560800620594) (lf 1269899)) (node (lf 16040452239) (lf 8855446057362144362542) (lf 16040452239) (lf 16040452239)) (node (lf 136904298930377) (lf 1004418175557320724) (lf 136904298930377) (lf 136904298930377)) (node (lf 114852565098911132447113276) (lf 7748299120674179547148) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10182981046450943836164) (lf 8265006115321614434320) (lf 9002956971651933814852) (lf 10182981046450943836164)) (node (lf 94902964506261946789871642) (lf 9298276008120105762874) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 1004418177033715754) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 8707754992490189996044) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638229) (lf 8264979100320919928860) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369576645) (lf 1135020364117213262) (lf 15369576645) (lf 15369576645)) (node (lf 13429734148749317144620) (lf 990900776048754758) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326259) (lf 8707836061681529323540) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335443) (lf 3342697) (lf 7748515307749944885286) (lf 1335443)) (node (lf 15503581351) (lf 1080977167783411756) (lf 15503581351) (lf 15503581351)) (node (lf 51132995625029) (lf 666609717040283660) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 97860293378056) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940485) (lf 7600761199080276983824) (lf 990899676335603768) (lf 9731940485)) (node (lf 11289920813158002606098) (lf 1008916279908368438) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810525) (lf 860290893927120932) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8707601870102859120652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237139) (lf 9150512881256066826256) (lf 9003002018643323879512) (lf 1237139)) (node (lf 1548349) (lf 963875879145603136) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 6936714443421567451156) (lf 3178765) (lf 3178765))) (node (node (lf 516129) (lf 1080973872201596956) (lf 516129) (lf 516129)) (node (lf 127008023044231) (lf 1080981565829988436) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584210991) (lf 990910671653404760) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 765702103586127908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 990885382684344362) (lf 11074183301)) (node (lf 129205167055019) (lf 1080987063388209196) (lf 129205167055019) (lf 129205167055019)) (node (lf 102762974726248130400632852) (lf 1004411577950584844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956283609) (lf 891816085010481160) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892968591) (lf 981863889644126224) (lf 1098999263142838328) (lf 13892968591)) (node (lf 16443138213) (lf 8855446061760190873654) (lf 16443138213) (lf 16443138213)) (node (lf 123709890977949) (lf 90166933577764) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 8117333081340843999244) (lf 2105535) (lf 2105535))) (node (node (lf 14496825492) (lf 8855446040869469945872) (lf 14496825492) (lf 14496825492)) (node (lf 139100906021021) (lf 963883583377424462) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 891816086688284732) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 765693307493105684) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 8855401011470265925660) (lf 1564827) (lf 1564827)) (node (lf 1925339) (lf 8855446079352376918102) (lf 1925339) (lf 1925339)) (node (lf 8657969261) (lf 1099008059235991647) (lf 8657969261) (lf 8657969261)) (node (lf 3211601) (lf 8117414159328276348964) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 8707854088174666743850) (lf 13356032135)) (node (lf 59926403915789) (lf 864786791604420654) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061472918) (lf 860277698713649172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315739) (lf 1062964968028782600) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 819734302656217104) (lf 972880880585080892) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1080973874214862906) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 1062926485121597452) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 1116978477548273692) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 1135024767264325718) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 972885278027612228) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 846758100785922068) (lf 3244331) (lf 3244331))) (node (node (lf 10805813393) (lf 109963377033260) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 81370235961352) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 747678904554258440) (lf 16846315731) (lf 16846315731)) (node (lf 3490135) (lf 8117540260117842952228) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3473761) (lf 990883183661088806) (lf 155655)) (node (lf 1315106069256880132) (lf 1116998268757737516) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410953375891) (lf 120959097602056) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 91263223513096) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740957888523) (lf 131954818023491) (lf 1098976173398753330) (lf 24740957888523)) (node (lf 1433745) (lf 9298239972726016966702) (lf 1433745) (lf 1433745)) (node (lf 1117015867454570696) (lf 81370840555540) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139105067245757) (lf 9002677717688710758412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1243039678521843716) (lf 927851484065415184) (lf 990899677141106756) (lf 1243039678521843716)) (node (lf 103916399648923) (lf 981894682815184960) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 105014769811498) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 8117540246923703418892) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 900825489059872796) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854511682) (lf 9298122896727891165262) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091627) (lf 1062972120894373958) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178809) (lf 1062930883168501780) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3260781) (lf 9002902911963730853926) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 123151745450028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734814781461) (lf 1004392886252634124) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295513) (lf 1062947375842476040) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3154255887) (lf 8264843985735028801552) (lf 1062958370958917688) (lf 3154255887)) (node (lf 16308953267) (lf 927841584434233398) (lf 16308953267) (lf 16308953267)) (node (lf 68725718605909) (lf 1004410480049553444) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056887) (lf 6936723446222775697420) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 1008885487811330064) (lf 1098999263142936668) (lf 12282159251)) (node (lf 33539064438813) (lf 1135012667535818816) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564517) (lf 122608700391480) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 8117306064141126238228) (lf 3457297) (lf 3457297))) (node (node (lf 778267) (lf 7896134290838605381660) (lf 778267) (lf 778267)) (node (lf 1035945575462789254) (lf 1117012562409111636) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194343) (lf 120953259155548) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 9002812838871671652388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3424633) (lf 7231970447087142141994) (lf 1105927)) (node (lf 1053944579064422562) (lf 1135039055815114796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 103367511432038939215151174) (lf 1004421473555382284) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754200477912) (lf 1062952873400696840) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1140973577) (lf 1134986279256424464) (lf 7748515319844572790844) (lf 1140973577)) (node (lf 16443220117) (lf 9298276005921082507318) (lf 16443220117) (lf 16443220117)) (node (lf 15101304989) (lf 1062939679261450276) (lf 15101304989) (lf 15101304989)) (node (lf 2023663) (lf 6936777489418304241676) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 9298239956233342550032) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 1117005970708299854) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 105015977771068) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 9002812830075578630164) (lf 3522847) (lf 3522847))) (node (node (lf 1826967) (lf 8855446047466539712540) (lf 1826967) (lf 1826967)) (node (lf 128657491869834) (lf 8855446081551400173658) (lf 128657491869834) (lf 128657491869834)) (node (lf 17248952557) (lf 747674506507681800) (lf 17248952557) (lf 17248952557)) (node (lf 3342673) (lf 7748515306650433257508) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188959098322862084) (lf 3473791) (lf 97863514652722) (lf 1188959098322862084)) (node (lf 11068532865973856059404) (lf 1080973873409556526) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 66526426882133) (lf 1004393986301149204) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 1062968266563715080) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 7084387473004291375120) (lf 8707854098070271393852) (lf 12013707411)) (node (lf 135801968320663) (lf 8855364999165921312826) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345474265) (lf 1062972118746890278) (lf 141302345474265) (lf 141302345474265)) (node (lf 8657838145) (lf 7969840193544191967244) (lf 8657838145) (lf 8657838145))) (node (node (lf 51131384569877) (lf 783712102706954268) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559201) (lf 1135026966287581274) (lf 12953559201) (lf 12953559201)) (node (lf 16846266603) (lf 107759119622212) (lf 16846266603) (lf 16846266603)) (node (lf 3506477) (lf 7969876226739257507860) (lf 3506477) (lf 3506477))) (node (node (lf 1581217) (lf 1080963973643681836) (lf 1581217) (lf 1581217)) (node (lf 7584096335) (lf 122606686879752) (lf 7584096335) (lf 7584096335)) (node (lf 2007157) (lf 882786895388639240) (lf 2007157) (lf 2007157)) (node (lf 3227993) (lf 990882084955062308) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 7231970444888118886438) (lf 1106053)) (node (lf 15369281669) (lf 117661166649388) (lf 15369281669) (lf 15369281669)) (node (lf 119861130453138) (lf 6980100104) (lf 119861130453138) (lf 119861130453138)) (node (lf 16712130803) (lf 1098969576328445960) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887652990688889487364) (lf 1008926174237950042) (lf 972880879511109688) (lf 9887652990688889487364)) (node (lf 1974417) (lf 9150422830154240180278) (lf 1974417) (lf 1974417)) (node (lf 104576584825608357357961242) (lf 1098959680724262932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 738667308461096972) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537312389) (lf 1008916277358231568) (lf 1098986069003403332) (lf 10537312389)) (node (lf 102816351084699) (lf 1135017070146060352) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 1099000916034355242) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 990868890815528972) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 8855301932278463594524) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393167559) (lf 9298140911126400680014) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177957) (lf 1004423677276291154) (lf 16175177957) (lf 16175177957)) (node (lf 3326265) (lf 8707610890496253411364) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 1062940778773151782) (lf 2483134469)) (node (lf 32438747504683) (lf 1008923970718318636) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133264076821) (lf 1004400582834143244) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528305946681) (lf 108856349229064) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301985295) (lf 783705503087034384) (lf 1062964968028782648) (lf 5301985295)) (node (lf 102816619585683) (lf 981884780365381686) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555767837) (lf 945860936114782244) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 8117315066942334484492) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 8265105194513416765456) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311917) (lf 9298140903429819285568) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676901) (lf 122609640030264) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 747678905762365460) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614215221262) (lf 963856087936303132) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118760746303684) (lf 1135030259721961556) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911055) (lf 1098999263142862940) (lf 16040911055) (lf 16040911055)) (node (lf 3260741) (lf 972867685371543588) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 9002857878166480322602) (lf 4764803079)) (node (lf 33538124898341) (lf 900819992709611566) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311441748167) (lf 105012756545548) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615723) (lf 972885277557686280) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035172900632860393480) (lf 783705505637187600) (lf 8707746011679214305340) (lf 10035172900632860393480)) (node (lf 134153036513428) (lf 8043645209526441345082) (lf 134153036513428) (lf 134153036513428)) (node (lf 1826911) (lf 1099000915631702052) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 8707664920497642422284) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 864776894657429532) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 123158724870228) (lf 516151) (lf 516151)) (node (lf 1108016365720617126) (lf 1098981670956818492) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260709) (lf 990873288056438804) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 9298239962830412316700) (lf 1318945) (lf 1318945)) (node (lf 1941725) (lf 9150666047623862812768) (lf 1941725) (lf 1941725)) (node (lf 7852679219) (lf 846753699786227720) (lf 7852679219) (lf 7852679219)) (node (lf 3277139) (lf 8707745998485074772004) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1138699) (lf 79170474893328) (lf 8117414167024857743410) (lf 1138699)) (node (lf 11142328850567594852390) (lf 8265069182209072152622) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1549304248956297302) (lf 122605479067668) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727329366109) (lf 1099008059235991560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 8855274904083629555728) (lf 9003074060844199149628) (lf 12013756563)) (node (lf 1107989974220062870) (lf 8043744288718243676218) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1153045214564941984) (lf 122606955462698) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 9002857861673805905932) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280076) (lf 819740899725983772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 1117024662405972080) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1062957271447494724) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 9002893894868871446548) (lf 3457327) (lf 3457327))) (node (node (lf 303139) (lf 927843783054671916) (lf 303139) (lf 303139)) (node (lf 184725470445646) (lf 12818251784) (lf 184725470445646) (lf 184725470445646)) (node (lf 112434676557187077582389332) (lf 1098959680723648520) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3391835) (lf 1098968476817358884) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 8117414160427787976742) (lf 1204359)) (node (lf 10847144907794593103878) (lf 136352864600108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51133264076883) (lf 129757338238984) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880279) (lf 972870983906312200) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720907) (lf 6420169578360718196752) (lf 1098981670956531768) (lf 86321394720907)) (node (lf 32439284424723) (lf 9298023804341949300790) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832853147) (lf 765702102982148132) (lf 14832853147) (lf 14832853147)) (node (lf 139104664395965) (lf 7748371178268217606156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237015) (lf 927820693713305616) (lf 990907373722501202) (lf 1237015)) (node (lf 9224227824150620029098) (lf 8265069192104676802624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 1004411580500721714) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 1098955282677825548) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615890572) (lf 109961632448540) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118210990497927) (lf 9150666037728258162766) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 1062972121699680338) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 7305676355290286866468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 846770192461004842) (lf 4630814725)) (node (lf 58827831894059) (lf 1008926169741606956) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 882782499154460684) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943288) (lf 6979780616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222795) (lf 109960826814480) (lf 1062968266563715128) (lf 11745222795)) (node (lf 12685041829) (lf 1135007169977679926) (lf 12685041829) (lf 12685041829)) (node (lf 12839366271999406669852) (lf 990896932388569124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105595) (lf 765688906225369100) (lf 2105595) (lf 2105595))) (node (node (lf 118757994446996) (lf 8265123208911926280208) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115557187741) (lf 9150666030031676768320) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099008066820014244) (lf 134155384815672) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391773) (lf 8707610881700160389140) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 1116978477548601372) (lf 1564833) (lf 1564833)) (node (lf 14497161412) (lf 8265123247394833252438) (lf 14497161412) (lf 14497161412)) (node (lf 1974385) (lf 129757338239080) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 1098968476816965668) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 9002893906963499352106) (lf 11208351879)) (node (lf 59927477723179) (lf 8043618181331607306286) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441649815) (lf 1062926485121916940) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 1098986069003108360) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 8855220860888101011472) (lf 8117513251714218213436) (lf 1204243)) (node (lf 31339772796967) (lf 9298023806540972556346) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 860290894061338662) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 891789696731381772) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 963856087935975452) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 981902379933450326) (lf 1564855) (lf 1564855)) (node (lf 1621357445551800420) (lf 1004411581708681284) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211559) (lf 7231970434992514236436) (lf 3211559) (lf 3211559))) (node (node (lf 4362346513) (lf 109962840096812) (lf 4362346513) (lf 4362346513)) (node (lf 14832672909) (lf 134153237332063) (lf 14832672909) (lf 14832672909)) (node (lf 16443662547) (lf 76972793364488) (lf 16443662547) (lf 16443662547)) (node (lf 3424597) (lf 8707755005684329529380) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11476770955) (lf 1134986279256612880) (lf 882803390479368242) (lf 11476770955)) (node (lf 11745452175) (lf 1080959575597416494) (lf 11745452175) (lf 11745452175)) (node (lf 15101272279) (lf 882786897200971796) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672658419804) (lf 6567707499954620760076) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 7600923328666862616592) (lf 7969939303522319876164) (lf 1220629)) (node (lf 1531963) (lf 9150593969139103825978) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 17248952545) (lf 882782499758440460) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914386186389) (lf 7084387479601361141788) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459212463387459588) (lf 981897974504915022) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941613) (lf 1099000917779185732) (lf 1941613) (lf 1941613)) (node (lf 3195187) (lf 8117513229723985657876) (lf 3195187) (lf 3195187))) (node (node (lf 1351843) (lf 1116994970222805036) (lf 1351843) (lf 1351843)) (node (lf 1728595) (lf 107764957872136) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 846766893925957640) (lf 139104933028083) (lf 139104933028083)) (node (lf 3244381) (lf 765703203097755686) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 846767993437749286) (lf 155653)) (node (lf 1315075282931302404) (lf 963875879145439276) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 102157552558725185994768402) (lf 122608834625544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 1062939679260966920) (lf 16712114405) (lf 16712114405))) (node (node (lf 1400971) (lf 131948912074796) (lf 9002983983354093436978) (lf 1400971)) (node (lf 96218744414351) (lf 9150593962542034059310) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101272265) (lf 972858889748545556) (lf 15101272265) (lf 15101272265)) (node (lf 114852675792886373586534460) (lf 7969660049559096819724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1243039678521843730) (lf 8855301925681393827856) (lf 8117540277710028996676) (lf 1243039678521843730)) (node (lf 94905178124558541550665754) (lf 927851487286640704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 972870984376451114) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 9002902897670079692812) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638221) (lf 8855274910680699322396) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495621) (lf 8043744299713359953998) (lf 13490495621) (lf 13490495621)) (node (lf 13429788193594314407980) (lf 1004423676470984774) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359031) (lf 990873288862040084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 729663413244969092) (lf 3178861) (lf 882796793409601574) (lf 729663413244969092)) (node (lf 12282290311) (lf 1117005965339246636) (lf 12282290311) (lf 12282290311)) (node (lf 64327672045651) (lf 1004384090159480844) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 846774590507466760) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537279629) (lf 702640712344371216) (lf 107759119401016) (lf 10537279629)) (node (lf 11289920815357025861650) (lf 1080973873946427446) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555817045) (lf 846766896274964516) (lf 53332555817045) (lf 53332555817045)) (node (lf 9335178535360133824700) (lf 9002749775282748817420) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237127) (lf 9298086833846011674640) (lf 1062968266563846232) (lf 1237127)) (node (lf 35738222026797) (lf 981890277923520576) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 105015977410616) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 1117002669220626460) (lf 778273) (lf 778273)) (node (lf 1035945575865450695) (lf 1135024762163740756) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7449927727) (lf 118754235899992) (lf 7449927727) (lf 7449927727)) (node (lf 3473729) (lf 8707628904894762926116) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 93465468141610) (lf 13221666949)) (node (lf 129204361715851) (lf 1117015860944044076) (lf 129204361715851) (lf 129204361715851)) (node (lf 102762974708232082422267924) (lf 945832893937762316) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140754200477940) (lf 945859281344233480) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7600842263877932630150) (lf 1008885487811002384) (lf 129749620686904) (lf 7600842263877932630150)) (node (lf 16443138197) (lf 9150593966940080570422) (lf 16443138197) (lf 16443138197)) (node (lf 16980353243) (lf 122606553202724) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 765688909446594572) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 9150593946049359642640) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 981897981886939214) (lf 12953559197) (lf 12953559197)) (node (lf 7986798663) (lf 1004418178241675324) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 8707628896098669903892) (lf 3359007) (lf 3359007))) (node (node (lf 1826971) (lf 8265123215508996046876) (lf 1826971) (lf 1826971)) (node (lf 1794187) (lf 9150593984532266614870) (lf 1794187) (lf 1794187)) (node (lf 8657969257) (lf 1099008066416705644) (lf 8657969257) (lf 8657969257)) (node (lf 3244369) (lf 846766896878944292) (lf 3244369) (lf 3244369)))) (node (node (node (lf 891803995751956615) (lf 3383707) (lf 1062942977796407338) (lf 891803995751956615)) (node (lf 59927477723149) (lf 8265006131814288850990) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798001593970114710) (lf 738671709124853780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 1098993765584617480) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 7896026197850478526480) (lf 8707836083671761879100) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1117002671233892410) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 1004421475300212774) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 1098955282677432332) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069845) (lf 1134992876326191132) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788228421268288241696) (lf 1008926176720978010) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 990899676537126980) (lf 8255283307) (lf 8255283307)) (node (lf 3375405) (lf 8707709960891962720276) (lf 3375405) (lf 3375405))) (node (node (lf 12953329821) (lf 927841584031383596) (lf 12953329821) (lf 12953329821)) (node (lf 16040714439) (lf 122605478772744) (lf 16040714439) (lf 16040714439)) (node (lf 16846315699) (lf 801722100888010760) (lf 16846315699) (lf 16846315699)) (node (lf 3539287) (lf 972867686445547556) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 548871) (lf 3490145) (lf 91266444886054) (lf 548871)) (node (lf 10773348923200854310916) (lf 1135012667535654956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 133605092909203) (lf 120952655151112) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 846767993437601800) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740957921293) (lf 1008919572671741987) (lf 9003074055346641010738) (lf 24740957921293)) (node (lf 1974447) (lf 9298276001523035996206) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 122605479460884) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 6125057699778824273932) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537312403) (lf 109960827142160) (lf 8707854102468317904964) (lf 10537312403)) (node (lf 138001394393267) (lf 1008916280579457088) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 122606955855914) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 972854492306014220) (lf 3252619) (lf 3252619))) (node (node (lf 121508719730837) (lf 7600923335263932383260) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027664488512300269574) (lf 8265123242996786741326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177963) (lf 1099000917913403462) (lf 16175177963) (lf 16175177963)) (node (lf 3211577) (lf 1098959680724336660) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 9002956955159259398182) (lf 2483101701)) (node (lf 1368229) (lf 131948912214060) (lf 1368229) (lf 1368229)) (node (lf 64327135158293) (lf 1004393985764278284) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440295481) (lf 1098976173398310920) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5301739535) (lf 8855139796094808195088) (lf 972892974139195448) (lf 5301739535)) (node (lf 12550824083) (lf 7896134305132256542774) (lf 12550824083) (lf 12550824083)) (node (lf 51133398294557) (lf 891817740586237988) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 7231871351402665394188) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 1080943082922999824) (lf 9003074078436385194076) (lf 14429642899)) (node (lf 68723570860077) (lf 8043744292016778559552) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778560549) (lf 108858027065400) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 738671709728833556) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 8043708243428550230044) (lf 188431) (lf 188431)) (node (lf 1035945575865442438) (lf 1135026961187029076) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194319) (lf 122610311299164) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 846766893926121508) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 8117414162626811232298) (lf 1006706695)) (node (lf 1053937981793255562) (lf 1135043453861691436) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103367511432038939215151126) (lf 990868890211549196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200461528) (lf 1098981670956531720) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1140957193) (lf 6862972500923845558288) (lf 7969876248729490063420) (lf 1140957193)) (node (lf 16443023509) (lf 900825491073138746) (lf 16443023509) (lf 16443023509)) (node (lf 139103322218653) (lf 1062972118612672548) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 7231925394598193938444) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 9298275985030361579536) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 1135020369217814606) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 122608163815484) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 846758097833099284) (lf 3178789) (lf 3178789))) (node (node (lf 1564815) (lf 9150593952646429409308) (lf 1564815) (lf 1564815)) (node (lf 1810629) (lf 9150593986731289870426) (lf 1810629) (lf 1810629)) (node (lf 140753663541484) (lf 765688905285599240) (lf 140753663541484) (lf 140753663541484)) (node (lf 3162451) (lf 7969876235535350530084) (lf 3162451) (lf 3162451)))) (node (node (node (lf 145136138895364) (lf 3506559) (lf 1098976173398360114) (lf 145136138895364)) (node (lf 11068532865973856010252) (lf 1117002670428586030) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 66526963769431) (lf 765693306889125908) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 1098999263142838280) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 900822189719633936) (lf 9003002003250161090620) (lf 14161191059)) (node (lf 855784546461073558) (lf 981886979388637242) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1153045214564942040) (lf 1098983323579875366) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050873) (lf 8117414146134136815628) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569869) (lf 8264925057125391384604) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559293) (lf 1080987069293920352) (lf 17248559293) (lf 17248559293)) (node (lf 1941739) (lf 122608700686404) (lf 1941739) (lf 1941739)) (node (lf 3359023) (lf 8117450179329202356244) (lf 3359023) (lf 3359023))) (node (node (lf 1843361) (lf 1135007169977434156) (lf 1843361) (lf 1843361)) (node (lf 6510206993) (lf 105014769303560) (lf 6510206993) (lf 6510206993)) (node (lf 68727597867123) (lf 945837291111350280) (lf 68727597867123) (lf 68727597867123)) (node (lf 3293529) (lf 8707854084876131860516) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 7305757421183091310630) (lf 1138821)) (node (lf 1368103) (lf 119860189937708) (lf 1368103) (lf 1368103)) (node (lf 133055269986450) (lf 14966128648) (lf 133055269986450) (lf 133055269986450)) (node (lf 16712130791) (lf 93462246801416) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887652997286160605194) (lf 1080987063388209187) (lf 990895278289027128) (lf 9887652997286160605194)) (node (lf 16174817425) (lf 900825490804703286) (lf 16174817425) (lf 16174817425)) (node (lf 12765696389844770185242) (lf 1099000914557960212) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 141304224653501) (lf 6936714439023520940044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286293) (lf 1080973871396290576) (lf 9003074065242245660740) (lf 1286293)) (node (lf 138001260109995) (lf 927847081992372288) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 860290894866645042) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 8707854071681992327180) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939732) (lf 9150449837458353291292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127007486189767) (lf 8855446074954330406990) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980517101) (lf 115455701016658) (lf 16980517101) (lf 16980517101)) (node (lf 3359035) (lf 765702100364902436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 9003074048749571244070) (lf 4630618117)) (node (lf 25841543503883) (lf 1080981565829988396) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327403610181) (lf 122604942196748) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926621024313) (lf 115454224302088) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 9731956875) (lf 819734300642869264) (lf 1098993765584617528) (lf 9731956875)) (node (lf 133603213631667) (lf 1008906378532257846) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057693) (lf 945846088077295652) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 747674510937079820) (lf 974959) (lf 974959))) (node (node (lf 14563860629) (lf 8855401004873196158992) (lf 14563860629) (lf 14563860629)) (node (lf 68723839311901) (lf 8855446067257749012544) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 118753631862840) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 6936723450620822208532) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 981870486714220572) (lf 1319067) (lf 1319067)) (node (lf 13490503876) (lf 1117024657037197396) (lf 13490503876) (lf 13490503876)) (node (lf 16040911023) (lf 1099000919389798492) (lf 16040911023) (lf 16040911023)) (node (lf 3293509) (lf 990882084149461028) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 8117450191423830261802) (lf 2617368583)) (node (lf 24741897609229) (lf 819750795330633774) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415315) (lf 76972794044428) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615707) (lf 990899676335603720) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956877) (lf 7895990169053459496976) (lf 9002893916859104002108) (lf 9731956877)) (node (lf 134152365310100) (lf 8265006138411358617658) (lf 134152365310100) (lf 134152365310100)) (node (lf 794719) (lf 1004400584578973734) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 9002812825677532119052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 109961632120860) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 131954818023508) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 1099000917242314812) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 81370840236052) (lf 3309861) (lf 3309861))) (node (node (lf 2214830097) (lf 9298275991627431346204) (lf 2214830097) (lf 2214830097)) (node (lf 1810573) (lf 9298240000213807661152) (lf 1810573) (lf 1810573)) (node (lf 7718199347) (lf 882782497342062600) (lf 7718199347) (lf 7718199347)) (node (lf 3293523) (lf 9002893903664964468772) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2885787659) (lf 1008885487810928656) (lf 846774593460338738) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 963865983540953134) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248956297300) (lf 846758100181942292) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 68727329366077) (lf 6051198665889813790732) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 9150422809263519252496) (lf 8117459212916736180292) (lf 14161240211)) (node (lf 66524816023607) (lf 8855419042361449857082) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564909216) (lf 846770194809847850) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249018097) (lf 7305793435686459179020) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663780156267462668) (lf 8264961085922410414108) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 1135039060915486832) (lf 680003) (lf 680003)) (node (lf 2056427) (lf 1062972120760156228) (lf 2056427) (lf 2056427)) (node (lf 3506479) (lf 891794097059708948) (lf 3506479) (lf 3506479))) (node (node (lf 319523) (lf 102260219002924) (lf 319523) (lf 319523)) (node (lf 184724396556304) (lf 14965735432) (lf 184724396556304) (lf 184724396556304)) (node (lf 13724936103172250681444) (lf 747687700647411720) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3440987) (lf 9003074047650059616292) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 846767996390572070) (lf 1335431)) (node (lf 10847144912192639614982) (lf 138551887888428) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933972369477) (lf 134153237331976) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 93465468026888) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940491) (lf 6862891436130552741904) (lf 891820483057057848) (lf 9731940491)) (node (lf 63225878437907) (lf 927851486615552054) (lf 63225878437907) (lf 63225878437907)) (node (lf 14698569883) (lf 1004396186398179364) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345131228) (lf 7969732107153134878732) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691175955) (lf 7896134284241535614992) (lf 9003002015344788996178) (lf 3691175955)) (node (lf 9224227824150620029082) (lf 8855365002464456196160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 1004418177570586674) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 9003074034455920082956) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 963880281889751068) (lf 270363) (lf 270363)) (node (lf 127007083520135) (lf 9298239990318203011150) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584211051) (lf 1098993770618060882) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 7748398213060121411620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3178869) (lf 882798990016839722) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1080983764853276716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 1004410478438940684) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950812216) (lf 129749620293640) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706443) (lf 927820693310373904) (lf 1098997064119550008) (lf 13892706443)) (node (lf 12685041813) (lf 8043744286519220420662) (lf 12685041813) (lf 12685041813)) (node (lf 12839492374438441861148) (lf 990882084351082532) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 6936741460621285212172) (lf 2105591) (lf 2105591))) (node (node (lf 118757994446996) (lf 8855419019271705673744) (lf 118757994446996) (lf 118757994446996)) (node (lf 139101174472891) (lf 9298239982621621616704) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 882810542942093372) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 9002758786880050085908) (lf 3440925) (lf 3440925))) (node (node (lf 1826977) (lf 1134992876326518812) (lf 1826977) (lf 1826977)) (node (lf 1794255) (lf 8855419057754612645974) (lf 1794255) (lf 1794255)) (node (lf 7584211053) (lf 134153237332072) (lf 7584211053) (lf 7584211053)) (node (lf 3260743) (lf 7231970443788607258660) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 8707755008982864412714) (lf 13355835527)) (node (lf 59926403964941) (lf 8264979110216524578862) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798002144061571270) (lf 1062972117002059788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 108858631045128) (lf 16980599019) (lf 16980599019))) (node (node (lf 1543675923) (lf 9150368766067990708240) (lf 945859282820808764) (lf 1543675923)) (node (lf 31339772796951) (lf 109963645714490) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843423) (lf 882796792805621798) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 972854491232010252) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 981870486713892892) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1008923977697722454) (lf 1564847) (lf 1564847)) (node (lf 1621361843598311524) (lf 945863686705791044) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260711) (lf 7305757411287486660628) (lf 3260711) (lf 3260711))) (node (node (lf 6509830161) (lf 95663149137964) (lf 6509830161) (lf 6509830161)) (node (lf 15906414733) (lf 105012755791880) (lf 15906414733) (lf 15906414733)) (node (lf 16443662515) (lf 1062926485121237000) (lf 16443662515) (lf 16443662515)) (node (lf 3359063) (lf 8117513238520078680100) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155211) (lf 89620667007004) (lf 8707746006181656166450) (lf 1155211)) (node (lf 16040452267) (lf 1116988373153251374) (lf 16040452267) (lf 16040452267)) (node (lf 136903762043081) (lf 1004410478975811604) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658419772) (lf 666609714423037964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46731190509587) (lf 864770298930003984) (lf 8117513256112264724548) (lf 46731190509587)) (node (lf 33539064487979) (lf 9298167921729048674362) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1004410480452206634) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 8707745985290935238668) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386186381) (lf 900822190524940316) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221259480481796) (lf 1008919572671791182) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930605) (lf 1004418178912763974) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227955) (lf 945837292588253204) (lf 3227955) (lf 3227955))) (node (node (lf 1368227) (lf 1135009369000722476) (lf 1368227) (lf 1368227)) (node (lf 50033618231379) (lf 107758515421192) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 882795691481792520) (lf 16712114419) (lf 16712114419)) (node (lf 3277149) (lf 9002776811174164250662) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 891803990382542886) (lf 286725)) (node (lf 1315106069726666786) (lf 1008911876090232876) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 102158438020455122562727954) (lf 122609640030216) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549861) (lf 1098968476816801800) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 837769590745808950) (lf 9003001997752602951730) (lf 1155085)) (node (lf 8781505959233624260750) (lf 9298167915131978907694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711950553) (lf 990873288258060308) (lf 16711950553) (lf 16711950553)) (node (lf 139105067245805) (lf 666609717644263436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1243039678052057092) (lf 9150449830861283524624) (lf 8707836088069808390212) (lf 1243039678052057092)) (node (lf 94905178124558541550600218) (lf 109964048367680) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 990885382885965866) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 8117513225325939146764) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682637) (lf 9150422815860589019164) (lf 121506840682637) (lf 121506840682637)) (node (lf 125357748953220) (lf 8265105228598277226574) (lf 125357748953220) (lf 125357748953220)) (node (lf 13429788191944845590572) (lf 1062958376529264710) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424567) (lf 8707854076080038838292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3195245) (lf 8707745999584586399782) (lf 1089541)) (node (lf 15503646887) (lf 1135020364117164076) (lf 15503646887) (lf 15503646887)) (node (lf 51132995624981) (lf 860277698176778252) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 990889780730806280) (lf 2039929) (lf 2039929))) (node (node (lf 10537246853) (lf 7895909104260166680592) (lf 1062957271447273528) (lf 10537246853)) (node (lf 12550856883) (lf 1117002670965456950) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057755) (lf 882810541331480612) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872510601273245884) (lf 6567788564747913576460) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1499287) (lf 963849490866536464) (lf 9003074076237361938520) (lf 1499287)) (node (lf 35738222026781) (lf 1008911876090396736) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 122608163455032) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 7748371182666264117268) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 1135017067730141212) (lf 221207) (lf 221207)) (node (lf 963883583378350214) (lf 1008926169741606996) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7449731119) (lf 1062968266563772504) (lf 7449731119) (lf 7449731119)) (node (lf 3506497) (lf 9002776810074652622884) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 1062942977796014122) (lf 13221798021)) (node (lf 129205167022219) (lf 1135030259721961516) (lf 129205167022219) (lf 129205167022219)) (node (lf 102762974726248130400518164) (lf 1004418175020449804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315284696) (lf 972880879511109640) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1187857) (lf 1080943082922672144) (lf 134148204068920) (lf 1187857)) (node (lf 12684927125) (lf 9298167919530025418806) (lf 12684927125) (lf 12684927125)) (node (lf 14832853149) (lf 1062939679261188132) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 8707628891700623392780) (lf 2056431) (lf 2056431))) (node (node (lf 1946378251) (lf 9298167898639304491024) (lf 1946378251) (lf 1946378251)) (node (lf 16980123837) (lf 1008919579651211342) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 990895278490615868) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 9002776801278559600660) (lf 3408159) (lf 3408159))) (node (node (lf 1237135) (lf 8855419025868775440412) (lf 1237135) (lf 1237135)) (node (lf 1925259) (lf 9298167937122211463254) (lf 1925259) (lf 1925259)) (node (lf 13577380161132323242088) (lf 666609712007053320) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260753) (lf 8707709969688055742500) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 1098971775352242218) (lf 1188959098322862084)) (node (lf 11068316684945203691532) (lf 109962840408110) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1777753) (lf 1004392886789505044) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 990910671452045320) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 8264961079325340647440) (lf 9002983988851651575868) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1135017069743407162) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321753) (lf 1004423674323501094) (lf 6510321753) (lf 6510321753)) (node (lf 8657969249) (lf 7231970430594467725324) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537050976269) (lf 6862972507520915324956) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 1080983770759037018) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 1004423676336767044) (lf 7315742763) (lf 7315742763)) (node (lf 3391789) (lf 9002857866071852417044) (lf 3391789) (lf 3391789))) (node (node (lf 15100813469) (lf 100061195714604) (lf 15100813469) (lf 15100813469)) (node (lf 13893165199) (lf 105014366601224) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 81367618715656) (lf 16309182643) (lf 16309182643)) (node (lf 3178841) (lf 8707836070477622345764) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 1062940778772758566) (lf 155659)) (node (lf 1351813) (lf 113263120072748) (lf 1351813) (lf 1351813)) (node (lf 133605361344659) (lf 122610311200776) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986798647) (lf 91266444738568) (lf 7986798647) (lf 7986798647))) (node (node (lf 24740957888517) (lf 1008919577168183374) (lf 882808885621522488) (lf 24740957888517)) (node (lf 1581201) (lf 900822192269770806) (lf 1581201) (lf 1581201)) (node (lf 12765696389844770185298) (lf 1062930883168428052) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 141304224719085) (lf 6272631652368769122316) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220755) (lf 963880281084444688) (lf 9003002007648207601732) (lf 1220755)) (node (lf 103916399583387) (lf 1080973874617516096) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 1062954526829281322) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 8707836057283482812428) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730829) (lf 864776895999770652) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736546106338197510) (lf 8855419053356566134862) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484331) (lf 972892974609006674) (lf 16980484331) (lf 16980484331)) (node (lf 3277113) (lf 9003074038853966594068) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 8707836071577133973542) (lf 4630585349)) (node (lf 1360036) (lf 136347495596076) (lf 1360036) (lf 1360036)) (node (lf 51133264076869) (lf 860280996711710732) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306077785) (lf 103358120001544) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154239499) (lf 9150287701274697891856) (lf 990907372917112888) (lf 3154239499)) (node (lf 16308986035) (lf 8265069186607118663734) (lf 16308986035) (lf 16308986035)) (node (lf 68725718605853) (lf 891802892548751396) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 7305658327697637818380) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 1116971880478834704) (lf 1099008059235991656) (lf 12282159239)) (node (lf 68723570860061) (lf 8265105220901695832128) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 122608834625592) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 8707601874500905631764) (lf 3178773) (lf 3178773))) (node (node (lf 516111) (lf 8265069172313467502620) (lf 516111) (lf 516111)) (node (lf 119310502125765) (lf 1080987063388209236) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943823) (lf 1062970465587028060) (lf 16040943823) (lf 16040943823)) (node (lf 3195205) (lf 882795691481956388) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 846770195413827626) (lf 1543577607)) (node (lf 1053944578863022218) (lf 6863008546213539004462) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215052822) (lf 1004423672578670604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 891820483057057800) (lf 2056315) (lf 2056315))) (node (node (lf 2214731789) (lf 900815592649768976) (lf 8117450201319434911804) (lf 2214731789)) (node (lf 103366039732372) (lf 7600923351756606799930) (lf 103366039732372) (lf 103366039732372)) (node (lf 16980353181) (lf 1098983323445657636) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 8117369110137863028748) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 819740897712635932) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 117661166649428) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1062972120223285308) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 882786895388934164) (lf 3195173) (lf 3195173))) (node (node (lf 1826959) (lf 9298167905236374257692) (lf 1826959) (lf 1826959)) (node (lf 1941701) (lf 9298167939321234718810) (lf 1941701) (lf 1941701)) (node (lf 1990771) (lf 801717702841434120) (lf 1990771) (lf 1990771)) (node (lf 3195219) (lf 8117450188125295378468) (lf 3195219) (lf 3195219)))) (node (node (node (lf 145136608681990) (lf 3539327) (lf 7231970451485188653106) (lf 145136608681990)) (node (lf 1433647) (lf 1135017068938100782) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 1004396185324437524) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072701) (lf 129749620686856) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 837748701165731856) (lf 1062952873401057340) (lf 12013723795)) (node (lf 1107989974220161190) (lf 1080966172667183162) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1013431976714764448) (lf 1098969576328912934) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050865) (lf 846753702739410956) (lf 17249050865) (lf 17249050865))) (node (node (lf 85835946946058649289785356) (lf 8855220867485170778140) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151776) (lf 1117015866312949856) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726059) (lf 1062957271447273535) (lf 15906726059) (lf 15906726059)) (node (lf 3408175) (lf 882786897804951572) (lf 3408175) (lf 3408175))) (node (node (lf 15100813457) (lf 864793387331960876) (lf 15100813457) (lf 15100813457)) (node (lf 7583948817) (lf 122606955347976) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867109) (lf 81370839941128) (lf 68727597867109) (lf 68727597867109)) (node (lf 3342681) (lf 9003001990056021557284) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 7748479278952925855782) (lf 1204357)) (node (lf 30239724199943) (lf 123158724870188) (lf 30239724199943) (lf 30239724199943)) (node (lf 133055538421906) (lf 129755190755336) (lf 133055538421906) (lf 133055538421906)) (node (lf 16712130775) (lf 846770192460890120) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887652997285959254020) (lf 1080987063388209219) (lf 103361072824376) (lf 9887652997285959254020)) (node (lf 131954281660560) (lf 864791189650931766) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832853203) (lf 1004393987374891044) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 7231862344203410636812) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1220741) (lf 1117002668415320080) (lf 8117540285406610391122) (lf 1220741)) (node (lf 138001260109979) (lf 7896134310629814681664) (lf 138001260109979) (lf 138001260109979)) (node (lf 1089999768121016482) (lf 882810542271004722) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3178761) (lf 9003001976861882023948) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939724) (lf 9298023790048298139676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113812943986823) (lf 9150593980134220103758) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484325) (lf 122609640210514) (lf 16980484325) (lf 16980484325)) (node (lf 3391803) (lf 6936741473815424745508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 801734199140040746) (lf 2483200005)) (node (lf 58827026571307) (lf 1117010363385823276) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933972254741) (lf 1004406080392364044) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 118753161838600) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956871) (lf 837748699420786704) (lf 990910671452045368) (lf 9731956871)) (node (lf 133603213598867) (lf 1080963973643927606) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718556701) (lf 1004418176631062564) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 8707610877302113878028) (lf 974943) (lf 974943))) (node (node (lf 14563942549) (lf 9150548910053085855760) (lf 14563942549) (lf 14563942549)) (node (lf 68723570745373) (lf 9150593972437638709312) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547813) (lf 122610311200824) (lf 16443547813) (lf 16443547813)) (node (lf 3326229) (lf 7231871355800711905300) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 1008892084881096732) (lf 1319063) (lf 1319063)) (node (lf 118760746303684) (lf 1135039055815114836) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040714415) (lf 129755190755432) (lf 16040714415) (lf 16040714415)) (node (lf 3342661) (lf 90166933258276) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 882798992432857130) (lf 2617434119)) (node (lf 59926403964965) (lf 7084387489496965791790) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441748119) (lf 122604942589964) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615675) (lf 107759119400968) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715085) (lf 8043564121643404345360) (lf 891816087292264508) (lf 10805715085)) (node (lf 134153036398740) (lf 8855301948771138011194) (lf 134153036398740) (lf 134153036398740)) (node (lf 778331) (lf 105014500982822) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 846753699786588172) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 927827290380140572) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 136352864600148) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 891820491177246788) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326245) (lf 1062930883168108564) (lf 3326245) (lf 3326245))) (node (node (lf 4362346525) (lf 819750793317302316) (lf 4362346525) (lf 4362346525)) (node (lf 1941645) (lf 9298276029010826690656) (lf 1941645) (lf 1941645)) (node (lf 16577896691) (lf 945832893064773640) (lf 16577896691) (lf 16577896691)) (node (lf 3342675) (lf 8117459195324550135844) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597722763) (lf 1008885487811190800) (lf 8707709977384637136946) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 981880382318870574) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709622509769) (lf 1004406080929234964) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329235005) (lf 6124985642184786214924) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 9297996761853464100880) (lf 891820485338775620) (lf 14161436819)) (node (lf 171531867463734) (lf 9298140900131284402234) (lf 171531867463734) (lf 171531867463734)) (node (lf 843877) (lf 1004406082405629994) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 7748515293456293724172) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736230924) (lf 8855256896282189807644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 1135043458961997944) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 1098986074036666436) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 9002902902068126203924) (lf 3522863) (lf 3522863))) (node (node (lf 352291) (lf 1008908577555300396) (lf 352291) (lf 352291)) (node (lf 184725470298128) (lf 105015977410568) (lf 184725470298128) (lf 184725470298128)) (node (lf 13724918087124272316500) (lf 765702099425329160) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3490139) (lf 765703199876530214) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204363) (lf 3260777) (lf 8707709970787567370278) (lf 1204363)) (node (lf 12282355879) (lf 113255335444524) (lf 12282355879) (lf 12282355879)) (node (lf 64327403610195) (lf 134148203995144) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781975) (lf 1062942977795899400) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246859) (lf 7084252365015470014480) (lf 945863679390810168) (lf 10537246859)) (node (lf 11289668611578869858322) (lf 109963377279030) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003407855771) (lf 1004400584444756004) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345131196) (lf 8117306059743079727116) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838659603) (lf 8043708236831480463376) (lf 1098993765584797778) (lf 5838659603)) (node (lf 9224227824150619963546) (lf 9150512907644345892928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 1004423675128807474) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 6272631656766815633428) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 981894680399265820) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 9298276019115222040654) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 1098993765584724050) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 7969759141945038684196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3228021) (lf 891806189405798442) (lf 11074117765)) (node (lf 90068884532266470469812234) (lf 1117012562409111596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 891817738975625228) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445145505848) (lf 134148203675656) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745222791) (lf 79170474704912) (lf 120953259130936) (lf 11745222791)) (node (lf 16443220147) (lf 8265105215404137693238) (lf 16443220147) (lf 16443220147)) (node (lf 12839492374438441811996) (lf 1004423674189283364) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105583) (lf 7231889365801174908940) (lf 2105583) (lf 2105583))) (node (node (lf 14496743572) (lf 9150566924451595370512) (lf 14496743572) (lf 14496743572)) (node (lf 12685107357) (lf 9298276011418640646208) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 882808887433527356) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 7231889370199221420052) (lf 3473693) (lf 3473693))) (node (node (lf 1269911) (lf 8043744272225569259548) (lf 1269911) (lf 1269911)) (node (lf 1925327) (lf 9150566962934502342742) (lf 1925327) (lf 1925327)) (node (lf 7584211049) (lf 134148204068959) (lf 7584211049) (lf 7584211049)) (node (lf 3293511) (lf 7305757420083579682852) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 8707836073776157229098) (lf 11208417415)) (node (lf 33538124849165) (lf 9297996778346138517550) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191327264458147414166) (lf 1098955282677751820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 1062958370958917640) (lf 16980599003) (lf 16980599003))) (node (node (lf 1812111379) (lf 9297942718657935556624) (lf 9002956967253887303740) (lf 1812111379)) (node (lf 31339772698647) (lf 963880283903017018) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 990868890009927692) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 1008892084880769052) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 1080981571735781462) (lf 1581121) (lf 1581121)) (node (lf 1621361844068098150) (lf 945863680263340100) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3309863) (lf 7969840197942238478356) (lf 3309863) (lf 3309863))) (node (node (lf 6510092321) (lf 1008901980485435436) (lf 6510092321) (lf 6510092321)) (node (lf 15906611341) (lf 76972189384712) (lf 15906611341) (lf 15906611341)) (node (lf 16577880275) (lf 1098955282677071880) (lf 16577880275) (lf 16577880275)) (node (lf 3408215) (lf 8707809048879858073636) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476787339) (lf 100060054863916) (lf 9002893911361545863218) (lf 11476787339)) (node (lf 11745419407) (lf 1135002771931168814) (lf 11745419407) (lf 11745419407)) (node (lf 14564384969) (lf 891794096455729172) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 6936642381429482881036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46731190509573) (lf 7896071233846752313360) (lf 945863680867319876) (lf 46731190509573)) (node (lf 33539064487963) (lf 9150666026733141884986) (lf 33539064487963) (lf 33539064487963)) (node (lf 942183) (lf 891817740988891178) (lf 942183) (lf 942183)) (node (lf 17248821441) (lf 9002893890470824935436) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230797) (lf 7600896313666168111132) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 1080977167783460942) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792429613) (lf 972886377539240006) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277107) (lf 9002956945263654748180) (lf 3277107) (lf 3277107))) (node (node (lf 1400995) (lf 109964048203820) (lf 1400995) (lf 1400995)) (node (lf 63227757764691) (lf 122608700391432) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549875) (lf 972867685371379720) (lf 16980549875) (lf 16980549875)) (node (lf 3293533) (lf 801731996895559718) (lf 3293533) (lf 3293533)))))))
set_option maxRecDepth 524288 in
private def p31910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd74143424983fe0922126c1ff0499092e0ff824a87d3138c1f442ef86b60bba179c35b05e50c861ac832086370d6418d431986b20c62115c1fd0455093e0ff824e850b01fc142446589c21192231c4e108c51186270846085db0d6c17642f186b60bc215cc201057109460ff825088bb138422e445f89c2117a1b7c35706dd13c626e84f08943137c25044ef89ba13ba276c4dd09d913ce26e84f2a49711fc92551ed83fe47b28aac4e122a9457e1ad915ea367038415191b30211495e0ea808d227e06a40b752559d52403c12e8ff68e8f1d1c0d951cfa39e0dfa3f1c80f0fc51e1e4268786a4a7016c0e850298bee0dfc3da88429e6f3cdc81445918e6a210a2a7c54f0c89162e2c585910a2d494603185510759196e10086610cb60ae205fc0bf017600921bfc37106fd49361ad8619024e0bc2811c4d50dd613a279cc32724993cde79b8f390882408a79bc42d08523cda927c331249b12cc90e524b825240b2924c1d7064e491e0a48170a48b10b487e5243888210b487f52418dc6136491e83fd0fe21fcc4328859100a1f7c8e4819f089948fe371846f096648b40ec881102e21d0e3d58742a43b077c90e523d829a19641fe8492a47707a409c52398cc20c6a793cf271f963c942138fcea46f138426e848aa46b16ac2d48516a4670d6c09382eca463135437191c90c7248be404884b909a212a916c4d503b212cc274522b9c92376c0b38deea4533e24887842b2239489e35e86c50d3948961b88039020e473c1bf52218bce488256ccad9132a261c1928962a05b138430f839908c540a679e902d085640a286fcf6721be10ac86a522383da121409e522181ee105290fcee91cfe10ac773521d89aa1bac27491932281486e0a583fd092148662bc851695b32b64505832713f5485e01e8588a42b137424281ed0de213c218ec3590639484e0da81bf0271484624281ed09e1378e7068de302ce372a907c1bd039604e2906d20303c206fc0ca520b81da105a904c2b9004a09040ad831ea40f137c2708410a40b153c2a586d4854707e4151520383c204e256cc32b06622b6251fca3707fa28fa900c0ed082947fe330831c9e4f47f479384231e5547f621e842b1fb947ee379836ea3f31504029855d23ef01b48fac8210e3f200c38f51f386ae07ac1a3836ea3e302ac13b431f86b20c7a8f7c3590cc20c7a8f6c579010a093a8f5c51f0ab947a62da85b10a2d0dee1b8837aa3cf07dc03a823e89eb1bec27a51e5928a02344e651e38a3e0dfa49fc93f115e12bc4a651e18d8a1aec32551df8db619fa8eec12908c1476e01a8380a3b306d48ebc1bf027547561ac85d90bba0c6a1c0c52507011ed640187b4a3a706d40df8140a2af038c01b842d22ae47468a981068e6b200c39a51cf8f6e1cde3ce87369cc3398473684291ca94736285850d0cd9472e28385090cd9472623784e8a38f0d5c37f81f106dd471637f84f2a3871bcc35151c18b460d54055827486cf1b741a781df06660d9a8dfc6df06c946f61b8852506f946ee03a9178a373148c33a8586a36f149c2b381f700ea083411e87610e9946d62e9843901c2041c15191b38ef21cba8d8d1950dda1b528d7c4e309c20eb28d5c6ff235546b621c81068ef321443bc51ab89ba07c427a51a983d202e406c4143828614ac293911482873f4c2918fd4827f04fc0db8142a34f03dc20c42e386a60b8a8d2c02f06fa01a603491a38e321eba8c8c34f23214686017837ca33f017406183aca33b1e7c3b6c8650ed907360dd81cd01b1466e403873b90b21cea8ccc1eb232f04a40a051958cba196c28b51938f4e2036407880ca323077c1b4518f824e07ac0a0518d8cb20534182419b86b219a42d486d4833306640da819aa2e7140c8b9858684171484105518b8a8e01641c85189841201ac8c3c74f0e33214c38c464d80a601b2324c64d0d7a19228c2c6ef0d39460e10484f9230320a43a8517f81d216028bec1f304151c363a8870d0e4a45e28bdc6730b0d45e60149177819a024a8bac50322e720944288812a2e319cc21f85f8841b07cc0198263041945be2b3825d0b0545b633a84f8a2d702a40bc818103a145a61be858722cf1ec4414c8451051459633a85f8a2c717042ad47138f6a1c4c8b0c7550411457e311813305e145763d8870d1052456e2e08582a2b314a401c84410701455e295820ca2ab188c0998460a2a71d4c399c8310e65454632f84a08b1301ec054458589ba13d227cc58909f216128a7c5f709fe15728a6cf4d05923d623e9c2c905763d2a3acc669063503a627e855a800f001c002914c81cf03a407381d08d4f1f4c3ac46a58d4a1aec353514d8ba60a8a3dfc12702711ee640187be8e0b1c143dc47d390a220623b0c8510ec11e4e09481d08e2b1c543c9470f8e1e1f4a8a5c541071d206e1168eaa8e131c2440d477f8e1e1dfa3adc8530eb51df642887588ec71df44228762a293150c2ae472b90721caa8a3c12d026200928a2c12f025600928a1c125024600920d7c1af0352195c18386810f2a219442a5141869e0d9a89fc08d01a50a160fe8285049144f6497892b08da249a89dc43b084642d2104c1f3041144e636186bb02a60c7289bd0970b82426289ac05b00be0742899d133226a00a40168e74a26b44cc6f080331b8d44ce0158031006e3722898c1df06c9) (ReplayFast.packedGroup 6 0x12a4933d26709d10b9630682e4a64f4c9c8628633225d4c9e317863721914c969928a4109522592992c4a7096a2572991c57d0d0903c607a80f103a14c860a9833f03214c7e1ac815303a14c760a9831ea637245c5b983ef16954c66242838697032e041f6892e963f0fb458f4f0b8dce15f432a84a70d01399e10f828697373c2c733492392462f4c4a483ed1735248e49183f107de2e5a491c94507d6248a98bc5b701860fa2985d30b14914c561f88b6ea6270a5c988c1e5069247ea987c30722824c363cb87a0a61729141f888c8a5c34b841be53098ade0932934c1df24d1125632c8494a60f166c2e6530596de245c1f68b4aa607054c8ff52f58cb24bd2980c05104394bfe2bb824ea5fb195434052eda5da05c297dc13308c54be60948462a5ef13a4918867e835f08cc0d752f5846647049758306a5e708cc8e052f1824218448e452efa50e05ca976c7410f314bae3cb876ea513052432b928902e54ba6028854323c54b9e01e80a8a5cb04a48db52e38296124a970c55d25bf1c243d74f0b819a3c2a96ec48509dd4b6e91884e8a5b30cc496252918dde4a4296bc6fb24c54b5639d8172a5a716542e652d1890a46aa967c12702794b363f08808a5971b1c2e652c9899213ca963c7f3100d123e1fe848ea58b45040b992c38e821e9a960c12908c94aa60a492a8a57f053c0a88024a5530cbc95452bd8d7a1b1435152bb8e5220ba95cc61b0da94ade2f086d4a56b169c13a52b38aba4ac6384874ea55f174c3a552ad8cd20c7a955c3371de14a0619a92808b4b0cbc2d252a98cae0c1a953c6fb09e54a962b7824aa54714d41c3479389c21e4a93fc6fb24fd4a8636f929fa2821a0494ec8410f414a160899284a53708cc183529988f6465a266c6f1099948562649214a52f1bc4264929583da13ca949c709104d4a462ca91baa4eb1bc42649274a51f45f4946c7570f6d46960e381388c1f1844090844e8b4b195c0a48351096a1b740ec84d5100a201c3ca873b10820c1c182817102e61a0433f91a500ea159c2e980e10b0620943b087790e9608f4151860f0b4a204a945c12705e10ade3328157056e0c82944c681250f1d0c4304495829a1252942c10d00490ace15982eca507049c179526fa4de4502940c6df228113360f384cd09e546fe3968741237d49fe0f384cb09e546fe8df80d2a4fb15441d5527b8382036293cc655092949de8c08586a4eb07bc279526190661db43ca926104e906be32b8681035e21543b68274a4e7075c938c6e9228149be39687a6a4db4504136926b8ed21e92934c6eb2281499e8cd8172a4cb05240b9483b8f5220ea931c1ed090a1612930c1a9060d497e0a5865507fa124a92ec5a704ed496e38787b2a4b319542495241838e050291ec4e90d0248c64208806a4371ed43a4520987c247c61de84d0a3c700443a451c98366205a8e2c5ad07d146fe0d48172a05314a481451bb8b5a17328dbc39308c546d636e84b509d146b63b38268a34b19fc2918680a3430804904516b807a45aa8b4c37122d145ee3059240a2e311bc918515783f246d28a5c371234944fe0169188a263135c90d486f805646b2436c6e3239121ae291917090d3148c8bd486583aa44fa42cc4d72479215e01791e290a70d548f8485189ba4712426c34f237d21160f9915687030dc41c0483984c646da407c3712341200e12e91ba8fef0dcc8a5420b83e6082a3e9c2c70fa50a7e0fc829e840b07cc1024369869e0da213ac35504e908fe0fb823e847b07dc11e438b86e60e2a1c8c37307210b961a982e4843b07d410e421b83ea086a13bc35504ed09c61aa827085cf0d4c17342e186a60b82139c35504e5081e0f98206854b07e415242a183f20a823d5c34f22610d961a7836486c70d3c1b14361869e0d821bec37106f90de61b88378871b0dcc1c6438f86e60e3a201c375080510161ba84048923135c248449589ae1252247c4d7091d1d163d587448f531eac3d4479b8f561e6a3c4c7ab0f111dde3d587768367203c0d94741901e1d023cec80f0fed1cb6407872c8eaf1e743ab47298f3a1ca2390c79d0e411e0e3ce87828023200c00847ff90061ffa3f6c8030fd91f2640187c88e4f200c39347d590061f5241bc839106d1dce41c87728ed320e43b447db909a1f6a3f0c84d0fc1210642c88568fe721643f947d990b21f623cbc8590f2d1d9e42c876690272194409471190ca1c423f8c8650fe11f7643287dc8f2b21943ca478590ca1e12418c83110811ff641887fc8f1f20c43c747fb908a1fea3e2c8450f891c9642287248fd3214c3f447c390a61f0a3c6c8530f191d2e428874a8e07214438147cd90a21f3235cc86b0d71219e43786b890c7219c35c481790da1ae240ac8690d71204e43186b88a072054281474b9026140a3a4c8170a0506ce3a481b28e8b1d2c0d947118e8a06ca008c71100211c2e38580108e0f1c1c00847038e060042181c35106050c161a88304860f0d44183449389ae124a225c4d90895113626c844c88a31364228444f89b2113a203c375080d13a626a84e8a047077c811523986b248e28a8c4df22a113d626e84f4a3f70d5c8fd521189ba48428eec4e123b948660ff9218a3ff0d648ff51918dd646428d3c5e7234d45661b89158841b149c106518d86a246328c5c37323151d661ac8758850f)) (q (ReplayFast.packedGroup 6 0xe41ac835706fe1edc3d88737105204242c3833519770cbc568425198d245e46538cc1184e09449dc8c6300720d641ad82b901b633b4659842922b220fe3db8737020d094612883d71991094628882511932159c6768cb30852174465d8c63057a328c33a825b0bf220fc41491b8997733b465984290ba2462442185f90cde0d641ab86750ce6328c9be8cbaa3131ed48ac5179839206ec6dec2c102713306660851d0a5235a2660cc6922f2147c6de851f058633028bccca7058635da8b2c5670b05367606d8d9c9b0f01440344d7180a2019a687c42d0ba24592128c35906ba094267fc05100d932b631885f698d3080c62cc1cd18a708541174c3f84c60822434c56710d130be06693aa97bb46042c141cd97ba0f440e64c018b061c369d4882e839b07346878c53195a1c3429082090e9e1c246008c178a82458a600cd0f195a314c386852118d208243aa87270e3e4e3c6008c3f181745e4066800900d507360e68d0f18a632b4386852118d24e3c62c8d871ae2305a5f6c7550e3e4dfa0e6cbdd07b2343c6298cad0e1a1484634835906ba0d5c0e693bf17da0a5c2dd859504121d543a787270e1230bc9b69379181530be656870d0a4231a49c793cd187d302e9d5936d019a302c0b68bf697db343c6298cad0e1a1484634938f185e33fc5f68d7180a603348c44d0f97ba32b463493bf1ae24e7c12a8263079e343a9cfcc69277e32b46178257079e31626b8c3d117b9355e0358d0ba3ea156a5eecd0b1aae35c45ee8c69277e32b412a8bec9ae332b46858d5718d24efc9cf870d0a4235c49e7539f9872095467c4d5798a632b4386852118d24e3c9cf82090eaa1c7c3da93cf0c9a355a9cfcc53195a1c34290820918a632b438685210eaa1ed41be8bfaa51b18dc2ae4d0b98a6342c9468bfb0e1a31a49c78d570a8232b42908053274a0822946cd0b18a632b43868521041232b43868521278536de946820a9a17314c6858cad0e1a14841be8d718f6e1d5c6298cad04161c32685cc69277e32b467c825707ae35c2629ccad005a00cc01d8bfb07a22f72386c70d18a60f5c6db4c53995a31a462982571a15314e608870d18a64eec6b493cf0f6e1d5c9cf8caca7770f443864c53995a080c9dd852707ba36da386c70d1b6e4f5462993d3195a31a412a8d0ba77e342a9eaccad04060f3c9dd53d38e1a36dc6568c11005a08243aa87b5279e0f3c6b453cf995a00b41be539f805a0822386ccad18a6098c2938c11005a4e7c685820900ea1c329dac72722f132b69da8cad279e2f9c0148c26a76b4f3c65693b527a54f269e4802f005230e29e4cbfb006a2f729aec6d30d864d72656ccad27924f3c9e9c3d1194d32b6634822d19594f362a0855a995b4f346138cc9198231a49c78cad27a6326412e856727a14f4e9df8c68a7a3146c2a085c10ab64a4c2c153cf845a31a29e6cc69045a4f241e78ca6a797004c1c353c998d24f241168cc0a793147c634938f06fa1ebc38487b70e421eb4382822d195a2f9c3fbc0530a821fda9e3c5db08294f168be93c3a51a0df29dac03b27693676071835906b633b415c85dd1b394f0603a87b9a73e33e2034c02f00d20dfa3a4c7b90e914e76017939ca77f0d641ad835d2713092c9c48248a77b1c7c32653bba776148428f8ca6a77735a42968cc0a7730d641ad93b781d60ae29dac02f17cd4ece01791f8a6bf125c2084c1d80764d7c8be4bf3983a18c45f953b1806e4cf29d7c05326794d7e3a7870926bd4eb6215922484a301ec1285395a72a08229d5c07501254ea63ab8208a74f00bc9d153a58e9a1d543a787050e3e1c243fbc7f700d60fbc2ad53a380a64e529d0c71700d94e7e1ac835d0af2092a9cec7b727371c840365399805a082a9c8d2b10ab521be2b3874a8b2303849c8859110dd4e4628e9390a72f1484959820aa72b461c0365393a30e08229c8c5d326f54e3e1ad835d271b1544031822aa71700dc9b253898a160064115528fa51e0dfa9c3c583105e1d5c1035385a58605c29c1c7550e4e025a9c0c54107154dfe066806a95e30c9c19a8af0a6fb063c1a6537b8c5e10e42fb537982c60d329bbc32f13dd4dce3a988310be931a6634822ea6d7176c3044ced86b20d6c674c0f70bce0ae266dc20519af4dac0494c6999ae0d6436186cf06ae33a49bb8c69059a0b1c676864519b618c49b9537781f64dba9bac35906ba4d9a9b9c11515b14dc61ac835d25494d5615193550f014dbe0e481bb02714db603a8096a6d71c943a853698b8215829b3c07b04914d96083915304154d8e2a0805307214d86101822ea6af00dc9ab535f8a8247aa9aec5cd26b70d741ab8296a6b3114c9005357a3a245f29aac735020d4d4e10485f710621d4a9a8c5db24154d3e1a8865710251e163c2879ea69b1ea44334b4996924d345a383ef12254d361f883eb12152d2648a8b4907da2db29a5c03b0e260de29a4c40d08c94ade2f292b6a68f195c3405345806e0812397c7030e5e041a9a1c12902754d0605281e3032d4cfe016852b267b01b499dd18722f94ce6028802f00da468c1bd533782be19ac25052f78dba4bda99ac0b5016e0092964c6f125910c160a48657060921460f88850a66712d40b95289865e4a22998d145004a0aa4178532f895e12b45d9532d96e60fac5a5532b87d6268a994c1d90296) (ReplayFast.packedGroup 6 0x17045db4bed812630546488ccd17da147461f4beda86230546488093199a4f5c1be8d75187e0f349d4881f106236c49fb8d9b0ba210945f685f6a7af324466687af0e124ea6688855d1a7218c461fc2cd1b892fb63188d38812730540498c3f17d9344627084e30a861504a154beda8264ea40198c1b285a2fb49eb4c3f8126344460a856728264ea4290915b0066148461f4a41948e12a45204d11a826024c9d48c150da21b2436081c518de3444a1f9429063e33dc2e685c112c227e419784f923020832a14d41300664ea46888c1528523424a1e85210da21b042e685c1288213e461fc82f0eae30faa20c4dd09be12bc25a8bcaa8533054290941327ee50a46818d13079a33f4214934aa87b00cc29084df09c650f2a1fc0330a42137c2718163287b08243aa87510e4e20a404b80730796158c8ad53a984c6095468840938066024c12a8c150a420f3ca098cfd1b6e0df2049c033182a14849d487b706fa024a9d4c03327523052a1dcc8902da31da049c4df09c615b41e58073079e00cc60a852122c236340198521012650e49c88208a873137427183ef07e22882a1bc4e109be50da2c3c4dd09be161aa06c51b22c5161e3db87b10e5220a404b858702c650323b1c2fd0ec550de496893d07fa24d2a1ac2cd28670b1c34f54318052306aa17c51f06f950b627084e300a60144a15cd8b24a233aaa14c18d09ba137ca07542780a24e72a12c9bb011a24ba5fcc709182d2fbe5fc825917dd508e2a1855aa843148428f851d1956507e1668d7aa83b00d40148bfea83736843188d32a83315bc1275417810e30540e786c1037a1b341be8cab059a35ec3228d2b17fe036431880cd11914ea629093a88e271c4c1be54158a861504a04cc9724a232c2957c1df0dd60da48c99022a46f0aec1648c71192a07e49575225819a4ff2640c08d144131ae27084e30a8615046359251190145a636086cd0c8a48da6c6c4e109c6150c2a08d8199be49446ad4ce589c2138c67292511b0133c627084e319e249446c64dc189c2138c2a185411b77339c9288d849b5b15bc2cc4d978a4235b60198208902b18e442588149a9b09749b64cc596fa2ebc1f780d912553236294922498af0fac5d4486984ba21a260ac4e109be30546cb84e318ae0f2c00f841298af30546cb8511240d305660a8c5707ae36ec1ea83d11b5a35b42928423198a32340719224998b305462b83d107aa36b46b6842307ae1b043648cc51a1b1a8c165869c998b36ec08a8c990cf219cc6a682cb1b81326626e84df137a2eb42548bb2982b504c6868c99191a50246dd8c1504ba33146d69169059a37043398425146145a664c8c8d2812331460a86c90d825012662cc99191a5024a0a8dbb2826343412e85670cde0f346b680350a4a45a260acc151989505626e84df022a134260acc99191a50246dd94131a1a305439387550419504e26f84e3282302142bc83ca982b00cc64c8c8d281236ec13193ab019a3052a04c4df09c615b41e783d3079635b46d68073010a00d42118d0d06f61edc39487572812025c0b68d4d058e33142968208a813096412a8d4d058e331264cc0e3006232646dd83cf07a635b46d6842b02d2040c39987b306f53266a048c991ada03ec04381cf037a071460a83cd1b5a064c06c8427019a229264cc03101c60dd42158c9923b5502626e84df02c605a40b38dad1a9a50246e0940f8d361342a04c1691b5a058c216940f02d236b41e694091ad9503e26e84df281b19bc268540b803202a2a04c4e109be00e429491590f6e1ecc39b8831020e17e406d80e30b9e10646cb540789c2137c8d35405859a1a72a01c2f105e60aaca00c2270a2d4ad605992b48fd31fa43d753ff8e4a1c6a9fec05122954fee3748362a7f34a7433f5393a72601c29fbc4e109be4fca9f8d3f1005e2f829f8d3f118ad4fd62ed9206a7e703b420953f18a3e0df43db872127e14fbe9f78c42a7e313842718be10c9a01b4621805127df494461653ed8ada16629f5c6dd0d094fa64de93e7894e26d29f2c66b02be0c7a94fc6df0caa4a7a93ec06324f948be26a84b10be221b4917863ca7c70d048ff532ba65626629f0c6f50c954dee96f855aa4f706d493d51e78a3a4dea70fc2551c3d1d8e152876323cd45863939160a7bf0c248f647d58faa1e028c1c67323054f7636585cca2eb45d48ad53db84be08229ecc62f08e14f5e2908208a7ab146c60b92b104114f4e13c824ca79f002c03653c38a86014410d53bf8a82014c1c751e78ace09748f353bb8cc21a7a9dcc54326014e962a0855ca73f181c34f538f87760e929bfc033005a3752947c0e5054a4a3c104537d8eb61d3a9bcc6e526ab0d94660863ca58b14ac2e9917d05464a3e3bc874ca3a34a04388879ea313075c96251798a5a00ec9474d9d81c24742203c0e5080d361e296803b041133b6296934a880f17542034ccf81c20402664c5670b0d33063d4884e95ef2bdc57e84a9131132ce372863d109e1ea41b44ca78dca0da2651c33513f932663db8737020504268e7810898d3141c631c5110c11309e070803926a92f9e27f82a284a30d641ad8ced18d233048bc8ca7184e32cc1288ccf058a177415f8c63057236742158017003e326405481cd018e361c5f34c99993206ec0e183df032932666318ca326ea3264664856704b6))) (q (q (ReplayFast.packedGroup 6 0x310e27b917d0e9e1c249b44c3389c2138c697925119b130b627084e327dd30963be8716984301442ae86a704352fbe27084e328292fb61628c9e97cb01ec1264bd1858a2b025cfd251045d2cce016805126792bde04983cf07ae4fc461e4ac1812630945608c91182a025c6338af707ba31f257bc521159700ec9e24ac1812e319c60a8ac1041600b45f24ac18b82148463593909573137c271807d079508e60208386812f025c1ea8238948308e404b83df012e08e40c582cd0d921b0426e84df2866134249fc80f25be458a437c8190aad08e604b8093184a30540e586c10d9a30d411682f3185a0b343228c61047218c462182cd18c24fdc623804310de2ae416d82c1186521be214841f187a312c29c8677875e0e1a11cc389186a305411c8c610c620f3449f4239a7e20f6461e423783ee146c43740978d921b0404b8237280a08dc04b8239059a0b1c33b8dc51b6a19e46aa493f98ba30f45f08c430a364eca33bc93f0ce619dc1638d4e927f36c433a82c71a9108e611b8097182a1b0436682cd0c8a08e46da8d370c6208b469b81cb0d9a0bcc6738acb05b60b0468f4239858e08e2351c0510a074e7440742398d821b341668645182a137411c850327ee24fc351941b17ae12945dc46a3982a13740e284e30d4635543188bd7173e4d041f6894c8d47305436886c114823714a0986a31a2529063188425177124fe6938d39182a1b44360941319e61a8e2e6825b0b0f17045254503837a1b041b782cd09be2f4459993f72836140c69d84251759140e0e586cd09be0bd42818ac0847306f4360836f059a137c11c858713922f4459983310d46349a2c3c239037a1b041b782cd0b0e34e4693825b282633ca2c3c4dd0b0e12a459c8bd706621a8e3188d548b0f072c366899713aa0bd44bc8503845a0bca11bcc89012e324411b8c950ce61b24360869d182a1b342818587094a31cc32286311771161e64a8c150d821b3426f8c730c8a18c45e84503992a305436084dd0d9a31cc322863117ad08e626e84df1482259211bc0971922024c612803f19121b2436084dd037a071426f82c3059231c418e819518ee1a8c33c8af705fa31bc03d82490516162204bc093012e0f5c61240978a661b2436081c5058e025c2b782c1059a0c74350824b051a166204bc0970472140c16381c50d920c7c60a86c10d9a0b3416086450d420f746188c3718c230cc11b8c348a070f7462743718a3e10ec1bc87b30f5e20c4384914e84730b1c0e286c9063e305436086cd19fa359c6a082cd058235ec32286a11a3234ac11bc67705fa18c4581409787ae4fc2049cc1509be138ca0980930a060f4c2b683cf079601cc11b941d047232746848cfd058e50bc67b87b702da1ca404b8091019a2fba11cc239079e0f4ca098c1506e250bc3db87af0e521c242c393ab17d20b1c5f745878a3e161c5f4486987da289a2c3c2c717de0b34a1c8bf50ac218c461043719956359c1638d4104b205b49b687290f6e3054a10941684730f3c1e98087182a073c0de81c501b208e439487b7285e32ac6b382c7019a35040cb825902da226211cc0cd010e073c0de80d909be138c2b683cb00e60f3c1e98c1509c24eac048825902c6508411c8cab06fa1eb43db87af0e0a1c8438487f700d632c40289251192d08e660a86c90d821b3426f82c7059a35546a486a10c8a349c318893e846f021c36886c9039e06f40e28c6b18de319c63e83710a3e00d41be87ad0f6e1ca45f280d9019a4eac048943b246e0aec116823704720c8414388cc8a0730545f6850310d2504c637851b079a31f401a858690d3140ca098c6f17da32246418c9510d220b4393880317c9320e60a8bed0a06021c36881cf0d8206f49fa8c830b9a2f9406c85c1019a50da281cbed0126140c60a9413193a159c12e851b22b620b4393880317d11d8e25785f3896a2e9a281cc1517da1d8c28193f7282617cc6a28dc11b36340a6e0d4130ba20b346cd8d129a8b4fdc6b085d10baa35ec1628d188be74fdc28d94130be633f46c68d6103ee09742b3837522e917cea098d9b0be633cc3188d449b3700d428d858786fa159c12e8075006a161a2f9c51b0be635161668d129a474b7c8f545f3a7ee340c1b884dd09be10a48ed87b3106217cc337867509a2063467b45038ec6305428d94131a8a140c6848cfd06e24fdc681842323b61ecc3d788310e12366c2e88d229b3730546e091ea9a4719cc2f94c3fa5be0df2281c763182a4fdc61f941f182a1d8c9fb8c3f1b82146c6cd8503059a36842ea82c11a45370660a85430a820b346784503806a0dc42b3825d03ee140c3a591730e4a1eb49b684b723b5366e1668db4987f159c0fb851b1b360dc461f8dc11b2610a42e8921b23b5366e2b3825d03ee146c6b08d8d1b36359a6a2c763182a146ca0993f7059a351467e8d611b1a359c6bd81f704ba159c6cdc3750ce617448b94d45a8263514689863119e535162b3825d006a347628d915d06f930fe1b8843b10d2459c8ed4763859a4fdca098087182a1b4436486c109ba06f40e284df079a1a742e682c705820c7c0cb87631b3607dc12e8567187e35146c98d1d0cea0bf457b4c3f8a360dd42e88c3f237219d441591731062370421285f8987f30fc6a447639a2636846aa8d230baa03943b14d9b9a06342461fc673084a) (ReplayFast.packedGroup 6 0x17f432253d188c2117409883a8a79708042f38516a78b013403553b385560bc29d7c2ab25154ea632c814d09254e9e8a38462a73f05540c9539d8652195c9c9c5f10cfd4e4606281d0a717076444f532388c64c8c22e538780fe09329bfc65502964da633f9287a50e05c296dd2db268d4d9619a895e86130c24125534b87f611929a4c2a722bd4d0696d93eaa67b048422648bd87e20fac45e533ba33613a2999c6dd096213a2997c4b5066a356a991c12d082d4bf615393e2a5f701ac383c7190e0d49961959264a5c3482c8ee48499082212296cd25107694b164a7833513d94a6699d8066a51f15049cb4d5580a635549e6528185aa0ab41a6525f954a2c3c17a8b72a46f00b49c9522f81e6074290dc15f02ae105a903c13305e511e623c864aa3e7283c1f788ba8e2700ec38951db822a4b9a8dccc25278546be0eb83351099468e3f987a0a2c300cc8b093aaa32700cc8b0809482ef052c97792fc82eb05d40ce8176a2f700dc10451758d8e1afc9cf517386120d3255bcbb516520bd455b5169898a1a728b1c15f064145768d18070a2b7150c9e186a78d4e156a58ecb1d07da2cd28a7c365198218fa898c60d19593716030845b0755370636386bf09921a726cdc0132815363615f82f09b1711ec97c4d858d7e1b2c30286449b0300ac6fe4d7d861e093a6add02323261eaa6aad1f500d5353e31891269a93007c0544099843e4a0a04ac09900060252511c3ed144535160a9831c9a831ed466c4d39a6f60df269bc0810499053e0a780f89a5f147c9704d278a4e4e1a68dc5d5251d32de30d8cb698df076c6374cad8db232b260ec51f1839346636d93229a2707649994d1188da45ea635c1d918d52b062548ac09a0700d41bf4c178a36305a680c4a9265d33de0f5813899e712b492f4cf1895a44c2436c4d510d9337e2968cde98e304bc6384ceb80764dfa673c61b26910c16197830499cb075c9404ce383da4a623d5c6eb0f55338637991f299bf00ec1be4cd98a3e203a66ac52d087a4d2a666c567047932de28a9147004a0e6c2314cb18c464bea656c46f245d327e30682e2993b05542504c9783ce13ba64ac061074d32460df81b70325320e2b883ca98fb131c20b4c7780ba0742638c22505e531be1b0919d10a531ae25484e898bb1fec3e84c47950a02ac4a24c3793260fac4c64c318b5e145a616c1d90dd64b6260dc5dd0c11301e03d824e97f31afc363869c97e307941b74ac182962b0257bc1d902e12b060ec817286e318c41b84ab98ba60a8a2b1c4a91251036e253929e812f025c56080db1aea311c57b40db812e29045608cab01b62fc40498c3d28262ae467e856304ae4f425f8c09714822b04655852101b6305c411875718852b06623809315ee2b041e88c5c9583024c5608a410a36036c60b88230eae0f44615802d0412504c12b8c3097c300b48be4ac1988e024c1e88be083f34fa44db4097948207e404b80db188e024c57b8c2b186e317401d826127a907e604b82c903f2036c28f802f188e024c61593a722f907e66168be0812f036c0fc8c470a3e025c56093f7196e00ec60341f9948207e406d8c470a3e2bdc666803b22fa1d5438f864d18352fb6371932890af2dfc5d783ed125907e6633822d01b607e442b851f06fe2fe43d741f981b6311c56081f910af00bc01d8be883f3147c1b986cd10ae31ac3828bf10e9607cc0fc8bec97e31b341ff85d50722014c1628bf098d71eb41be4c67988e025c1174c2d988e024a603d3af180d2fae015864c8833033404840db81b61064520cc47012d19de29c80470ced106627084e32811036e06d8ac108324fdc5204bd186861a8242bc563157110661ba80db012630b420c83d1127d106606d841917d6148436684e109c6215c57b87af0e122f4492891631b152f4629086cd22c633aa49fc4e109c6360220cc52117d61b3427084e3083249445e88d5b15ee24fc6c54bd181260f44616441995824fdc5208ce1083233c420f842919ca337c1d7916888332b049fb8a41012630b401e8beb0d9a106466f8af7127e33aa20ccce10a6a0f6c1c38ce7075e106c67240db97d600b427084e30832339463380db148210b4215842719e22f449288cdf075e14d49e583a697a3356c1e68d8481b7036c27084df234e4fd4209920717a233c400d850d087e4b1422091af1b0a0b646ad8ce107b608ac1ec8c2d04de09e46c588391a01319e63380db81c6038406d8a410bce2f42633cbeb005a4d92630c5212716002c9d8441981f606f40e584670275036e27084df01b6038c20c8a40989706249734c43806e45f2619c0e30842041a602c42d0bed2f4627084e317a11cc638c873097df1ec4414858097a3346c9288cd48d9b311c3664a4189c2138c67192511af91b365208bd10d9929062a1854118662fac366940709ee14f46788631188e024c04b8c2d17de00b48be8c430eaa1d4c688871f10620f746028a411b1a10a46be4c4781f6483a520c4f709fe32b2366d20f03961b3417885430a8213dc29e80fb14822fbc5f5802d22fa1d343aa87610e3e30146708c4709ba138c03680710096031c115828d1691311e2a185410a7a03ec5208bef17d600b46028ce1012630b427e806d0012012c115826f04f2340411e82571a220f741da4c05a35e012c0364beb89c2138c602925117d5)) (q (ReplayFast.packedGroup 6 0x343e2918d0e9a23129468854b98a5a5332a53c57b297d519e33094a6a7af1b84a3353af8c3a4f5a981c61d275d35163328d44a40f188c9034ce7825a339a1a1c34326053e667cc94b916de11a45b054ed859e1a6416a54eb84c63e52a63c6e309d1336e0198cdaa0a33af482854b99f3211bca634f9996a62d5c2368b4e9d7f3afc131825d1f313afe75f82571d2d3af6a5c8ebca4eb3fc493a8f18a973099412d82611d1d3af6a5c8e9504ae3af2a5cc263297153a6593898f09522c92a73c7fb0f615396041849d02c13ba677484291de52b2e2968acaa9c710b477b511fa23e10ac7c6400f801e0242a70ca19142e0fac50754dfa0ae095c7e854dd8a42014c94c54db9f723b8c12a9046a97309741328f969b9b52e46e64e1b9072386aa5cc25d04c637da4c1c98329715366210843322393dee21c8431083e3deaa6bd417141127d65018959064e27d2732c43b084639928f1c05923c5535603a81690121534e8a1923aa9a314a47f94f519e9e3d642148f50a75b038c9d654cf8a4244baa66c5250a3e3fc2a65c5210a4e14b488854c9a992110421590b4a99342a4216909e9bdb13140b04deba99237ac6f684291be55326a64844108563992a64ce5b085a3942a63c46b16b95316960848aa987181ca6151758d8e1afc34f9175298717fc91a54af864e52ba6e6cdcd04ae372293ac25520c9387e6ee8e1f1c094516028929881370a2c04d914503d251dc0a05145a28a026c93a5479859604fa99ac527253300b494c5331a28605028aec80f005e457293ac22f298604fa581c631160540a601c84412051026ea49809a9a1b179ca3c4cdb80ea095466d46d1806e37aa287c52722f9026e149828b01361b4408781170a1d1b460f4948f0271026e04d81e9051649d48a286d30d8e1b4435f809d01aa028c998813903a2043ca61822f03fa00940319335076a0f6c68653358d96122c232849d241605842889334a9871b1c35f9434a663049c99854c19032305aa5fc525028552f672590ef1f8e434c6dbc02f1b6e3362a5cd4b9132152ee70a82571bf1507e81e82571f5d502e10885138c0e14ea0f1d4b1131627fc1958acc81430524119830281370a2c1a591452816078ca0f811528ea484c0e38125024e064428980a1013607eca1654b995aa0cac50354b788fe465aa5ac2c9045d52ce5b982f5154952c6a588331064e27c2a58c955064a25f2a57c149231152b624591d2a95707ec1078024a95304e409f81290915529e1a0831ea94b43141318fb68a271b1c35f869f059e17fc289541fa83e0b1498154a39dde098c7e250519de2414412a8fc6a94303c42095417a82e25841928984a93f07bc06c549d9ef610a47b64af7829612a457b5497961a525c587542f8d8e1b2ca17549b8dd20da2a2ac60b28a91c4e296871285c318341704a91829605245484273846609caa4cc1fd03f608baa4bc3eb160951f616d8302a66b0d041579420a353045416b51458d9615a414582930b2e45140f493310272043c08b83d70a1f07a48d480d90a1e4cd2998d331291e08bc04e80a328f9500e41b85c69307500c4c1832512bd525637485c6a9271afc36594918c061912a0bc331064e27e2a01c331064e27da8a2d401282e523c04e80a322895006a0b9402a767505c0999207276650028b0c25522c1508691c942123fd523e0db81c701b15236305844aa917286419889a2a65b4cb4194833513054cb657e8327139d4a1e32a814b095e124a340d2870d01144e28982b896074cb45b7498796060ca419a8986960727541938b02a91311ec2c254878be211bc25892f6a90b13241f0548387da2c12a40c059043940b68168516a8ff02b40558a72a8fb07ec8a1547b88f604f2929c6d30da24cc4929822aa5cb11fc972547981ee105aa3bc127266151d608a9202a8e703ec16a543b854e50ec18e54718c1a0bd48a752db87420192472c60b11c948be1cb80648b7312d496d45138da61b44077922e8a1f143c28985b8a8df1b941b2546d93222b541978b38a8d70ca44be54698a920eb2a33c6e30dca2cd28a7c6e5229d519605b8064a663017ca204c7198e24cc2a31c4a909662d42a30c5490749517e00e8019002608948a28064a8bb2cf44c9832f15ad516e28f914aa8b31ba45b9545796122c442358b06957f182c55f54558c1a2afaa29c52522955146961816ea8831b4c36386d10d7e5102a27c07900ee0742a26c0410151512e02e83a8a89315cc1265447876a0eec23f83aca88b02040e8544388fe4be2a20d205045550b68a1942d004950fe15d8320a813182ca04520d822a4832a1ec2a727c650ee0df82f0a8730704190533b8c62448a6e0c5951b81344e25a933b1a2550de2b9824aa86717fc5fc541da83a0a92a18c03f0b11351619f82af1a8950be2ff85e8a71f4e3c1d8542d821e04e2660c4090bd121360eb8335109a33049f5542b828a0c82a14c50d0a2216e2a0fc153283d34de18d8d37063950860ad824ca6d312dc9b4541f8d8e0cfc98e941503215076035871f0f01506e2b48598a82f07f410082eea82b15cc5f2540b8d8e1afc1a5869ea8134d3c32b832f280b215433f486389b233cc32a87f310c530c62d98c30a7e30abc18e53ef92c20cd452553eb8db217c431e53d7843e4f5a9f4c6bf0d96122432553d785560bba9eac6bf0d96) (q (ReplayFast.packedGroup 6 0xef46718b4688070f441b8c40307a60dc2387c03322f90dc620183d506e21c3c61d47cf84ca45b2387cd6b09b613546b985c107e61f043e587290efa141c5fe880319f60214126826f04f24f0c66e440386e235ac1b8817b1aca142426d84d709b213543878d730a6632a42018d630c5e10c423887ef0fd61d5c3e287fb07ea12ec1eb8c3b011a365a201c5091aca1c3c6b985331952146426d84d709b213546988d5f0ba2109420187d70f9e1f443ab87c30ff60fd425d8c23182602341044d319aca34d428484db09b234c45ed8d5908a631142084d318a121c3c6b984db09aa34c269ac5091aca1c3c6b984db09aa10fc63d93591ab22f6c698c7bb0f8a0fd41eb8c3b19a303345fe4c238066304e1eb8c3a8e1f136c26a85c118ba0fcc6af87c10f8e1c143fe8bdb183e356421f843118f64d646b1437182f6142428c8c1318460dc4387803919a210ec6d483790f5a34c43e68c5e99a3142428c8daf190e2d0c6d487c10f86368c38287af17b60de46c1842926b23642387c3710a121464668870f06fa34c63d687af0e0a1f0c5ed8b431b5e36646c4843b1b4e114c2088d2d89b61364622c3bd16f12d0e26d84d516851c3e26c84d5086a18bc6cf837e86e314cc28c870f0f5a1c145ed83708e1f337c1bc843b19790dc63878d8306e234b2387c5191b5214cc6988d351af21c3c01d8cd107ae3112387d52b0e1e32d269ac3d7189134c628c8da9006a334469a8d791b220dc46984d359b460dc469a4d7988a614242828411082a006c1de83ac9847304c0bd85090a32136c26a8d79184600d46d48cd106fa1eb43d787050f862f6c1f985c11b7e14cc65a8caf1b6632e26dfcd991b12369c6d9c49708a61042387cc5f0e1e1ecc1bc4c2382f6304c6bc83d5184536a626c84d5086a18bc1bc8d9f8fd211c2611c5090a32136c26a8c290a66316c2e083f30f821f0c38287af17b645641bc84350852308a6bcc20307a614ea609cc1302f5308e6228c2318824d646244c138a32304c6bc8dab0876203c3d887b3019a1ff462a8c1f07ae36e26bcc519005e33446ca8509092e482c64584411aa7136c26b84d909aa2d445bd8ba1174e0e4c23b83b0983f135c26a8c1e99a310a46684cefa6b232e2668c37f24b6317a649cdaf07aa316a62fc4d709b2174420147b189b613541fa87b106f1317626b84d90ba2109462f8c5d0805317e26b84d50ce6109425c4c1f8ce612e23f3c0cd2a75060e3e687e682f7307c6df817b192600acaa08d7903061f2c390875700de01b4066805118be33bc1ee822d1b86334428d8c42830755046bc84db09aa0fcc1fa85c1019a060a5edc4db09b24e025a7c453169d101601c842b06f6496c26b84d901c610125a1c5c107e5060e6e183dd18bd05eeaa08d79079a36ccaa08d79008a136c26c84d502f60f141e183bd0306223c5be8b87228e2d0c6d4841b1b3e10245a38bbd870640b25a1c4d909aa136c5c38137296e2d1a0c1c4db09b254dc242847b168505ee0bd953702f6136c26b84d90306111623d8b84830755146e18dbf0b8205ec26b84d908f6551c5de417baa8a370c6d995411af2011407d8bdb09b6135c26981a50d5a136426a8bbb171a224c5d383c1228e55242338dbf0b822f2c2d685cd0d7a1bbc37e8bcf166212dc33c9141138a354c3d1817b03061f6c0e8844507ce4d2aaa4c0451b52106c6cf80ed2416142465b8386aa8f1bec8dd5545aa820f3c6bc5541aa82334460f95292a86033462f8dbf0b820f5c6e1554389b6135466f87b107e954a626d84d52a51550660f8dbf19b2509c1168ceeaa7f1754151553d8c6e1582a9dc02900d554e60429308aa63018ca98553783da13baa9ac6170c8954ce35f83e8a26b44d411555318aa20ea2a97c61f08c54bfe18892fea6a714ac9a952ed82924bb495445df8bc6177c36a552d8c361b542f184649f9710947e5552b88763f762148fdcaa53337c1f987b18f8a1ec2a93c5d90bae1b52a92c1d5066e02340b955238caa12ac33d552183b6547e1999140aa3b076c1929140a4bb02cc92e551b886210e40ba550f8c2a184c28b50bd8df2543a2c5c6f50b16184c2fd8644a15b42b485e84292141546630b9517872646dca8ac1c707d1544e23b83930771544614b9501818616dca80550f868a2fc2a86c6ed0d3902561c9931680e313e495d809480df01c4000806eaa1715b41e55509874a5184a83c54d0da954168ec8192aa0714c41c354fb8a720e1a278c6f7090e13c20a8c151250949ee0fe82868227132c0f384f30d7e53cc93d94fb19220d740f384dd021a04d40899499017e4c7c0e88151004a0884a80d1ed050d32466489474a9ff01741d3527ba9f6132c0f394ff022a49ec0c954ff899649fc4288296a9fb076c8a053f9a7f24502a7dc0a7013e04540f3813929f352648a14f3f9ee2095c79f5153806e45f48a98100a9ef442c21390fea3e747cc50c526f83b649bc0694c638a5e318c2cc54f58bb6104288fd11f222553ce2658c96a9e3177415c54ef8a0a142c2cc54cd84b63f12a5fc4131e4d4c3e0ea8337011a05da0cec32504661ba42d1819d04ea06840d4930e833b1dbc3b687970f3e0c1c0ce9270812f025c60a410b83da121c082c6f70b0900160858005020945ae052916aa8db0ca44e9532da65a51b24e3c4b3094a271a6b8c02b1ae1) (ReplayFast.packedGroup 6 0xecc3788728820b07b408285850d7a1afc37884632a2a0de2333c3950b660fa21fac3b3080605ec26b83f509da1bdc33343f58766100c1fa872983da16121fac3b3099205ec26b86f707e9199e37883f486f3136c26b837916f50ece26b84d516ca100c1b884d509ae136c5c68d7909b22eec44983c10cce451c1c283b28ccf54bc8db861b0cc70efc28b4465838e1192241c6c50d7619121bcc4db09ae0de2238c6630cce145a201c40300ba0dc40bd84db09b2135423883bd0f622e1c3dd8b8909061ca45bc47bb88e20ef426c87b109b605ec5bc84d909aa136c5c385f1252e2e2a3d8c471077a100c02e837102f611ec23f84db09aa1ca45be447188e211ec201847100ba0dc40bd84d709aa11fc3948ba6817302e41f447299b5610ec21f8d6b191617e6022838688e3136426b817b08e22efc5d084d709aa13645dd85f1252e2f02238c4d709aa13645dd848316b5100e0bd84d709b213542018471177613245d08bc10be2042c5df447189b6136426a84c1077a2e1a201c18309ae135423d847f16c90fd65a88b6b0be22da20c1c17b00ba0fd424b84db09aa13041de818316f90fd602e83cd1ad50de65c885f11725060e2148d9480bb0fd40c1817b00ba0de420183d51875100e1fa817b00ba0de42e084db09aa0fcc3e587c90e5220845fe880319f615e4042940d0a864f4c66e43f5879a060e238840307ea060c1d7805d06e20e1c60680470f61100e1fa8183075e01742e0817b06e2136c26a85f908060fcc3e387fd183e10fc1c38045008e31922fcc3f503060ebc1b8817b0bf210fc1c3804517c517e60bd851d00ba17043398c1f0ffa1ffc41588430b0214042fc447182f601741bc8d6502f6017433985c10a3a136c26a83f30f861f24413882122fd0fd60bd805d06f2170426d84d507ea1eec6ac43f580ba17041fa817b09b6135c26a83f30f821f1c38287fd17b6360c6018673183e10fc20183d1097a31fc6578c4102da0b1c6a143f582f601741bc87bd1a6201720c1c17b00ba0de42e084db09aa060c23883f50f7a1eee5ed87bb0f8a0fca3dec3cd1ab111c62e084db09aa0fcc3e087c70e0a1ff45ed8c1f086235fa1fac51d1b46304c6c1418382f601741bc85c109b6136426a83f503060f343de8c5d1b1e18bc21883f3205a11c20c1c4d909aa358c6af862f083e060c23847bd9b46364420f8dc287eb05ec02e85c10a3a136c26a83f50c5e33bc1f947b1880632f21fac3f5189205ec02e837907a2358a1fac3f5181205ec02e83791ac62d3c3e387fd0f620f346d147b1990a307a1fac17b00ba0de46b185c106e2136c26c84d5008a03b41c38c0907e60f4420187cb189232e43948803019a07ec6828579010a00941cd8397049a0a2c48e43798a3a2d0c3e187af237a203c01a8bdf06f210ec40783d5181901760bd851d100201746b98da91b4e0fd421d8441085236bc6478d990f62114c6c48bdb0e0a1eb41be803519251ec607684d909aa104c26084c516ba2f1c24485f117890fd628e8d731b52369c1bc87ad0e0a1f345ed8c5f1b1236642298d2d09ae13645d0405d87ae01720f7c03f015101763d8880102f601740f7817b0a3a0de43d787c307a6306426d84d502f614741bc87af0f860fcc2dd87b30ffa15b41b884d71b6612e20f7c17b10021ec402e83d30ada0dc426d84d9187635940f78d5917fa2d3c3e087cd18be357c2298c451aa507be26d84d709aa2f6c3de87bb0ffa1f148b6405d87a61fac6b284251abe10fc63d80ed1876136c26c84d519a20fd43e0870517b635642299359082614341de891d170e07bc06c805d07591fae28e843b189a00d41be87af0f8630623d8c80102f60f5c1e987b10fd6358c21d8da28fd714746d484311ac91ec6400817b0a3a1fac6b18c490f62033460447eb87a615b4400817b0a3a0dc426d84d709aa36a465a8d650fd61f143fd916d87e612e42dd8db38cde1662400c3cf100130666268c0d169f136c26a8db290030f4462d916d1002369c0bd84db09b2135460c80cd07ea1f0438287cd26c6317c6c48d99075e2d3a8b6d16d06e220046d38c1902f6136c26a80cd07ea1f043828bdb1b120ebc1e683871b5e011421f8c8e900305ec1e7880108620f346d74801879e05ec26d84d5196a1fac3e283f5100245b61e88c5aa05b1f143f54dc39b46364465a81838306317a643cc870872368a642c431087e32126dfc56d0a2d36ce06683f49b3f172436a4d7989b6135c26c84d517760e4c5c647d18de213b2201c5c109b613541f987cb0eae4e621b8c40302f61f441b84d358dea1732698cbdb0e0a5302677c7c9104215823e8c3d10fa132d626c84d527b1308e3aa871f00dd1f4629885390a12136c26b84d50fa2332c61485c107e61f043e387050ffa2f6c65783cd197a317433984bd183e32d40b4843119de31923e8c5310fa2316c2e084db09aa0fcc3e5875727322f7a609c54117b618bc382886e8faf033403747d18a621f4426d84d50fae1d543e483f51003033460c47ef87ce512a3ebc03304151f4626d84d50b820fcc3f787ca88070dc40bd84030a72330c62a85311b72142426b84d507061f440b187d71b5619cc25e88010fdf1d5c10647d789ae135426384cb16c91f461e68c551b72136c26b8dab18ba36543e88999077a267a3e8c4db09aa05a464592012416))))) (q (q (q (ReplayFast.packedGroup 6 0xeec022815d0c060b141658b9923321bc214ac0f909b2135426d83c9170e1f1c23e813e81f3067426c84d509b60f245c387c70736223c26b8b8d01f206d40ae8295022e4d0a07cc4db09aa0f2408284d7171a223c26c8b87033a1f1c1cc847100ba03e425084c50c12175c183c47f23b903e607c819d09b2135426d83c9170e114c3e38385077503e626d84d50792041426b8b8d111e13645c3819d0f8e0e64238839b060e03e422983ba81f301741e484db09ae13545c684d9170e223c082819d0f8e0e6c1cc8471014a26bc35981ab034a1ab42508b7d111e17ac26283c51732306c8a3802501f203ec1659369063a0cbc5744307860e0e061e684a0860f102c0bdc3c5004905760ae817a833b136c26a83c9168e13541e484db09b22e1c02e819d0bae510a0cec4d50792136c082888f09b22e1c26b819d17190a5626c84d509b611fc5c340a58792136c26b84d5171a131c052413b8252078409d40a580ba0f2426d84d709aa2e3426c8b87020a02941e88155052a0e1c02280d2852b223c3de819d8786492c28b40a5814a01741e484db09ae13545c683e1033a2ba414a833f03310a56335815505960b1418e419d89b2135426d83c9170e223c02e84d7171a1ef408283c30a2e187c2bd81550d66134c06982cb032e06ec0f28b1b052a2e64347865f0b2a1b545ca8a2123d20674539429580ba17ac35981a50d5a0ca40d8c5850cf9034e0f08192814b01741e484db09ae13540b186b3035606940d88087014a288449082950702149c12b826107162ba48f683071a0e33ec67a879903121cb463680d3087a203ca7384ba8717136426a84db170e223c04f80a7228e135c5c683c309a619ac99b840b16fa0e2c19f8d471a7e10f463a438189b2135426d8b87111e135c5c683c3013e029c8a3815509a60e04335933708162df41c5838d08070b24161831c871b32f4654843d18c90e2e1ac80a7013e45ac0c480bf270e4c721c0c4db09aa28840b184d723da0e3465e8ca91936096c652818918ca10f401c84bb29ce0e0214ac05d052a0e2c1c6c2c924190e2e1eb8cca852b01741e484db09ae13545c687bd020a223c1e1851707ae0f246b9853d09b2135426d8b87168e337c1cc87ad1b121c141c5410589b613541e484d9170e017428285350a6e14bc3e381051b7235cc6658cdf0f5a1c145ed8d890736511a082c3c909b6135c26a8b8d00ba14bc29a8105078a0f8429b82950b8236ac6618d6b2a86337c06387b30ffa135426b84db071a2884973857d191610f425c438d82c612f42be8a20852b0f2426d84d709aa2e3402e852f0a6a04141e283e10f8e14dc44784d9170e2e541f987c10e0a0a540538403193a102c012804b07360e346ac9529195d100e35d86c708050a5629784db09aa2e5429a83e10a0a101458d82950152004ca23440589aa136c4d7852f0a6a0f8404384050c0e2e62202c4d509b606ac3568335231212dc5be410580ba0f2426d84d709aa2e342f586b3034a1ab425184c7098a26bc0828b9916360cd49fc41058792136c26b84d5171a04142628b98820b0f2426d84d500ba14bc29a853707aa04144d787cd172a135c5c684970946288435981ab034a1ab419b857d0d0236642028d728f9b0a546408920820b316c62a8c29020a30ea3e5d2ef0cfd1f1e1e484db09aa2d1a378d369063a4cb21e4c3bd0791119629a860887930f243fd86f10f96189c23286bd00ba18243f587cd090a1f1a3f5c05d0a6a0f243fd84650fd60eec3e347fb89aa135c1e48b6509ae135426c8bbb0d7a4b923e5c46507921fec1e487cb0d7e017426b84d5179a190ca8c8b648ff71f2c3f5c6bd0f9b11ec09481ed25c204f23e5c4d709b213545dd86f7177d11961e4805d0bd617741de84650dee1bc437f87cb08ce11ec35e86b709ae069435684d917822cb45df87eb26aa136426b87fb16591f2e1e484650dfe1bc437b83bd00ba177435e85eb0d66135c0d286ad09b21f2c5e08b2d177e54dc25187eb0f9a1fee17a928b15791fae26b84d906460cd419489bf22722bca3e6c67f253a51ba3e5c3c900ba176c35e91dc88cb13541de84d707921af435f805d0bb613645dd846507262d92232c46507d11f269a280371b3913d617a884c87930ef427a83c924c61f1e26b84d916b51ef62ec85db19391eee0af866b06391ec60f5836e89eb13541e484d909ae13d22c2c8610f52450227ac3bd17750fd630b847d236d0f2626a84d700ba0f241de83f516ca0e4c0dc847f07664d449a144038a5e17321fac3c9037252221e4c3bd07910f96424863887930f2423f83c908f6135c26a8b64879301741de83c90d960f942ed91dc87cb1b2c1f2932287930ef426b84d507d20e4c3948b64830714bc6df41058b8254a202ec05d080654dc0c1810486e31afc35e951680bb04141de84db09aa01745be417b82b2009202ec4f509b6135444784d9170e0fd4082840300ba0dc40bd8da50772107c1cd83991b2a102c20484970a2e0f240128045190a321a27ac40307760fd222fc6ed0c8d0fd626a84db07ea2d1a22ed52f0a2d0fd61de81048767117c22e81c70d960fa21bcc1ed09e90d969618364820b135c26c83b307ea04141bc921517810de61d984d909ae04141fa817b24c61bdc5df85f11741041620183b307ea05ec08283930b0a042c1bc45858806) (ReplayFast.packedGroup 6 0x1aa43414d2d8466168c93085c698771b1435e833918760c72694c45324f9348e18e83190aee2f9268fc6410c861b525f7c4fd17dd345e5b889a1095e2d92689c43d085642ba2a3c6150aa511f62a3847c883f10d420f90fc883710c4217841b2205342625684b709662f3a683c1d903ae07544814d059f6642ec12b904099f752ec71e4c978c22325a67cc6f50c8933d6376949099df373470f478d8f1a1d3a66ec6c70d41334637c86f5052d332e1a7814b23a1330e36e84e8997f0cec5f84cbd83d61bcc19e836e99730b041174cb587fa11340d39258995f1afc9314ca98c1a0bd431e4bdf97be48c48114c0d8cae077c6064ca5836a1aec2794c9d80a64bea64dc4d928111c1e383806c992f0ff499e4c939df23c1c2148f16991f12d490e4c8b865e491a644c319063606d435d836e8f9b0cd43e64b7996f210d420e90b48fd307848eb819088eb11d43f4837a990f4e14a7e4c859f76412412a8ee49903075c0a5817098ff195436f867e98f74c341824c79811a46220e2c1c50da931d61318fc098db0b6c381877b0eb6313a600c02d0a4e3002632c6dd1a251f6615382ef05da1b143ec4c5fa84e336262ec51f19b24b7c9e64c5b8c324f8262ac42922f1313e2a39480989b045409f4c498c8a3116362869e835f0cb40d74c41896a076436e846919e64b1c2744349869220aa61dc1b506dd100686e90e90846434208fc11f0802113261cc1ed09e130a688d842b1f09307e88b91050852448a60dc1e1022a065260cc65519e61b642f887f12809304e0f0931e981f07849cf4c0d8652521a604c129090204f2601cf55214a10ac8584bfd8c0a19225fdc4b301492f8e23d91aa97bf0ca49a34bdd81060f2a2b4c5690ad61b525edd44f272122a61f888a8979b0cc44584bc58d7617a25e0c49709a12efea2e8bbf130a0cd45804bbf864e51b2511c8c71446290a5ddc0f722a92e4ea6594b91fa6146c7e84b918bf6180428b4b8b9fca18c47f44b899a9e44923c1c6f90f052e1637993ba96f3427c20f90a896bb3dcc2188f6c96b72d6c7c184351f1d2d6e21b8441224d2d3e01a837c968b002411e4b43859a19223eac7d505492cb660d82ce881b00e41be412d873204b42064b198ba60a92206c461081a145a58bc03515e7147c2a18d38957b3edc3178fba955b04a430b848108c112f62e984bc9527473c0024a739a463362528c4971a19293e0f587be8f7b43243de8ee493af150c94649bf8aa2457c11549ad810a15e412649ab8bbe105a449d303249a0b3c16985370c11223e244813e910f109c226487f83da049c0a048618c324a0a424c32724e505de257817690571be43d84801a4ee08223fdc67513d91fce27092b88fd74adc15c430382920c0a3efc52b27b51f660df831c888f13a422387d9100d1f3636f814b095e46223e3c66527e11f0625188508f7b097482447b9a1e609748294799849201fca2242a18ba60bf415047838c32192a397cf570856429a385d4c91ea11c0e072953e8de3148410346b78f06208a359cf190c623c72356cea304a63b1a355d50b07c11a061328e928baf149428f8529225d136e28f94d0855307fc93d429d85520bb2128d2bf032107d6242813e83773afc82c8fd304aa3bf2008cc59039a094468b8d6917f634a42a1805105b608743ae877f00220a7c15080e10ba631e41668d76802300449ba8cf9039a35a42a182511a2e34a416d8bfb00a208743ae877f053a0bf469e82c9157235da008c1cd1ad2150c1288d171a520b6c5fd8051043a1d7c0dd81f506b630e49e493c109b60a74008887f04661ee214ec1cd1ad2094468b8d29053a038463c82cd1aee18c428e84bc89b730e49e093c9039a35a42a182511a2e34a416d8bfb00a208743af81f506b21b0c1ad86cf110e00440708c79059a35dc3228631152506ee0e6835b06ba0d5c69481bb04a2345c16d8a5113ae0c9469e82c726dd09460e6835906b633a412882c3058235749e08d7718f20dd4071842d00622fec269c1f500a21cba0ddcd29039a07241ac81bb06b60d7452782db1b7a345a261c52717ba083222fc60308bd12f62a182db0aba20643be8779043a002c15144bba5764db2202c405148232fa25cc1f700ea1c0a249c04729f511f60fa91e2880b11f46b383d1181e313c2028db50a56504c684840b819a4582202c40509c2138c02880531b75101662794131a1201d49fa8d9306ea102c20280e519120b1468f440b8066102c0f9870b0e4a45da23ec40b0e25111602993b08817504c684825704aa36c41eb8c4e880b038c0708d1f280e364a1e4c6dd26810e3625a81d925ed0e2e33e86b10b8d0a562558858835712b497141a58d561aa41fe844d092606763f987de820b0d742da86d4814b0764933405d89b2135c26d83c9014a041422280a5020a11ec05284c1020a0f2402e810b10a2136426d8b1716f2119c35b8b8903da4a5c08984f3171626ac35e833509ea12dc5568d47024e3632082c0a523560f2402e85eb0d66136c26b81ab034a1ab426c8105170a2c645a2819d052a2e4c5bd84cb135a0cd49b480fb0252488a14ac4c901490676a9b80a4820b02940f680a5098213ba07cc4c3192d029626d84d507922df43e384d9170e03e423e810509ae2e34447819d073211c41cd80a5135e01742f586b303560694356829501f6)) (q (ReplayFast.packedGroup 6 0xcdc4c7522f913e0cdc484520f83c21e4a902c68f1879478e45083371231475e224918aa3a30cdc5894d398a3e34e28e7c51f26f62d3a6abc0510a86355a8dec6311de5316e37a91e118b62fa411551b7a7c21924297950ea36303ac01240d781ae03540e851af88d221b4966948c8f97052c32a87caa34b4694751851b1d41469629085271e314676470891705ea23e245ac8b9116a0bd4464516da2da22ea8b9d17305a9461e0ae84a0a2ef4e0c102516d941e0fb450b51478a56310a82ecb0d05ea2a8a184c56f06111c8e58283ef161d12e69d584b90e45127e8a3849f1e06095482e449f84ae098c76041c5893e07128b5c67909f145a647083ed15394586a4188f8a2af0b6c8ab515584c2452612f8f0ea28f3a647ed825d1f353e867d08e9f04ba3fb28a2c2571f6144e625a84a7133d44d60ad912f82ae009288dc1b9234909ce2d18272a16b4f946865077821e045c05f4d6b854e0ce46b55049875e34a27f4c07301213dfe25b8a409ed317c425b86829d8f07b4094947a9b430ce48e34d9fa3d2365e05f82869af709e44d6405f80be016c0e8400f801e04026bac51d229135868778d611aea2084411871f0e2a426472582f7045a407c02882db1b4e41dc1608f649aeb42646b08d7b21e614742ae85431ae935ee6b082cd05863d9483b8d7b0f221c7c725802b19fe35d26bdc2f705b635d6116901e9ac318dc84c4d3ba40e4882699cd331a763dfc21d8f689a77108c2128f729a6752747c44d2b8cc20cf43504d1f8102074267ec657065e0e3266bc1e502a60cec0c84c778a4e081a049c09318ed1526049854899a7024c6cf4cc98126347a5edc09317b515a604985689357024c4d54c138126304a3ccc0930f311fae04987ea820b024c0824cab81265282650c0932a5931ce049944e8bbf024c2ef4c3d8126549a615c0932a113056049913497ff024c95b4bf581264c7a078c09301e12fa6049920494e7024c8d8419b8126066a073c09301cd1b5604986d483a3024c0e84a418db24e4a49fc1490cae1f2a1b2c1d7064e0d9492446cd83c2541226ec09318ee0ea2202d3e30c11073e01580cd29a9072e2e0916e812f335c6cb4093812e072c5ff8acb0125025e0498acb0396025c6bd852b0d9a073c20280cd09ba0f7c61e46cda5324514029893e89bb024c56581cb005a025c6bd852b22fa1d5439384dd18e6305226ecd75194230f20e5c1cf079a10120dec00b22a5025e04b8093982a072c0de813914822fa45fa86cd039e101407d809318560f6c6558a7309ba18c46694ca1a826200c67e4c738d9a073c2028bff27321d3c384940d07be35d262ac5d5054930d6016939697eb072c0de8bf501f604e25faca4119422fd46398c351a56315469d8097982a025c633cc67273131569fb8c551a6533163e385169933098c3894c67a30e00b467f4c35839e101404983db1869315e00f824e95270384083476384ae3322364c2db0e051b0601c8a9289c73fa44d344e19d8e2df20e7c1cf012e085463344df936e26e41f888a489bb305462f8096839f1d8c25186c90d82138426f84e30d3a542c1e7801f0826073c26e8da1084635ea26ec4251ac1073e36086c909461d8c34e859509ba137c0e78c57174d073e82486c10d92128c3b1869d0b2a138c1eb8c99039e13740de84a91989326626e84e321691d8e824911b0ec6326288dc4dd09be342488d84a50956273a88dc4df09ba34244e484b1138943f625284ab095a273c2ca89caa16b42d44db4763a092137426f876327ce26da3b1c4dd09be1d8a85ac9b907d626a2858c3ed1629414e58a83ed11f9412608a920e9ac310ec6b044f18166169c278502d925212c44a04c5789be138c62b8b7a8c8f11bc91645af8d961afc2d985af1d7e191a7f4d46b131532d642f879d10b61f8465a46118c224cf26b5cc3b28760bc435d8d6a89ab1b7426a91df10b6215442588130b7e18e26cfc5cb1b3d3f9678e825520d13e0e2c685930a2d3db626f809b0c061bb432f869d0daa3d462c785972a1d3b1e1f683ef175d3afe30285fd0a2d387e01c837a9b9b09d4358929a9b87197c8b44dbf84ba3fd26d4c4af1b5131de0308c769b7b12bc9874dbb82be19ac99b9221063936e695f81929b6b1aec9654db383c2484c0c84db1818200926d7c1dd290d36ae90d91fe9b53052c92c91a3235d0006000800b020d1d263a4838e8ac31b2c35f86448abf158427b855e9b4f00ac03645498a92541a0cec19d192d36960f692dc9b474a743414d9d8ba64d4a616c4a9185936660e68c6703a107160e181c497bf1b7c5ef45b983b216e2632c1d918c936560ed83689a8f1b7c6a34d3f866a34fa20fc431083d26fe03189be9b27121443f47df80661f7a26dc52d09b536462908c42853b04ac14e4d8f80f64bfa05fd499017d16e636e85b89b1b12bc9bf4d898dbe4e726c1c43929b1152e2a592529aff1654a424d79818248ba0a6c14d25e913c6934919d04ed132e0f384cb09e135de26c8d738c16204a6b5c1b706dd35a626088509acf07ac8fd4d65840207f49194d6388de4cca6afc6df2a41357637792d29077525441d93fa9ab3076ca4d4d5389820f2a6a7c1c7050d351e19494fc8553030c2db82a8833b067442c4d438dde46ea69fc4af18fd34f616d8ed29a631b6c2be867c8d0b16c414346838d0a) (ReplayFast.packedGroup 6 0xcd456654e78d8e17a29e0c981137a0ca44c753b38a1216629b4c3f107de2ba24d8c9b1115a0fb44e552f998620fa2978ca2b117e0fb450f41cb8a36072a65ac4ab196949060dc924089af075c26b4251a9320942970c43925c11d8e293876299531b946544e1f887a387a976c6232765354e2bc8d52a36b199497c51758dc24f02159c1d9236904ae09582b2a0a7049ca3a4d2b8de634aa323c6e30c8d3e0ea4c8f82862f179418b4ccba932145a5f4c21517d1136626c92f0990f075464344d38056134a26bc4d7199531e61988c78983312b460c44c384c6130a7c4c32f25d93daea4c917496bb48748294a39a9a6282a502ca39140920fe2178f888c433dac3108b5c86f700e441f837a9ed74414884843f1ed53e2621a8f889aa702146a95103884e4da488140f381e6074297cc2af0635117609492f90d9e11729aac2ad063149161938ae6a45348a49aa92451a6503c607889aaa9b7286c4ff82f513c5536691a86d48fe71fcc36a45b9865e16e29b2d365140d53565088a1708de286aa69c963066a2932651c32719454fd633093f4a6cb4d945234a3992b60cd451c54d18dca1b7c52654c9943a0cd44aa4a378dca0d8a514ca29146e29142358a32946f53242348a36945328bc5148a2aa99b045c0878024812f00cc04b546da57e51b22c5c58b0c2a33d2a65c5a90b563afc2b04be9839a2fa2a64c46f145311b451454c1943a27fc4aa87cd142952ee2e691bb190543f628e8d5695a32b44195898e939343f468489c9291952e61538318862f0c5c07982b8a96f14bc30454a7896a266a91ec6dd2479272625889c8987f147c61f8556a9430d34a4ec2a725155236a4690fd1a122712a46cbb3291a2e9aa4dc3b50a92511aa46c4a7095e43f44db42f1869a0bc4a465495987a1822a3dc4b507911176650845ca8c700e473a461f8c3e154a9a3c61f268d103e2079150a27351ec13091389a17146c6855139a8f6095c8274d0b8a86342a828c18920a1345e68b913928c6269a369c6c30da61732a48c4a513911a9e2a186a7277140ee81d8fad04ae42629eec6bd27b952361538320a913095c1318ec4a90b09748275483866649b28aac52122a95206a408df704b637eaa40c25704c2385aa3dd4cd1f454e068e8815327e145560168d54a0a30af49c046ada0a21ab412c825f1f493a7674e91551dd551b689a834ca8d7014ca2953c99d76096c76b50478a0a1434304415d810605741e54adba7924cc24cbce730852398a4c4d04704a642624bdcadb131225ec1968996a8bb385c12e8dd2a89f429c76c825d207911f61b9847ca88b15dc36a5149a1ca45247f3543f9ba237e41318e3ca85b097c771542784c2098c76b54139d4209747d1540984ca096c7625407a80e099412c9046a80f426412e903aa80b385412e8e3ca7f3536c9fc825d29d54fe674982571d754fde094862493130c94199898895b70cc419b832b15b54fc69f88b13065a2b329fac6ef0d3d4fc6199832515cd4f9e2f282d09a17342c03753e183f6083ca1653db8c3a4a2a9ecc0452a054f4ea1f834c9afb02046be4ce78882323265bc4c7181d04b665b812d19cd4f2601e813e8c7f1b8431f53c18dc61b645ea53bb81460274a69452d8a5214b4a538ff4a6830c8433293409f1318847c4539f822e50b2529c2f514a54d4e3118c7097772eec8af419b86b21b540cd9352a73b1b3c0e48462a72f4d249c6430f861e1e629c9c5690b31153e2a786450c3208aa188c5770621458e3359162a7230aec190815b02ae52aa9c2d38d22be49f2188c31104954e0e2ef8414a7030c841a6537f9e1a18c4788537b97d2305227ac60d09e90bc6362830d05e104ee23f813aa6eb186467a536d887a11047f75369887a34ca9aacd33088248a22b5c56b26a7199428b47f38fe6187c28b48e791ce0bd4481535188823c429a5c8a511fa24ac9978930a68f0e642a94cad83ba36bc3578cac91c7238c47e4c25984a01b2471c92f05ea238a816d02d094a129c49853459722158215bc2b706424d063348516a67b0d742a4919ea65b246c1f5892a97134c9c5c44cc188e23302991ceff0c623bea784c42b08823c2298fc5df263b03c420a4e839d023a2c2148e82a61f3b743178ee0a61b4c5ca08410182021cc4037514da29a4bde97b843d087e42a297bd0a30882430a8a6d14d1e9e4bd621d8f52a5df2ec45dc84b513754b8e4ea84b113994b86220843f2209188621b84390866443a30ec6210c3a145a83bc24f0a220ae22bac5750da93f365ad91069e533f34794843d1fc50c3e18781d0838f06e40e3907702714b7e2d891e91a8a093a56bc99306562b5a849d09325be43c431990e2a5bf18c431b90e6832307840c852dd8c624352969cb5328c6266a965c6f51d7e4b1ea878644a58702344c552b9826a04dc0e85093a136425c3179092897b18c428e84bca56f1a8436285532329116e1da845b07754a7618f86691989496e92d86c519e94a6e03d8d23049149ee03c80a8a4ef14cc6d6522f911e12245a14bcd979a48ba933c43b21e146f68de8eeea4c308540e68bff05d215a428b4d619ac2439292dc6030dda1a7a929c243198949262eb915c998b52641088cc4a3a3061c8e8898a830f0ccc19889a682ff061c0bf81d0a48f12243125231a4620ccc19889bc979b0ccc5e652319656))) (q (q (ReplayFast.packedGroup 6 0x48c433584d11a6542c614985bb2ab642cc5e690b0a1973acc4d6849b1a2d3ba69938265212536a63198bc18c6e3c6a24bc1ef092e0f82275d4d305ea4b1224dc34d0cd6261a24bcda903de126c67192d70df613048dd8db527ba1b4c39484eb282252ec941801f092e0a44a6d8ee9045d27be473894493cb279459c8337132127961998331139d261e163921327a5126e9ee928303de36d46d48291130e536c117828d135a13445e0849b1dd1261e0f7829127ba4a0c6da84a31b520a4c1dd846709a22f041de849b045e0a344d693d3063e3ba4ac788b513ce261c4f78a0d12a656445054987a43a261c17a83ed13c93ba69e9831f1dd225ec865945d04ba413c8258c5f1ff13ba618f897b23ee3ba4166921e9b5307bc1f0829103de0a4c2dd933919c64b5c260955b1222243448c88a111f236a44875339894607bc146822f052216ecaab82932ab626b47fb82c72166501c858c8b911960cd444c4ff7852616ec09f8ff708ce42c4462437586ea4ce4ac68d3883df0a4c0f7822e97db2c9c55a82f517612a3e5478b1113162c2c5f68b0c951f48745b786e505ea25c4a578a8eab272c44583898b16162c2460c8b128bc33dac6ae44598dc618e20cdd49903364d0436284590bc250b2650c129194156462f88cfc8ff70b6c3fd558f940e291417a89e8ab1b00e40178de8ab17465434f5589aae61342032d14300c9561e30e9282ab0b55f4a3a5583869a0af48b149e793ce28bc17a8a02ab0304546d9557fa286480a68fc4b3255d01fe03f8d1ea303071c1434c7789f2460463b4d49802e3522abec0a72af7027c8a15579984e02344db83ed1351309e6138dc6aaef04d4abacc7325cd55ce4d69162aae314cc11744798c2e11e2ab7d21f23ed55b614981ef80fa07ba773cee71d563bbc62f8dd2aabb4fc44ff89f106522872a85d1d12a15162ea4c858a9e2f00440e6955d1a953b3e78e8eb7097a3b4a759cecf1d663c4c25e8f16aad7532c2e652c3a58623e20d8c6df036155a65a6891907da2dc2ab3c90907da2c82ab2d49927cf532c69a4c279b9e372c6ea8dd70baa0b6c2158c269d0339dc7438c5f1d014ede4af889907da255a9a8c955065e27c296dc13125b54bde9f393b69d0b4d4474252db81824b6a97ad2f71e9e4bd47ac5557aaae3b82ab1d1611619558612b8c00a2cf459c1be555f85de15b430e4ee9a3ee3ba4773555d98be2fda99cce49203a4ce4868555baab6555c0668e31162e382aaabcdd11db200bcaab8ea8aab738ec0668ee0aaaf150caab555997fe30f416955579dc234e476c5391a7220d32aaac28d13593fdeaaa825d1fed554e773904b04ba434a865d0ef21a6392c269cc5f203d0dd68658f5b1c82404c1ba80e309a540f65cc83ed17022aae17a8aaa9fef411481e95531fed555686290a7201e554e9e48af2a167425c717908f200a00bc5794bef86fa2fbc69c472f8e5e42ca81dd41f214d3e568518acb1f691a063408f95207555467d6954f9596423a8fbcee71d564ce46e950ada3ee156a5bccb79215944f62ef8410926f44f449b893308d625129dbc2d1276e0b5aaa6c90d16a60fb45a051838a4e460aaa5c567180124de2378469126d552685087131f651e3600d942685f30be43c6917ca94b529477043a5aa620e92aa2c1eb0dfa0dbaaa1c53526d5550603e92e6aa5b014499f431186da0c4436a4fdf873601927cecf9d1d3609747ef4245848a0a1a2d2c5a50565549e522952d119103c607881d08a9b17042af43a5a40e0e9464a854d05e535069e18d410ebd4df69be93c2973b16dc06182868487090c5ce542d8daa152431254278032058402f4fa78c3a0bba6dfcea51b7e3e9a7cac25b04c23e529e4c02f0072379a69dcd3b19d12626a0393c91dc51a064c48fb8861f1a04a93942d1f710bae0e08286850b0db41b58311271250dc14286d505d60c3a15cc0f305711cc60b080928d03549ca138680800b1cc4002553f8afa1b6c6de539b86f61edc005939aaa5b0fb4512530fa61e3b92a95c27d28912b060468ac0aa5338e43398e3c97e31be45f855279dae3eb41319098a25f0c6c18e8241225d54869218f62a9d34f5c5e95491a9d24f046848990a783342425894909d3b3a745a9483f907e18829d9c25f1e314736a5190ee997714449d94af195e24f0465d8b2aa29347341d54e9da55e2c1a6d4c3fd1b5131d68a48c751d3913ae1f08bdd09d615c2578caf1278142c695788b89d7b47a41434b9d817e1a125ccc8fd21622c9a492cb9d124a251c1f78b98924b0fac1f8892495332a645988b2f033a2b5263ac26518e91ab675e86acaa3303cc8d05517a46228c4501833512b147368e68548a8d316dca3441778db205daa6bc14b0921505e2e585932929198e1ca866299a716343368cd2a5670fb450042b782ae0ada914c4710941440e0c2817d03a12e764a58bd507da2e72079c0ef01e52b5ea0b8ad729ad34ce9148d33087e440a539c6cf0d8619122b4c52f0ad21a1c2cc41c58a424acc10440f1838a03c22bac6ed0c8915c62b88574892f125c20946018c0229caa7dd4fb117d540e01d9502aa2b1bb4963550ba99227faa84c6ed0d41541e2bb8cc880e319e40b68070aa0b12cc25889a6a8c700d4a315503806600dc74054fb94560fc451654e78d96539aa75c42322314cae99589a0959b) (ReplayFast.packedGroup 6 0x37869c6822e90771ad441d4d9fa33e49441434a9995322c9a4ccc8a113460fbc4cc44db9f02448c216911688af40b46f044559b3e136c7ea851d1fa103c622b845501e105760e083e902b93f866d883e89fbb0f0401248fb91f624127e5c5d326e6081a47dc8fb120501960328024800b00140364f6b958e183c5e34aeb87e20fb45754de19256251c255893a8d9b4bbc97184b3096e2f5a0a8d49902a21b3260fc02f00723782566c45324a11b3e5bd892907de2ea20cbd1dd0d9e065a271c4e3183e2b3417d832f09c53c5e5878b75066a268a47dc3eb07e223ea58dc3ef16353c268ba86dd0dce2f626d8c0bd1b613b9e02d83e899bb1afc66e4eb381e61faa741c6bf0aa5228e1f588a28c3f1834659439f873e187a740c9a508d62672674c8fd12620cd4452446188c233a2732d1950d4139460b38f12994b0c6c65283189b3f136c295852122252f7648c8b7507de2d32502ca0517ba367a20ec0cd1d29106e20d841c9b3f3f2c7ea4d7fa4ce434260fd245162528167f78fdd1f9d178e7328e51084a396a20dc41b0bc610ec50245e3883653ac884446188c210bc21890d488c3439c21d90cc832f04a423086bd032d107e9f28d0d0bc5107660f841f221e107488e4ce9a1c243b421a90ce8bc70c6c18c85e32435334e4e784ab138932de1568d9e992b0fc459341978d8a1b2c3f9415182a2065a07ac0f529c92f7621d84231fc12c5e208942922792a3e4d888ab07de26ba513c6c50d961b3c3f94a05884a43ea30ad0b519d1162e5138a01065227ca1d3d1670b050dd6195833715cd072688f92431efa10a47b7408997ba022437a8a050b160dd4148834d18ae51d40e481150b162a3ca4c86410bfa334cabe8cb686eb022450286f506ea2f7c62b437581122814a4c94cb0dea4dbcaac83750c2a19121bac08905265264a65936f0dea55644158bdd140a162c2bd8a8f090e122424084670c823e0c6698547077a32541d392030036366c9c181e3052616ecab7837522da55340668913162e22825eecbdd0112281437a94b518ad2f7650280890dea2f7462bc645184f184c30ac6151f052f765ee8bdf859a08ba5eeca0501121bd4a4c921317ba191424182d70c2a0c7c299856f25952f76909822f0586555418c4b5d867220aa5a1c9b7011a24aa2bbc577062a315c3f54a8f845e2d0c09f4a05a9324f9c04449ef8dde36d434f49e7aafa480a048d499069651d408a957d1b65022604481150121279682e8b6e81235264044920303c202449098193aafa064a048c3d30121062e4f78e828123022408a8089031636cc901812502461b4c0f0921322361e4c09f846727ba4a0c4f2822f0522128c0b1927f098e104c191829305760b249f08073078228144f38deb019a00a404893ff00dd28166138e8113ce27be78494e31dfd279e5ae8bec93cb062c146829109460224ac0818d0b76556caab808924fe26b47fb418b845e0224a4c818b007e55ec90148e1a09a0974875466b96960bd454e41efa7ba4a0a044c0890cd60a440f78d7f11c20a3411785950dde0a4c6ae83e127ba46ec2d489ad094613149418bdd29b64674a338f6b058e078c09f8467151e02344e4c9a107da2662470c5950dde46ec1f08db50da61314a4d8019297519ae04481ef052208bc146866a8e6301442a190ac8cd716ecaab8d7f0b2a1bbc1f08db52ab6128c4d694351fed13ae65a9522892f27949b2419ba292006400d873081130a4ca4c84970b261634ac3829109d6066ca6d919d01124b0c046835992e20bd44d240898112125c14994990b261634ac384eb0522066c1178203051a4674a6d83230b9615ec0f7826d0ed21e941ac8ce3252a1304ac98d5f29fa1b945bb435985760d34ac482c90576432a0cdc4eb0522125c044834d06b20a4ca4c85930b1a561c2e585c903de4b5c1dd83b508fe505c335822f051a0b1c15d95392426126c0cd913d09a20e5469989e711c60334abc466b892e0eec1488089069a0d642e4941708fe0ed496b84eb052652642c9858d2b0e172c0f785bb045e0a3416382bb2a72484c24d819b227a13441ca8d331d66238c81e948c89d7022414882932932125c2c9858d2b0e07bc2dd955b045e0a34163813f08ce13ac48c88e1122e228447c84f5121913ae163813f08ce0b24191829325ae4d2ca9c914d09361342044c2910526526424b85930b1a561c0f785bb216208bc4e4808929b646748e880cd06e902260f784972932164c2c69587052242c4117828d0b96172496b83bb076a119c23f8389011213ac4bd8359282e19ac16087bb135a0c648da866317b919ae4bd83592ab20b4ca1692210cd5022624b83bb08fe119c96b81ef052652642c9858d2b0e0a44858822f13920a342e585c90af616ec78b941706ea033403788b511c627bc38d80890f8a0b0408783f727060f8c5029573162e22c444f889d09622f7a58bd24f11d616e4ab34a0589a240b48769073080212f480d43759c92383458b8e4081133c5ca4c85930b1a561c2dd955905a63e0c910853d140a02240668deb06e9281614985bb11c6437c6f58f37005243f4a9049c99dce542c77385cb0b9216ec96b83bb076a119c23f838909d625ec1ac941713922ffc91082c10cd650b2275c4eb2b1e2814506895313c20acc966860e939325ec91887bb09a22724759466b92f6)) (q (ReplayFast.packedGroup 6 0xe743ac80b7257200442eb915d17ee30445f98ad8816f07a414981450386035c3809275016e125c4bd83c3177d02de9198293018e1cf425186cd0ad602dc2008e61249241ba05bc293018e01a45f682f5016d1cf61498ab515921cfc39e958e8e7f3c2490e80a5186d1cf639e899112ea0bd44e6473d82ea1cf439f873b0fc21da43d08f6b04da33942be8b349593424484d8429211d2ad614980c700d22fb490e80b6956304d41d7822d021e0274a3294aa8fd707ec9dd435b816a026c2a7835b076a03540f487eb007a04d463980e7045e29ce0fe806300490d6e1ae835b1fa11fae0f487bf05163f422c5ca47096e257a2b5c56b0b1612c425a89728b172ac41f58ac88ad72b1c55a84b712e9153e1e880b48a27410c7da825721810f0e1f5858a86374f945c284d084533fac12b90608137026c14780b501aa021c0f482930452496c0af80fb026a043c28982cd0582120c539831b257231cc0b08145077a542c1e14513816a0354147809b090208a492d815f01f652640438293045e085493e81cd25720514a8583c307d24f546c28c308453026c240828b051e02d406a808703d20a4c191815f01f600f408782c7059608bc2b08a7324fa4ae405c81450a9e08a41e1d4972656075c0b7873b0f4249a4672927317a908a60fe834119a6509a0afd4992775026e14780b501aa07a414994a9091604d404d822d059a0b1c160815f0f2636649298d4b1a4a34546a8415f821e0b0416382cd01f6021c0a2807927c2035c96d950b292e4cac8fb856a81af1a9491c8dec813707a4a548135016a00f4149949909160a3c06a80c7045e08540e68c7301ae039c9cf9353009608a4031809b02be0b142628b9325320f0ca8592312aa2170492f43c3842a073428985ff2472145c1e19426898b14d42fc415f8526031c1688615062e531435e86cb0fd61a7c7f0815f2a16345c268909521d22c0c896409b845e07a4a548135016a08540e68c73293203549cf82290096035c0a2803d01ce03ec1478087018e0b2c1e88b930a76026cac18d1709a2499c7008acb1ca9026e0318215039a07a4149834101364654a138fe1098a0c8c34e86d7292e4cac2b5c1d728a2450206cd4990ad502de58a83eb165102d60f480d9016e02d4a47923b29324e7a7a9d0a31a263d4a813d07d222a444481384bd214d4b166e58dcf097a377a959ce0d1c9a38bc25e8e249d5b3ab425e8ecca0df404c86a906f097a423a94ec2651bf54a6694e8acb2532396294ece0522963f4a500c215039a1efc9098c1493e728044ab832713e549d698e94292705153e0fe854f0dda51b2933d15d25323f3a68ac4bd1a293a769698e9ca0ef0204079831320ed06764f88a1113c6284c0ce8a14a3ef4f5ca2c40699c5e423c84d852900d11d663ac91f6a4c347d4037525383c647fca8540a3813a028c8a14d0b8b82342a922d0bf1b590dd69228375134e0cb44be5245a6a22872921d27d050e2e74a305231a1de435c868946b1c9115a636286bb0ad1487e31b933a9fef14347fb521ba4fa08ba4ead4d306660cc44ea512d9cda3fbc99a912ca4334cdc8f651f7a36a145a8dcc2651d4146c693a9413291249d28cfd1b900dd453e0b484be90af4c9442b4abfa8e22afc8a748e58c1a239258ec2571d9121a6523886911952c6e29e83ac82a307840a848fb91f62c741f88b1aa2ef4acc50340c5916e231445c88cb181a232203bc077018945d604689d4a2cf004c00d911ea29b109c84f4b2d965a561a5c8cb912a1e04125f4cbe90455437e9b48af89d071af4741467b8db219ea596cf6d27b520fe59682d68b671c7c9e7440f83fe437a15bc467107d008e01182b682b30564207439f8b660e7a784c4e51e1111e637b8478848b1b7ca8f40bb817609125c2c33d1709452610091b0825b1424096474986e61d22897c6f9258d437e96f94488f9712bc3e550b5a4a64a727b6c20124c1334e2628f6c89b30d4c26c4187830e53221cac3cf072907e60fc93c119a50e5623f9499072a0a240f591fb0ada16642998fd1045e293c11290df25b10e56a4c829707a615b423f8485076a42d42cb8cdd038e44bc116820f230247b412086611b760e541e59219072e1d2a897c47f045e0b5c11092d9026e437e1e0939e8e970abc897459d8b3a167c3a550b5852e53bc65d90b5038e437a85ac701052e0d7411790b504fe0a0431286d505ae0b4418b92b890af291c51d84af12bd138642b84e1265944f69c683b89a9f16dc30ed11f1fb90e5614b83b5045a0e54a08828685570aac30e82f323d2353a88fc3971fc12a3e25a8a2a9447288c45ec8bd118a0fbc5104981864a26024d8ccdd2835228e4d88a8f07e226c44518a8e9153271c25984a5115132de1578cb6a23b18542b793caa21f3f741d644e187e21382884c03322ed437e86f8296a1f746f476b50eb84460a1a870d52b0da9437e299822d24ee506c14350a9a27642a2865d2dd21a142fe2b794212549287e50f88be8aef15dc36a4a1f943e0fbc51650b781860a5a85ac22f2167087c14b50b19db245e474950ad85060a5a82ecd97052d35d63188d74944f1af4513504d844a04bc6bc503d83ba4e2a2b5c56b063d40b64b989bb05ea263a730c5e31cc13fde115822e9fab049c30e940095a7430c85b862f217d2a46548814b02920bd45694fd1876a) (q (ReplayFast.packedGroup 6 0x422c02f8fab27321d5439385b31daa348419c89b1050a40e402f8fab006630ba4d8c05f1f56098c12a908d254a40e22d9d08b0b0f25947a5858702c638b402f8fab006e14849cc91530b661d522c3c58700be004483c908b1f5638b49cc87550ea21ed44148cd920fe01041ee83db0b12423484390390cf21d8a4b2c0110ebf0454aa045d7802255da2c3c05f05aa00f40c4801100fa02a22b7c0751af640e2296c051184a4f0a18cc011052d0546066880327fe54ea02fd08b1c5a0544846805f1daa08b480181118052146c066852c80bf08b4801805f02a2031c846908b1a1638b202fc05f02223d2a02fc115286240e402f8151211a38b408887d320f2096c83c822d2116400c62f907f07b6175c84386790b0d04460a8811080bf054402f8f4b02234234716802b045a422c801854300a201b48fa940c80bf00fc0fd8d21063205e40c08111013e009402f83d101110c661488151211a0b1c83c92172072096c0ae803f24f60c640a8908d058e41e412d856f07b6175c843867912ca0c9c506456f82a2423483c825b0ace16ec83f85252116160c41687b519b238b20a8c1511daa15bc716822d2006317c845456f87ba41fa1a1c43d00564e6c70f415182a240e41a1825920f21f4c71680cd211601bc38d87210e4a1edc0e7908707b2336483f43438ade00441168e2d2116400c62f907f13621f4c1a1829704de4f0c3af871f019a35c21a1c34502ba0f641a149b18a6615bc716908b045a400c62f907f0022083c0a8907905a60f6484389b102da05740888d97052e4c442b78abd8a664fb22b7c56f0a6607ec116955e8adf0a442b786f518ad15be149906d116a03347164553819a22d21a1c169210d054604281510a6650642a98dad06860d040ae907902da0f4c8434553851a4c220a8c56f02a241e46be8533010a4c24a0c828d27c636b20a8ce2d0ade021c299906d03f60c8c116908b1f4e2af4039801901022d1492292a5217e0a4c04482910b96172469b8cc507b219143628553019a46745e683af02a12d1611690031c5a00a413793c31a821d7c83f83d90e4e421c0b68418957b08b4801908b1c5a4c241378d41079e41fa4fec51b0ab64a4c8b749658af619e435289fc829f1bbc2e6410d821a053a4b1c6bd1889258681f91452155257e110829692bb0a5c4adc27f045d25660fd8297045a3af234ec4830d3903260d480c902e5255e8bc910482c30ce40b04955957a18dc3198ff292a70ba41154951882a106a4a7cd171f29046608c80488c034c3c5e08f1083fb08540e681fd0c01226693582688e471c8c47c415d82ba257c44c896125ae255244cc95902ba257c008889912aa4b444a981db02ba257c0858963002222641f7895512ae4a5c968951312ca254c4ad85f10c1611ac65982f51b26253a0aec011113213940ae83f112c121f630b84810c95123e10f951082bb0a4c4af848f12aa4edc5a2815c8c8b191461385cc891f2554008887d091e258496b93b690fb16b44b0848f995e21f44af415d92be0574247896110fb0fc4008889882bb0ef44ae83bf10fa0e141e683d1079e256430e801b17360ebc1f480b9262e05749c3889907e2258469a8d5d2376258c4b286fd0caa254c6d78c0d06464d544a84b9b92b2004444c83f112c234d44b1846f1735123e4af829312aa4edc1dd8959091e12941de895c891f2554244896308fe256c4af895908ce16b4149889903ba531c40287f11aba25941de895d0caa123a5a2c3bd12ba12944ac4b41a5fe438211fc567047d2cfe4d693f8960739e474482571ce92b3ea819462959331ec6724ab5887a45e2558cf9908ce0de254fc02d272927ce0ff9143049e093405f8c1293ab08b40444997922e02344d24995a71a3b9c115497f943222ec3f5c3f1142d001601580048eb30d4c1a78a948e7f2d5439ecb4107de2432361d48521dd1a7e35e8bc48bc749842af45d787ba0f6c352458b961a0cc44d040d9a9de36b406c456b93aa2cfc19b899487530ea423b83ac8a9f26945888b690f9a2dda114c229225114b62e08d5689e7007c156941889a74fbc504432593e6134c4bf83251319134e1958331159d10069bb8a0c87870dcc64e415f8a860872008c011022a057a0f4c6bf0d8e1a7a051c6af0c75004600881e90282523ca4c80a282871f1c20240f58a920eaa06ac0511c5d02d62b38b44813b306451e409b8b1612cc25889648023004414589ac80d313141684011816a0f5c147815f026a02d40088487090a11ec06a81e90526031c2a792972a16050c11682cd058e043c16082ed013a52ac025809b09824fcc034925f073a03d42e090d128a6392207ad027132e134c877409b826a0bb4243848509e6329404d86c3257203d4034839d1afe178ca2d906e873b2c1c54f82f516ad050e008815f0a9e4a5c1498487090a52641478135016a00f423d80d508ce07a40638b93045e085493e81cd01ce31cc012804b28be4a640e1814324be15f41adcb7716260bd455441c39422278c4ff8a1b12aa13d450e415f82be02d20a1ccfb229640ea06bc52d028502de7e7825720a9026e84a9073203643b425e90e8802302d41eb828f002101a6564806880230d6c06380b501aa026c233848908fe1fac5588211045a0a2c16082c7021e0ed41c482cd026a03ec10181fb010e0274a55804b1af2) (ReplayFast.packedGroup 6 0x15e94b8113002218044528931125a21cc469891b0b460f8c059873d25a2369447e8ce9094613040eb8ce512521e9c3cf84d70f9a4a7c3a0876d0afa320413a82770062037402b84b88c03042c94b811300ba39449688da50946130436b89bb1372263c4b589bd136a168c32a86011b2625ca36bcb1524c61af436b810b00ba075454b8b2b176e29fc5dc8bad07de2bb4939836915e20bd4a4e8aba95db2e0ca898ba5029602ac0ea87a7036604846c98aba952f075458a92630d761af436b810b00ba2a5c5d48b2514ee2eac1f78ce50156168c5bd87a30f3e544c3c3876d174247043058231269e2bb4a4e8ab305ea04841718711053250aa54bcb1524c61b5c0a58a9714f62ca40558335190e135c07d811b24452c561a7835514c52a5e1f7865503aa498c35e86d70216017454b8a7d14e2298ca89833519ca4a7c53a879f0b7a35ca54bc6550296075405585a31caa2bc419a949d162a2a5ca8984d9164539b63d3879d24f139562d180ab0caa052c0ea848503da395439c879f02e2339407d8b152a264b3c59184d9152d39563f892789ca34a5c089801116b2266c5aa873d077a38b65a8953f1421246e94b8011123624c41de89290caa38b44939513121938b6008892d11a6168c1aa92971262042c49786d90226229402e860b10261e7c48692d11717339447e40a3814619f24aac95517163eca5ddcbbb14e5316631880c6984f31641e78c2698b300449ae4c2798b227546134b4f8a3e2d3a70fc5db26b1380622993c69be718c49d2425b84b609947644ded88da531a6ccc37f0f5e1c243d988310bee13fc8f54d83879a39b26bfc8290e1245fa25fc4e7097d35966b2816b02d23bba6b2ce5121d1345657590de86130c246c1843f084e4462653c1d7194d32de31092e1056e10f489147bba3da26b43dd930c862350dc1884b459b924a7470246a98b4609da051c6a9014504b6288812c90671a6468a46d3a93220ca010c02116890a16369828498f735947ea401d803a35fa28ac51518f50436091810c959f0ddc56740bb8b6202ea0e6d499042a073437794d886bb077c008903c85570d74a8c420184020aaa5f7c51b17dd1d2e1008cb6874f52643a543578a4a0e9a188c357062104b628a812c9aff004c88f4d7d8a563f2a6a8c6d32ae931ee2868c7a99435264ac5407184ca01c21b8c5ad249611fc1c992e506e24e746508f8327b919fe319867e9a97195448846b986a61b6430686b89a5b01fc1264d258dc21b6c5bb4d219a921aaa68ad371240a177413e90be97231bb45c8951497371b6c5cd4161868a0582547cbfd070d026e0ae809b151e28c2371cd150dc61b945864d1596de1bac5884d0b961a0fc45874ca584ae3d0a184cd8309b5031e0638f73061237cc1168f8d18be3cf2184c0c71ee62b2c79840c79be6031c1e78f8e818f3e3428d83d11d1600a406380cd0b82355409f8d571eee3cf41d783091949275e4eb91f519fd330695d916e818f031c7c68df313aa3cc46db8f72818f031caaa8f468d4f0b6c35340c7818e3e3c2b38df30b76330411695611e61330679e8df300a233041e88e8a9983031c7c781511be51f4e0f08a00818f031c1eb8e8a818f031c79885331f1a37cc0148087052652642dd85c90b9603346608f3d00a2150c03591cf0e2e1c847b9877d104608742af829105b2189c7ac919d116a0b6c09f92130fa60f641d78f6703224adc5e64cc1994a031e0638cc0861317041318a18818f3e3468580870406095412f8f471ece09e47c68309018e37ca685c5211ada1d543da8b4f079e3dca669c5210b8203a4261423f8ec208fa660cf3d0406314a652c22d1e61327606690fc98f7186c6604c738caa129c91e454f932e153a633d15f1eda481a62bc19902b9311693e8b9d29fe490a61bcc5f202d04be09782ec985f30bc85490c2985f30bc8578429214530be89d8425213d1b4e3698c2780224d6a369c1cd042a1b4c1ee808889f713fc27d928c984b089cac3410980720422611d49926612fde13c822e97eb0454a4c81e117ee2fd4abe9320982703348cf4c11845e124c0444c0580222d225fbc11522352fce249822e97c3440488a842d1ee122fe00888be81ab03548024bc5a196423a5e0cbc104c609847554bc1a03e097c75b4bbf8b823eda419d13523dd18b602e857d0dc2168c1968657106618b46964b9b8b4615f40d748338cae1b849a7883310aa171c318867c968b145c8f480ba8aeb1a6c2ba49b18ba23012300c6e9069e0bd4306934d1ab105de5898b0b02ee262a2ebd27d0b674c5c4ca4587803e00541208d96847314d411c456f984636422aec16702b9154e2958be0818f4e643a687550e3e00b43bc805f18a6031c29e84ff00da002c02582a3054a0b6417d822b254a3ff412a8eb8818f4e6461a87550e3e01bc9cc874d0e0a1d5438f8521005a1d3c38487f7019a08bc3008f05159626fc77f83af24f9017e02f8fab2116031c8018c671c59031e84580c704f240e4137805f1f561484716906d05120a2c10f85871daa15bc12a8d6d0e9a1d3c3b08709047a13f42ae86270aa50a1609b85d6818f38b4845805f1f564e643aa871f20da0b442d98285018e01ba142c285052d16ce845805f1f564e643a787090eaa1ed42d98ed50a4216eca9e9085019a53748418b4f137e49f41d7907e850b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c36a4bd19fda10f479746078bfe181c618469d86964832310c66117a1101e376869c856f0adc3108cb7080e3e025edc011118929fe8b6829329c129f653e8b71134212dc5a94a7daa0a529c5ac46458dea191253dc0e3084e4d5a53cc3af25451b0628f843d02d61b0253bc52f0d1e163c2a4851694eb506c4da8c6294e3062414247998a523662188c24b06221e642858511024e4fda533cf5119e91e4e1d583e70f25298e6da918486771224324419582a60cec0ca4a55a62e0a5a4eec0cd031525ae500808891a707543e5437186e2299a253d22f045d0dc600888d3094e29ec1b8810b07e229e2253c3710dea129c9f485cc894f0dc424494990b1a46da1b8cbff17b62ffc1b88a7925ae299a1b8ca6717fe277453e801111a652641f68a710b5a0dc46ae8a7514fe11b499792af12d6128c253811528ea29dcabe8c0e93bb2ffc5338a7d0022234c6038a6305ea295496b905314f225ac1f68a710b5a0dc44ee8d5d14ea0cc453f846d191d301e1488bff8632299c9688a7b14f200441f888d297b70a445314bb98b822fba5d8c20304cd26061af89f5066226025d6cbc11d192e065c08bb0975745dc45c4ba58f761ab2400c5271001136e14082968613136c1848f7b018d2e86581825d04c63c7a5c5c2c7045d2e0e14b8b7b8b6a43aa5a0c15d03ae075445c44db8612136c06384251ef12cae9cc802d27450ae661382b880ff309c03f4b25984e2d0207acc2701e92c8e6139076962f309c58b40f1984e03c258acc271d65066e613819a82ff309c0bf4af1984e5562576cc2728591e36613878c81e7309c0794add984e4e4a2b4cc270ad12aee61391028ae3309c2b847f3984e1fca559cc2729292a5e613949a9463309c95c49f3984e4dea4decc27241d26ee6138c5a89bb309c26e4093984e024a2a4cc270a9126d66138cc89367309c5ed49ab984e26aa3cccc270f3126a66138caa8bbf309c2ef498f984e30f24bdcc27185525ce6138c148f27309c3c94927984e2ffa073cc2701cd1b5661386d483a3309c0e84605984e4c7a2f9c14b185915de37d84c1252915ce4868a11011a266a207cc2702f24a140c08092849b0bd44b841ff802201ec8ed81fe83f307e46808d090be62eb20ffc01100f60934a1881ff18d2249a126c1ff18d2301c03d80a713e60cfc6a282ad0c1214dc16741ff984e01ec0ff8605049a0784abe8bf5022a103c09e9507049d09361138011242e50c409f86430c82309c12685732889093661386050bfa01ec0ff824d1d7e47a408285771b1e0b3a493cbf70499246e163836e880f10f42034873943202344d14861921a2d5456e8b51029a299a113c127249a089c0f5882b0e7b0af409c42278c3249344398227058633e2113c861044e1cf4926887310c2246c16b86f529324c0c30292351eda173248dc61910e649341628cf890e721843eac011216510064bd84008e7b493415f861910c2004467c90b288030574651840086cb10c41b246d78bfe181c28b44d783da1efa21ac3f1176109de21a8437018d096e98b89ac84733d8c36b8f231bd24e6436b82771eca3c8c1068e7f0e7a3d842e0852704b63d6c3a8874f10521c2460b940d1eba13f42c084d70ce60ebc11c80c6841b334c958820c8e7b096c1e68f5a8daf3d8c13b8f6504b63d6c6f486d70e7a0ebc7ae8053182e208438f83d10fce39fa39ec2771eca170412d8f5b1e9a37a428d8f5f2a7a208438f806f019a0f4473f46d784b6124c7ad46018ce6246212dc25b1bd1135e7af82771eca3d342e0953c88a3095c8b244078876031a1b4c7550f6a203a13bcde904ee39fc1ee8f5b04b73d8c12d822d18be3cd213bc2771e463d8c1168f3500a23d3401480cd00d61c5c390877d10464ee46ba82db018e0b0c7a442e398ce4e3213bc3cf1ec636dc7ad425b9bd236dc791425984b2096c7e4826321e5096e12f82651fe909667528f1d04c23bca06ec25b20d2096478e40c9984e34b202bc011252e07b40858057254e128c26080c901ba0b8c5958bb912622eb4372827685c7015c14681ed00ae4a9c26092d716a2037406481ed00ae4a9c251837908f64b5c37d810b252e044c008951705c6101c36f8368880f015c96b80c9160d0da60a58c7914210b8e32a8b1500ba24bc49388fd0db2182c0eb8ce525421e7c2bd93071025037602b92d70226266a064c29100af044c02b92d11336214426080dd252e2d647168b5480af037402b810b252e044c06489bb1372263c4de86d907de076c4cd89a91b4a498c04a83bd09461af44d989b50c160b8c1b4809920590b8e4de8655131e0d3c02e879f102616f4a8b92a08193037494b80c916562edc37483ef16b22e0c6d283bd09462eb413bc14b18f228c2064c0c904ee3394594427781ba032467282772a7e280a13bc0c901ba09dc1f784d7077a339459240c981ba075402b9499021607b402e87a30f4e1e7c3f087870e8202cc13b83ef09ae4c5c1de85b707122d445928bab07823694242809522ce0d3c19a84a31742032430594cd259e2acc17a812105c61c4422885d5080e03940a487d489af00445bd873d0982369213bcba9098236945aa40dda52e044c00888a5126209dc49484af25a202cc06e44af8022243206ec011126203744524277802224b426083bd1b4a1cf206ec011171502ce257814b1cd9) (ReplayFast.packedGroup 6 0x1f3a124c5bb045a1e144ea8291051a2fe4348803103ca36dc6518d990a46379c6d882bb049240347058fff019a16446aa8b4f0cee401a124c5bb045a1e14148828d17f21a4401881e51b6e328c6cc85231bce36c415d86b705f60d340b18de904ba09244d6940484930144066811100d6411438d82490e4a3fa235bc0310d6e38ec8358051019a03842e9941c9b33366480846b78c0a508c71180e10ba61adc1524de993aa1e14148822d051a2fe40f28db70b761a440188ca302c604fc33b8691006237a48068e0b2022401c28e80cd1aa937a634880311bd236666cc8e3e9bd3148c25d89ad208a181470a4de78d2235b419181671b9b09946e4cdb302b9328e8648ca3201d36de6da8d6d05920b0c6348d371b6236cc2004db1a00a425c7178111213136668648111218d1e166b6828d1dc63664770851b045a3aa44ea85bb2846207441485810b0626b41e689890f0a0b247724d998ace26b475d4bf993aa52640a794c3079a2fe26c9c467027d35b6ab6809f007e0a4c3af8d4fa93255fa184c41b27b20c2267cceff1d5a3bea0a0c14129450be604382f888a3149c228425f84be35b2098c1311fbd31fe09281388c3714746f9412d8c3604b256dc01518fd2b3e5678ada97431ba45d046d180761b42591c1c11645007600d801c8a2b142428a4c9d858e0b2406346658646494a302c02919390e9e33283a681e303c4302427784ee3a12591c1b516450aa61548d4e85db0a9c176430d869a0c3416a4c2999f2245a211cc291f0a3dbc2118f7c985353dc21e8c28977f2efc7dc4d8f931e060a6c0d287190210b469f444d887e10940b781a7089935ce2f8853e9aaf468c6724d2d866202341354d1383d652a267fc47707b130c603d944c968b30c45a2826304be392a63fc01f00f6365a62bcb4f086e1a4261ed14124e22e825ddd14124e253a25adcf1504aa418a5acc4b71f112d467e68b5b1ee210e488a4b338a2e33ac6fe80291d2d206e6d8881b00492b6ea818e9700623c9255cc5411a5d266e3b687950e8d1f365ac8b0713361f345a849d783b614fa40dc08303a11fa69038bbb274d1e1677186731dbd16164bf8095144507f6376927d187a07f4a9a45538dca1b84504453f8dbe161463f42f981f6128c0b48c56830306e4a994179a932485c03d817903024524012929b04f6039a173ceef0a3a3b5c2f591bd0fd23a5416882991ba6154c0168c35267e2ccc3aa87530e9e0be429f804f0e3e1e3c384806f05ee54f40ed82e70f0a49c23f4c81b1ba608e476b8eef0a3a00ac3f4481b9dae0b047658dd3000e206a4b9c7790efa0b6c55c800b02bd1fa64eb881a8f2347340a093b31fe1050613091b880d307aca4c8069028201f49984141802a2b6a034c069022a1fa2034cd13169e33fc0f5836f0d7655148e38d6700220a2409f924123a605048c7812500d20b34160822d21ce41c487184bd203101a67fb8fc10f220c7c15c8acb00d243323c8d217045e25cca7787909a2707ac8cb91c710563e6267fd545238e359c0088cff2a8a471c684c01112fd33fe67f91e307e2268419b8b7099ff2dd419b89a28f2331d44bf478b8c6e4a3a003c63305b60bdc3c587910ef21c7c0038cfe9a0b18c494749f584c633b24c0c98113e9295634c8d6714a934065ce944a99f34c545b942e985d22fa267ac8a314460cc447d4ce9899a122a1cac0110729334e1ae8d07132133262438648969f2d3c71b4cab82162d225a7d0b9195642ec5a79009045a3ecc1068edd1af60f446829548996f0f3c1dd4cab87ae2d3c804822d1f6614846558d7b208132ae2058edc969f014465583d71dba00a4066806b0e421edc5a783cf214132ae2a190bb281a04444108edd0f6a0f4466c90a0983f3d4c689914c807300ec60f4037807200dc6c04ba18dca1b7c5ec4b0397422c0c79782551e89328e8628c9d1c792b461318246930326045684a398ad21a3c4c78a768ad715ac51c4c8fa9de32ec0c143d987760f64a9b4c87866a0572633cf411e56095c7c34c63857a04fa612c71717cf1df43bc8be7260127ce0468267237e1daa25dc4bb22c920d63bb88168d231a4473e883507a23d3a348cde71eaa1a447ab8835079e3d3a348c0cd00521704106851b1e42355c34848359bce3d5428f89f3106a39f40668c24906b20d41eb8f56984b08b49fe8f32906b20d42e08f54906b20d44f9cacb1e4120d66f38f55005e2bcc348c22d1e651a2623f924683f75264282850b184907960fd93e6832b07940ca4517806a00bc01d8dc8848f03342938d6d227e1d5400493b482b710040ad87c70a2e091c95644998daa12648e542258d121a4436a412f844a04ba3a3c1490466373235ad2d50e8d18ee5d68f9304ca3e421c5c4a723a647844f940a38db60e2c42580a30c76217435a940287171b6c41a885b07150c7635d836d0639140629186730ab2207c40e88311052160428085f492d70a344b54c5b97d208ba03bc05b00ed30f6362861701e930c66ee8dc904c2374a616d4991fb91b4601686d098570784a544c27a52a122a4e4c9c9114130560089312980f004c00c8c22817302e452a46b9a93247a202ec05d0d712ffe02e91c8902b017440a486780ba4d3a3a3c05d0e8d06ce02e81b28e230174388474580ba1d1240bc05d10cd204e02e88168d270174409468b8d26)) (q (ReplayFast.packedGroup 6 0x28b409e8a35032a306c4fc81551a2228f222fc3450b4a05721fac66325f10e2e37c81eb05120e2a09ec13d19c6290a09ec13d145a0fd40ae84b30c6a19d4504845f149211bc2c28f3913d650f44fc445f8902117a33acce1027918d6259813d0c46185c4f58a490b0a3384504458585ea18d21fac01109ca04f42c28c14827b28b4525813d02ba19d41fa8a4908de1a9a1fac4e5025200441fa8a228d4f11fc15988110f5233948cc8a088ceb0044272897e827b078408a801109ca04a409e847f12fd12962528645877a28f22d2c8851106169419c89f88c6b4abc31a8a3508d228b231ad2af0c6a29242378a2c8c6b139430b8a1900224b9451146058dda180ca9a45f586d60a5a2c8c3cf076907c62998adc82cf21441ea8166833b189456e4167a356121424985f508f616440f886ff238e0a4442882890592130458b87bf045a128c24381130022119c19183d31aa60ce415d819d10c237ac0e4870b03163cdc4cb8c5f0c62059c81345f58b2207c463f81f10b2204e409183c12955164616391c68abb543c325455b943a284c50d8a11183228522acc1490d6902ce0598ce480830104618927b064106fe00881b5037e35449094501a9325612177c11505de13e6a4c89e6897b180c5314421899e0fde08a8c9085df045464881132b020cfc08a81e109460bbc6048227098e364c54c42efab02128c089834b16720cfc56a8657164e0c8c08a8b371482217c3ce84c716622164597812924050b9ea4c91c50b5a3f84087911a85371584322411d8536047464f42498bba0ae20f2cfa116b6095c1318ec283970044511416799f2097482d414392322dc41f88b748203146c28140c7a64e2e245a7406b9de60b9c775405f97d647d49e6400f9ada16ec148822d13aa0a345fc8249001e01ac06382c705920aec96281cb0a36017c1778631097a39dc015859123f23ac433b8eae818f01ac1088d6d0b7607940638ddd1b96374c28d94231032207c3bc883102ce377c080814282cf0b0c9b58dcf0d92375a0a1cdc70a36374c1698ddf0c6219d4687856b0bea375c0cc85cf01ee31f2063c1670396146c0a184210a361cc401580c707ee08e2210ceb91d560fde3188db30ad5050e10882c305de1a9c7558db30802484c0a142ef9d4e39ec015873083973a2475b802b00a201b439887170a3a1df478e815f058634f20b3c2cd05823b3c28d805f02023aac25e8eca80bf3ae4353805e820318c408a856a80d735b42dd8f191bb63ad4028806b1dde4f746da81011da20bbc16d8167059a3c6c33a89ed15360cc408a897882cf1404777410185820b0c7438f1b005619d4036871b105213e44d6940880d7014416382bb1d0e3b4401582db01c22f9c9d0406784ca1572007c24917f20844107828d13aa08b41488d6d052616ec9ee8db52aca0404007806702ce00a402880cd0222181403587170e361c843be87c510464ee49e1855f05b20b6c17a8635116a467448492d711c6239c25883f70b4e06bc47581cb059a07be160805e8397484c6d98403179a43ca0b3c0671ada16ec0e581ef0ab615647398df105864dac01881671c56398c16d85d518da46cc72f842114f239aa2accd6d0ab1156e11c8e4d00620b0c9b58e251c8a0b6c63687031c861e0453c87351866391a2acc2650a020b0c06382f91b05140616992131b66100c20041ef859a0b047268e7305de017c13282db13da278408a8c868397150c318851d0ab2206440e89731052072c1608e250f9e38aa0e5c51d0ab22074414881f106217ac16981ef1362072c7318e4b0bce03dc2b58c7d0331072e28e8559103a20a43e781cb135a385a0f7cdf10f9e08e2033c5430b760b1c16482bb00ce07bc64e8de50c62147414fc97310dd07be2dd81ef00be39cc07082db0a36508c02f8819103a1de4414829f03960bec8f68e2083df150c2dd86310a3a156440c89731c5614041e68e2680cf00a402880cd0c0a031c02f81ef00d5003e148822d13aa0a345fc8249020255949ee829300ce39bc066800f21de0b1c15d8f8b211235c40f7c0e105b63092007c00f1f160b0417788b5022a2f32007c02902ce35c438e871b0e661c940074067852208b44ea828d17f2092408093dd1ada019c0f78e4904ca156c9158dc88ab70b341608e7105de1fec71441ef858e0b2415d8def1ce238a401880e10ba6455c16d8e6905461dec3ad8c4f0cee3972033c9d5052208b4146824902025594149802900a203340f788b504ba019c38b877d0ab60b1c15d813f0cee1adc62782db135a40da35bcf752102178e07082db17cd156e13289ad0d8504069ee8101250640cc70780cd2aca0a4c45a825d135a3fea080d56527ba178c080851b041e16ec2ad8e13005203346aa902b052616ec941806f233a1c841d788232a7a40c22adcd6d05920b0c16682ef0ab603347068de31b99156e14988b504ca3834037851b0b7600a40668d550e361c8441488230ab613f42c1813f04ca29e480a4101a06a384416482c3059a00a4066901f20023cec0b380e10201178e2dd86310d6e384406685e28d6f18c42dd855f1042207438f882903961f5c4d68e0884932fe411682930b761e1412482cd171636c46cc86b7201e382c65190109b33431c8628e3b1947099433a80cd11951ade35b90c9022238fa35bc51d0c0a508c71e881d1052) (ReplayFast.packedGroup 6 0x4c00a8017008a011c926813f2236484c29584810326486c1f4452b89020f3435f86c70ac203d49e384a119061b1c35f931718b51416079924d070e124c95185050c9212042b080111956175c1174193802232aa079c19301e60b1419d419381e6011416080eb002252642fc8bfd1b0a1204655921b1fc1050e0a189a115922b82079c3cd293204e4909819322361efc1e6813f0902488490985e501e6196c24484931872004490d82d719560f041f483cf07a21b2c35f8b250f0903ce079865b079a30e4a4c81f914ce14aa2f2c4a1266e179415c478583ca25fa32dc13f090212242498011293214d42ee911b1956486c97c452baa1a1efc32d44a58a5612923c0c14903651dfe30688128ef708c413545538dd2154c505428f80224b9a0a2c28f028903960728c548ebb0454142468584fe08aa338ca370f46212c65444ef8a36456a276c087019a33ba0c0c4ed030213ba303c30f0c6e1e422fbc5690a5e29d22ecc521186a13fc2fb45afa932181c51c8a548a23004461444f980223342267c5790d09133630484958a2217642ee8d36884337fc7358e1b1bb10ece0ed81df11890ec660f8690806f00dc792438ba99a446a1b3c0530e0d0ade4a8841b01da0ada181c34127e90b9e5a994990ce212242d7801d07825334447417f84620c0a0a2c10b028a0e2c5a94145825a0fc41c5890c825b0514085812c828b05145db812d0c0604b419d8b54825b04b402b8145828a26e404e8337002224b41d9842116521cec3d08d5e825b2edc0968b54828b044c5d7814507622eda0a2c14502fe28b42638ba909460ecc0f0811516520d9c3d3879d092a4c84577417f8226051400894992afa05fc1d990b709c1051608a84f9192104b690a8baf076226e42668bb5002248542708baf07662ca40a287a7101a04b48114145876226e41d98b29242a2ebc3758011125a4644173814518f202721d8c4cf07610ece1d989b90eb704541a284f92b010ece02b8baf07661336254875b17510ece04e84cd00ae2ebc1d98420899b0cdc6708bb6884300444968baf09c22b041de8ba887671cec40387390fe2004449681d509ca13845aa838b176a531c6f6846717460e4c1d9842107f6535c5d4438b8912089c1c5442180220ef427043b1a9323054210957d241a13340088abb01861382096c3bf07825264233846d174604a41c9812d07611d6e008892d077a0fb45bf473393361e7a0a2c14502924bf4577471d9b0a1ae216ecce50f3e075c1a78ac902920b74388470b9a7634ca37ec5431a5d0f6624283d88d9327fc50e929f14291b0e4c589a7253e267a310c5730f9912f68b48aa286931bb462441fd8692133430186ed097a2d242678621052e54442db9317044608840fe44bd899e165425e46718216138209dc115027516f62de8671102d1ad6049879281bb1ad406e8ef28d6f1bf48dd455d8df2157235ac0dd0f71186690392830d7a18646134645822a485a1cec2e700ae2fb2173c645156e0a34272801111c60fb41ce86a7045e3f449c6838505ce2e045558b988d4f27541e7800e8ceb03ec09f464580ae004447183f117d9156e58883351349110e0a48bfa86eb042c22187c106e9110e0858011088624645898b77134e1b94246c14b095a31e450e44438ab6042c00884ab0886515c7408335091a243c5b085f113ad12366ab8cf288871954221898b134a26743058cb5030e2902221c011091a33cc22187f91622245c3d486df066a53f22adc47b1b161af4394444399e61fd43f08c970fe221543ed83fd0be2306469f84430646138c54a80fb054e224a246cb0916c2075c19a8d7286eb2f8c2ad83751b422b7a1bac375029636844be437587fa195492c87f110aa0dd44d286d90be21234a9143759b422b941ba8c188ab73684573448d891a471c148832314822dcc4d2857d0ab518d65af8b6718322dca2d2c4b7127d16168b982d68ac736fc1318b1c89a71be4a9a44a58a4e533a248c2812719117e8bc8df8854352e4200412d870a04b45de41a5a93239920cac019283231120aac47f244101b649585631149001677080051d0e0b3416082c71e363b4477781951e1a19dc780822d1d6a0b6c627875d0efe0a843dd8ec4800b3b8407d80051da201b4786819502aa3c6a036cddb000a3b440d282c91e36124c1d7806d00a63c02036c02b01c201b438e8733020e10fc14ac3cd1e2506960028ed101f6011c1698a791bb63c04015864d0e3a1ccc66783cd1ac900161e682bb05863c6c6ed822d1d6a01447898d65087e00120aace8701c208b46ed8eb500a20b6c5f3871702a90656233813f05823b44770822d1bb6001c75a4155859a369c743413da336322a04eca19032a292c0aa8a4302162924089815d145a04f451a92d11b4a134c260809c832b055494b8a4282ab28b400888c7027a28d40ee8469032a292c999880510221fc43d481a502ba12444fc82951a8e28f450484c708be0552248c1a517ea05720d2c01109ca0694511419580221394511819502ba06963228a2d096604f451a846902961244524822713d6048464b81a50fba20149164491829604f451a83fd0966191c40287f10921065600884e5144625fc09e8a35145a11a446381dd03c212941de8c15099e28f498b80c307fa0e244d491af222e12245244155905629240898a43022a))) (q (q (ReplayFast.packedGroup 6 0xb7c19382dd0dc609340938133019e0a4c050956327ba2c445848b0d0b5a003c941846d029e35eca3a84ed077a542c4c5932916150c9e14980a111f10b7612680cf2a8e0e9405082dd16210b7e05089fe8267093409980cf0526338c37180a1162223e458691610b5a053c589947513160b7ca8583bd16164ca431988d285bf0a4c16f42dd86f211ec5848b070226262c0f6857725922c2c5898375065e3062138d4990b5a0f041f480c107150286126812700220b740508b4904e252749a482a705da1b14365927d043e0fa44d6943884e30b7400880a1185209343718271064e23b41ac8919181a24321acc011122a024445088490f4e2034323890c864f0fc457183591a8e53f45ba83270122268a1acc3f10f4e20341ac8b75181a04b21acc3f103be04b4436864709461a744d1427180221b8c5b68ae112262d244bf951d0f3e1db4979848f14d10286126812700220b7437180cf051a4f74941928b042a0a64a3a8359296212ac050891315c2268450b8a69091a53f2050d4b124d21e7c3ca827111da233c45080a1117509c6a5880cf07da09c40ae8a0f13e22b242d6814f143909c693487a110821e7c3b687a7101a09c44b4864706e109c6067885301561ac42cd8271029e08cc573897d096a19fc15944aba9622dbc5728917143629b44d29269091b02ac3994359849a033c9ee949c85bb004494b835905ba245a1acc24d252e044ca85805706b21b9408982f3134e0d6c2468b6a86b700442bb83bd17b90bce02b811303da004417984a3096e12ac953899f077a2662179c0570be21b940ed91410f4221043cf876d0f46212c0898d89148214fc34186af0d6215ec17986bd0c464a5439484c108ce18e42e0899f27ba18d2179c12701320bcc10a8853293a29621acc11300222464450833519ca12dc2f881d70f4214fc42089111b12130447692950d7a527216ec1db02262ddc2ad89a50dbe45043d387a10e821e744208057096e0b746c08b6885bb00442bb83bd26350936008919d049a0b741ac929713c90d661f883ed296619ac0678d4285bb09341ad856106b20b7425b839c85bb0d6c008919d049a13d42e480ab0b2627942b0835900ae0b742e594b3019e15dc1bc8db50df6551c233847b29b625ec2a783750f9d172e126856106b200448ce84f50b9202ac67287a110821e7c3b687a70e5a0cd436f81db0d52536c046857d1a322194a96948285bb33943d0884105ba362455345c994a629b22c9c24d0ac20d6467287a70e820cd4008919d096a487423394db011a19d40ba4561849a00448ce8113022a07844f2850107ee56041f884a3064652cc90e846726862ac227ac24d0022467414694b30ac2044c27a4561849a0a34a598011233a076c1f883ef13ca015c2b082f50be225c454e8335096e0ef429f8aa08ac34c6c4d283bd01662da2126c24d14c215841468b0e85bf4b0c4ff424d849a164c08a84c70a02303a126c561161e004412686ef05be27942cac0cf2376458216fd297049b262c008919d0362158458780cf16222a54306875906b61b641268b0d2a8e2c142d382df0aee2c2a126c24d161600441de9160849b262c1ad8011233a2c4436c81b129b6542c12687cb0c664ca22c9cb0b0022467458882ef03ba164c1ad86550a02560419194870739164e2b08b0f019e16361a585e08ac31584177801107e246722b0c56113fd0b7e32a814b05bd15864c58011233a15841ad83ef2a7e2c141de8b0a8ac300448ce929709eb0fc44f242df8156205c5ff877705be214a126d2c3011a093222ec59108ba0a6c34c858f002252643438d67052e2e442c7869929321a5c3478c27144e1a1c3f9829b252e359ca6290ad09b60a5c13e85db12b208ba278c01f1a4111761dc829b0d2e1f44602829b05c7004452a429b8ac2033e27882930536033c1718b4f293216348db930509ea12f42c985cb0b921e4a171c593019e526414d858d236e172c2e482e308ba3e6227ac29305ea0a44ab144f185c617241f480cf24810a6e2e58729019f0f5c06741fb9226242c27888ce819f033c1e983f6819f033c37d83d3252906c60ea81db1315064e6a58918819f0f4c2e483cf0b2a0a4ca4c857b0522542c0fd86270dea0a6c4da85eb1b1e2754327853d166606c41de8d170326033c7898d2f1df106c64e495692ac6341c0d841fb879e119c27a81fb26063e0a27ac595052615ec27a8d17032627540678ef915963a7a067d50b019e1b0c04686c889eb1654a8582930af60ef44e484bd22da55a4ab193051a0e339430684f505ea32cc3d0932f0bd61d9c4898d2d011a08c487d849b21611f3e5b58b0b133e13d455047cd93ba37aa14fc543053d1ee6089811518551bc66c382050de200cc77d479383f62cb23c2c063288d196e23f92508bcb083c63842e38ac20b8c93e808905c649f45f942e39822164c1714561879e275414685cb0b9216342c9949901120ed47e8855116590b8e2a885c90b960a34171452b858e04fa282c9bf24a109566e88e1504aa37e2240c2d1098a0b3a173c01105cd03ce009813701e613143244193914223e448c80b3122103ce00981b9293203cc29a85fd07ea0b340878137008a0ee41178a7324a20f149058aac81e7004c09b86488027004c4478013091201143249499232e4cc41dc83c124a22f7a009c0f30a0a) (ReplayFast.packedGroup 6 0x3c1af80cf0df617342d585a903da0de411794771402032414293f8829f0a340a78113022a078453f911b0f7e08bc2d6938d07d1053e00782931176009c36f855b06be033c6ca87a7101a05740a78a1729aa0aca0a7c00f052622ec2ad835f0cde061c50d837905e6119c0e14041822a0784829822f27f24c849c4402780820a6c0139499029e530c6e04041804e49fc14d828d2a8e156c007835f019e0a4c0c3891914de2d342d38c5318dd009e0078293004e010448c8a1d16e2269c04695690be60ef45b54041851a156c007835f019e526414d82930082285c4d0858b16de244c5348ca701561e7c4cd8ae1029e530c18140418dde156c007835f019e0a6c14991910f4e20348dd93051392191caa640278aee156c007835f019e2ddc5b89191022a07843d187bf02721e1c1178aa902360854172400f852227fc013829307160a6c16e82910ab6033c146800f07f6366c6da91d1045e01041a682a7271a2fa437d82712ac5010614d82930d023eb4618954e804f0a6c146800f07f636d40208481004d010616e829107160a4c1a68041004f0a6c007838b0ab60a4406785bb045e4e1410584f71f5e009c26444f7959637e462e8fb084173edc56590a4804f0a6c14985bb0a424f34411875704164e64013858919f5132614d829312c230c484e43fb8522156c067829b167d0e2e16e8291052623e4589855b1622033c14d927f161a27fc00783fb061e0c8c1c543fb85ba0a44589829311f206c493f8b0d05364f742ad8b11019e526403e80a718e22a548988b06836307740d8811316190e2e6568b0685bb0a4494b82930dde165458641f785364f720f9c1f303ee09a206fc0df02162db406f812d00220b745fa811503fa2b8c5ba84b107162c3c194921d08ce11a492091d9137a2d7a1c5d0bd01bd0b765b68011122a077406f812d13460b741fd8b5f19c22d745ba838b15c50fee37c887c85bb2db409689a30966004448a81dd161e1bac5a482dd243a450423487a716be1e7406f8aad07f618145ba83bd250e2d9a16ed48b161d037e0968b730f72268c06f8b0f05ba2db4237924f01390b7606f81430f72268c06f8b0f03ae2dcc372812d05ba03ec27b84c909822dd478b8b670be2363227bc2dd01be1ee44d18b73025a4a5c5ba8f170be212dc86182cb21290b763dc89a301be2c3c5b9812d1d8e2d7c305846b109a4a5c5ba40df8f72268c06f8011122a21cc0ea91c706460d7c5b9812d19c236845ba82dd15c617c42d240df825a2dcc3dc89a316da191c405872b100e210439d88050eda0764259846f1112222c008891519c22dd42f88cfd15c635ac552860d22e20a2450c887314d60cdc27b80ab290e1a0c0ba80df028e219435885650ca2146c07f92e910a513de5ba89a3066e13da2e5c5c11c75172637684072a6a177c9af45298e022bb227bcb6d134631945ba44c58afa46b225dcee30b823b8204bc009012d11d639785c1180510be2e08af2883b0b649c643438cba19a41a642f99dd60834872421d91420fc44d1402f9bf63f0c0a08fbd1f8210bc01784e708ea3eb431b8006828308741e880070a3605047e08dfb083a17047d692612a7905060a083d11d2905060a0821d879e3f1a0a0c007010e37ec2bd81111f22050411c83cd1f8635ec10e4141879a01140038dfb02223e442bd8087083a3f0c1a181411f7e154453c83af0fde1a9417c949f14f9050604380071bf6170428d841d02810d0e043857b000e37ec0888f910b82146c01481631af63e5c35684ba85f3001c2e0857b122a13144f786011f91091e00888b0843b1ab417c414180523552083c5390bf1001e00390ef079e041a003ce49000e0f440834007800e3f147778141048d041e00385c921a1038e7248007053643bc2dd8fc5051a26b482791392a95001e08383cf21de392429c821d1dde08b480e805101c60b0400385f9075e05443dd904e800f038c16690f1058241d4724822d203a425c00390e281c73924116901d043a3bbc0669097047235c438b87050bc641d416190f101c6437409f81070cee48848eb90d6843b0f44083c22d020e43bc72490d100220874777875f04720d0c1ef90e8843b40740289097019a4894a9d84f70a521c5c878877d043a0b6c1619074820f43441168e490a4a1a8c80e40e39c9210b40718107191a4342083c107079e43ba083c02b085a038c2e881070e6a210c43583cd21d117265658fc48b3700443224179807a05e22c9cb2112120fb459c458d940e282c8988a028aef0a6c2c645618536429ca278d6d283d156e37a9499053655aa2a7c907163e2cda27ac1eb062113a614d8d3489af0a6c6da43b1a5ea4f1c1d844ab853646ea247c29300fa312a246c27927110e9614d8abc871b0a6c2cc438b8292195c19784b70dba11a427480a5071a20244028807011a1f843ca873b060a322c14c842d249a18444f142dd9a4a0b7436c8b1105222dca16ecb1305222dd2145c6571efd050e09980cf063104ce126821f026608bc1088c7a8267093410f829d017604cc117812fa9560b040974133849a087c05d85b1053a0a2c0999499019e08bc10785e529560c9c6cb8243025e506414c82c312c60b74586957f02850d6610882c11f4d0b7616e824c864f52ac15d812e85bb087c9198cb909ad04ce06780110142139468588f8819f)) (q (ReplayFast.packedGroup 6 0x1c8a07bd49901ed009e0088026843b004410e4179802205e22c9c0110b25153e008854e832700440c948cb80222e0a1acd49906b113c600884f091930044a934869802221a2463d49927b50ece00883b28b5f00442d748c5a93248a2454c01111511576a4c855c9187004482e4621802218820fec01103f92306a4c8c8e80db00440364573802215ca36bd4990dad17d600885f4917b00444734065a93201923f4d4990fd122eea4c910e9037526440d48b9802230c245bc01119a522d60088cf4916700445d548b18022509203bc01100ed056ea4c815a915f00445a044db8022136a456c011168522aea4c8a76914f526453343f5a9320fd2452d4992509103ea4c840e91475264a6548a1a93244d244fc01112b92276a4c94cc91375264a8a48938022257a445c01123e5222600889588e7f004439f40c580220312442c01111c9220e00892f090fb004447d461da932187243dd4991f4d21e6a4c918690ef0044a7d48758022287a439c0111179115e008845690e300444cc486f80222f72367c0110d9d065ea4c819690cb526451348618022352242cc0112585198ea4c8662909b5264abe4849a9324d02421c011116920ce00891e4905700446cd481f80222e6240ec0111249137e00884de9027004445144e180221382405d49926891fcea4c87f28ff75264a3647f5802250c23f7d4991b711f76a4c912e8fb7526496347d180222f323e7d4991d7d1f2e0088d068f2700444d94471a93211c20c1d49903051e06a4c92be8ec70044a88475fa932530a3acc011188d1cce008930a8e5f004498d472b8022248a394d499232902a600880a88e2b0044466470d802221da381c01110e91bf600888708deb004443d46e3802221e2012d49900491b7e00888ca8dbb004445c46c980222322362c01111e51b0e00888f48d63004447846a5802222da351c01111ed1a7600888ec8d2f004446b46838022226a340c011116519fe00888de8cef004446c467580222472335c011124119a600888d08cbb004448f464f80222512322c01111f118d600889188c0f004445d460580222442300c0111215179600888ce8bc7004448945e1802224ca2efc0111149173600889308b57004449745a9802224a22d3c01111f9169600888ee8b2b004449b4589802224d22c2c011128515e600889048aef004446145658022245a2b1c0111255158600888d48aaf004446e454d80222302289c01111d113fe008894c89ef004444f44c9802222b225ec0111139105e00888ae882b004445543fb802222821e5c01112910ea6008894a8733004446d438b802223fa1bcc01112050d86008890686430044453430f8022251a181c01112710be6008890885e700444a042dd802224f2153c01112750a8e0088900853f095c38687628527368c9fd4271a4a254c41cc83a883f70d443c0417b819a15ba017c02f000e038c77640f78ad220cc53b40598afa057a025c0591c82001c07b804b04e237ec1168e0d25662bcc166958c80b30a4c717800701ee012c71282711bf6146c02c8e4d0c6208b414f8e0c80b3016407b80071c5e391c31b855f10461c540258e2504e237ec1168e0d05b60bda0afc00f01bd016600382711bf6011c717804b1c4a29e47218c1710321df40fd82db00b2057a07bc0070b82392c1e7804b1c4a001c2e08e4b1c5e09c46fd822d1c1a0b6c2a180f7047214cc07085bb2932390428f958d1a5e4acc1be86270ad21eb43be8779189e0a8c3818e430b9e391453b936a81ef012c1388dfb000e08b416692b2809709c46fd82c104e237ec1538e4b0586393471780070c620b7402385c10a3608e4a4c82f30aae206440f8705106226c472285e701ee04fc33b8e43082a105c2248391009605ea179ce2f000e18c428d84ff0a82150c7218e0d0a9a207c41889b123ce39148248e4685bb001c2e082391c82563481484ff187d0a9e1e78e412b1a001c15383cf1c8209c46fd86fd03f50a9e00382711bf638bc31882c31c9909c61018271052f35ec117427184e22b2c720427184e20a4e1e78e4a84e3001c70b85670b82080ca408d2681c708341e785211c96033491b83cf1c96021c10186ad04e21c5c38280e3075e436412d936308922e940428579079a0f2c910921881c7021c10183cf04e21c8441186ad00220ee417c822f0c0e2fdc0718297231e4e32138c3cf0fae392a105c5c10ea235fc3a740e38b76157c07141fb845a38320c3cdbf0ac63f920a7c29b14c5033e2338e9c819317c4305846b26f1003e353800e8083148428d8fc6804f28dc1b081db122d003e01380c9029e0a6c146855b001e0d7c0678040804f003c0a7829b051a156c1af80cf004e26b43404027830e009c0a780c905360a3419f9367031e021c2ad800f06be033c36f833306c61e843b385bb04da08bc2898fb70ce63eec15f938509ee0f447d7418781920a3419f93670ab6003c1af80cf029e2b2c1e8856081930324013800f029e0ccc14d93dd051a19bc2ad835f019e0a4c1178215030e082c18794a5287e52849c6825b139207ec0468e9316563b6a105c293242e07fc2c24187829e08bc10a80c90ab6003c1af80cf004e1b7c19983630f461e1c14d93dd1b6a0a34337829327f21a046cd81bf20a20d34a50911b06424e34a2083e905324c1417084bc8193053c14d828d0ab6) (q (ReplayFast.packedGroup 6 0x7429786090f0608bc144913c80430184208801d01ea00842978609015e15b42ae40af81ea0d92010c01d01ea018414d80210916189c37c90bd028a2d740f584d103f2066c00980bf1cc200b4502402180424f6409f4021815e3e6407a80610f7213440fc8020815f007407a8061053642f40a284d10611007614d801d0631008620d86d0803b03d414d801d24ee14cca0d822d2301007614d801d180a486c98b401d803a008405784890ce102fe05f8acb1fd628143cc8fee817f3f3c885928f21e902be05f829b004208b4449827904fe03d465d8061003a10441fa85190a6214bc1eb83c107a622940fc877701ea018414d82e7025a0fc405740bf911e0072010c01d067603d414d8cbb003a1c742978569136a36b45ce80f5053653bc1e7938e803b03d414d87010042007465d94ef0a5e1ae46d68add0c4a087c14e8e67017e256a010c29b004249f42d6402181ea0a6c3808cbb29de08bc93b81f1017e0a74312401d803a0a6c07a94ef19761c0401092d90faa14c40ce4021853603d4a778cbb0e0203dc010941902320a74312815983e208ba08cc29b197602fc11740a7814e046205fc29b0a66083c05f88888043007414d80f529de32ec00c8021075a14c41da40f781ea008e117829b29de49dc299820f0e9616640118242803b0a6c07a8cbb01860fd4299822f018616dc1e080f5053632ec1fa85330a62141c00e931700c20eec29483950cda0cfc44e830c81eb0a6c0ac80f701ea0d1c1a0876311260ada07ac15901ee03d42cb911b07ea1a5414d834706820c643b185b7045a249ca7640f581ee1a6407a85970b1e226c24540f581ee1a3434a815905360d1c1a08319018616dc65b83e9032a03d207bc15907a60a6c13980f70b5e33740d2813f003a0ade1e0889c834b05642fd829b04e616bc1e98cdd0b2e163c1f4927d045e083c15b850d034a0eac379801900360c646cb9419295a331215bc15907a60a6c13980f70b5e0f3c1eb82b7241a2d5c2b9851284e7165c2c78273113503de24581590bf6165c2c7829b072a1c8c1fa86fb01ee263c2ee91d5118e12446b3876282b30a6c0ac83c507a6163c2cb845d093a018414d813f27e60f3c20d84e0893b0a6c1ca848a88bb180c44d41598ad205621e2c29b06460d1c1a588a706ba0f1404e887d00c20a6c12791410f4e20343a0845d0942127439582dd0b1211b463544a18536204a24ecac107da2e3a22ec29b0af6272c2c2808d079e301493692d926c10d763e5835c878b0d1c14d887d06460d2c45383c5068201841a786e924e21e9c3cf87410f2a117424e85a107de1ac432782a70bc219646bb449d86960d04191857b135e2ba43358b8d029202348c6816f24da0a6407d820329d9117693887a7101a018414d83eb10261cac1f886750cba12a46f643c58536072a1d8c29b079e0c8c68a808d029205bc07d82d505321c2c8c686ce849f1b943758bd280c30f4c14d878900c2093c1e7856d077a166496c957085d70a6c460424f8cbe0a6c0ac9509072a32da0acc5970bfe22ac22e406180c205641de925103a70e9411741598b221e22030c789077a01841dc9251171604fa030c7890b22119c3c4829b0d321a542c7859711360d1c18c83bd078a0d04127834b0cbe0c8c1e9857b24a24cf42a483af045e2e2c66583ad04060aec0ac93af00c20bac24e81d103a6072c40984e110fa1cac1d886e5249e49b404688bc85d7197c250942f05d51e2614d83bd18091b464ab8fe286bb0d7436888b68a530a2410f85288eef28147308c9308162b2c82a474796e21d161f886348e470a6c34786950dda0e5237dc52f08ba0d922e3c6e10b8d1bd614d8cba8d6f0f4c6954671a4a20ee231ed18f0fa918ce14d8d088bf70a6c0dc80c323f60c622fbc29b180916b698b8c04835f168c5b88ae10db606ba2d4ca6907e21792289d30f1b524dfa212cad3243e44ac319912086cb0a6c2fb42a399e20a8a188c595169d0bce14d93ec85e308744d042e387e212a430242a19a161912139c29b0bf61a1c45582e283af0bd433841b7827e03cc1db415598b21a42044c35501561d1201ed29125ae00f414d85ad27ba36d435b813f2236484c8e28667075e02246bd896b036e07848f8828d0d4e26545c982f125160a840aa8239094207e486793ad21b500f614d84ab0df61bbc01e85ad003a043c616403d822a00f402292088167039c40d40af8bbe17342d380b30b5101560eb80af00aa204427f830f0b9a191c1a28246815f18d40eb830f09fe0be43728055109e1f9428982f30c1a0c8c057846708fe356c31e83030b9a109430840af83ae0c3c27f80af0a260bcc5a741d78a260bcc27f8635090a2d3c0f684850b9a465c2358302823b10e41b240558a260bcc27f83230f52015417c946f0f56075c1878113048d02be23785cc80ab1c8c1878345048e1b7c19c86a30292144c17984ff0f1204740f5879b0eee0c8c1488289075219fc18882330e8e09cc02a85cd1c2a48fc07f86f50dc60a2433f80af25f51c8e8d584850c690bce27f860d06a60bd417c872309fe0a441d486e106721a8c1a282471022233418782890cfe168c40b86591ad20bca466c6470b991c8e19c86a3068a091c0a4829107521b7c1918723051219fa391c79b0eee08cca3e82728da3076c20a403780721b4401b40118022) (ReplayFast.packedGroup 6 0x146c0b686790fbe37e40888b4f020e0ebc9e68e32822310c425f40678096042407d80351c620f3c71e83d100ce3742084c035079a38c201ac0351c7a0f4c08881091c7e38e421d80351c7a0e9422f4111806a38f494b801c821304245658df88213042401a8e3d059a1a4421e8110821300d471e810902230f4c71c41099c76147c088845f12ca0b2434882c3009605ac08480e11c45044601a8e3d0a5e00740889297033904460888df904aa33b2088ce3b0a3e374468187b30ffa00d471e801d09ca0b34348914f0cde0e9201ac03506ee06644b28110806b08b41bb803482230ddc01a822d0d2215ec7188df9022250fc55a83d51c7104466fc86911c620ad46e8811113e90ad66fc8e310d220f5466a8e38806b382c71d8e31006a25949e4842e806b382c71d8dd11c6200d4217411181f6374471880350a4a1104215843d18ae38fc71a8e390bb60df43d6870526be11242298e332316044470541999bf2374464c8e30822338c46e8822d193237e2038c3cd056a033408885c100e2402a033c19900cd0ad61168ed70af636c2109cce3243504ae251953681e703cc4474085a09a16dc061821f1cce199c3b184cf010a04ac01282b504262fda15acccb056a21ea173c4f713220fb41f8898b131a00f44c942b78c0619220fec489056e524c244800f0c06007420382a706820f340fe82c7223647b4153940b0c06120c37686d50c260d1c44441fd8912180c376801d080e54d490d83d503fa180c00e8407079a4dd431382e70b9206ec0c391b1093e10a460e8f9c85cf0a9c1a0848d045d07f6244846703f90ade68488a31ab907f600782a7068e07f409682e707e2007415383230c061bb417385a7243a370c03642a78c0600841a4428b913e232a079c0f3077509ce14689ba84e30cbc14540a186be0282121c5bb0aa508060fe8ce883e31adc5c241db88fe46620d8c1db0361074e0318270834b0f6400e4191822a06420cec29b1b59066e14d9276832b0a6ca77418399fe00720add51b0899056600e9208828b07544f94119853652ea082c32f127d03d6191815a81db080443d40df8656266a06cc0290831033e35a84dc814f188c3f44095822a353a030cca51e590086085801c803f0d4c3bf401d803e018423f801c803f008414d82f10536037c00f87470db6301404a80cf077a029a067c095003e0a6c06f8747066e008453e806106ca119c00e857b07e2076490e83c9095e19142f884d30a2102be4d0808d0bc5029e010801f0af62dc45b289a11b7a178a04ac01d00c211fc3194061803a04a41e783bb003e0074030952f1962118c36585f70b66074a030c0610042007c0539531045a025429880af271a0a241de813307a6253a057c29b0c79029e00f829b197653bc11792770a6602bc0538318815f466400e40618c92007430b801f0a5e17f432580610df20a6c6d694ef045e13e4053cd01111101862a881828043007c14d8021067e054c06c852f0a6646a2010c29b00420c641a2806107be4832030c29b00420c641a2958080430f4c00e813b23da008413f8281003a018404a8533014e17dc1f483a10f0226f204ac01f05e501861ee83f68043007c14d91810d961afc0ac401f87a6007c346920d0536007c363801d19c219842c7859725da219418c80210d1a4bdc3948223268e0e7c107865f07a60e1c8f684f11b2d007e2c7801d0b2e219414d8ce10632008497683d300c21bb434a801f012a1c8c906813f2496510c08b8ccb07360e9c4b280af019e0f3c23040cf99c200742c7859710ca0a6c18c80610d2a007c04a872307a64834a21839b027e045c9258ccb074e260c19283eb15ad02be14d839d130221d476b90931161007e06780610b1e00742cb88650536338418c802101da007c665869f058202bc117401f80c200742c7859710ca03b496080cf0bf21afc14d8ce106320f4c111839f074608bc107896510f25044355801f1b2d02be1eb86bf0536338418c827f003a163c2cb88650dda088c07a83e90d2a008416880eb015e0f0453940f7849a30ba057c5970bf202ba07ad531298a4f42076c0610d2a163c00e859710ca0a6c6708319004203b4116822327960b42076c0cf00c203b42cb85f90d2a1afc00e8ce105360c641e9822f041e25941608d9701ea102407b801925b61aaa07bc29b19c20c641078695074e47b207acdab23d9033e03086950d7e163c00e859710ca0a6c670831900424bb416982d7041e08b407a80cf223a179c74183a32341033e2c7801d0b2e219414d8ce10632008434a82d325da1afc16b822d041e1bb407a8d971646124c1e98d3322a20e748ee920d019d03d614d8ce1063213cc8c040618b1e00742cb88650536338418c802107a61fcc350829b19c20c642db8c0519c20d2c1ae834106460a6c26d83190b6e165c35c858f003a219401092ed07a6226c03082c7057a14541e7872b09c221f440981cb27ae45043d3879f101a1d043ca8647076222f415384ad1f29018600e847f027d00863478687020a1b5a00ec01d053603d455e401d81ea0a6c65d802101ea01841b2801d053612241ca83390232045c07b411983d60b5488d8a4f057103de010810f079e0ed45cf80bf872e30b2057c11700910186057806108220f3c07a806105363134268841b025a19240fc8425086a16aa057c0f50042))))) (q (q (q (ReplayFast.packedGroup 6 0x1322125c003132508fe0018b3a846f000c59a420980062a220fec003079507de00183a8839b000c1cc419980062f220c8c00315f106260018a8282fb000c4b7416d800625da0b5c003112d05a6001889482a3000c5e9414f8006270a09dc00313a5046600189d081c7000c59e40d980062f52062c003160102a60018a8a814f000c5ec407780060b7203ac00310dd017e526917509fd010612d9410807b058c4308e00807711c41c0403983fa0ada013c37505f64ea427187f90f52009a019c095015100be4c78464801f0bbc4c840038522003c96b86a7001e00ec1dc83bb0006029c0fb828d00be04ec183839b00ea00bc45c80330802527408c40338d4e00cc14d85bb0082050401680e30e623aac139954300d500be14681f70d4e029c01d800f0772017c09d807500720eec1e883bb007a1a9c14d86ad10d2057419a809b079a00ba03ad4a11bc1017e007803b077200f4928825e8077003c01e825f03320f443538003006616ec02f8521005a00ec9e693bd104100ee03a805f00760a344d6829b1e061a9c2dd8ec1093e552a03ac03300be1484353803b05360a342dd80cd22aa26b424f923680bf1a9c01d829b051a00cc2dd805f00ea3f6c28d8077135a3e6a03bccc1100501d614d828d0d4e003c01d83b500be033401480a7006616ec0298d552a76146c38d87c50e4a26b41e68fa507f23fb403a93ab09ca036422b81cf0d5a2c0c0b1958280bf00cc14d85bb234a3a8c74c8373279a1504029805f103239d43828391089226b474782370b9e480474d85d10baa3a941628e908077097c007803d0cb500e60078039077600f423f92d904bd00e60078039001e00f440f8383014e164c459829b051a153c2f8803b07a201dc06289ad030d031615f833f2ae65244a0789ad03c901de266825880770f44053800f007a164c40f854f0be222cc14d828d00ee00ec1a640778d5a05ac12c403b814e003c01e8593103e153c2f888b305360a344d68187208e0b2c3e9825e8007003c01e80a705360a34001803b029e01dc2ad8151067e0314459859319de207c1258c6902d217c42a740c5829e029c0078003007601dc2ad8151067e0c8c01e828d006616ec062829b051a26b467741699bbe39cc1318e06818b21a41d988c929a2450444187a70f3e1e842f880c5101a1db44208d631442277c4fb947f256a497432b926f0a8627f433e415186ee00f414d804b168a21a445983b3119253441c18329110605444fb8153032105462f8846f0962111c07d883e80ef053c001807707b6483203bc00f029e00f4146825f00ee213455d414f8076000c007803d014e07dc14d855b2aaa053c1ae8869119222cc441815d01360cd4672804b0f4e5284406806710da563a0a7c3d119dd00ee96b800e8007003c96b800280734fa4274400380660a6c2dd814f0006381401d803915e6384201cc00f077600f40cc4003829e003c1da803d006616ec5658003007210bc69c8df50a7a1e1201cc5170b3600e2001c29b1726003c01e80a7051a00cc2dd8df70ace05a40a8804b290221a4459858306ae0ca44128003047d05a65998cef1a3905461da83bb02a20a141a68037085e37d49cb92d882a30ed40be8189030a00dc04987931a72116c58d414f853616ec72c8dfd029e555470c414f84ae0ad208cd38d04bd029e2dd815f0dde12ac6ae84d705361d7c6e180a7152e006408c40a79aba1d7c1e6814e8067003c35380331c06029c1da8fd900a600cc14d86a71fe255541e88fa302a23a82053c00f04be0a4426b81f7051a00f42a8938d00c614149289053288e11fc1838385070604fc2f380a7057a073407a800680675554019800702d209842dd8d2718ee159c33c8209079a41820b4c033000e0a6c0b68f1907a205a20b6c29b2aaa41941298075221205b489483cd02d100ce14d80332aaa419412a83d11e32336c14d80cd1cdd095614d803302d32b2c88840338b7655540b48033091e095410484510ace20bc26187571b0e3bea104d55505e100ce0b495550b760f341e882550412159c8308ec50066460c165906684130a3410185bb09860a5a0b4d5550a4e16ec10483cd07a209540b482b58ace349a0b4c25520c23d0c76281692326033470e42098406555429385bb056a0f5412a8acf04121d44414916505e31c4c82b42b584060a6c2dd82b504ae08a47a18ab520ad0ad629382f108a220bc3ab8d8705690bc68308f4319aa415a15ad17b1edd0a5e14d85bb1e32376c7508c010ace26b4762425f8d4e08ba12ac29b0d4e46c20cec3bb033311fc96c416b98d2092a088c29b0042050c642873f0e5e17c44374109803a0f4ca9b4107989a0d72033c067052e041a033c0351c620f3c71e810700ce042471c82c705760b243488e231c7e174c070886b107a1de458c82fb23d9041e01a8e31079e041c67d8df91c7a38542b38e3b0b82349a083ce1500ce041c1638690820f019c08480351c620f3c08395290221041e0848e39006a38c41e78e3d020e20b4393816b07a237420b5c16900623532083c067020e04461648e3e820f00d471883cf1c7a159c29185cb0b01019e02581091c7200d471883cf1c7a019c34883d11ba2099471d851b0b8245ac4178757020e38fc12f82cd1bf1041e01a8e31079e38f413281091c7217048b588270e1220bc3ab882d0ffe) (ReplayFast.packedGroup 6 0x401182f1173a08c403e82a107e20ef419981df01b6181203ec15f004e1b6c02c8b0d0bc60ccc44c94fc804701f453e8023020501f6011810300b20a24013815f0b522e6c084815300fa06ba084c49302b1040e5f881151a25008e011836d05120f6c48d8d1280fb0fc434e402384220b241df87dc804301f41448023003a4a5c010803582260d32010c1a50046007494b93f10042189c03e8133079e09bc000908f000e40146a08034804701f400e92970002008a07bc001045d02de119826b01be1d92010c02100fa069400080b7173a0c1a05bc01d252e00040cd822e80fb0074178800102ce08ba03ac6e10be20f9468c405b80b62c52030d047140100964c785fd05dd00061168d7b004a000400e929707ae0f4c1e782eb10a2042416b83a1009200f49408c2d03a60ed4088403d83ce1fba000c07507a200946bd8001007a3cfc792403d80ea0f440008b9307aa01848888e59221a3f4c63093b1088a29ec219843f037a43e48809107007a4452030c3d11af6537c6bd83d107aa02dc01285c100c2310c12b8e1918c24ec410584b7037901861e883d500fa057c1dd83b500c61544019847f288e005c09683bd297d000603a83d117260f5403e80251af60004030843d086e08a420687b70f5e1d5c3848c4326da47f45e88f29182e3f5c700801700650186000807507a22e4c012803707aa35ec633837d0f5e03dc3e180610b82057c5f783bb076a12c41f983e315962b34793400180ea0f445c98025006e35ec1bf800101ee112c03040f7804a01d43db875707a22e4c01b917d1e5d000603a83d11726009401b837f0f6e1cdc1ea808722f200047f88e051fda331c360915d0a0609b406880cb0016013c3b5810302ca06ca000c07507a22e4c22583d122f2009401b837f0f6e1cdc70180010a05033e9289531077611dc1a44075804a35ec9fc8cef16061ab403a9213236203dc24f80630aa2033c02483e103762e4c66c915d0a061edc276800b0eae339c6c881871d461a6c02c847f090a511c05f82bf077a0564a7a810c819f154403183cd075e41241d580cf155a07ac1ed8431049903de5f585410e361c8438c87250f6e208c3a78cd9281a36440dd8fa51d460f340e781e480eb04fc012c11500ea0f046bd80f7003a2594356819506d6067407383bd06720d1c3c68025008a05620cec0f7003a35ec03a896523621ab49fc83e307ce127c67793bf0e0a206430d82cb030d065603a83c10742227207bc96500ea0f0407b819d00c6227207bc3d9252e01d41e083bd05d2110437a819507a60f3c17583ad07420e9c45285d70c42482c23c80f685d30674115cce324f906766bd93f90d5a01d498b82f110a20b2c1e691b1030e18c422940759af606740888319252e01d44b2810b0d5a0b2c18381870be20e62088c01d252e0f5c22082eb022106760ce822b079e0f341e88d7b27f2061c0f291b10c6236941798039022a10a2115cd7b033a0f3c1e882cb0d5907c61de831880b7016c34241bf8b8202720a9c339037e054c65f86bb063e01ec0f8803f012907c60df8153197e1aec18f859b037e0a240a98cbf0d760c7c5f28bf103e231a416b41bf837e1aec3d84225939e0fc409d41bf851220ac0df87f5044a08bc35e82e9187506fe0df831e844b20ac3fa8be5045e142ca1d822a83e34a5c19e8661003a470c048833d03e220ac14491fb036a348c8f794150fea2f94112822f0a16254a232c6371e31118e3148d3088c30acc234812c88bf358c096445d8a02560222dcfe70e26441a0fdc1d503f51166423885508b2170433d44478bd6111a1afc35f05e1115e7818ea31bba111474444539666127c8d88ab9037511469199283057e489a226c3f1166d112e2e0812c8893046404681fc80af015c1a44441803a0f4c428443b839217045f040d3822a034a21ac07d006510c610f8618885f1aa442993c488530dcc1a4405980b2009a20cc30519160a64a394389827e0d6e08b8c22804f10645b8810b029a050c0a68b1308322dc408989a70c6a057c6ac87a30fc201d40858b7700ae0ef45b584ad19c62d8c23583fd0c16112c1c48026829b10645b8863502be287414491c714de0c8c6d08ae7029a0d6c5b5442584de0bc220dc08d04cd10663a2815e8823027434083f113bd0dce1a984b706e5102610e89a0880f083472b43f99fa641f468d910085171fac303400380060a2a150c0030541093e001824e836f000c0db408580060212079c00301e500460018010843b000c10e40138006004a1f6c0030a210f7e00188a8825b000c09643dd8006230a1edc0030be90276001809c8797000c5dd43c9800630f21e2c00317410ec600188b48173000c05c43ad8006136a1d4c0031a110e9e00187d4874b000c44f43a18006224a1cfc00311150e6e00188888733000c39f4397800621f21cac00310ed0e460018aea8703000c438437580063c221b9c00310390d5e00184de86a7000c4094349800613820e5c00303950cee00187628653000c4e3432580064f5a18cc00318090c260018732860f000c39742f380061caa178c00306310bbe001870085bb000c36242b58006261214dc00315fd0a5e0018af48523000c5ca428d80062f0a142c003139509ce0018bca84c7000c561426180062a0212fc0030b11096e001858484ab000c2bc42538006)) (q (ReplayFast.packedGroup 6 0x340008b8b111e04ac64e800104220aec0408b8b296a0c8c01d801b007e080c8c0813f073a08c4233800f01da08fc2f880e2801f0e74191835d001d04ae0008211057602045c594b5064600ec1ae801b007e080c006888f230204fc1ce823108ce04ac007c00f07921e843b3826704d205dc2be83f100a9003e09784f707e2003a097c021025e2ce459b83790afa0234359412f86ea48b41f88807098a0be2095c03b007e080c137800101da08dc11f80e3049609542f884b101fe05140468f1b0a5a3ae2076c35d078a0f243d387a1101a1d9c1338177089248b40b640dd853a0d6405d812e8077006c01f800d004200040fa922f090a07b416682c706b6161c200806b2126017c224857d1ac1006e0068caf0262006c095827d0b6216d42db803f0042000410886b901da4f540a591b509a20e7420080070076037431882f28077012c01080010252176c90982390076554c2158c3682ef20cc17a88bd011a25d2098d29706ba16d42d8880b003604ac25185b70d7e1b2c010800107620bcc1cb83532506015c10886d7064a45046e18ca10f4e0d044068a910c8e31e445e401b825616dc00d929706ba0e5c108800d00ce09f401f802113120b1c348802b0d9615d494b85b705e61a6c3de83230002495425185b104de03b402b813f08724874296847f157d006e13e803f0042262414186c70d96003400093d309364e441a68109003604c418582110d72104c2f4412b84fa1b1c01f8021025614e435c943302ee261c4c44177825614e435c93d504fa16d435f803f001a00840a591b524221004003804b02ee037409485db0326484c46281f8832700844708eec82ef000428e863102061b3480d414b84fa1b1c4c3412b804200fc1f04109800252d207ccb7b288d00fe01f8434815f0f441da40a392ca04fa040c29d064e02ec43d400d851203e400680810666009c0488333004e4a5c0af83f10b150206084800d0102542ca7982a0801b003407c81b102960204049801105424a5c1de94f310b205da006c0f90296024c313813302be00046ac87a10ece0034013929706322e74057877a801b057c0498627026603e46ac87a1108206c40a5808104de0084000800d0146066c8178cb303264df473540a382be00342df809301f20fc40a58627026635643d483ef069e0204370862b0c5e205c149865502562d1c1de8b64801b052c0af80930c4e04cc07c8d590f421d9c0f987a5106e09bc01080010b8e028c2cf85ed0bde064c3a6877d0b3a003410d90328327024c2f780f902be189c0998d590f421d9c3d3872d0e82052c0d880810dc200040c9819504622e7418c94f307010656135870f04d1064e046948322fa451c016925681f3052c04080930c4e04cc0af8645032a178c94b802706662d3c07c80a30be212ba07cca370f4221043d49297004e0d3c0af86e10c5616fc40b819301f20fec7b484ae832b19140ca8331066606941fd41958002057c0a586450126189c099919107d618045ce82310f4221043b3826b077a02bc3028f0b004d052e02c819502960994057c0910126189c0998a370f4e203494b835d015e06740af81f105c608720cec15f01260fc443684ae8297016494b8319032a016494b83bd0122052c2f186050be60fea0a5c15f00b24a5c04880930dc20fc45b2858b1342052c8c484ad25a5065602c8109a52e0a82040c0930c4e04cc233808102120654008410982be170404986270266119c040810900224a5c013809302be0ccc51b87a30f42212c420819b27d60e620cac15f01260c6494b8059004e0ccc0ca408180022e740af833b033a19141509297004e0ef4585953f13160cfc040419d8126189c099815f0dc2020419183630f421d9c0ce41a58122009a0cec081064608c45fb83410406016413441098002042404986270266057c118808117ee0c8c10182690ed21e9451b8b0d07e219120cdc6af08c5065637083630f46212c41d863e8103024c3138081051204ca0c3c33701c505b612582f502d904460108001168a44cc2968bc10c7501ee01f807b006502060c38081000208bc1078067051209ec13780930c4e008c08887f5032a078c33282410fb2198485a87c7055a468403283a3091506560008007200a3b5c204808d233d061e0408001045e083c144827b00424a5c08981ed03a253e41208401030d0206000822f051206d404093e1032a4a5c0109381030d06560498627000252b496d8318830f016484c4165861e15f412d412980022f7a088cc4d28ea04a4100410d8afa017a06dc15319ad024e0af810d252e009c049810b0dfe036c65f8ae5051229b43e08b9a81b704340858565252e009c0af89a52a7e0fbc5b483bd1695024e178810d252e009c000822f01b60c8ca8583332aba4e040f38b111a8a42d4107821108f21bdc38e850b0a8e1f6c6228093059a07fc12840db800208bc086929700b2008406d804b000e407c081851f0926434a06dc001045e080c0af810d252e009c36d805901b604442b28b11036203349364111821a000411782c91991036e000822f252e016401080671cde384416382c901b504361f680f70072008a084cb9d0631040e178826f0a86308206dc02100b237c47398d7510421ed48ac84931cb101f616687170e421df441193b91aea0b6c0f740238632009c02c820302be) (ReplayFast.packedGroup 6 0x560419f91ec80570bc413781030a5a00ac0aa404181160ce404581eb02a60084000836f01fa037c0208135021a3224168831d00fe010c0e0815700ca0ebc1f0410d8082022c0a9802105821ab41898a31038e26b2020c08b08fe36ec0f5836f0d76484c18f808b02a600841f083af0081037e07e808b00ea13943ad80de81fb04a40f5836f0d76022c0a9802124260c7c20189ad0f2209bc08840df85120432045cce10115023e0ec808d015605d439c873b01be201ca63829a811701d423f875b08ce12241ba811f011604ec0fb812d018a02341958442811711fc03a8489023e0dd4233812f07e21b8c27f83030d461734323860b065605244048bfb247e1f84045808f01f603f467b8a4f0236015422783c3009504be272875b0109047e272875b08ce036408f835707e212c425e841706420d4432b832d0be2182c26a411f8afa0cdc0ec83f10b7251ec2d285f10d85036609684b1015a0acc403884101b207f413882dc81b30acc403873b03b20cdc0468ac124ca0e441de8296815b0ad408c82530cae0cb46d74085844a091a03ac4850002129c0428075051211fc23380ad065605246708a87178e0c3c06c8bd70c1602340ea80ab25e61b8406f80b70ee21ce442385c10fc205cc31c815b176502b6056807519c22bf2056c33908fe32f403a830f051202140468bb3178e054c3ad80ad021a36ec0fc8bcf135a0ff420f8f06821b00844d6831a815b000424a8609042208ba042c75b00ea33844e7407588fe01d424280ad0eb626dc142857d0db6270423389cd0be2182c04284eb138904162d183550db6195c41a92f2810b0a1420a83ef077a26ba03ac485066e19bc144847f0002119c08281a1033e068c0ea80850cee178412d81650db2168c3058563096e3da403a885b10aa21742aa87e10eda1a4c3b4822f023e113c35482750ca61944101823504da023c23e4105866e0a2423f80ad021a0544146825b0db2023409684b70be23064082827303220ce4095c9ad27c904360009361021a11fc09785e10c161c0c386857d066e1d6c010800108ce04c4045808f115a17c47b4885b0fc208bc08f812b00960b247394131821a04bc2be833704da1da442e8f690ac504be08683ef0afa023419b8001025e4d84136412f8afa54fc19b876910ba3da45d383bd16f904362be80ad066e0a243ad8021150a1d6441980b715f6054c07fc3391de102b600084a6810b0754244864e80db0004a80405786ba011c178800d08ce000402b8085015a01b41bc848908fe1ba48a0864f0bc21e8c3d3879f0c161f843a0879501fe056c097937881ff0de48a087a70e82193c8c48175028e03fc098406d808e0d74042805705e20034086847f165e0e5c036876b0f3a33c41de8b30821b02b4023835d010a015c178800d08ce0fbc37491410f461e9c3d087e10e821d9c036848908fe2e5c5c3860b021a06a40d68c79110e05ba086c60b111a22441ae91410f4e1d043d1884b0fc20084000926f021a128c1b9815b1952051455740ad808e0d74042805705e200342338021000205ac12d823702d2122423f83cb049e054414687a30f4e1e8430587e110961d043b3806d052202b4937810d09460dcc0ad8ca904c6051694184512579043608f8c7902ea069c0a380ff06ce113a042c05705e20034233924f09660434244823f010a531a086c467249e1b9c9168085900e1d9c036839680af04b402b834900db0bc40008b9d04622ec45fb40578ed21e949388c950b4d011e178800d08ce04340468489090a011c45685a700da015c042839c808f0bc4006810d011a12141ae8489008e11fc047808b08ce052c0a281310c8e493c40287f1077a0a8a0a5c38b249e17820a2c35d011a023c0458131249e0e5a098c60b05e2000412d83790e1a1c0c93887a30f3e1f843ca811f0256019c097c8bd25061b2c9198299024e0bb48c0817f0d6104ae38383c3009e113a086c2f1001a119c086812b06ba22b44c8828524e211fc3d189c10fc20d4c1de8085138a325c4ba412b85e21214006410d88ce139408684f706a6177c095921c821b1394233810d05ce13941f8921d06a60ef4194406d89ca023468f92af06920ef4036412b877a0f7a086c3f10259038e98b83af02b1011e2338449106622c402383f1249e105a023c3f106c100a601f826f00420004003804b01c600a4023852d203d011e025803f000e038c014826f0a5a011c01f80070096038c014800f0cde00045dc9012808f001c01f804b01c60974014800f054e09bc000852d1ff2011c2e08448808f011c00380010c6e18c480c902114f20b0c3dd40e384de00840008ef11d5600ee28d85c122b5003e01d803f001a09bc0108001001e038c0868007009604ac09781f7011a3bc42778eaa825f012c003803f04de0084000812f04aa02347788eab0afe456a097c04b000e0d7400d803f001a09bc00082450f4e1e844068767025e157c40c877d27863aac9178448825f080c00086370566460412d8231083504ae086835d04960a1409d92690f4e2034917845f02310436086824b066604ea086c331030d038e01d80e3092e0fc43e840ed8fb20b4c09f8af1062a0ab423f8aed00c9038e007804b000e084401d801b007e00341378001245e0bbc55980e31de6304c81040e380420004318851d0206407c0868eaa801f))) (q (q (ReplayFast.packedGroup 6 0xc604692aa803f048c0ed92d100ea007c04e801b027e313407d803100ba01f409684b300ee03640fb80c50656023a03bc46f08d2066202ec285027602b40964031803e027400d813f12ca474c62681db03d64b4400e805d050a04640a7846d067200c202ec01f013a006c09f812912ca01f403b80a700ba07da03bc09d003604fc07d8c4d03b60cdc25a8077089206640ba873b100e118203bc4b5013a0cdc0ec801b027e04a44b280fb03b601fc12f8ded100e1cec57b8339025601da03fc01b00b901f600f809d003604fc094896525a2096c0a8805d811a144a00fd2d1003e054c02e80db00fa273c1878bd7148e023400d813f0252144a03ec0db02a6007403e801b0afa04fc094807f066e021441980fe810b15f400d801d018d01fe00e80c7139901f606d815d148a076c519860b0db601d42d181db146601d41aa8339145604ac4318a3a80bb007c968805d00fa0fc40a981db067222fc2a6958102560574620857680fb076c00e8001003615f409f812900fe0fc45a7902f1cd6449c028806f267e3f9c03e912480ff0fc42ca405d83b607ac00e808b003604fc8c791d300ba0fc4181846d09fd01760a983f100aa00c61b78c7505820c7200fc07525a2007c018808b00ba006c09f8c4d231e04a403f83f1010a0154195909280ff0fc427f405d87e21a8a018c07525a2007c018805d07e21a9202ec031003a006c2be813f02520fc406386c28063007403a8031003615f45cd823309ce26b482f403180ba076c018815d022a51d4909807f09462134069407f9452195c37385a30136077403f88bf011217c4433845881371b9c2d18cc3100a219c1f88089910a1b22018c05d0dce168c0ed81d9096a0cbc0a48031027e03ec0b8873907e20c2444288668063052419784b503b20d5423382b3014a201440388110f2a1cec18292a902e203ec070803119ee046c388808901621bf425c405d83d6049c3df918f28ea03ec233804102ba026c15981d90279007e2d181db003e049c8c794750082057404d8a2b148e29144fb8a330be21b6c64d401f83b60074088801f13ee2bec00d857d027e04a4063401f8222048400f89e9158a5154082401f8156195c36d85a306aa02a452288811466515400f805d0fc61dcc35491c1145628a410c8217047617c440a860f0c2215541ff83ef0e9102a600d8233020a3134054860d13990486088864f17b6006c316831082230c3c5e38ac715fa291c055812125e6006c3ba8c4d03f6273a054d1c125d64aa203ac0a905e2368403a40a985e202a408884108247089c244922f1bc206da054c13506be2994091812f028a359c054412f86be299403a89df02720cdc097413982460d7c53280750cee062400e857d02a63bc4046812f92da036e08a80da82470d7c532833900e902a60548a86823f195c20c85eb23bd01d603a811f0216104208fc075023e02a44ef92d113b5047e94b841080eb338403a41118002189c09c40758eb601d400081110126129c0978a84822301d40888627026a048c5438677031225b40ea808d0afa047c944413183d60004919812725061af439e836e80eb044c2728111235601d453784e500ea0dc40988093029209c425b885f0e8254942f241458c4e042c543860313be024c03a8648826313940ae807512d104460a2813101522974088811312cd044638a813114be051c52b81d5028a02a452e811114b613046d28a58828f29640a28131015229744ec8075235504c60a29297026229720a2c62713b2000409cc4a7012504460888370825f04bc5464131826a0bc2054c131025e02a209ac131025e3384054c3f1015104c6097867f19c20bc2097c1310aae1a0417881350eb607342be868303b20cdc639812f077a1a5a09ac46d0bca076c2b0413182621d6c178413182620fc40be413185e204c409a83f1011a057c0ed804104c20dc409f846d0be225940948f10826b1394208413187e20822097c3eb07e219a2091c6e10db202a208fc4b706e1044667287a70f3a1d0419a84b70caa14fc640842d035504361e681808213037c1cf40fda62e072a076d0590e263e92073c4870751037e00682f081834c5c1cf40bd85e200341d4408b87e21b7a032c06505ad01fe52281dd0d9101b61c183f5037202f4060889d02710196a7882ce808f20e482b404380023b847548ee50a3a040a015c0c30b6e039c30e401b808203dc021802b008e006c163803e803700ac09b813500820bc407b8043003612140009181021e01fc03694aa808f03dc015804105e2010c023848500ca000400d8587026a2274036cd790761019603282f080af0bbc559402b81ee00ac909806d0d76100c02080f7008600ac084805705e21214032406d808203dc02184890056042402b853705e2006c909848515e20b0c202806580da0ec202bc047007f0bc401f80291dad00ae02080f70056446c9098043090a000419182f107620cec33390b48057019407b804105e2010c01f8485008e015c0158029068201b41a9402b80420004015806680cb03dc020820f05e2010c00d803f090a1224010800105de003c0338065008e00ae7728ee11d5200ac2918ee280cb446c14383230802161c0764043808203dc01f847f000204540f0958107ee51d488d82c9098e048c4d4820f04220aec02183dd29ce0e6a021c0f7007e) (ReplayFast.packedGroup 6 0xf346bd8f1300a23b12009c0530026000c16583d115a2080c1178001005a143c3a6876100c23c6c1378bf7267e02d476240618ea61e3c3aa871f1dc2144c3268f01083a0bda029c203045e00040df404f8b82057a009c01307a2080c001801f009e12041d7805280af2fdc03a4053805a143c3aa871f15a21934780404f87a2080c1178001005a143c3a6870501f60c8c1658ad11e36314402783af1e02014c99a809d0b860fbc1c784fd0a8a20042de86730e863c4c0ba818d02b9013e16583d115a23c6c101822f00020ea494b80270ce60a52009c203045e0004016850f0e9e1c240254003827e080c117802d000208143aa87b519be00b4101801f05aa08bc00082050eaa1cd4009800320fa3dc466781630e3e44445f590f90f9235bc5c9874d0ef20b3c19180570ade4ec477e80cb01a2013c4308e0122020394213855880070f440098203005a08bc00082050eaa1c7c00187d71e31000e101801f045e004c1e880010a42015c7718457075e4e1414480030265015e01682050eaa1c7c3f380cd012d004e0098527040600b4117800106d20812009c0130406007c16a802d045e0004102874f0e121d5438f873515a2012c83d8f6f1df602945498ccf02c621841ea8e010845004e101801f059e015c1b580130406007c16a822f00ae0b3c144834706d6018202bc057111e000e101801f05aa1904321822f00020b3c951815f002a2c9430383ad00060fc44da87cf142e132c1a1405780da080c00f82d50a6a08bc16782f1074e12141d6822300ae1a2c2ff868880db080c00f82d508ce08bc00085eb059e0c8c1d389e313fe075c50d406580024a5c1d3808a80bb338c02b40518cf20a7a025c5c1281a13f4693403d87764e1201bc01b01bd00d604e803500fa278201ac09d00fa1634506401f806e00d429a85dd058a080c1178001003e00f45fb895b0446087c6659213255a0194124801701de07b4951806d039500f6101822f0002007c0434035803e080c16b80eb006e01141178035007a023c1448bf7044608841408615229201141e0810905520f1c1dc8383032e367a01ed18f074d00d601b801f04060b5c1178001008a04dc01a808712b608845188317055614241c39319009500d6000821f00a20e9a00fc037079e0af409f8203006e08bc000809d057e129410387550e3e085415e829907a244cc01e8067006a0ce400f4035840608bc17883a700ba121401a833f252e080c233822f0002121c0e14035a52e00d202ec203006e08bc00083a900970ebc07e403d840608bc15e804b00ba0dac19c8289007901761788203006e08bc000805d01070ebc24280fc80bb080c117805d090e050a02ec0010751012e15e8203045e293c1d3403da236280428682b8806f00f4101822f043e08845fb8289006e012c30a805d058a2274041864916f20eec099408384060e940418a3080bb080c01e8bf7006e08bc10f804b0c2a0a24000809d04460b5c2ee813f00ba223c0fa80a3011611d202ec4670bd6181c4f189ff03620174099861f1435017632187cf0c8215c2025c03d040608bc110800117ee0a2401b805d058a11541038753106233b40258117022a260436995168097012c00390d5178a176202ec203045e000404e813f1422121402e40a59ede029472b40a3803a4a5ca5b408f85e20214034403d806e0bc48e38203045e000401e408785e201468e3803d813a02141454037857a0afc09f803d07ae2b2c10180d7006e45f43aa871f007a0a64117821500020274024805102a6007e1448345068e01d40ae85a3085e1dbc3cb801f13e20c140134051807a080c1178001013a0e941d682f10446014424283b510e60e4c1de91a708760e52028c087073e0ea41f483bd252e371455d94c0809339642e08e56807b012401e80210e2500f6024803d011e006c3894049807a01240fa801c8093080c117803d0136012410180d707c24f7c5288051039208340c54049840614ec02480a2814b2fac87b40a3876a033c05f82b10cc5026e6ea84071cb1023e0479178807b00f409f40519dfa102c82c403d8406012407b8051045e026c00e929710a20e7c1d0803d250230b204dc607003a130468687cd14210146565820301ee1bc43aa871f08aa026c8898e571ede4ec45f58051108a43dc8128d2921fd026e0af85c11ee23bf40bd8e58811f09dc64c8b50811b441c31b91108117027402cc843008f0fc4ac7403fa222011c77d403b800203f2006c067019a12ea002c001045e003400d80a3001a006c1dd803f011a00740b1800500b20004178826f001e3b8c754803b00cd010e289804280b30a2400f403f807e003407b82c7003604fa01fc00d003604fc0b1801d011a003402c808b03d20a9c178801b0136023c01f85130662113411f409b80022b6c147408f800209645a28bad18ea46943c8862f0205022e006828900ed0166006801b025204fa018c28900e9003600680df1ace0d1c06f400d801a01d405580df011a00740af802700b20fc419b80b715c2054c19c803081132f6c6708a07054e291404e821501120bc41d389e92b1e35643d1878705c20b9414c811b04f251d491c898281133384153809d003a0e9cac79136810b01dc178407f8dba2f6c4218d1f117d01f61d983f1148e29144f48a2b0be2187a03bcce1003d017651583f1117d)) (q (ReplayFast.packedGroup 6 0x1d2015d18100e9009605d8074804351a403a401f838e01d200dc09900e900661118074802f000c7cf401580063f9a009c0c300e9004603380072132423c06a810080170044009801b013a119c11682f100164a5c1a5803904220aec0ae808100fe011c00d809d002a01ec006401585e24a5c00d822d173a072a009c52b00230044233822f00020274178821f00164a5c1a5803902ba01fc0238003177e0272008c22f05e2087c00582b7045e000404e929700b208bc000834b02ba0d0415b8003169e08bc000809d048604fc16589551f76282c4fd811d145d002e005820f002a08b417880110026071c019807b00322e7407c4015801608b400882f1090a006c00a833f0676072a00ac4850036038c0e540138036020a008c52b00170044244800a8023000c117800100220b2c00982f1074a0eb45fb848505de00bc00a8017030a063c0788f270729005e00182ef005e0afc165834d10c2458ca0788571e563ea47e780e106f626ac8fe4015875a0bc424282ef005e009411183a7002a0cfc1fb86890932182200ac2bf069a458ca0783e0802751e4008c22f0016004419f82f1074e0eb4242822305de045416a81e100b5004600582f1090a0bbc117822317ee0eb41d0834d074e0004008853b00260af442481171141004e1a682d5061a0abc34486d4802312141d780b90395002e626822f05e20d341d08bf704460eec1c283831142318c424400987e201fa001c00307ae0022001c003001600445658e590776149c56580030036081c3a78e570e1217040748d268023002c0018acb0092057a005c3d10013002400e83d900120074101822f045600241e78ceb079e007494b800300ce2b2c7278e570ada34141c6852f1cb50026101822f0002002437887550f6a000c66f809a801300440228009040608bc2a880630016043c67188ba8017002c0088045040608bc000810f010a0aa40e5400b80220114004800b040608bc0008003003e4e1493e8a8f04de09e42108ce329a90046004813f0017080c117855100c6007c82483af270a54c493e8dc505120a0413f800b008a04dc059400b8406007c240822f0006019c16a853500262ab402e4009840608bc0008009001633ac37887550f6a337c00180671ca6393c3c58e56801700540048203045e000400183b9001646ac1d4400b808a019c1dc8a8f0142002c0084015801204fa005c10d0541002600480031596026a004c0090a6a002c02293190012002c1658203045e000401d80868017002429a8203045e000400583852632072c98b80848017080c117801f059e002c0044013868e180c032400ba546005c00a853500020ea41cf9297262e0ef41df83db05e20db40858161005e31ec2a54009840608bc00f82d5008a0b4400583832632000409b81cb00560022005c01f04060b4416a822f000203041cf83db00130bc41de83c106720d143c6889c8007000c1eb8003003a4a5c1758003001632dc101801d04260022005c003003a4a5c1b28203045e00b40018021040a1d543da87270e3e007494b801f05aa0f3c22a86f50012074c2439359077a203c0058c0b1d9a3bfc9918ef71b3a00fc0c18a3e8017302c76c4009800600841e7802d040a1d3c38487550e4e1c7c5658c0b00a5000e01e83d10026000c016801f040608bc5c9800122fa1d343a9874f0ec21de43c7870900960134565845b214e41f48888a9f011a13ec004800b038a0bdc15284fd05b20bec9c6848d04de08f4076404d840608bc03180011726007c53882d1297a387c0bc8acb01da41f417e83f8809700b401e83d104062e4c8be87550e3e004c565864d21f100f601e8013005a080c1178b93000245f43aa871f0e4e1ed46058efd19b23c6201ec02d040608bc00082050eaa1c7c393803d0096302c101822f0002027400182cb005a08143a787090ea61e3c3aa87ed0e3e1d343bc8013003e3c647878ed31dc63bc48d285c50b7e2a7c23284fb00de0bdc005804d01a20fc4152847306020bfc26c404b807a080c11780010006011400980c70c92012c04e86c906120fbc8d58a2505e2043c154404b807a192400980c7040608bc01fc001143500f60168203045e0004102874f0e121d54393871f0e9a1c140018045002600fc53c803c807f00b4101822f000208143a787090eaa1c9c38f874d0e0a004c01f83af007b302c01e403f807e080c1178001005a08143aa87270e3e302a01fc01f04060b44001802d045e0004102874f0e1201140098f1d1e323b4c77186310c3635f4781866f00c64e14144827f0ff628c201ecf191e0646943fb401380a2004c101803d04de2fdc14480610776080c11780011596004c016850f0e9a1d84001801f00960b2c01f804f00e601e404f8ccd0cca412a027c40f051d00fe565804f007d012e101822f00022b2c0288013005a143c3a787090c92050c02590a480c3080c117800100a2004c1db80c0807b080c11780510026007c01e800300a20184165808e80c3004c016850f00062594565874f0e122b44029405180061d74101822f0002004c016850f0e9e1c24565805104de2fdc0304051840601441178001010d0186025803e80a3000c5388203045e00040098ad100a1014e77f8ed91df6186c77a4051959600b4287874f0e12012c77d401380a6004c00383d1040608bc016852715a2) (q (ReplayFast.packedGroup 5 0xc8c6d0810b045e0854303809d0b46075442987750ede1d043cb8841000a27ec0088a2e800b27c41388a108007000467080010062000c0028009000e002c2378045095d002e0058000800f000401880070006001400e800d0c4e012c19c8131007601542958015002e15f411982dc801b0004018800b808a024a004c001008a178a002c001006201140018007000a0fc40af4005800200140348001068a2682003c001000e000c0208ce10045001e07b8003800200c404e804505150006004842500024a5c0f68113180e0034001822d04224f8409f8ce3171600944b2838d001632bc01980130802003c00340138002044c457815d0006084494b822d084a00240f68c0727c200941c6800d027e2e2c4b282cd01f621fc015803304621004003806b21260e7402f8b5913f5002e06f802680070034000811303da4a5c2128009002632dc0058389045e00641dd80030ad603d429a8038802700340008113252e037c6718026801b042c000c009084a007405e800b23a6313409f8013000208b41668965058200348ff801b003e2d3c033800700863ba456c401f80522b645c482650a25006e004813f021e045c01681ca801b002405e813f00022594166822d0026313400e800b084a00340078b4f00ce001c0218ee90ad500360098009017a04fc0008965045a10940248c4d003a002c00d800d1085006e00e8009169e001c1ca849708de15aa000c013001202f409f80fb020e31348e9801d001610941178057000202740ae8243003e519c044801b06ee000c4c08ad9096600e42378446803f02f4004822f075a004c626801d00160bbc00d802f000600e42b5401b80120eec05e4013801203cc05e4009809a121400e803f003e00dc2448467001600241168211041e00840ae8013003601fc01a807b001b007404e8047001900d6015839b0bfe07a200dd2330586006a009c04d090a00740058009041e004c010c22d08fe00fca3a9581012a049405780210079004e0268485091200dc04e8467115e057401a8009009a121401f8211006e4c0c0094009809a121400e800b045e0e9c0278091006e01341178485009e022404e848908ce00240ae404f890a122422e8037013a119c457815d006b01fc02380348037006c91982bb12c501360268037009e4a5c23d8113004f22bc16f89ff1436009c5088a132a160322027c0370751013601b80e68027072c00983f4802312dc08f400780ce001c0088ed700e24262025c26f011d003e00780748093037403a404584de01da01fc26f010900a601480748007000c0a0403d95b601d201dc26f09e900e600189548067161c03a402d8552) (ReplayFast.packedGroup 1 0x400191ab0002000c0b380f70002000c2429297029a00040018167090a00c48e3834502ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31910 : (runProg 6 (evenMask 217) (s31910,get4 s31910 0) p31910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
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
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h76 h84 h86 h88 h90 h101 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u90 (R u84 (R u76 Z1434 76) 84) 90)
  have u37 := (R u101 Z1871 101)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s31910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,Z7330,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5365 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2087,(R Z5994 u68 68),Z2087,Z2087⟩,⟨Z3002,(R Z6760 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),(R Z4297 u86 86),(R Z7602 u116 116),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z5496,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u76 Z2278 76),Z6136,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3201,Z6891,Z3201,Z3201⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4854,Z7757,(R (R Z480 u12 12) u26 26)⟩,⟨Z1454,Z5706,Z1454,Z1454⟩,⟨(R u49 Z2518 49),Z6316,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3316,(R Z7006 u116 116),Z3316,Z3316⟩⟩,⟨⟨Z708,(R Z5131 u106 106),Z708,Z708⟩,⟨(R Z1737 u38 38),(R Z5821 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2774 u38 38),Z6584,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3560,Z7163,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z7352,(R u65 Z29 65)⟩,⟨(R u84 Z949 84),(R Z5393 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2140,(R Z6028 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3062 127),(R Z6792 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z284,(R Z4758 u36 36),(R Z7647 u92 92),Z284⟩,⟨(R Z1257 u26 26),(R Z5612 u36 36),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2344,(R Z6188 u92 92),Z2344,Z2344⟩,⟨Z3226,(R Z6914 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z531 15),Z4879,(R Z7843 u116 116),(R u15 Z531 15)⟩,⟨Z1499,Z5731,Z1499,Z1499⟩,⟨(R u49 Z2545 49),Z6446,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R Z7041 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R Z5153 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R Z5838 u106 106),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6672,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,Z7198,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R Z7429 u92 92),(R u65 Z68 65)⟩,⟨Z1063,(R Z5411 u86 86),Z1063,Z1063⟩,⟨Z2156,Z6067,Z2156,Z2156⟩,⟨Z3100,(R Z6829 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z344 79),(R Z4793 u86 86),(R Z7683 u92 92),(R u79 Z344 79)⟩,⟨(R u90 Z1322 90),Z5646,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u102 Z2376 102),(R Z6222 u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3251 127),Z6937,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4897,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u90 Z1533 90),(R (R Z5761 u36 36) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2597 49),Z6496,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7078,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),Z5179,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u101 Z1901 101) 102),Z5856,(R u102 (R u101 Z1901 101) 102),(R u102 (R u101 Z1901 101) 102)⟩,⟨(R u40 Z2871 40),(R Z6708 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3689,Z7243,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R Z7483 u116 116),(R u65 Z129 65)⟩,⟨Z1094,(R Z5454 u36 36),Z1094,Z1094⟩,⟨Z2238,Z6100,Z2238,Z2238⟩,⟨(R u127 Z3154 127),(R Z6870 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4828 u36 36),Z7723,(R u1 Z414 1)⟩,⟨Z1363,(R Z5668 u36 36),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6260,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R Z5085 u86 86),Z669,Z669⟩,⟨(R Z1627 u24 24),(R Z5777 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6548,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3517,Z7124,Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5341 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5956 u68 68),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2953 113),(R Z6731 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3719,Z7282,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R Z7338 u92 92),(R u1 Z8 1)⟩,⟨(R Z887 u20 20),(R Z5370 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2121,(R Z6011 u68 68),Z2121,Z2121⟩,⟨(R Z3012 u106 106),(R Z6764 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z250,(R Z4577 u36 36),(R Z7630 u116 116),Z250⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5506,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u76 Z2288 76),Z6156,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3209,Z6899,Z3209,Z3209⟩⟩,⟨⟨(R Z484 u26 26),Z4858,Z7762,(R Z484 u26 26)⟩,⟨Z1478,(R Z5711 u36 36),Z1478,Z1478⟩,⟨(R u113 Z2527 113),Z6336,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,Z7026,Z3320,Z3320⟩⟩,⟨⟨Z714,Z5137,Z714,Z714⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨(R Z2779 u38 38),Z6595,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3579,Z7169,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,Z7361,(R u1 Z36 1)⟩,⟨(R u84 Z953 84),(R (R Z5397 u86 86) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2144,Z6035,Z2144,Z2144⟩,⟨Z3073,(R (R Z6815 u68 68) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R Z294 u86 86),Z4763,(R Z7651 u92 92),(R Z294 u86 86)⟩,⟨(R u90 Z1264 90),(R Z5616 u36 36),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2352,Z6195,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z6920 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4884 u106 106),(R Z7849 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1504,(R Z5735 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R Z6454 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,Z7048,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),(R Z5165 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u97 97),(R Z5844 u106 106),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z2834 127),Z6687,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,Z7223,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3859,(R Z7433 u92 92),(R Z87 u68 68)⟩,⟨(R Z1070 u86 86),(R Z5415 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,Z6083,Z2189,Z2189⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6836 u68 68) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4797 u86 86),(R Z7687 u92 92),(R u40 Z357 40)⟩,⟨(R u90 Z1332 90),Z5651,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u102 Z2388 102),Z6226,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3255 127),Z6945,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4901,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,(R Z5765 u36 36),Z1542,Z1542⟩,⟨(R u113 Z2632 113),Z6520,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z7096,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),Z5186,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u101 Z1917 101),Z5860,(R u101 Z1917 101),(R u101 Z1917 101)⟩,⟨(R u88 Z2889 88),(R Z6714 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3694,Z7247,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3883,Z7488,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1098 u24 24),(R Z5469 u36 36),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨(R u127 Z3165 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4837,(R Z7727 u116 116),(R u65 Z437 65)⟩,⟨Z1382,Z5683,Z1382,Z1382⟩,⟨Z2477,(R Z6282 u116 116),Z2477,Z2477⟩,⟨(R u63 Z3273 63),Z6986,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R Z5092 u36 36),Z689,Z689⟩,⟨(R Z1631 u24 24),(R Z5781 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6558 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,Z7131,Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5348 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2028 u104 104),(R Z5964 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,(R Z6737 u68 68),Z2961,Z2961⟩,⟨Z3726,Z7286,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R Z7342 u92 92),(R u1 Z18 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z6018 u68 68) u116 116),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u63 Z3037 63),(R Z6777 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4635,(R Z7637 u92 92),(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5593,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2317 u37 37),Z6164,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3215,Z6904,Z3215,Z3215⟩⟩,⟨⟨(R u90 Z491 90),(R Z4863 u36 36),(R Z7766 u116 116),(R u90 Z491 90)⟩,⟨Z1482,(R Z5715 u36 36),Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z6344,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7030,Z3325,Z3325⟩⟩,⟨⟨Z718,Z5144,Z718,Z718⟩,⟨(R Z1789 u36 36),Z5830,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2790,Z6659,Z2790,Z2790⟩,⟨Z3586,Z7177,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7391,(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5402 u86 86) u106 106),Z1023,Z1023⟩,⟨Z2148,Z6044,Z2148,Z2148⟩,⟨Z3086,(R (R Z6819 u68 68) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z317 15),Z4767,(R (R Z7675 u92 92) u116 116),(R u15 Z317 15)⟩,⟨(R u90 Z1271 90),Z5631,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2360,Z6200,Z2360,Z2360⟩,⟨(R u63 Z3238 63),Z6927,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4888 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1514,Z5743,Z1514,Z1514⟩,⟨(R u113 Z2573 113),(R Z6471 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3413,Z7052,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z739 15),Z5169,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5848 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2847 127),Z6696,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3635,(R Z7229 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,Z7442,(R u1 Z91 1)⟩,⟨Z1075,Z5432,Z1075,Z1075⟩,⟨Z2215,(R Z6089 u116 116),Z2215,Z2215⟩,⟨(R u63 Z3125 63),(R Z6842 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u40 Z371 40),Z4805,(R Z7694 u116 116),(R u40 Z371 40)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5656 u106 106),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R Z2397 u106 106),Z6231,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3260 127),(R Z6968 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5076 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5769 u36 36) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6530,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z7112 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z757 79),Z5190,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u101 Z1957 101) 102),Z5868,(R u102 (R u101 Z1957 101) 102),(R u102 (R u101 Z1957 101) 102)⟩,⟨(R u49 Z2920 49),(R (R Z6719 u68 68) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3701,(R Z7254 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z3987 u86 86),Z7583,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R Z5481 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2263 u36 36),Z6120,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3182,(R (R Z6882 u68 68) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z447 65),Z4845,(R Z7731 u116 116),(R u65 Z447 65)⟩,⟨(R Z1390 u92 92),(R Z5692 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2503,Z6292,Z2503,Z2503⟩,⟨(R u127 Z3293 127),Z6990,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,(R Z5117 u36 36),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5785 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u101 Z2738 101) 113),Z6562,(R u113 (R u101 Z2738 101) 113),(R u113 (R u101 Z2738 101) 113)⟩,⟨Z3539,Z7135,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5353 u36 36) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z2050 40),(R Z5980 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2977,(R Z6746 u68 68),Z2977,Z2977⟩,⟨Z3733,(R Z7290 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z7348,(R u65 Z24 65)⟩,⟨Z935,(R (R Z5379 u36 36) u86 86),Z935,Z935⟩,⟨(R Z2135 u97 97),(R Z6023 u68 68),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3051 127),(R Z6783 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4752 u86 86),(R Z7641 u92 92),(R Z273 u38 38)⟩,⟨Z1235,Z5604,Z1235,Z1235⟩,⟨(R u101 Z2329 101),Z6174,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3221,Z6908,Z3221,Z3221⟩⟩,⟨⟨(R u90 Z502 90),(R Z4867 u36 36),Z7836,(R u90 Z502 90)⟩,⟨Z1494,Z5727,Z1494,Z1494⟩,⟨Z2541,Z6412,Z2541,Z2541⟩,⟨Z3352,(R Z7034 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z722,(R Z5149 u36 36),Z722,Z722⟩,⟨Z1799,Z5834,Z1799,Z1799⟩,⟨(R Z2801 u86 86),Z6667,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3595,Z7192,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7422,(R u1 Z44 1)⟩,⟨Z1032,(R Z5407 u86 86),Z1032,Z1032⟩,⟨Z2152,Z6062,Z2152,Z2152⟩,⟨Z3092,(R (R Z6825 u68 68) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z335 79),(R Z4788 u86 86),(R (R Z7679 u92 92) u116 116),(R u79 Z335 79)⟩,⟨Z1287,(R Z5636 u106 106),Z1287,Z1287⟩,⟨(R Z2369 u38 38),Z6215,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3247 63),Z6931,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4893,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R u90 Z1527 90),Z5749,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2577 113),(R Z6488 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3451,Z7062,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),(R Z5175 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5852 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2855,(R Z6703 u116 116),Z2855,Z2855⟩,⟨Z3642,(R Z7236 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,Z7451,(R u1 Z104 1)⟩,⟨Z1084,(R Z5444 u36 36),Z1084,Z1084⟩,⟨Z2223,Z6094,Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R Z6846 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4809,Z7703,(R (R Z401 u68 68) u104 104)⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6248 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6972 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5081 u86 86) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5773 u36 36) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2669 u20 20),Z6535,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3498,(R Z7117 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z762 15),(R Z5315 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1967 102),Z5872,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2943 113),(R Z6726 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3708,(R Z7262 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4045,Z7587,(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R Z5490 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2274,Z6130,Z2274,Z2274⟩,⟨Z3197,Z6886,Z3197,Z3197⟩⟩,⟨⟨Z455,(R Z4849 u36 36),Z7739,Z455⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),Z5702,(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u49 Z2510 49),Z6310,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),Z6997,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,Z5126,Z702,Z702⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5817 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 (R u101 Z2745 101) 113),Z6567,(R u113 (R u101 Z2745 101) 113),(R u113 (R u101 Z2745 101) 113)⟩,⟨Z3553,Z7158,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5360 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5988 u68 68),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R Z2990 u26 26),(R (R Z6752 u68 68) u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3741,Z7296,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7331,(R u1 Z4 1)⟩,⟨Z864,(R (R Z5366 u86 86) u106 106),Z864,Z864⟩,⟨Z2104,(R Z5995 u68 68),Z2104,Z2104⟩,⟨(R u90 Z3004 90),(R (R Z6761 u68 68) u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4301 u86 86),Z7604,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1165 88),Z5503,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2285,Z6148,Z2285,Z2285⟩,⟨Z3202,Z6895,Z3202,Z3202⟩⟩,⟨⟨(R Z481 u12 12),Z4855,Z7758,(R Z481 u12 12)⟩,⟨Z1468,Z5707,Z1468,Z1468⟩,⟨(R u49 Z2524 49),Z6328,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7007,Z3317,Z3317⟩⟩,⟨⟨Z709,Z5134,Z709,Z709⟩,⟨(R u102 Z1750 102),(R Z5822 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2776 u38 38),Z6587,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3561,Z7165,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,Z7356,(R u65 Z31 65)⟩,⟨(R u84 Z950 84),(R Z5394 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2141,Z6031,Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4760,(R Z7648 u92 92),(R u102 Z286 102)⟩,⟨(R Z1259 u26 26),(R Z5613 u36 36),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2348,Z6190,Z2348,Z2348⟩,⟨Z3227,Z6915,Z3227,Z3227⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4881,Z7845,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1500,(R Z5732 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,Z7042,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z729 15),(R Z5154 u36 36),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1811,(R Z5840 u106 106),Z1811,Z1811⟩,⟨(R u63 Z2815 63),Z6675,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,(R Z7199 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R Z7430 u92 92),(R u65 Z69 65)⟩,⟨Z1064,(R Z5412 u86 86),Z1064,Z1064⟩,⟨Z2159,Z6068,Z2159,Z2159⟩,⟨Z3109,(R Z6830 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z346 79),(R Z4794 u86 86),(R Z7684 u92 92),(R u79 Z346 79)⟩,⟨(R u90 Z1323 90),Z5647,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2378,(R Z6223 u116 116),Z2378,Z2378⟩,⟨(R u127 Z3252 127),Z6942,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4898,(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1536,(R Z5762 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6499,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7079 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),Z5180,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R u101 Z1905 101) 102),Z5857,(R u102 (R u101 Z1905 101) 102),(R u102 (R u101 Z1905 101) 102)⟩,⟨(R u40 Z2873 40),Z6711,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3690,Z7244,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,Z7484,(R u65 Z130 65)⟩,⟨Z1095,(R Z5457 u106 106),Z1095,Z1095⟩,⟨Z2240,Z6102,Z2240,Z2240⟩,⟨(R u127 Z3162 127),(R Z6872 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4831 u106 106),(R Z7724 u116 116),(R u1 Z415 1)⟩,⟨Z1364,(R Z5669 u36 36),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6980 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,(R Z5086 u86 86),Z671,Z671⟩,⟨(R Z1628 u24 24),(R Z5778 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,Z6551,Z2700,Z2700⟩,⟨Z3521,(R Z7125 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5342 u36 36) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,(R Z5959 u68 68),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z6732 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3722,Z7283,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R Z7339 u92 92),(R u1 Z9 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5371 u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2122,(R Z6014 u68 68),Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R (R Z6767 u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z255,(R Z4579 u36 36),(R Z7631 u116 116),Z255⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5507,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2289 u106 106),(R Z6159 u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3210,Z6900,Z3210,Z3210⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4860 u36 36),(R Z7763 u116 116),(R (R Z485 u12 12) u26 26)⟩,⟨Z1479,(R Z5712 u36 36),Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z6338 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,Z7027,Z3321,Z3321⟩⟩,⟨⟨Z715,(R Z5138 u36 36),Z715,Z715⟩,⟨(R Z1786 u36 36),Z5827,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2781,Z6596,Z2781,Z2781⟩,⟨Z3581,(R Z7170 u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,Z7369,(R u1 Z37 1)⟩,⟨Z969,(R (R Z5399 u86 86) u106 106),Z969,Z969⟩,⟨Z2145,Z6036,Z2145,Z2145⟩,⟨Z3079,(R Z6816 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z308 15),Z4764,(R Z7658 u92 92),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),(R Z5625 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2354,Z6196,Z2354,Z2354⟩,⟨(R u63 Z3233 63),Z6921,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4885 u106 106),(R Z7850 u116 116),(R u79 Z550 79)⟩,⟨Z1508,(R Z5737 u106 106),Z1508,Z1508⟩,⟨(R u49 Z2550 49),(R Z6456 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,Z7049,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z734 15),Z5166,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u97 97),(R Z5845 u106 106),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2837 127),(R Z6691 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,Z7226,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z7434,Z88⟩,⟨(R Z1071 u86 86),(R Z5416 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2210,Z6084,Z2210,Z2210⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6837 u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4798 u86 86),Z7691,(R u40 Z360 40)⟩,⟨(R u90 Z1333 90),Z5652,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u102 Z2389 102),Z6227,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3257 127),Z6960,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4902,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1545 90),(R Z5766 u36 36),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2633 113),(R Z6522 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7106,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z753 79),Z5187,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5863,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨(R u88 Z2900 88),(R Z6715 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3696,Z7251,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3884,(R (R Z7575 u92 92) u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1100 u24 24),(R Z5470 u36 36),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2245,Z6108,Z2245,Z2245⟩,⟨(R u127 Z3166 127),(R Z6876 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4838,Z7728,(R u65 Z440 65)⟩,⟨Z1387,Z5684,Z1387,Z1387⟩,⟨Z2492,Z6288,Z2492,Z2492⟩,⟨(R u63 Z3274 63),Z6987,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z690,(R Z5095 u106 106),Z690,Z690⟩,⟨(R u88 Z1646 88),(R Z5782 u36 36),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2731 113),(R Z6559 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3533,Z7132,Z3533,Z3533⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5349 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z2038 40),(R Z5968 u68 68),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2965,(R Z6738 u68 68),Z2965,Z2965⟩,⟨Z3727,(R Z7287 u116 116),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,Z7343,(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R (R Z5376 u36 36) u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z6019 u68 68) u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3045 127),(R Z6778 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4694,(R Z7638 u92 92),(R Z270 u38 38)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5596,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2318,Z6167,Z2318,Z2318⟩,⟨Z3216,(R Z6905 u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u76 Z496 76),(R Z4864 u36 36),(R Z7767 u116 116),(R u76 Z496 76)⟩,⟨Z1490,(R Z5716 u36 36),Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6348,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7031 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z719,Z5145,Z719,Z719⟩,⟨Z1796,Z5831,Z1796,Z1796⟩,⟨(R u102 Z2791 102),Z6660,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3587,Z7186,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R Z7395 u116 116),(R u1 Z41 1)⟩,⟨Z1025,(R Z5404 u86 86),Z1025,Z1025⟩,⟨Z2149,Z6052,Z2149,Z2149⟩,⟨Z3087,(R (R Z6820 u68 68) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z320 15),(R Z4784 u86 86),(R Z7676 u92 92),(R u15 Z320 15)⟩,⟨Z1273,(R Z5633 u106 106),Z1273,Z1273⟩,⟨Z2361,Z6210,Z2361,Z2361⟩,⟨(R u63 Z3239 63),Z6928,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4890,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1515,Z5746,Z1515,Z1515⟩,⟨(R u113 Z2574 113),(R Z6472 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3417,(R Z7056 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z741 15),(R Z5172 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5849 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2849 127),Z6699,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3637,(R Z7233 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,Z7443,(R u1 Z92 1)⟩,⟨Z1081,(R Z5433 u36 36),Z1081,Z1081⟩,⟨Z2217,(R Z6090 u116 116),Z2217,Z2217⟩,⟨(R u63 Z3126 63),(R Z6843 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4806 u106 106),Z7695,(R Z374 u24 24)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5658,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z6969,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5077 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5770 u36 36) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2645 u116 116),Z6531,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3493,(R Z7114 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z758,Z5191,Z758,Z758⟩,⟨(R u102 (R u101 Z1958 101) 102),Z5869,(R u102 (R u101 Z1958 101) 102),(R u102 (R u101 Z1958 101) 102)⟩,⟨(R u49 Z2921 49),(R Z6720 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3703,Z7255,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z194,(R Z4023 u106 106),Z7584,Z194⟩,⟨(R Z1151 u24 24),Z5484,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6124 u92 92),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3194,(R Z6883 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4846,Z7732,(R u65 Z449 65)⟩,⟨(R Z1392 u92 92),Z5693,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2504 u104 104),(R Z6304 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3294 127),Z6991,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z695,(R Z5120 u106 106),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5786 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6563,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,Z7136,Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5355 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5982 u68 68) u92 92),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z2986,(R Z6747 u68 68),Z2986,Z2986⟩,⟨Z3735,(R Z7291 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,Z7349,(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R (R Z5380 u36 36) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2137,(R Z6024 u68 68),Z2137,Z2137⟩,⟨(R u127 Z3056 127),(R Z6788 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z275,Z4753,(R Z7642 u92 92),Z275⟩,⟨Z1247,Z5607,Z1247,Z1247⟩,⟨(R u101 Z2330 101),Z6175,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3222,Z6911,Z3222,Z3222⟩⟩,⟨⟨Z512,(R Z4876 u106 106),(R Z7837 u116 116),Z512⟩,⟨Z1495,Z5728,Z1495,Z1495⟩,⟨(R u49 Z2542 49),Z6416,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,(R Z7035 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z723,(R (R Z5150 u36 36) u106 106),Z723,Z723⟩,⟨Z1800,Z5835,Z1800,Z1800⟩,⟨Z2806,Z6668,Z2806,Z2806⟩,⟨Z3596,Z7193,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R Z7423 u92 92),(R u1 Z45 1)⟩,⟨Z1038,(R Z5408 u86 86),Z1038,Z1038⟩,⟨Z2153,Z6063,Z2153,Z2153⟩,⟨Z3093,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4789 u36 36) u86 86),(R Z7680 u92 92),(R u79 Z340 79)⟩,⟨(R u90 Z1319 90),(R Z5637 u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2370 u38 38),Z6218,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3248 127),(R Z6934 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4894,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1529,Z5750,Z1529,Z1529⟩,⟨(R Z2593 u116 116),(R Z6492 u92 92),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3452,Z7066,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),(R Z5176 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5853,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2859,(R Z6704 u116 116),Z2859,Z2859⟩,⟨Z3645,(R Z7237 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,Z7452,(R u65 Z126 65)⟩,⟨Z1085,Z5449,Z1085,Z1085⟩,⟨Z2224,Z6095,Z2224,Z2224⟩,⟨(R u127 Z3151 127),(R Z6847 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,Z4810,Z7719,Z406⟩,⟨Z1343,Z5662,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6250,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6973 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5082 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5774 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6536,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3500,Z7118,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5317 u36 36) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1968 102),Z5951,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2946 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3710,Z7263,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4047,(R Z7594 u116 116),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R Z5491 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u76 Z2275 76),Z6131,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3198,Z6888,Z3198,Z3198⟩⟩,⟨⟨Z459,Z4851,Z7754,Z459⟩,⟨Z1447,Z5703,Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3298 127),(R Z6998 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z703,Z5127,Z703,Z703⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5818 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2753,Z6568,Z2753,Z2753⟩,⟨Z3555,Z7159,Z3555,Z3555⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2083,(R Z5990 u68 68),Z2083,Z2083⟩,⟨Z2992,(R Z6753 u68 68),Z2992,Z2992⟩,⟨Z3745,(R Z7304 u116 116),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R Z7332 u92 92),(R u1 Z5 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5367 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2105,(R Z5996 u68 68),Z2105,Z2105⟩,⟨(R u90 Z3006 90),(R Z6762 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R Z4303 u86 86),Z7626,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1167,Z5504,Z1167,Z1167⟩,⟨(R u76 Z2286 76),Z6151,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3203,Z6896,Z3203,Z3203⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4856,Z7759,(R (R Z482 u12 12) u26 26)⟩,⟨Z1470,(R Z5709 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6331,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,Z7008,Z3318,Z3318⟩⟩,⟨⟨Z711,Z5135,Z711,Z711⟩,⟨(R u102 Z1751 102),Z5823,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2777 u38 38),Z6588,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3572,(R Z7167 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3810,(R Z7359 u116 116),(R (R u65 Z34 65) u97 97)⟩,⟨(R u84 Z951 84),(R Z5395 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2142,Z6032,Z2142,Z2142⟩,⟨Z3068,(R Z6807 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u102 Z288 102),(R Z4761 u106 106),(R (R Z7649 u92 92) u116 116),(R u102 Z288 102)⟩,⟨(R Z1260 u26 26),(R Z5614 u36 36),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2349,Z6191,Z2349,Z2349⟩,⟨Z3228,Z6916,Z3228,Z3228⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4882,(R Z7846 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1502,(R Z5733 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2547 49),(R Z6450 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,Z7043,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),(R Z5155 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u97 97),(R Z5842 u106 106),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u63 Z2824 63),(R Z6679 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3617,Z7200,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R (R Z7431 u92 92) u116 116),(R u65 Z70 65)⟩,⟨Z1065,(R Z5413 u86 86),Z1065,Z1065⟩,⟨Z2160,Z6079,Z2160,Z2160⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6833 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z349,(R Z4795 u86 86),(R (R Z7685 u92 92) u116 116),Z349⟩,⟨(R u90 Z1324 90),Z5648,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2382 102),(R Z6224 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3253 127),(R Z6943 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4899,Z618,Z618⟩,⟨(R u90 Z1538 90),(R Z5763 u36 36),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2608 49),Z6512,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3460,Z7080,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z750 79),Z5183,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u101 Z1906 101) 102),Z5858,(R u102 (R u101 Z1906 101) 102),(R u102 (R u101 Z1906 101) 102)⟩,⟨(R u40 Z2876 40),Z6712,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3691,(R Z7245 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3881,(R Z7486 u116 116),(R Z139 u68 68)⟩,⟨Z1096,Z5460,Z1096,Z1096⟩,⟨Z2241,Z6103,Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z6873 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4832,Z7725,(R u1 Z426 1)⟩,⟨Z1366,(R Z5670 u36 36),Z1366,Z1366⟩,⟨Z2454,Z6276,Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R Z6981 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z678,(R Z5087 u86 86),Z678,Z678⟩,⟨Z1629,(R Z5779 u36 36),Z1629,Z1629⟩,⟨(R u49 Z2705 49),Z6555,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3527,Z7126,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z787 79),(R Z5344 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u101 Z2015 101),(R Z5960 u68 68),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R u113 Z2956 113),(R Z6735 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3724,(R Z7284 u116 116),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R (R Z7340 u92 92) u116 116),(R u1 Z11 1)⟩,⟨(R Z889 u26 26),(R Z5372 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2125,(R Z6015 u68 68),Z2125,Z2125⟩,⟨(R u63 Z3025 63),(R Z6768 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z261,Z4633,Z7632,Z261⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5508,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2295,(R Z6160 u116 116),Z2295,Z2295⟩,⟨Z3212,Z6901,Z3212,Z3212⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4861 u36 36) u106 106),Z7764,(R u76 Z486 76)⟩,⟨Z1480,(R Z5713 u36 36),Z1480,Z1480⟩,⟨(R u113 Z2531 113),(R Z6340 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,(R Z7028 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z716,Z5140,Z716,Z716⟩,⟨(R Z1787 u36 36),Z5828,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 Z2782 102),Z6600,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3582,(R Z7171 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,Z7387,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5400 u86 86) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2146,Z6040,Z2146,Z2146⟩,⟨Z3080,(R Z6817 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z309 15),Z4765,(R Z7673 u92 92),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),Z5626,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2355,Z6198,Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z6922,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4886 u106 106),Z7851,(R u79 Z551 79)⟩,⟨Z1509,Z5738,Z1509,Z1509⟩,⟨(R u49 Z2551 49),(R Z6459 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R Z7050 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),Z5167,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1817 u97 97),(R Z5846 u106 106),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2840 127),(R Z6692 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R Z7227 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,Z7440,(R u1 Z89 1)⟩,⟨(R Z1072 u86 86),(R Z5417 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2212,Z6087,Z2212,Z2212⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6838 u68 68),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u40 Z366 40),Z4801,Z7692,(R u40 Z366 40)⟩,⟨(R u90 Z1334 90),(R Z5653 u36 36),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2390,Z6228,Z2390,Z2390⟩,⟨(R u127 Z3258 127),Z6961,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4903,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1550 u86 86),(R Z5767 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2634 113),(R Z6524 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R Z7107 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),Z5188,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 (R u101 Z1955 101) 102),Z5864,(R u102 (R u101 Z1955 101) 102),(R u102 (R u101 Z1955 101) 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6716 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3697,Z7252,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3885,(R Z7577 u92 92),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1102 u24 24),(R Z5471 u36 36),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2248,Z6111,Z2248,Z2248⟩,⟨Z3175,(R Z6880 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),(R Z4839 u36 36),Z7729,(R u65 Z441 65)⟩,⟨(R Z1388 u92 92),(R Z5688 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2501 u104 104),Z6290,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3291 127),Z6988,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z691,Z5098,Z691,Z691⟩,⟨(R u88 Z1647 88),(R Z5783 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 (R u101 Z2732 101) 113),(R Z6560 u116 116),(R u113 (R u101 Z2732 101) 113),(R u113 (R u101 Z2732 101) 113)⟩,⟨Z3536,Z7133,Z3536,Z3536⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5351 u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u40 Z2039 40),(R Z5970 u68 68),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2966,(R Z6742 u68 68),Z2966,Z2966⟩,⟨Z3730,Z7288,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,Z7344,(R u65 Z20 65)⟩,⟨Z917,(R (R Z5377 u36 36) u86 86),Z917,Z917⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z6020 u68 68) u116 116),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4709,(R Z7639 u92 92),(R Z271 u38 38)⟩,⟨(R u88 Z1228 88),(R Z5598 u36 36),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2319 u37 37),Z6168,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3218,Z6906,Z3218,Z3218⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4865 u36 36),Z7768,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1491,(R Z5725 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6406,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,Z7032,Z3328,Z3328⟩⟩,⟨⟨Z720,Z5146,Z720,Z720⟩,⟨Z1797,Z5832,Z1797,Z1797⟩,⟨(R u102 Z2793 102),(R Z6663 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3589,(R Z7190 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,Z7397,(R u1 Z42 1)⟩,⟨Z1026,(R Z5405 u86 86),Z1026,Z1026⟩,⟨Z2150,(R Z6056 u92 92),Z2150,Z2150⟩,⟨Z3089,(R (R Z6823 u68 68) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z328 79),(R Z4786 u86 86),(R Z7677 u92 92),(R u79 Z328 79)⟩,⟨Z1274,(R Z5634 u106 106),Z1274,Z1274⟩,⟨Z2364,Z6211,Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R Z6929 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4891,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1516,Z5747,Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R Z6475 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,Z7057,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),(R Z5173 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5850 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2850 127),Z6700,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3639,(R Z7234 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,Z7449,(R u1 Z100 1)⟩,⟨Z1082,(R Z5436 u106 106),Z1082,Z1082⟩,⟨Z2218,(R Z6091 u116 116),Z2218,Z2218⟩,⟨(R u63 Z3127 63),(R Z6844 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4807,Z7696,(R u88 Z382 88)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5659,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6244,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z6970,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5078 u36 36) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5771 u36 36) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,Z6532,Z2658,Z2658⟩,⟨Z3495,(R (R Z7115 u92 92) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z760 15),Z5192,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 (R u101 Z1959 101) 102),Z5870,(R u102 (R u101 Z1959 101) 102),(R u102 (R u101 Z1959 101) 102)⟩,⟨(R u49 Z2932 49),(R Z6721 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3704,Z7256,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4033,(R Z7585 u116 116),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R Z5488 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6127,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3195,Z6884,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),Z4847,Z7737,(R u65 Z450 65)⟩,⟨Z1401,Z5699,Z1401,Z1401⟩,⟨(R Z2505 u104 104),Z6307,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3295 127),Z6992,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z696,Z5123,Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5787 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u101 Z2743 101) 113),Z6564,(R u113 (R u101 Z2743 101) 113),(R u113 (R u101 Z2743 101) 113)⟩,⟨Z3542,(R Z7142 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5356 u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5984 u68 68) u92 92),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z2987 u26 26),(R Z6748 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3737,Z7292,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7350 u116 116),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R (R Z5381 u36 36) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2138,(R Z6026 u68 68),Z2138,Z2138⟩,⟨(R u127 Z3057 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4756,(R Z7643 u92 92),(R u102 Z277 102)⟩,⟨Z1254,(R Z5609 u36 36),Z1254,Z1254⟩,⟨(R u101 Z2339 101),Z6176,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3224,Z6912,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z524 15),Z4877,Z7839,(R u15 Z524 15)⟩,⟨Z1496,Z5729,Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6428,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,Z7036,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),(R Z5151 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1801,Z5836,Z1801,Z1801⟩,⟨(R u63 Z2808 63),Z6670,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,Z7196,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R Z7424 u92 92),(R u65 Z66 65)⟩,⟨Z1046,(R Z5409 u86 86),Z1046,Z1046⟩,⟨Z2154,Z6064,Z2154,Z2154⟩,⟨Z3094,(R (R Z6827 u68 68) u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z341 79),(R Z4791 u86 86),(R Z7681 u92 92),(R u79 Z341 79)⟩,⟨(R u90 Z1320 90),Z5638,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2372 u38 38),Z6219,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3249 127),Z6935,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4895,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1530,Z5751,Z1530,Z1530⟩,⟨Z2594,Z6494,Z2594,Z2594⟩,⟨Z3454,Z7067,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z746 79),(R Z5177 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u101 Z1899 101) 102),Z5854,(R u102 (R u101 Z1899 101) 102),(R u102 (R u101 Z1899 101) 102)⟩,⟨(R u40 Z2862 40),(R Z6706 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3647,Z7238,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,Z7459,(R u65 Z127 65)⟩,⟨Z1086,Z5450,Z1086,Z1086⟩,⟨Z2236,Z6096,Z2236,Z2236⟩,⟨(R u127 Z3152 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4811,(R Z7720 u116 116),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z5665 u36 36) u106 106),Z1344,Z1344⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6255,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6977 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5083 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5775 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6546,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3503,Z7119,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5320 u86 86) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1969 102),(R Z5954 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2947 113),(R Z6729 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3716,Z7279,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4126 u86 86),Z7595,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 Z1159 88),(R Z5492 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2276,Z6132,Z2276,Z2276⟩,⟨Z3199,(R Z6889 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z466,(R Z4852 u106 106),Z7755,Z466⟩,⟨Z1452,Z5704,Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6312,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),Z6999,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z705,(R Z5128 u36 36),Z705,Z705⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5819 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2768,Z6580,Z2768,Z2768⟩,⟨Z3557,(R Z7160 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5362 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2084,(R Z5991 u68 68),Z2084,Z2084⟩,⟨(R u90 Z2995 90),(R Z6754 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3746,Z7306,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R Z7334 u92 92),(R u1 Z6 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5369 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2108,(R Z6008 u68 68),Z2108,Z2108⟩,⟨(R u90 Z3009 90),(R Z6763 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z247,Z4423,Z7629,Z247⟩,⟨Z1181,Z5505,Z1181,Z1181⟩,⟨(R u76 Z2287 76),Z6155,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3208,(R Z6898 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4857,Z7761,(R (R Z483 u12 12) u26 26)⟩,⟨Z1471,(R (R Z5710 u36 36) u106 106),Z1471,Z1471⟩,⟨(R u113 Z2526 113),Z6335,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,Z7023,Z3319,Z3319⟩⟩,⟨⟨Z712,Z5136,Z712,Z712⟩,⟨(R (R Z1762 u97 97) u106 106),Z5824,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R Z2778 u38 38),Z6594,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3575,Z7168,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3811,Z7360,Z35⟩,⟨(R u84 Z952 84),(R Z5396 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2143,Z6034,Z2143,Z2143⟩,⟨Z3071,(R Z6814 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z291 102),Z4762,(R Z7650 u92 92),(R u102 Z291 102)⟩,⟨(R u90 Z1262 90),(R Z5615 u36 36),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2351,Z6194,Z2351,Z2351⟩,⟨Z3229,Z6919,Z3229,Z3229⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4883 u106 106),Z7848,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1503,(R Z5734 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R Z6452 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,Z7047,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),(R Z5156 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u97 97),(R Z5843 u106 106),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u63 Z2826 63),Z6683,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3618,Z7201,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R Z7432 u92 92),(R u65 Z71 65)⟩,⟨Z1069,(R Z5414 u86 86),Z1069,Z1069⟩,⟨Z2162,Z6080,Z2162,Z2162⟩,⟨(R Z3120 u92 92),(R Z6834 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z353,(R Z4796 u86 86),(R (R Z7686 u92 92) u116 116),Z353⟩,⟨(R u90 Z1331 90),Z5649,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u102 Z2383 102),Z6225,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3254 127),Z6944,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4900,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 Z1539 90),(R Z5764 u36 36),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2610 49),Z6519,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,Z7081,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z751 79),Z5184,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u101 Z1907 101) 102),Z5859,(R u102 (R u101 Z1907 101) 102),(R u102 (R u101 Z1907 101) 102)⟩,⟨(R Z2881 u24 24),(R Z6713 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3692,Z7246,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3882,(R Z7487 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1097 u24 24),(R (R Z5466 u36 36) u106 106),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2242,Z6104,Z2242,Z2242⟩,⟨(R u127 Z3164 127),(R Z6874 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4834,Z7726,(R u65 Z434 65)⟩,⟨Z1367,(R Z5671 u36 36),Z1367,Z1367⟩,⟨(R u40 Z2465 40),Z6280,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3272 63),Z6982,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z688,Z5090,Z688,Z688⟩,⟨(R Z1630 u24 24),(R Z5780 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),Z6556,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3528,Z7127,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5345 u86 86) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u101 Z2016 101),(R Z5962 u68 68),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u113 Z2958 113),(R (R Z6736 u68 68) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3725,Z7285,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7341 u92 92),(R u1 Z12 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z5374 u36 36) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2128,(R Z6016 u68 68),Z2128,Z2128⟩,⟨(R u63 Z3036 63),(R (R Z6776 u68 68) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z264,Z4634,(R Z7633 u92 92),Z264⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5588 u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2316 u37 37),Z6163,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3214,Z6902,Z3214,Z3214⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4862 u36 36),Z7765,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1481,(R Z5714 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2533 113),Z6342,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z7029,Z3324,Z3324⟩⟩,⟨⟨Z717,(R Z5141 u106 106),Z717,Z717⟩,⟨(R Z1788 u36 36),Z5829,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2787 102),Z6655,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3585,Z7172,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,Z7390,(R u1 Z39 1)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R Z5401 u86 86) u106 106),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z2147,Z6042,Z2147,Z2147⟩,⟨Z3085,(R (R Z6818 u68 68) u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z314 15),Z4766,(R Z7674 u92 92),(R u15 Z314 15)⟩,⟨(R u90 Z1268 90),Z5628,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2358,Z6199,Z2358,Z2358⟩,⟨(R u63 Z3237 63),Z6923,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4887 u106 106),(R Z7852 u116 116),(R u79 Z555 79)⟩,⟨Z1510,Z5739,Z1510,Z1510⟩,⟨(R u113 Z2572 113),(R Z6460 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,Z7051,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z738 15),Z5168,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1846,(R Z5847 u106 106),Z1846,Z1846⟩,⟨(R u127 Z2846 127),Z6695,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3633,(R Z7228 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R Z7441 u116 116),(R u1 Z90 1)⟩,⟨(R Z1074 u86 86),Z5431,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2214,Z6088,Z2214,Z2214⟩,⟨Z3124,(R Z6839 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u40 Z368 40),(R Z4803 u36 36),Z7693,(R u40 Z368 40)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5655,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u102 Z2394 102),Z6230,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3259 127),Z6967,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5075 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5768 u36 36) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6528,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,(R Z7108 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z755 79),Z5189,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u101 Z1956 101) 102),Z5865,(R u102 (R u101 Z1956 101) 102),(R u102 (R u101 Z1956 101) 102)⟩,⟨Z2912,(R Z6718 u68 68),Z2912,Z2912⟩,⟨Z3699,Z7253,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3886,Z7578,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1129,(R Z5472 u36 36),Z1129,Z1129⟩,⟨Z2254,Z6112,Z2254,Z2254⟩,⟨Z3177,(R (R Z6881 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R Z4842 u106 106),(R Z7730 u116 116),(R u65 Z446 65)⟩,⟨(R Z1389 u92 92),(R Z5690 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2502 u104 104),Z6291,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3292 127),(R Z6989 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z692,Z5099,Z692,Z692⟩,⟨(R Z1655 u92 92),(R Z5784 u36 36),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2733 113),Z6561,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3538,(R Z7134 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z793 79),(R Z5352 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z2040 40),(R Z5972 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2976,(R (R Z6745 u68 68) u116 116),Z2976,Z2976⟩,⟨Z3732,Z7289,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z7347,(R u65 Z21 65)⟩,⟨Z934,(R (R Z5378 u36 36) u86 86),Z934,Z934⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6022 u68 68),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3050 127),(R Z6782 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4711,(R (R Z7640 u92 92) u116 116),(R Z272 u38 38)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5601 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u101 Z2326 101),Z6172,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3220,Z6907,Z3220,Z3220⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4866 u36 36),Z7833,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1492,Z5726,Z1492,Z1492⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6410,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩,⟨⟨Z721,Z5147,Z721,Z721⟩,⟨Z1798,Z5833,Z1798,Z1798⟩,⟨(R u102 Z2796 102),(R Z6664 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3591,Z7191,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R Z7420 u116 116),(R u1 Z43 1)⟩,⟨Z1027,(R Z5406 u86 86),Z1027,Z1027⟩,⟨Z2151,Z6060,Z2151,Z2151⟩,⟨Z3091,(R (R Z6824 u68 68) u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z331 79),(R Z4787 u86 86),(R Z7678 u92 92),(R u79 Z331 79)⟩,⟨Z1280,(R Z5635 u106 106),Z1280,Z1280⟩,⟨Z2367,Z6212,Z2367,Z2367⟩,⟨(R u63 Z3242 63),Z6930,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4892,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1520,Z5748,Z1520,Z1520⟩,⟨(R u113 Z2576 113),(R Z6480 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3420,Z7058,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),(R Z5174 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5851 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2852 127),(R Z6702 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3641,(R (R Z7235 u92 92) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R Z7450 u116 116),(R u1 Z102 1)⟩,⟨Z1083,Z5443,Z1083,Z1083⟩,⟨Z2219,(R Z6092 u116 116),Z2219,Z2219⟩,⟨(R u63 Z3128 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4808,(R Z7702 u116 116),(R u88 Z393 88)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5660,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6246 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R Z6971 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R Z5080 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5772 u36 36) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2668 u36 36),Z6534,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3496,(R Z7116 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z761 15),(R Z5314 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R u101 Z1960 101) 102),Z5871,(R u102 (R u101 Z1960 101) 102),(R u102 (R u101 Z1960 101) 102)⟩,⟨(R u113 Z2940 113),(R Z6725 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3706,Z7261,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4035,Z7586,(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z5489 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2273,Z6128,Z2273,Z2273⟩,⟨Z3196,Z6885,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),Z4848,(R Z7738 u116 116),(R u65 Z452 65)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),Z5701,(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u49 Z2509 49),Z6308,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),Z6995,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z697,Z5124,Z697,Z697⟩,⟨Z1712,(R Z5788 u36 36),Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z6566,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,Z7144,Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5359 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5986 u68 68),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R Z2989 u26 26),(R Z6749 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3739,(R Z7295 u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3797,Z7351,(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R (R Z5390 u86 86) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2139,(R Z6027 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3061 127),(R Z6791 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4757,(R Z7646 u92 92),(R u102 Z282 102)⟩,⟨(R Z1256 u26 26),(R (R Z5610 u36 36) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2340,Z6184,Z2340,Z2340⟩,⟨Z3225,Z6913,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z525 15),Z4878,(R Z7841 u116 116),(R u15 Z525 15)⟩,⟨Z1497,Z5730,Z1497,Z1497⟩,⟨(R u49 Z2544 49),Z6436,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,Z7038,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R Z5152 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,Z5837,Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z6671,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,Z7197,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3845,(R Z7425 u92 92),(R u65 Z67 65)⟩,⟨Z1048,(R Z5410 u86 86),Z1048,Z1048⟩,⟨Z2155,Z6066,Z2155,Z2155⟩,⟨Z3096,(R (R Z6828 u68 68) u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4792 u86 86) u106 106),(R (R Z7682 u92 92) u116 116),(R u79 Z343 79)⟩,⟨(R u90 Z1321 90),Z5639,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2374 u38 38),Z6220,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3250 127),Z6936,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4896,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u90 Z1532 90),Z5752,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2596 49),Z6495,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3455,Z7072,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z747 79),Z5178,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u101 Z1900 101) 102),Z5855,(R u102 (R u101 Z1900 101) 102),(R u102 (R u101 Z1900 101) 102)⟩,⟨(R u40 Z2865 40),(R Z6707 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3649,Z7239,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,Z7481,(R u65 Z128 65)⟩,⟨Z1093,Z5453,Z1093,Z1093⟩,⟨Z2237,Z6099,Z2237,Z2237⟩,⟨(R u127 Z3153 127),(R Z6854 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4812,Z7722,(R u1 Z411 1)⟩,⟨Z1349,(R Z5666 u36 36),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6978 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5084 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R Z5776 u36 36),Z1606,Z1606⟩,⟨(R (R Z2672 u20 20) u36 36),Z6547,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3505,Z7123,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z768 15),(R Z5323 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1970 102),(R Z5955 u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2952 113),(R Z6730 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3718,Z7281,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4263 u86 86),Z7596,(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R Z5493 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u76 Z2277 76),Z6135,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3200,Z6890,Z3200,Z3200⟩⟩,⟨⟨Z477,Z4853,(R Z7756 u116 116),Z477⟩,⟨Z1453,Z5705,Z1453,Z1453⟩,⟨(R u49 Z2515 49),Z6314,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3300 127),Z7000,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z706,Z5130,Z706,Z706⟩,⟨(R Z1736 u36 36),(R Z5820 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2771,Z6583,Z2771,Z2771⟩,⟨Z3559,Z7162,Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5363 u36 36) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2086,(R Z5992 u68 68),Z2086,Z2086⟩,⟨(R u90 Z2998 90),(R Z6759 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3747,(R Z7320 u92 92),Z3747,Z3747⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31910 ok31910)
