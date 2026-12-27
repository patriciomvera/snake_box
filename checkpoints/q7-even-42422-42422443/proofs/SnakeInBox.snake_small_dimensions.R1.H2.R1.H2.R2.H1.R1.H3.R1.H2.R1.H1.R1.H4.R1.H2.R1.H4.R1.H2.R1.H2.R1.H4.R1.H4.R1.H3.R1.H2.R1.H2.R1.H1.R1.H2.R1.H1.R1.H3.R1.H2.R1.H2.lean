import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 120952453464100) (lf 90117)) (node (lf 3557105701) (lf 9150341744470226436112) (lf 3557105701) (lf 3557105701)) (node (lf 139101174472861) (lf 1135009369000722484) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990885) (lf 1062954527366152242) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3375425) (lf 7231970447087142141994) (lf 9597722763)) (node (lf 4094042155) (lf 963862685005709336) (lf 4094042155) (lf 4094042155)) (node (lf 50033081278475) (lf 9298239990318203011150) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 5460866824533992112136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3473789) (lf 882806689014251576) (lf 14161207443)) (node (lf 102816619585683) (lf 756690502795198492) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 1004400582834143244) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 8707854069482969071624) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127663781805736230924) (lf 864791194952532022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35737953542169) (lf 8855256902879259574312) (lf 35737953542169) (lf 35737953542169)) (node (lf 696345) (lf 111057050353700) (lf 696345) (lf 696345)) (node (lf 139105067180221) (lf 801722100888141844) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1089541) (lf 3440925) (lf 882808885621522468) (lf 1089541)) (node (lf 127005338427527) (lf 7822239221555506102288) (lf 127005338427527) (lf 127005338427527)) (node (lf 35738222010417) (lf 1080983764853276724) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 1098981670956818492) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 3293515) (lf 1062947375842476080) (lf 86321394720901)) (node (lf 7315365925) (lf 1116988373152940056) (lf 7315365925) (lf 7315365925)) (node (lf 15906463941) (lf 9298140915524447191126) (lf 15906463941) (lf 15906463941)) (node (lf 16040943791) (lf 747672307484622856) (lf 16040943791) (lf 16040943791))) (node (node (lf 116558702747794) (lf 89619862126608) (lf 9003074060844199149628) (lf 116558702747794)) (node (lf 64324987412517) (lf 954848888547082268) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433477) (lf 1062954524816015372) (lf 7852433477) (lf 7852433477)) (node (lf 16577880247) (lf 891789696731217932) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117414155484147122316) (lf 113260637192270) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 136351858475176) (lf 9298113868637915480104) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675162) (lf 882810541465698342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 846758097833033748) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1105927) (lf 3375401) (lf 120953259130916) (lf 1105927)) (node (lf 31339370061861) (lf 9150539902853831098384) (lf 31339370061861) (lf 31339370061861)) (node (lf 614467) (lf 9150666024534118629430) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1062972120760156228) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 3440993) (lf 990899676335603760) (lf 11745222795)) (node (lf 131403384971431) (lf 954865381221548056) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339913230) (lf 1004384089891045384) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140753663541484) (lf 8707610875103090622472) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 31337759285257) (lf 13087014936) (lf 31337759285257) (lf 31337759285257)) (node (lf 30239992635415) (lf 927827291588378652) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 1004406080929234964) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315284664) (lf 801717702841729036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1564833) (lf 1117024659922944112) (lf 1564833) (lf 1564833)) (node (lf 102816351084699) (lf 981880382318608430) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492372788973043740) (lf 1062954526829281322) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056383) (lf 9002857866071852417044) (lf 2056383) (lf 2056383)))) (node (node (node (lf 22541666230281) (lf 3391797) (lf 8707745999584586399782) (lf 22541666230281)) (node (lf 101166412513416) (lf 819740897712504856) (lf 101166412513416) (lf 101166412513416)) (node (lf 963883583311200390) (lf 9150539929242110165056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 1062960569982378058) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956873) (lf 3457393) (lf 1099008059235991600) (lf 9731956873)) (node (lf 62125695688721) (lf 1135023662652096536) (lf 62125695688721) (lf 62125695688721)) (node (lf 50033618214931) (lf 105012488110088) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329415221) (lf 7305712368694143107080) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550627475) (lf 1116982328255512604) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 7084333443002902364200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 91265840758820) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 8707691942095406694412) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214797329) (lf 1116971880478343184) (lf 2214797329) (lf 2214797329)) (node (lf 4094124061) (lf 9150539919346505515054) (lf 4094124061) (lf 4094124061)) (node (lf 778327) (lf 122609640030256) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 93461709930532) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 828760191729549348) (lf 77978150488493595035746308)) (node (lf 30239321546759) (lf 6862972500923845558288) (lf 30239321546759) (lf 30239321546759)) (node (lf 1135012671898730652) (lf 1080969471201902644) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 1004418177973239864) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3506497) (lf 9002857878166480322602) (lf 11476787339)) (node (lf 2885984269) (lf 1116985074618007576) (lf 2885984269) (lf 2885984269)) (node (lf 12175328519691862294538) (lf 9298122900026426048596) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416036) (lf 630578717843881992) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1220629) (lf 3383707) (lf 8117450201319434911804) (lf 1220629)) (node (lf 1089973376620322978) (lf 8043537106642709839900) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5704933445) (lf 882810539720867852) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982748884) (lf 6272559594774731063308) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 103914386186381) (lf 927843788759089210) (lf 103914386186381) (lf 103914386186381)) (node (lf 66524279119897) (lf 7896071247040891846696) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120967193) (lf 120959097602084) (lf 8120967193) (lf 8120967193)) (node (lf 141304224522429) (lf 891794094777729044) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 1062952873400696868) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 8855274904083629555728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96718788228421268288176160) (lf 138546787385396) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693605) (lf 909834889686761540) (lf 7315693605) (lf 7315693605))) (node (node (lf 702640716170477700) (lf 3162451) (lf 891813885987192880) (lf 702640716170477700)) (node (lf 11068532865974057386020) (lf 116553870114840) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1941701) (lf 9298239994716249522262) (lf 1941701) (lf 1941701)) (node (lf 8855513644349823500462) (lf 828737101985251336) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 1134996725959720976) (lf 9003002007648207601732) (lf 1237015)) (node (lf 64325524332597) (lf 1134992876326256668) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995510293) (lf 1098955282677751820) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 1098955282677268492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270351) (lf 981901273039798307) (lf 270351) (lf 270351)) (node (lf 33539064487979) (lf 9298122875837170237480) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 105014769352746) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007711) (lf 990873288056373268) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 134148204068900) (lf 9597689991)) (node (lf 57728185999397) (lf 9150548910053085855760) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 927843784262795322) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1004413780866187334) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892968591) (lf 3539297) (lf 108858631045168) (lf 13892968591)) (node (lf 1071961176664260750) (lf 963875879145439256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13893165199) (lf 1004393985495842824) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 7305676339897124077576) (lf 7718199347) (lf 7718199347))) (node (node (lf 3825410057) (lf 136347495456792) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 8855392004271011168284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 909808494965243924) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 891789696731316236) (lf 2056315) (lf 2056315))) (node (node (lf 1564827) (lf 756683904919994384) (lf 1564827) (lf 1564827)) (node (lf 9224227824150620029098) (lf 8855256906177794457646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733455517) (lf 1099000916034355242) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 9002902902068126203924) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79790579942186610048679940) (lf 3408183) (lf 801734195516145706) (lf 79790579942186610048679940)) (node (lf 3959775243) (lf 981870486713761816) (lf 3959775243) (lf 3959775243)) (node (lf 581701) (lf 1080969471202164800) (lf 581701) (lf 581701)) (node (lf 16040943819) (lf 1004423677276291154) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805715081) (lf 3277173) (lf 8707709977384637136946) (lf 10805715081)) (node (lf 4362477585) (lf 1135024762163740696) (lf 4362477585) (lf 4362477585)) (node (lf 102158438002440724053245970) (lf 1098953083654496264) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329300533) (lf 7231952413996934955016) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14698373275) (lf 1080956280485314600) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 9150368779262130241576) (lf 1515577) (lf 1515577)) (node (lf 8120885333) (lf 14965669924) (lf 8120885333) (lf 8120885333)) (node (lf 2072701) (lf 8707709956493916209164) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 702640710196887568) (lf 6509830161) (lf 6509830161)) (node (lf 35738221977629) (lf 1116988373153349678) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 129749620613168) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 882798990016725028) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 97863514603556) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 9150368766067990708240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 516155) (lf 113256140750900) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 1004410481660166204) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 891806191687614506) (lf 7453250302387237781643)) (node (lf 7315218445) (lf 837765192095219736) (lf 7315218445) (lf 7315218445)) (node (lf 15772377291) (lf 1080980466318442580) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 8117197971152999383048) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801155093) (lf 3539327) (lf 8117459208518689669180) (lf 46732801155093)) (node (lf 33538930286643) (lf 9297915703657241051164) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045651) (lf 909804096918732812) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896951) (lf 9002677717688710758412) (lf 7986896951) (lf 7986896951))) (node (node (lf 103914386137229) (lf 1080966176089964602) (lf 103914386137229) (lf 103914386137229)) (node (lf 66524279021593) (lf 9298023796645367906344) (lf 66524279021593) (lf 66524279021593)) (node (lf 67626206978131) (lf 14966128676) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104127525053) (lf 1062930883167944724) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 990899676335603748) (lf 4630683653)) (node (lf 31338833174565) (lf 8855301925681393827856) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197728417) (lf 864791190456238134) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443613413) (lf 945863680263340100) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301739535) (lf 3391835) (lf 1098979471933243440) (lf 5301739535)) (node (lf 25841409253391) (lf 131948911951896) (lf 25841409253391) (lf 25841409253391)) (node (lf 1941645) (lf 1117024657037197408) (lf 1941645) (lf 1941645)) (node (lf 13577380161132323242088) (lf 990866690986508296) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5838659591) (lf 107214061027352) (lf 1062960569982451786) (lf 5838659591)) (node (lf 33538661720085) (lf 7822257242551085383708) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785941) (lf 122605478903828) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306077753) (lf 765688905688498188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 778267) (lf 117660831187030) (lf 778267) (lf 778267)) (node (lf 94905178124558541550665754) (lf 1080956277062631464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 860290894329774122) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 6936777493816350752788) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 846767993437683750) (lf 11208351879)) (node (lf 57727649128457) (lf 1116971880478933008) (lf 57727649128457) (lf 57727649128457)) (node (lf 15369674949) (lf 1116994970223116346) (lf 15369674949) (lf 15369674949)) (node (lf 7584161833) (lf 108858631249990) (lf 7584161833) (lf 7584161833))) (node (node (lf 26939175854089) (lf 3309923) (lf 990907372917112880) (lf 26939175854089)) (node (lf 4362477615) (lf 954876376337989656) (lf 4362477615) (lf 4362477615)) (node (lf 1974479) (lf 1004400582565707784) (lf 1974479) (lf 1974479)) (node (lf 16443662515) (lf 828737101985349640) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959660571) (lf 89620667072540) (lf 3959660571) (lf 3959660571)) (node (lf 101717107957911) (lf 981870487116922908) (lf 101717107957911) (lf 101717107957911)) (node (lf 7986667591) (lf 990873288258060308) (lf 7986667591) (lf 7986667591)) (node (lf 8389615675) (lf 76972793659404) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826967) (lf 837748699420622864) (lf 1826967) (lf 1826967)) (node (lf 1548349) (lf 864786792409727022) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 105015977410608) (lf 16980353237) (lf 16980353237)) (node (lf 8658067577) (lf 1098959680724336660) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79174032212100) (lf 3522871) (lf 891806189405732906) (lf 79174032212100)) (node (lf 129204361715851) (lf 1134992876326060056) (lf 129204361715851) (lf 129204361715851)) (node (lf 581641) (lf 8043735292514105196622) (lf 581641) (lf 581641)) (node (lf 15772246187) (lf 1062970465587028060) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570224147) (lf 3424633) (lf 9002902918560800620594) (lf 5570224147)) (node (lf 62126769446953) (lf 1135026961187029016) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211795902611) (lf 76972189581324) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028083) (lf 7231970428395444469768) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51129237020685) (lf 1116999921649516590) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279136309) (lf 954855485616848936) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510272537) (lf 122608163455012) (lf 6510272537) (lf 6510272537)) (node (lf 68726792364093) (lf 891789699013197836) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329809) (lf 9150287701274697891856) (lf 12953329809) (lf 12953329809)) (node (lf 68723839311901) (lf 954863182198259764) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 134155384815664) (lf 942181) (lf 942181)) (node (lf 1157563659344281792) (lf 1098971775351734308) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 891813885987192868) (lf 1204363)) (node (lf 100616656707719) (lf 954842291477315600) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564859) (lf 1080980466318344244) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 990895278490615868) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887580933094851559428) (lf 3162439) (lf 846774590507466800) (lf 9887580933094851559428)) (node (lf 4094042125) (lf 963865983540641816) (lf 4094042125) (lf 4094042125)) (node (lf 1663173) (lf 9298239993616737894484) (lf 1663173) (lf 1663173)) (node (lf 16175194343) (lf 666607514862911496) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840616371454885892) (lf 756694357259911184) (lf 990895279094595644) (lf 83418980840616371454885892)) (node (lf 33538661834789) (lf 9150368772665060474908) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 1004418175020449804) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 801717702841630732) (lf 16712130791) (lf 16712130791))) (node (node (lf 6936696433977169445004) (lf 981890282822516800) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 136902151184553) (lf 8043735271623384268840) (lf 136902151184553) (lf 136902151184553)) (node (lf 104576584825608357357961242) (lf 134153237332004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 765693303735009300) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 108858631045156) (lf 13221568645)) (node (lf 26940786663433) (lf 9150512881256066826256) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151776) (lf 7896161326730020814902) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 1004423676336767044) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 3293533) (lf 1062952873400696880) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 954863182198259736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970471896088716) (lf 122609103093823) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323209264) (lf 747672308155727880) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 12282159239) (lf 116561319460888) (lf 12282159239) (lf 12282159239)) (node (lf 93089501971846011145191444) (lf 8043645193033766928412) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 122605479002132) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 7305676342096147333132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86441664369572614215221262) (lf 131952334995552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138001394393267) (lf 9298239969427482083368) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 891817740988891178) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 9002812830075578630164) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 6936804525309719674918) (lf 13356032135)) (node (lf 101716168335497) (lf 9298275985030361579536) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821735768159698950) (lf 7896161332227578953792) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035244966473436872716) (lf 3285391) (lf 1062970465587003440) (lf 10035244966473436872716)) (node (lf 26941189333009) (lf 981901273039798296) (lf 26941189333009) (lf 26941189333009)) (node (lf 16107815056) (lf 1004411577682149384) (lf 16107815056) (lf 16107815056)) (node (lf 16846315699) (lf 990866690986606600) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361555) (lf 927831143905607708) (lf 10537361555) (lf 10537361555)) (node (lf 135802102669463) (lf 1134992876326617116) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1062972117538930708) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 6936804511016068513804) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214830105) (lf 963849490866044944) (lf 2214830105) (lf 2214830105)) (node (lf 68723839311931) (lf 927837187193028654) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 107758515421232) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 846767993437601828) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 92368641532036) (lf 3473723) (lf 1098971775351783466) (lf 92368641532036)) (node (lf 1053937981793255562) (lf 837761893560287256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7046995977) (lf 981897974907617358) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314408036) (lf 134153237332072) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403094675) (lf 3375485) (lf 846777891995222072) (lf 10403094675)) (node (lf 1466419) (lf 1117024657037197336) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 1004396184787566604) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 8707745983091911983112) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127537679366701088780) (lf 10939531316) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 31339772715033) (lf 1134999473396023336) (lf 31339772715033) (lf 31339772715033)) (node (lf 794709) (lf 108864469516324) (lf 794709) (lf 794709)) (node (lf 114852565098911132447113276) (lf 1098955282677825548) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 7822176171160722800656) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 1116992771199516724) (lf 8389107741) (lf 8389107741)) (node (lf 942115) (lf 882803389875388466) (lf 942115) (lf 942115)) (node (lf 3285391) (lf 107756703318052) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 6979715108) (lf 155655)) (node (lf 88255274414891845003001860) (lf 9297915697060171284496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565801365660) (lf 954868679756480564) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876163) (lf 1098983324385181746) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3408193) (lf 8117414162626811232298) (lf 10403029131)) (node (lf 3288686605) (lf 981877083783626776) (lf 3288686605) (lf 3288686605)) (node (lf 12175328519692063694914) (lf 8043744303011894837332) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 630578717038575624) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013756563) (lf 3506557) (lf 891813888269008952) (lf 12013756563)) (node (lf 133603213631667) (lf 7084306414808068325404) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 860288693293219852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 1062924286098735112) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 86322065875085) (lf 1080963977066709046) (lf 86322065875085) (lf 86322065875085)) (node (lf 66524816023605) (lf 9150404808059149271080) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120868889) (lf 122609103093796) (lf 8120868889) (lf 8120868889)) (node (lf 141304224719085) (lf 828743699055018004) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3490077) (lf 891816085010481188) (lf 872488965)) (node (lf 6715398561535624495238) (lf 8855256889685120040976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 96716463925156082222497824) (lf 1135026961187029044) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258149) (lf 1099000917242314812) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731940485) (lf 3359055) (lf 1098976173398310960) (lf 9731940485)) (node (lf 7315169293) (lf 1135002771930857496) (lf 7315169293) (lf 7315169293)) (node (lf 13624713357) (lf 1080981565830070358) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 765686706262540296) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558232961156) (lf 1080953530431176720) (lf 8707755023276515573828) (lf 116558232961156)) (node (lf 64324987412501) (lf 981870486713958428) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704818709) (lf 1062926485121916940) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 990868890009763852) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615890572) (lf 1135020366734786638) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1116998273120780456) (lf 963862685677174824) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956933029609626) (lf 105014501376038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 882786895388868628) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 1062970465587003428) (lf 2617319431)) (node (lf 26940786647049) (lf 9298113855443775946768) (lf 26940786647049) (lf 26940786647049)) (node (lf 680003) (lf 7822284280641524072506) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1098986074036666436) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706443) (lf 3473761) (lf 107759119401008) (lf 13892706443)) (node (lf 131403384971407) (lf 102261024309272) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893198023) (lf 105012487553032) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 765686706665242632) (lf 1990771) (lf 1990771))) (node (node (lf 1677893641) (lf 131952334995480) (lf 1677893641) (lf 1677893641)) (node (lf 65424633258023) (lf 7896161312436369653788) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364884) (lf 882810540257738772) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905708437688) (lf 828739301008605196) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1826977) (lf 1135039058432458864) (lf 1826977) (lf 1826977)) (node (lf 138001260109995) (lf 1080959575597154350) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441811996) (lf 1062972119015325738) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023663) (lf 7748515297854340235284) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1677860873) (lf 3424565) (lf 8707755006783841157158) (lf 1677860873)) (node (lf 12349415560) (lf 864776894657298456) (lf 12349415560) (lf 12349415560)) (node (lf 1035941177349128326) (lf 9298113881832055013440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 1062972121162809418) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417976457) (lf 3482023) (lf 6936804531906789441586) (lf 88520417976457)) (node (lf 4362477609) (lf 117654187327512) (lf 4362477609) (lf 4362477609)) (node (lf 63228026183699) (lf 74773770788872) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867093) (lf 801715507442368520) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 7822203205952626606120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 105014769303588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 9002839847275296391180) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346521) (lf 1134986279256260624) (lf 4362346521) (lf 4362346521)) (node (lf 8389107771) (lf 963865984212058158) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 12818645040) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 801734195516096548) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 846774590507466788) (lf 1106053)) (node (lf 56628540153895) (lf 7084333429808762830864) (lf 56628540153895) (lf 56628540153895)) (node (lf 138551150198940) (lf 1116998268757737524) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892547) (lf 1099000916973879352) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3522881) (lf 7305793452179133595690) (lf 11476885643)) (node (lf 7315218469) (lf 1134999473395925016) (lf 7315218469) (lf 7315218469)) (node (lf 14698537163) (lf 981901273442500692) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999))) (node (node (lf 29138736029715) (lf 3408255) (lf 882808888037507132) (lf 29138736029715)) (node (lf 1089971177395601554) (lf 756690505747988508) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7852433491) (lf 882782499154460684) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 666609713886167052) (lf 2023543) (lf 2023543))) (node (node (lf 88521223348365) (lf 954865386523361338) (lf 88521223348365) (lf 88521223348365)) (node (lf 35737953443865) (lf 864783493874843688) (lf 35737953443865) (lf 35737953443865)) (node (lf 991257) (lf 120952655151140) (lf 991257) (lf 991257)) (node (lf 139104664527069) (lf 945837291111481364) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 1098981670956531748) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 9150422809263519252496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268019740704) (lf 1135039055815114804) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 909834883244310596) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973579) (lf 3227987) (lf 990893079265738800) (lf 1140973579)) (node (lf 11068532865974057336844) (lf 117653515960344) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1613965) (lf 1080983764853325914) (lf 1613965) (lf 1613965)) (node (lf 1974385) (lf 846751500763168776) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 89620666875928) (lf 1098986069003403332) (lf 3691192343)) (node (lf 31339638464533) (lf 7084369465202851627036) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045589) (lf 1099000914021089292) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 747674507178983436) (lf 2039929) (lf 2039929))) (node (node (lf 778273) (lf 116554675683363) (lf 778273) (lf 778273)) (node (lf 32439015923739) (lf 981877084186689576) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 93464864096298) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 81370840170516) (lf 974959) (lf 974959)))) (node (node (node (lf 10134560903) (lf 3440941) (lf 1099008059235991588) (lf 10134560903)) (node (lf 57727112224777) (lf 981863890047156240) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 8043735281518988918842) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 1004418178912763974) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 1062958370958917680) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 105559559241752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 765686709819359240) (lf 16040714383) (lf 16040714383)) (node (lf 16577896691) (lf 765686710423339016) (lf 16577896691) (lf 16577896691))) (node (node (lf 84626873552489231146975240) (lf 136352529055768) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93696104730989123407757334) (lf 9150539909450900865052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 909804095509233676) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826971) (lf 783705503086870544) (lf 1826971) (lf 1826971)) (node (lf 9224227824150620029082) (lf 7822257252446690033710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 105015306240048) (lf 16980353243) (lf 16980353243)) (node (lf 1958079) (lf 8117513229723985657876) (lf 1958079) (lf 1958079)))) (node (node (node (lf 92918464454791) (lf 3424567) (lf 828755793683021866) (lf 92918464454791)) (node (lf 7181131819) (lf 85768349646872) (lf 7181131819) (lf 7181131819)) (node (lf 7047012421) (lf 1116998268757999680) (lf 7047012421) (lf 7047012421)) (node (lf 16040943787) (lf 1062972121699680338) (lf 16040943787) (lf 16040943787))) (node (node (lf 720655664502898824) (lf 3309941) (lf 9002857882564526833714) (lf 720655664502898824)) (node (lf 7583834161) (lf 119853210615832) (lf 7583834161) (lf 7583834161)) (node (lf 102158438020455122562727954) (lf 860268902083624972) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 7305739390291907379208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8043618171440365453450) (lf 1134999476013858856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35737953558581) (lf 9297942731852075089960) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167513) (lf 122607492284452) (lf 5839167513) (lf 5839167513)) (node (lf 68727732019293) (lf 7305793435686459179020) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6510092321) (lf 7822122127965194256400) (lf 6510092321) (lf 6510092321)) (node (lf 68723839311925) (lf 9150666020136072118318) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321697) (lf 129757338239024) (lf 6510321697) (lf 6510321697)) (node (lf 17249018097) (lf 891806189405683748) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1098976173398310948) (lf 1138823)) (node (lf 100617059377319) (lf 9297942718657935556624) (lf 100617059377319) (lf 100617059377319)) (node (lf 516151) (lf 963886874261880884) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 909830485197799484) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3260741) (lf 8707755008982864412714) (lf 1155085)) (node (lf 4094042149) (lf 864786790262095896) (lf 4094042149) (lf 4094042149)) (node (lf 14698504331) (lf 1117009263874277460) (lf 14698504331) (lf 14698504331)) (node (lf 7449960527) (lf 630578721601978376) (lf 7449960527) (lf 7449960527))) (node (node (lf 46732801187861) (lf 89619861536784) (lf 891816087292264508) (lf 46732801187861)) (node (lf 31339638579237) (lf 783712100559470620) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995624981) (lf 1004413776973873164) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 747674506507878412) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572181645) (lf 1116994973108994106) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719529) (lf 7822347321140702724136) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278171) (lf 129755190755364) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131228) (lf 1098959680723779604) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 107759119400996) (lf 4630814725)) (node (lf 22542605918217) (lf 9150449830861283524624) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305118368) (lf 8855301946572114755638) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 1004418178778546244) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301723147) (lf 3178845) (lf 882808885621522480) (lf 5301723147)) (node (lf 61026049810471) (lf 136347495333912) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832672909) (lf 1135043453861691488) (lf 14832672909) (lf 14832672909)) (node (lf 111225898279995991999184944) (lf 74773770305544) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5838921751) (lf 10939170840) (lf 9003002015344788996178) (lf 5838921751)) (node (lf 64325524299813) (lf 837755299040804892) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470319301) (lf 860280997248581652) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131065) (lf 6789167508031340363788) (lf 8121131065) (lf 8121131065))) (node (node (lf 188431) (lf 119857706958938) (lf 188431) (lf 188431)) (node (lf 94905178124558541550600218) (lf 1116985074618466344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 882810541734133802) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 7231925398996240449556) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 891803990382477350) (lf 13355835527)) (node (lf 57728185999369) (lf 1134986279256850448) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276495052932) (lf 1135009369001033786) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032745) (lf 1062958370959122502) (lf 8121032745) (lf 8121032745))) (node (node (lf 26939175837705) (lf 3342691) (lf 1062964968028782640) (lf 26939175837705)) (node (lf 3288719377) (lf 113256140750872) (lf 3288719377) (lf 3288719377)) (node (lf 1695889) (lf 1004406080123928584) (lf 1695889) (lf 1695889)) (node (lf 16577880275) (lf 846751500763267080) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107144219) (lf 819744752848519196) (lf 6107144219) (lf 6107144219)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1004423673115541524) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 1062926485121531916) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564815) (lf 864770297587499024) (lf 1564815) (lf 1564815)) (node (lf 35738222026805) (lf 8855301942174068244526) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832803997) (lf 103360468844592) (lf 14832803997) (lf 14832803997)) (node (lf 8658067569) (lf 765703198936973348) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 756683911430455428) (lf 3359035) (lf 909820588183650346) (lf 756683911430455428)) (node (lf 129205167022219) (lf 783718697226534936) (lf 129205167022219) (lf 129205167022219)) (node (lf 7047012361) (lf 954876377143345230) (lf 7047012361) (lf 7047012361)) (node (lf 9224444023324234301610) (lf 1098999263142862940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570256915) (lf 3449251) (lf 1098976173398753330) (lf 5570256915)) (node (lf 62125695639569) (lf 131948912312344) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605361361107) (lf 122604942032908) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 7305757404690416893960) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 51131384569877) (lf 102265520603188) (lf 51131384569877) (lf 51131384569877)) (node (lf 35737953558569) (lf 963862685005807656) (lf 35737953558569) (lf 35737953558569)) (node (lf 991319) (lf 107764957872164) (lf 991319) (lf 991319)) (node (lf 114852675792889672658419772) (lf 8707754992490189996044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105563922071696) (lf 6420223621556246741008) (lf 105563922071696) (lf 105563922071696)) (node (lf 4094074909) (lf 981884780365135924) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 860290894866645042) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 97859890708516) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335435) (lf 3490073) (lf 101162049536036) (lf 1335435)) (node (lf 127005875314855) (lf 1080943082922737680) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564855) (lf 1135023662652096564) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1004423675799896124) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720907) (lf 3162443) (lf 882803388063301680) (lf 86321394720907)) (node (lf 7315365937) (lf 981880382318559256) (lf 7315365937) (lf 7315365937)) (node (lf 1810635) (lf 9298276022413756923988) (lf 1810635) (lf 1810635)) (node (lf 16175194319) (lf 6567707497755597504520) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108525670547) (lf 89619861766160) (lf 8707854098070271393852) (lf 117108525670547)) (node (lf 33538661834773) (lf 819740897712701468) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241820741) (lf 990868890211549196) (lf 6241820741) (lf 6241820741)) (node (lf 16712130775) (lf 828739301008506892) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117288054694580748428) (lf 105564055797824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105565532897448) (lf 954855486422417448) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003407855819) (lf 134148203995172) (lf 138003407855819) (lf 138003407855819)) (node (lf 9335178535360133824700) (lf 8707628896098669903892) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 1062958370958917668) (lf 10000375941)) (node (lf 57727649128487) (lf 8043735258429244735504) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231119008) (lf 954863183003811894) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 107759119622212) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956871) (lf 3318163) (lf 1098981670956531760) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 100062001020952) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879339946054) (lf 630578720997998600) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577380161132188991536) (lf 6789149491433807593480) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 14429642887) (lf 117658683621400) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 864776896805077020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 860285395295158292) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283577) (lf 765688909446594572) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319067) (lf 136350381572192) (lf 1319067) (lf 1319067)) (node (lf 103916399583387) (lf 837765192095268910) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 1004413778987139114) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 6936804515414115024916) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1122313) (lf 3195187) (lf 828753597881057318) (lf 1122313)) (node (lf 101166412513416) (lf 756690501989793816) (lf 101166412513416) (lf 101166412513416)) (node (lf 127008023109831) (lf 8043735284817523802176) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 1004423676739420234) (lf 8255266891) (lf 8255266891))) (node (node (lf 10035244966473436872712) (lf 3375473) (lf 1098999263142838320) (lf 10035244966473436872712)) (node (lf 62125695688745) (lf 116554675683352) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 1004413776705437704) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 74773770403848) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361547) (lf 981874339434151964) (lf 10537361547) (lf 10537361547)) (node (lf 100617327796375) (lf 9150666010240467468316) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 1098983322371915796) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 7231952416195958210572) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830097) (lf 981863889643962384) (lf 2214830097) (lf 2214830097)) (node (lf 4094124085) (lf 8043735274921919152174) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 122608700391472) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 990883183660941348) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2885787659) (lf 3506491) (lf 6936777505910978658346) (lf 2885787659)) (node (lf 1053944578863022218) (lf 864783491727163416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 860169) (lf 1080977167783559246) (lf 860169) (lf 860169)) (node (lf 139104396091627) (lf 134148204068959) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 3391869) (lf 8707709980683172020280) (lf 12013707411)) (node (lf 32439284441139) (lf 1135039055815114776) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056162730178) (lf 105012756086796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 8707754990291166740488) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663781805736280084) (lf 131952334995508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136297) (lf 7084369471799921393704) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967253) (lf 108858027065380) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792886373586534460) (lf 9003074034455920082956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368227) (lf 7895963147455695224848) (lf 1368227) (lf 1368227)) (node (lf 106115557187741) (lf 864793387331960884) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 1004410480989077554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 108856349163556) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155659) (lf 3244301) (lf 129749620228132) (lf 155659)) (node (lf 1368103) (lf 783705503489703952) (lf 1368103) (lf 1368103)) (node (lf 138551351550138) (lf 981890277923356724) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876131) (lf 1099000916571226162) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3440961) (lf 846770195413827626) (lf 11476770955)) (node (lf 7315267627) (lf 92365419511832) (lf 7315267627) (lf 7315267627)) (node (lf 12175256455500754599946) (lf 963886874932985940) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 6124949611188743929864) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161240211) (lf 3539325) (lf 1062950674377801784) (lf 14161240211)) (node (lf 133602945163411) (lf 7822176177757792567324) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 860290892316508172) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 1098953083654569992) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 103914386186389) (lf 1135007172595253302) (lf 103914386186389) (lf 103914386186389)) (node (lf 31339638497305) (lf 7822257249148155150376) (lf 31339638497305) (lf 31339638497305)) (node (lf 991329) (lf 115461539381284) (lf 991329) (lf 991329)) (node (lf 141304224719037) (lf 846758097832935444) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 990895278289027108) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 9150404794865009737744) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 96718788228421268288241712) (lf 131948912312372) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 891820484734795844) (lf 7852630117) (lf 7852630117))) (node (node (lf 10537279629) (lf 3490127) (lf 846777889042399280) (lf 10537279629)) (node (lf 7315365901) (lf 100059182432280) (lf 7315365901) (lf 7315365901)) (node (lf 15906463885) (lf 1117010363385905238) (lf 15906463885) (lf 15906463885)) (node (lf 16040911023) (lf 74770012209160) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848892909928580) (lf 1116982327450206224) (lf 8117513256112264724548) (lf 954848892909928580)) (node (lf 33538930286629) (lf 85768349843484) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852433429) (lf 1062972117002059788) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 76972793561100) (lf 16577781943) (lf 16577781943))) (node (node (lf 270363) (lf 963886879429279828) (lf 270363) (lf 270363)) (node (lf 136352328261800) (lf 8855401018067335692328) (lf 136352328261800) (lf 136352328261800)) (node (lf 9224371956382669815962) (lf 122606687420454) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 909808493555744788) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764803079) (lf 3522857) (lf 1098999263142838308) (lf 4764803079)) (node (lf 57727649128485) (lf 963849491537641488) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 9298023806540972556346) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1098986069003329604) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 3490145) (lf 1062957271447273520) (lf 11745222791)) (node (lf 855780147877691534) (lf 1116994970222805016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040714443) (lf 74773166325768) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 6936741458422261956616) (lf 7852679251) (lf 7852679251))) (node (node (lf 3825410069) (lf 136347495194648) (lf 3825410069) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 8043735265026314502172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 882786897200971796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754200477880) (lf 846753699786522636) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269911) (lf 1135043456478969976) (lf 1269911) (lf 1269911)) (node (lf 138001260109979) (lf 1135002771930906670) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853205) (lf 1098983323848310826) (lf 14832853205) (lf 14832853205)) (node (lf 2023647) (lf 8117450179329202356244) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2751602697) (lf 3506485) (lf 990883184466690086) (lf 2751602697)) (node (lf 1400875) (lf 954848888546885656) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 963875879816708160) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 1098989367538212938) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940489) (lf 3506545) (lf 9002839868166017318962) (lf 9731940489)) (node (lf 3288670225) (lf 1080981565829988376) (lf 3288670225) (lf 3288670225)) (node (lf 102158438020456222141603906) (lf 1062924286098661384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 9002812823478508863496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550627467) (lf 837761900606865448) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651826838) (lf 783718700582027304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 122606955348004) (lf 6510272597) (lf 6510272597)) (node (lf 16846119099) (lf 7231970430594467725324) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830169) (lf 6198808649475800924176) (lf 6509830169) (lf 6509830169)) (node (lf 68723570860061) (lf 981880382721572910) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 14966128688) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 828755793682972708) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 882803388063301668) (lf 1138821)) (node (lf 30239724199943) (lf 783705506442493968) (lf 30239724199943) (lf 30239724199943)) (node (lf 138551351550108) (lf 1135012667535654964) (lf 138551351550108) (lf 138551351550108)) (node (lf 1892515) (lf 882810542942093372) (lf 1892515) (lf 1892515))) (node (node (lf 13624369291) (lf 3547567) (lf 882798992432857130) (lf 13624369291)) (node (lf 4093992973) (lf 95661001654296) (lf 4093992973) (lf 4093992973)) (node (lf 15772278987) (lf 9150566961834990714964) (lf 15772278987) (lf 15772278987)) (node (lf 7584211051) (lf 6936606350433440595976) (lf 7584211051) (lf 7584211051))) (node (node (lf 29139004497941) (lf 3473791) (lf 8707746011679214305340) (lf 29139004497941)) (node (lf 1089973376418857106) (lf 8855193845887406506012) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933397) (lf 1004410478438940684) (lf 5704933397) (lf 5704933397)) (node (lf 8121147479) (lf 6789068428839538032652) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638229) (lf 981886984287633466) (lf 103914654638229) (lf 103914654638229)) (node (lf 66524816023593) (lf 8855301938875533361192) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 122610311200804) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 990873288056274964) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 891820483057057828) (lf 4630618117)) (node (lf 1384489) (lf 7822284257551779889168) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 7822257256844736544822) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564517) (lf 1004413780731969604) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140973575) (lf 3277139) (lf 101162049536048) (lf 1140973575)) (node (lf 1433647) (lf 119852807651352) (lf 1433647) (lf 1433647)) (node (lf 1941725) (lf 1117012562409160794) (lf 1941725) (lf 1941725)) (node (lf 62129856946281) (lf 882780298319003656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838675991) (lf 92369915805720) (lf 1062958370959196230) (lf 5838675991)) (node (lf 64325255864357) (lf 7822239228152575868956) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 105013292859412) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295481) (lf 747674510937079820) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 221207) (lf 116554675683395) (lf 221207) (lf 221207)) (node (lf 94902964506261946789871642) (lf 8855419032465845207080) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555816989) (lf 860285396771553322) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 1062930883168043028) (lf 909407) (lf 909407)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 6936741474914936373286) (lf 11208302727)) (node (lf 31339370061833) (lf 9150566924451595370512) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 954865382027067450) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 1004423676470984774) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187857) (lf 3228003) (lf 1098987168514752560) (lf 1187857)) (node (lf 8781505959233624260750) (lf 1080969471201902616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 105012487651336) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 8707628889501600137224) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 138549404860440) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 9298113862040845713436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839151175) (lf 1004418175557320724) (lf 5839151175) (lf 5839151175)) (node (lf 8389615723) (lf 945832893065068556) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237135) (lf 79168327057424) (lf 1237135) (lf 1237135)) (node (lf 9224227824150619963546) (lf 8855274920576303972398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 122607492284464) (lf 14832853149) (lf 14832853149)) (node (lf 1827007) (lf 9003001981259928535060) (lf 1827007) (lf 1827007)))) (node (node (node (lf 92918464454789) (lf 3473719) (lf 846770192460939306) (lf 92918464454789)) (node (lf 102816082649227) (lf 1080949679992307736) (lf 102816082649227) (lf 102816082649227)) (node (lf 4765294601) (lf 9150666030031676768320) (lf 4765294601) (lf 4765294601)) (node (lf 16846250187) (lf 1098993770618060882) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3252619) (lf 9002893911361545863218) (lf 3422724115)) (node (lf 7583703057) (lf 1080983764853276696) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 666609717040283660) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434528969722038816768052) (lf 828737105206640648) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1286173) (lf 95668451147822) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 819747494782468136) (lf 31339772813353) (lf 31339772813353)) (node (lf 794711) (lf 105015708942372) (lf 794711) (lf 794711)) (node (lf 70926889558125) (lf 882782499758440460) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805813393) (lf 702640713149677584) (lf 10805813393) (lf 10805813393)) (node (lf 4362575901) (lf 9298239972726016966702) (lf 4362575901) (lf 4362575901)) (node (lf 12987084341976450695200) (lf 134153237332016) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018049) (lf 93465468026916) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 846777889042399268) (lf 1204359)) (node (lf 96218610196615) (lf 819734300642934800) (lf 96218610196615) (lf 96218610196615)) (node (lf 516143) (lf 981901273039798324) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1004413780195098684) (lf 1990851) (lf 1990851))) (node (node (lf 1140957189) (lf 3293509) (lf 1062942977796407338) (lf 1140957189)) (node (lf 3288637453) (lf 927837185984806936) (lf 3288637453) (lf 3288637453)) (node (lf 129207314800843) (lf 1135023662652194900) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 8707493781512778776584) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980732527781374738436) (lf 107212047581200) (lf 8707755018878469062716) (lf 83418980732527781374738436)) (node (lf 31339638579221) (lf 7822203199355556839452) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 945860934504169484) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 765688905285795852) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719730837) (lf 1135009371618508858) (lf 121508719730837) (lf 121508719730837)) (node (lf 136902151184567) (lf 927833888658145320) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626206978123) (lf 129749620613156) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345131196) (lf 747678905225494548) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 1062957271447273508) (lf 9463472261)) (node (lf 57727112241189) (lf 7822347307946563190800) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 9150449851752004452406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 990899682979577924) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723143) (lf 3244381) (lf 990895278289027120) (lf 5301723143)) (node (lf 91276186993368266130636814) (lf 138546787024920) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906414733) (lf 9298276037806919712880) (lf 15906414733) (lf 15906414733)) (node (lf 13577312605488510992432) (lf 1062924286098178056) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282159251) (lf 116559171977240) (lf 1062970465587101788) (lf 12282159251)) (node (lf 64325524299797) (lf 9297996768450533867548) (lf 64325524299797) (lf 64325524299797)) (node (lf 117112149942421) (lf 105013292957716) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032761) (lf 6936741460621285212172) (lf 8121032761) (lf 8121032761))) (node (node (lf 778263) (lf 1080983768276009050) (lf 778263) (lf 778263)) (node (lf 103916399648939) (lf 1134999473396383784) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 882798991828877354) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 7305712375291212873748) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 91266444820518) (lf 11208417415)) (node (lf 89464347826477860678582308) (lf 9150666003643397701648) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5839118407) (lf 7822347334334842257472) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 1062972120894373958) (lf 1925227) (lf 1925227))) (node (node (lf 82208726765350394861289480) (lf 3506539) (lf 1098993765584617520) (lf 82208726765350394861289480)) (node (lf 7583703087) (lf 1117005965339246616) (lf 7583703087) (lf 7583703087)) (node (lf 16174932113) (lf 882780300131205128) (lf 16174932113) (lf 16174932113)) (node (lf 16577880243) (lf 882780298319101960) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959644179) (lf 837759151358033948) (lf 3959644179) (lf 3959644179)) (node (lf 101717107859607) (lf 1080949679992864796) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1062954525352886292) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 1098955282677366796) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826959) (lf 927820693310210064) (lf 1826959) (lf 1826959)) (node (lf 4362575931) (lf 9150449847353957941294) (lf 4362575931) (lf 4362575931)) (node (lf 139103053717661) (lf 122608163455024) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 91262686642212) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 92368171745412) (lf 3391803) (lf 93465468076074) (lf 92368171745412)) (node (lf 837765199679471754) (lf 92362466721816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 860229) (lf 9298113889528636407886) (lf 860229) (lf 860229)) (node (lf 1941613) (lf 129749620686943) (lf 1941613) (lf 1941613))) (node (node (lf 5570453523) (lf 3187075) (lf 7231970454783723536440) (lf 5570453523)) (node (lf 62126769446929) (lf 136347495694360) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410819158163) (lf 1004393985764278284) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 846751503716155400) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51131384569869) (lf 105564055535668) (lf 51131384569869) (lf 51131384569869)) (node (lf 35737953558553) (lf 92365419610152) (lf 35737953558553) (lf 35737953558553)) (node (lf 712729) (lf 107758515421220) (lf 712729) (lf 712729)) (node (lf 114852675792889672658288700) (lf 990868890815528972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 303139) (lf 756683905725431824) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 100062001020980) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 1004406082942500914) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 101158828245028) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 3375389) (lf 1062950674377408548) (lf 1335443)) (node (lf 100617059360903) (lf 1134986279256490000) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 117654187327540) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1062954528037240892) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940491) (lf 3244363) (lf 990889780730806320) (lf 9731940491)) (node (lf 7315267597) (lf 95663954444312) (lf 7315267597) (lf 7315267597)) (node (lf 1941707) (lf 981902372954128470) (lf 1941707) (lf 1941707)) (node (lf 16175194287) (lf 8707529810309797806088) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 837759150552727568) (lf 9003002003250161090620) (lf 117108525670533)) (node (lf 64325524299827) (lf 837755296490618908) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852499029) (lf 76972794044428) (lf 7852499029) (lf 7852499029)) (node (lf 16712130743) (lf 846753699786424332) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414157133615939732) (lf 1080969474624847936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116998273120780456) (lf 8855392010868080934952) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956933029675210) (lf 134155384815652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872510601273245884) (lf 801722100888240148) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 1098987168514752548) (lf 13221601413)) (node (lf 57728185999399) (lf 954842292282884112) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 9298140897932261146678) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1062957277017636932) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745239183) (lf 3375457) (lf 891820483057057840) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 1080963973643681816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322848423038629232654) (lf 1004379691844468744) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194349) (lf 8117315064743311228936) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429905047) (lf 117660831105048) (lf 14429905047) (lf 14429905047)) (node (lf 93091568025198314593337364) (lf 9298023790048298139676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 860290892853379092) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754200477940) (lf 8707628891700623392780) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1319063) (lf 136352529055840) (lf 1319063) (lf 1319063)) (node (lf 138001394393259) (lf 864786790262145070) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861204) (lf 1004423674591936554) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056431) (lf 7231970434992514236436) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1140924423) (lf 3326259) (lf 8117414160427787976742) (lf 1140924423)) (node (lf 12349415590) (lf 783712100156669976) (lf 12349415590) (lf 12349415590)) (node (lf 118211393151111) (lf 954868680561950784) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 111057654505546) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035244966473436856328) (lf 3408241) (lf 129749620686896) (lf 10035244966473436856328)) (node (lf 35737416622097) (lf 1080980466318344216) (lf 35737416622097) (lf 35737416622097)) (node (lf 50033618231379) (lf 1004418174752014344) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 1062924286098276360) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550643867) (lf 89620667432988) (lf 12550643867) (lf 12550643867)) (node (lf 135801968418983) (lf 9298239962830412316700) (lf 135801968418983) (lf 135801968418983)) (node (lf 999917328870719638) (lf 1099000914557960212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 7305739392490930634764) (lf 16846315739) (lf 16846315739))) (node (node (lf 4362346525) (lf 79171279847440) (lf 4362346525) (lf 4362346525)) (node (lf 33539064504349) (lf 954858784957300782) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 108864469516336) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 91266444738596) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 5033271307) (lf 3522875) (lf 6936804527508742930474) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 927833887449874456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 1117005965339394126) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 1099008059235991647) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161191059) (lf 3416479) (lf 9002857885863061717048) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 1135043453861691416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8043744303020015894674) (lf 122604942131212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 9002902895471056437256) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736280076) (lf 138549404860468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 66524279136281) (lf 7822239234749645635624) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510256153) (lf 122608834625572) (lf 6510256153) (lf 6510256153)) (node (lf 139105067245805) (lf 765693303332306964) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1400995) (lf 756683908678221840) (lf 1400995) (lf 1400995)) (node (lf 139101174472891) (lf 954865381221548084) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 1004413779524010034) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 111055640854564) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286739) (lf 3326221) (lf 134148203610148) (lf 286739)) (node (lf 30239724216359) (lf 6715398548333900709904) (lf 30239724216359) (lf 30239724216359)) (node (lf 1135012671898730652) (lf 105559559241780) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925351) (lf 882810542673657912) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3473729) (lf 8707709972986590625834) (lf 13624254603)) (node (lf 4093992997) (lf 1080956277062172696) (lf 4093992997) (lf 4093992997)) (node (lf 12175328513094792527882) (lf 8855401042256591503444) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 6272523563778688778248) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161436819) (lf 3359103) (lf 7305793462074738245692) (lf 14161436819)) (node (lf 837769598262853778) (lf 7895963154052764991516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820755) (lf 1004406080392364044) (lf 6241820755) (lf 6241820755)) (node (lf 1135041812513980628) (lf 666609713080860684) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121506572230805) (lf 864793393975787578) (lf 121506572230805) (lf 121506572230805)) (node (lf 66524279119913) (lf 7822284270745919422504) (lf 66524279119913) (lf 66524279119913)) (node (lf 794649) (lf 122609640030244) (lf 794649) (lf 794649)) (node (lf 141304224653501) (lf 882786895388770324) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 103361072824356) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 7822257235954015617040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241696) (lf 136347495694388) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1004411581708681284) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537246853) (lf 3539279) (lf 882806686598234160) (lf 10537246853)) (node (lf 11068316686594471133196) (lf 105557411659800) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 1810629) (lf 1135024762163822678) (lf 1810629) (lf 1810629)) (node (lf 16040714415) (lf 801715503818375176) (lf 16040714415) (lf 16040714415))) (node (node (lf 116558702747780) (lf 1116999919636250640) (lf 9002956971651933814852) (lf 116558702747780)) (node (lf 33538930286613) (lf 1080949679992504348) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045637) (lf 1098983321835044876) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 1062926485121433612) (lf 16577650871) (lf 16577650871))) (node (node (lf 270359) (lf 963886881576763476) (lf 270359) (lf 270359)) (node (lf 1531963) (lf 9150548923247225389096) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1062954526560845862) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 945837291111579668) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4765048839) (lf 3375405) (lf 129749620686884) (lf 4765048839)) (node (lf 31338833158153) (lf 8855401004873196158992) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 7822347331036307374138) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1099000917779185732) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706439) (lf 3514795) (lf 1098986069003108400) (lf 13892706439)) (node (lf 1071961176664260774) (lf 954868679756480536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040714439) (lf 122604673597448) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 7231889363602151653384) (lf 7852679219) (lf 7852679219))) (node (node (lf 2214797321) (lf 136350381572120) (lf 2214797321) (lf 2214797321)) (node (lf 93696104730989123407855654) (lf 954848889352650780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 1004411578487455764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754200461496) (lf 882782497342357516) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1269903) (lf 702640708586242064) (lf 1269903) (lf 1269903)) (node (lf 7010609527555859234970) (lf 7822239238048180518958) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766869) (lf 1098971775352168490) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023615) (lf 9002893894868871446548) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2751668233) (lf 3359031) (lf 1062940778773151782) (lf 2751668233)) (node (lf 3959808043) (lf 963856087935844376) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489704943750) (lf 9298140903429819285568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1099000918181838922) (lf 15906726059) (lf 15906726059))) (node (node (lf 10805715085) (lf 3539313) (lf 8117414167024857743410) (lf 10805715085)) (node (lf 7583703081) (lf 1117010363385823256) (lf 7583703081) (lf 7583703081)) (node (lf 102157552558725185994768402) (lf 1062972116733624328) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305913909) (lf 6936804508817045258248) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698111115) (lf 92369916264488) (lf 14698111115) (lf 14698111115)) (node (lf 9076653868811560468630) (lf 8855220874082240544808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712789) (lf 12818186276) (lf 712789) (lf 712789)) (node (lf 9298289549712696230074) (lf 846753702739410956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346513) (lf 6420169578360718196752) (lf 4362346513) (lf 4362346513)) (node (lf 4362575925) (lf 1080959575597514798) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 129755190755376) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 846770192460890148) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 891810587452260388) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 8855220860888101011472) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 532543) (lf 954876376337989684) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 882808887433527356) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3178821) (lf 8707746001783609655338) (lf 13624500363)) (node (lf 7315365931) (lf 819750793317302296) (lf 7315365931) (lf 7315365931)) (node (lf 13893197963) (lf 9298140914424935563348) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 7305541231908302716936) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190542357) (lf 3506559) (lf 9002893916859104002108) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 9150341751067296202780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995625029) (lf 1004411577950584844) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 8707529812508821061644) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638221) (lf 102265520914490) (lf 103914654638221) (lf 103914654638221)) (node (lf 66524816023577) (lf 9150449844055423057960) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398278219) (lf 12818645028) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 81370840072212) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 945863679390810148) (lf 2483200005)) (node (lf 26940786663461) (lf 864770299735310352) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 7822284278442500816950) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 945863686705791044) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154255887) (lf 3342675) (lf 1062950674377408560) (lf 3154255887)) (node (lf 26941189349415) (lf 6442876952) (lf 26941189349415) (lf 26941189349415)) (node (lf 1810573) (lf 1135026961187078234) (lf 1810573) (lf 1810573)) (node (lf 62129722695729) (lf 891787497707962376) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838659603) (lf 95668450738200) (lf 1098987168515031110) (lf 5838659603)) (node (lf 64325255864341) (lf 7084387479601361141788) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206611) (lf 81370236092436) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121131113) (lf 8707610877302113878028) (lf 8121131113) (lf 8121131113))) (node (node (lf 221199) (lf 1135023662652096547) (lf 221199) (lf 221199)) (node (lf 94905178124558541550665770) (lf 9298140890235679752232) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 860288695306485802) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 1098959680723877908) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 828753594659766310) (lf 13355786375)) (node (lf 57728186064937) (lf 1080943082923098128) (lf 57728186064937) (lf 57728186064937)) (node (lf 11953940565910645915652) (lf 963872581281824826) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121098345) (lf 108864469794886) (lf 8121098345) (lf 8121098345))) (node (node (lf 26939175854093) (lf 3260771) (lf 1062960569982206000) (lf 26939175854093)) (node (lf 3288719401) (lf 1116998268757737496) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 74773166424072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 801715503818473480) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946378251) (lf 756694358065217564) (lf 1946378251) (lf 1946378251)) (node (lf 101717107957927) (lf 963856088607408156) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151127) (lf 990896931314827284) (lf 5839151127) (lf 5839151127)) (node (lf 8389615707) (lf 990868890009862156) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564823) (lf 819734300642705424) (lf 1564823) (lf 1564823)) (node (lf 9224227823600260169882) (lf 7822284274044454305838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 105015708942384) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 1062930883168501780) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 756683911430455428) (lf 3506487) (lf 882798990016774186) (lf 756683911430455428)) (node (lf 129205167055019) (lf 1116978477548142616) (lf 129205167055019) (lf 129205167055019)) (node (lf 860231) (lf 7896161339924160348238) (lf 860231) (lf 860231)) (node (lf 16846250155) (lf 1099000918718709842) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3375481) (lf 891810589734125618) (lf 5570207763)) (node (lf 35737416572945) (lf 1117012562409111576) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605092925651) (lf 105012755988492) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676543674628493180980) (lf 8707691939896383438856) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 33537050976269) (lf 1116988376039227438) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772813337) (lf 864783491727261736) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120967255) (lf 105015977410596) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366109) (lf 8707745985290935238668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12953329821) (lf 8855139796094808195088) (lf 12953329821) (lf 12953329821)) (node (lf 8389140541) (lf 864791188308672564) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 134148203995184) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 1062942977795899428) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 882806686598234148) (lf 1335431)) (node (lf 127005338443943) (lf 864770297587728400) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581247) (lf 116554675683380) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 1004418178241675324) (lf 1990819) (lf 1990819))) (node (node (lf 1946296333) (lf 3342661) (lf 828760191729549360) (lf 1946296333)) (node (lf 7315267621) (lf 954858784151683096) (lf 7315267621) (lf 7315267621)) (node (lf 8634058124478159274122) (lf 9150666041026793046100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 666607514057605128) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840614172431630340) (lf 734172510832263184) (lf 8707809062073997606972) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 8855220867485170778140) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 945832893937762316) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 76969035464716) (lf 16712130803) (lf 16712130803))) (node (node (lf 121508719730829) (lf 927847087293972544) (lf 121508719730829) (lf 121508719730829)) (node (lf 136901614297257) (lf 7896161319033439420456) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398212635) (lf 129757338239012) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345000124) (lf 6936723450620822208532) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 1098986069003108388) (lf 10000343173)) (node (lf 31339370061863) (lf 927820694518611984) (lf 31339370061863) (lf 31339370061863)) (node (lf 9445602264933595545760) (lf 927841585239539766) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134156258156740) (lf 990899676537126980) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 5301985295) (lf 3277149) (lf 103361072824368) (lf 5301985295)) (node (lf 91277957943850287122169894) (lf 864791188308672536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906611341) (lf 122607492390962) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242032) (lf 1098953083654012936) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14429642899) (lf 116553870237720) (lf 14429642899) (lf 14429642899)) (node (lf 64324987297813) (lf 7822284264148849655836) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 81370236190740) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950943288) (lf 7231889365801174908940) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778255) (lf 1135026963804553306) (lf 778255) (lf 778255)) (node (lf 103916399648923) (lf 9150666016837537234984) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 1004410480452206634) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 801722104512135188) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 1098969576328527910) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 9298239956233342550032) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 47834057990151) (lf 927847082797678656) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 1004418179181199434) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035244958226898321416) (lf 3260781) (lf 120953259130928) (lf 10035244958226898321416)) (node (lf 35737416622121) (lf 963886874261880856) (lf 35737416622121) (lf 35737416622121)) (node (lf 1974417) (lf 1004410478170505224) (lf 1974417) (lf 1974417)) (node (lf 16846315731) (lf 891787497708060680) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107389979) (lf 864780749122306076) (lf 6107389979) (lf 6107389979)) (node (lf 135802102669479) (lf 1116978477548699676) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1062930883168428052) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599019) (lf 8707664920497642422284) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627507527822) (lf 954842291477086224) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 35738222026781) (lf 9298023799943902789678) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 107764957872176) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 828753594659684388) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 92368641532038) (lf 3440955) (lf 1062942977795948586) (lf 92368641532038)) (node (lf 1053944579064422562) (lf 819747494782369816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 565257) (lf 963883576398102606) (lf 565257) (lf 565257)) (node (lf 8389533805) (lf 129757338239080) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 3219847) (lf 7305757431078695960632) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 138546787385368) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 133605361377491) (lf 860280996711710732) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 8707709954294892953608) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85835946946058649289785356) (lf 119857706909748) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 66524816023607) (lf 1080956277062271016) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120885273) (lf 122608700391460) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672121417788) (lf 1062926485121990668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 68723570810909) (lf 1080963973643681844) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 882810542271004722) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 103358119936036) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 1098979471933243428) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 7084369458605781860368) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 119853210615860) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1062972120223285308) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246859) (lf 3260747) (lf 97863514603568) (lf 10537246859)) (node (lf 4093943821) (lf 1080959575597105176) (lf 4093943821) (lf 4093943821)) (node (lf 1663117) (lf 9150566962934502342742) (lf 1663117) (lf 1663117)) (node (lf 16040943823) (lf 9002677715489687502856) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771907383428) (lf 864780748316999696) (lf 1062952873401057340) (lf 85771907383428)) (node (lf 29140480991253) (lf 864776894657495068) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820693) (lf 122604942589964) (lf 6241820693) (lf 6241820693)) (node (lf 16577880279) (lf 882782497342259212) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414157133615939724) (lf 1135012670153392192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 136352328261814) (lf 9150539916047970631720) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191345281055680184474) (lf 105014500917286) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 828743699055116308) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 990907372917112868) (lf 13221666949)) (node (lf 57727112241161) (lf 8855391997673941401616) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 1116992771199860790) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1062957271447494724) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892722831) (lf 3408225) (lf 945863679390810160) (lf 13892722831)) (node (lf 96218744414351) (lf 1116992771199516696) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879339945998) (lf 860268901815189512) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 747672311913824264) (lf 17248952557) (lf 17248952557))) (node (node (lf 963870385950048390) (lf 10939531288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772796967) (lf 7822347314543632957468) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 846758100181942292) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410315284664) (lf 9002776796880513089548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319055) (lf 138549404860512) (lf 1319055) (lf 1319055)) (node (lf 138001394393243) (lf 954858784151732270) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839366271999406669852) (lf 105014769811498) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056415) (lf 8707709960891962720276) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1677795333) (lf 3375413) (lf 8707709970787567370278) (lf 1677795333)) (node (lf 11342758024) (lf 85765396856856) (lf 11342758024) (lf 11342758024)) (node (lf 1035945575865442498) (lf 8855392024062220468288) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 109412288176133265261412394) (lf 1062960575552520266) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731956877) (lf 3441009) (lf 134148204068912) (lf 9731956877)) (node (lf 62126769446959) (lf 1117009263874179096) (lf 62126769446959) (lf 62126769446959)) (node (lf 63228026216531) (lf 1004423672310235144) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 1098953083654111240) (lf 2007157) (lf 2007157))) (node (node (lf 14698127515) (lf 1080953531236483100) (lf 14698127515) (lf 14698127515)) (node (lf 7010591510958326464662) (lf 783718697629237288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 105014500835364) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 828739304229896204) (lf 16846315707) (lf 16846315707))) (node (node (lf 6509830173) (lf 1080943082922508304) (lf 6509830173) (lf 6509830173)) (node (lf 68723570860085) (lf 8855392014166615818286) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 122608834625584) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 1062940778772611108) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 5033517067) (lf 3350935) (lf 828755796904312874) (lf 5033517067)) (node (lf 3288686629) (lf 954855485616750616) (lf 3288686629) (lf 3288686629)) (node (lf 58829979639883) (lf 1135020364117311566) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 1099008066416705644) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013723795) (lf 3441021) (lf 7305793459875714990136) (lf 12013723795)) (node (lf 92487031319405306755432466) (lf 6420223628153316507676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929188018558074372242) (lf 860285394758287372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 990866691792273416) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663780156267462668) (lf 837769597188259894) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542185) (lf 819747497601056808) (lf 35737953542185) (lf 35737953542185)) (node (lf 991317) (lf 111063492804644) (lf 991317) (lf 991317)) (node (lf 139105067245757) (lf 81367081975828) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 8855193839290336739344) (lf 1466531) (lf 1466531)) (node (lf 139100906021021) (lf 102261024309300) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 1004423675128807474) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 115454224236580) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p31691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c8b042c7883a0b1a166c41d0599133e2f484ce84eb07f413a427983fa09e213bc1fd04ed16762f2859c892f112424b515583fe45521b0c41b06c10d9620d836486cf106c1b344fb889613ea1e7c419079d0f2620c83c8878f10641e3422983f608a2112c1fb044908ae0fd822a84f707f413d430783fe0c1a185c1ff0615140e225850289fb112c27e422383f6088a232c44708c9158e2f385628ac3179c2b0455f8bce157a1afc41b06bd0d8e20d8362a2b710648ad430f83fe0c3a184c1ff06110c360ff830c84fb07f413e4467888e119a231c44708c5117e223845e88c3111c2304501889614022adc5e70ab515762f3855c886b105c21a4437882e10da219c417086516962f285a48b4317942d0459f8bca167a2d1c5e50b45482e223920aa3e7112c8f951e383fa478a8e4c1ef239145f62f3917ca32f07fc8cb51898836462240cc8f310310b2611182290c860b22092c0fd024920a641481b8a4331824380484391e6210a435c8f310d5485e02881d6a427484c37652158d3a1b02909c89511d521068db8840a42307bc21c520f902a23aa906c67b0d021862093c167024d482e02c864908cd482606280c1003d481e7d490b502de3d3a902c2e505ce28c227fc44b09fd480e20e80bd22e92096446882482f305ec1528178a0630ba417589fea05f1d6c1e44f8b9f1640bc7c385132061114e01c84528ad3160c2bd856915c5480634c86970c3123c647988f0a3ff47fc9008a7b06ee29da900c38f06fa2dea8ffc39106f60e3455b51fb8f661eec3c944ff8db613fa61acc3523f513fe08384fea3fb11243388618879710641e54c35986a0e2c1ba8b82986b2e3c1bc8c34a3f72afc5448373159d47e607e8500a3ef47c48fac04d045147ce2f285e709f547c632386430f9d0bf60fc82fca3df0a6c1528f16a07f112c07e84fe9f1b1d6c1e54f8ba07e3e2c2878f8ca07f14a428b903ea33b1f9c8ce51ed8fd210da450c44b09fd213e450884ea3d702bc15d51e983da0ffc2eb91e4879b10641e651e788321d6c1e651e582ba067a8f1c671011e09ea8f0c7d10dca1dd2165c41d0595477e20b81ef0865477616391db8d4a1a8430c515194de025c4f04c0b8292050c78644c5898a125a5fcd15123b6302c5f7838f17f1302e1ba837d1815476e8a88ab3154a0ddc55351d98f761ec43a251d78c4e113a44ac8bb1129205645d881491ef18c43c68700902f10f40b8918111ee225c43f8816a3ab181c3048766a3a717fc3008766a2bb19248ae51d1822605ea8e7c7e90f314736348841505c202bc15c51cb91f623f446e51c98802471e3f4843888531f5420781eb07de10a28e2c7d7084d470e2ee87df0bd947060f88438a37f46bc3f287cea37b111c2f485e708cd216647a8858a377041c281434988260d22182c01f22c60c141b151b98bce459400f815903ad46de484884ea36b22fc8d9c8fd103d46c645088a2a35f1d5c3aa8618a35b19a4354422783f6089a8aec1fb22b910ee20b87ed072a10ea8d5c417087546a63ae84f30b4146962ee81eb234a17b48d3c889118b231c46251a583d610aa8d1c413040e1a4415d81b30695468601d916f003d467e3a9815707611d8e20c8763233b1a5c3e7519b8bca10643b287cea3331be43cb51978db6041c1855195817a068e0f880ea834306840dd81a291ef0c8c29680ed023120ce3118202900320cc47b88008e8f00ec0c8811e8e871d1c3d98742a3271f9c3c951918c0617f4231518f8152060c0c581d6a31b0eec0eb518b831e038c05451898e4e04f41b1489b913623d44475187802600340385185802600348c1c0e500e1460631580310a5a113a8bfc6d90eca0c328bec727027a157a8bdc11922f320d4409c8d9102545de0df81bd05961f0c1b251758d3a0b2a093c7590b410486093800f024145ce8b98297052a3a528b9ce83053a3ad203cc085015101de03c800b00ed45c608f916f81f203dc0eb516d8ab21ca28a1c41d05911e762f486a7099d1e6e3cd87b10f3922b60ff91429143242446d489991ea226a3fac7f51131216e0548019023d1fe63fc88ac907b20f447b885a858b107416247fd8ffa228241dc8f5107545ae2228452a2d303748b3c8c31017238c4055165826e04ec00f5163827204d400f4439882e10e28b0c75902be16828afc0af05ba036a8aec0590451456e1fd81ef08714566439890911f1455e2078428a2ab03ec185470980d601b400f47038e1218043815153a2a60e0c1b5837f1705454e8a98c3506da2e3a8a9c371070e2dea8a8d15122a60e241b88ab6a2a7454461a836f159d45461c1836b07022afa8a7d14d1e620a8c83b514d852e0a5413f8f3ca2973c5c80282911fc1412e8259007053a3ca28a4c2a3052e3d528a3c57d0af61594573514587b6310a8a1c0fb0da20c2a8a0c1bd038a067a872c1bf038e067a805c34f073d402680490e5201640ac18990eaa0134024188c32906220c94809513fa27e0ca41929006a27b1ee43d8815d0795402e18b832d2015439689e9009a1ca0c741999008a1cb407c18c90e4a27f3fd419990b0a27b4054871832121f944ee028805503ad3a0601d8124804b142428d8fca804700947408023004e3c1a740c0251d2e00ac7404025804a00a40178e82851f0a9414d828f1e6144e6147829b05423f8289bc1eb084d) (ReplayFast.packedGroup 6 0xd9a976d19725da0c2297ac66f04f54bce0d683b2a5e304340ec817aa5df1d3c3bb52ed8db21682975c03700e14ba6162826d22c54b9e8d28070a5cb0c0490452e382b2046c0cd52e185f6467a96fc2fb07614b6609992d8a5bb03ec18352db827a158296cc5e108221c5417d834910e22352920c7d524814b5e1658215043a0e82966d2cd09da1eec2d04449889611242cf52d585f64262969c0c9059547ae13391cd23d60eca968c2011fe94b3e38a8348a59b13b42cf855f09264592965c49302ce168a964c03700e24b1e00a811ea58b031403852c3872646ac95bc7b30f6a4ada960c90502f947ae43a8850a2ef19dc17687d5238647ac46187a722ed4afe01d8078a57b24143ba52bb807602a240fc5b9103d4ae617c8362a56b084c16382c50f864ad293cc4c1097e18ec93c8488a56f084c16592b5839a0d92959c64900b21192958c47b0d71309e0648c26a55f1a9c26c47f7913a1fda956c0c909b14a1620c9284a55700dc8d2801ea553191423252a78a7a45aa911c1eb24454a9607d8122a54717fc3078704a54309e413a8671248d4a7e8ab817d1046222294ec0b101b14a6e34780b123394a6610e8301003d47063f791c0a52f05640ad8708a52b02848dc526d82a249b2949c15902b6007a936c3e524d9471e0f891c6a523236c35b528f82ba479a946c7b30f761e62945c26720d94a2638f87cea50f1a5425f52858ebe0f2c36ac6d50f9d4a0e0f792818fde10e293fc695057149f60f791e4a4f711d485952798ffa20b293bc04f00e149d61f887d722ad49ce2dc87d50bd949c63de83cca4df0544936c751076549ae3338276a4d318d48b552678fae49968ab877711d2220a931c06301b548f63ac815f2479498633a84b8a4bf1ec43da85a30b42478c27a920922854976053811d033547ae3ef91eb2385495e04b9256a4931f84924525b858a0b2c350827aa4b320e444b525785da02bc13380d9239a49568db8808a4a702dc26052518b72202a913c7650b49202e0ef82ed012e470c91388c3035e202c06c524f85ea488a16ec2dd015e49368ab923101b1492e34882df249348d490e86b6a48f05a42d14829a36620a2482c825120949160ab87530765490e0268226a48347ac2f6523f82be168a91ec48b0b4548ee3c68548a44f077c913448f891e024291cc48b246f05a43b285a28f43043c0bd46bb8f86158235ac6bb0f421ad291ac1dd24671f848ab5231901a2222917c5e709da4582916c0bd228548ae3f19156a4531a1c37e8792a44f470c8da817ca44b02f48f752238fc6455c8d3d1a70bd9488647086b8a43f05440be521d9116239a90dc2e51d49481601a91a500e547fe2f691f7918a23928f7c69d2285309e353914285771a5415d4845908a239a559cab30b0e309a2ccc74f0b31472e8e58776a3d71ddc8eec8e9117d475e8e1916701b5471611f9002a34b012402581d68ff71fec4165169a2d2470a8d1c1b911a1467606c86b7101e239a8ccc01300dd463e7fc862b200d462e7a890dd052241d28bbc8e10d6d457e34e82c6a26f041c36d830c986b00ec8c744c588921312182c41b06090b260fd82c8922310748ee490f83f647da486c2db2345242e20791a492130b8c90249078eae467247ec2a123dd23ee20a91ea91eb47fc61a48f3881e4712476c43d23ad205e018881691c707048bb483383ea20ca463c035231522ee3f291988857103c21542b9882a0ae2452c1e722bd17b62ee85ec8697104c1a5420f83ee083a108c1f704210aee20a82ba856b105415a44878882121a1a6c41306990d1e2098346868b104c1a243af88220eba15ec41505790ade20a82b6840707d410142ff83f20bfa446c40f226d109e2078426884b103c2124423881e108a227c43d089d13a622184e888b310fc22c44e588861392273c44309cd12fe2f184be90572234415488b911a222a43ec88d10f921c64468870908b2234422480f911a203a0dcc8c70371208e463882290ff231c452480d918e203240dc8c71035002643f8008907321fc41c480790fe201a42ec87f10b91fee45d87fa917322ec45c48e191c6238242ac8e310a92136471884c90c723cc43148e991fa23ea458c8fd116121d647e887490c323f4430484991fa2122467c909119d1ffe48487fe914724244514873921221ca433c90910cd236646c88e8916f236445b48b591da22d244ec8ed1139215e4768856900b23b440248cb91ea232a3f9c8f50fe522a647a88a88f5f24343d748d592221eba469c90b0f5d234648787ae919f241c3d7465f91aa197a2fdc8cf0bf5233646685fa9197232c2fd482f91a617ea416c8d10bf506e641681b8905720bc0dc4827905606e23ffc827037100263ff80088ff71fec00447f78fee00223f9c7f30011207e0ef85dd0bda22fc47e881f02a205ec47d87510eea22f4484887306460ec2817c4c3092d0eb620883ac876310441d843b388220eca2ccc5df0b3112f62f184bc8977178c25d44c18bc61302242c4410909122622084888907110424144eb888613aa012c5230049049e2f2812688a710648174445888a114a8f6c41723d947d60fd91f4a3fb07f48fe4f8d88323e328f4c0a523d147e622591f8a38707a48e151bb8db646ea8c0c43d230146460279190a2ff07fc8bf519f8822467a8d4c5e5235145d620e9174a2c3)) (q (ReplayFast.packedGroup 6 0x183c368827d1ac60f642028d851ae634b428b87c108321f343dc841d082e100c0cb91611b12151c3c984a51afe163c625826717b50f6620c860f083a09f46b18d991b0a35cc69685171abe35bc19a83d9055e359a1ecc419083a105c5df8bbb177a151c1ec83d7178a1754589465985f21964317862d2771196632c8e6d230632fc9e391831cda196465f8ceb2736345401986ed1abe39e61178cfa997f357c65f8e79273e08bc6f1539f866e00cc9db4e79a73e39e265fc41908360c2469a860f197e09fc69953c7a73e349a9dbc203106e22548c046ed866e1bb4101539f8832106c9c951839cda4e6c17c8d5f1c5e350c017939f23061bb410193b5845e375a376c6c50a3203bc4188837106a22a440a88d909d2045c2bb86eca73f0cdc9dc518385f24ee2736c41908364b726e7c203045e08c46e74cbf883210749db46598832106c96e86589067013c9e046598cb220cc6758e6d08f232fa736c41908360c1c00a8dc5806a460a419c6590066357c11a8dc5106620dc44a91810066357c11a88332736106420d939f272639b29cfc837112a145c2274dc58832106c20e8337060e0c2400c860f0da209f46e28e2984fe37b2361d39f106d196617c84190836196496e93b9066e350a32cd39b1c5e110c6848d5f0c7a08d40fb84190836107418392dd061200646a186c30c1e00bc13e88331b6620c446586590cba38f42528e28a75336cc6eec2af1bad36fe20c841d0cce4eda6dcc07d0b1e12226afcd5f1b7135e614b828b1b51357e2268d791abe36fc9da93ca9b7f357c9e18d79052a0a246d44db99af236fc6af93a927864f1c6ee827f08d636e26eecdbf1abe4ea42358ddca78f357c6bc93c71bad4f2e6af93c31af233dc14593caa76b12d425193b527954f360a281169b7f357c6f18d7904fe4f0c6df4d79a79a35e42558d72a7a30b4c1748bd2a79b4f346778d9327a20a446b153d1a786357a9e7c04d25d54f366bc84a91ae535e66af93a91af14f2e6af93c32796375c6f38da9096a0a2467d53cb9abe4f0c14a827f278e33dc25a8dc0a79314f409153c784fe4f0c6d953c58e561bb29e1c419083610749d2c277274a09d29e0c0e525d54de69bc8b6ca77f183c3804d799b1e11ac6bc53bd8016005409153bb86120c1c304801504554ee620c841b1c864e4c6fb53b7810a09f29dac7c108321f2c20d841d276a181c339822b002609d29dac419083a0a5c14582771b514ece3f9883104054ec6316832104054ebe2bb858914894eb652489e10ae229429d5c5e3016e06e21bbc9cf06ee274a9d4c41b083a4e9e324805904554e96303801304554e8e0278464a7431e440cb8408a73f2254227539d809e460a9cdc4190836041c36d830ea73312c43605397883210746d34d9f883210749354d5f9b3e357a9cac19108054e4e3688308a723064c0904da38032048a6d0c03f254d367e6d18d9f08ea36829c7c1931d012c7658f8b1d07b22ca26d3c08504e9367e6cf84a9052e369a9c6c02f022e45e4101538b81fa048a953c635254d4e2646c8834a70f1da40b68406a70b00fc8b553838c6a11129c0c6c70dd94dfe3c68404a6fb1b3c8fc537b8af22dc29bcd37906e60de4553537994ea0dd45b753778836105c1cd5375883610749b9c04d04454dc62088751119d4dbe4338880a6db1f840f382f5249913e6304846309f14dae0fe81fb058d13e627c8562a6d31fac36046d58db21b529b3c7510eed4d9637a86fd23b54d8e34882e10d714a1e05b9286a6c31ecc3e186c0a6bf02940f6819e90032004101535d82d21d942d0535b817202ec00f5359a46210aa9abc72506cd4a760f4929ca6ab1c54099834aa6a707c49a0c39926814d46165925b0f6a456a937c3f904ce49ba9a7c5b902f94d364358876a69721d44695349a19211b48614f03a1ba3c0c1219046a68f16e45d05345848e400a9a1d1dd0ef54d063f691aaa67f4cfc1278241208d4cfe802824921b94cf699e933f2036090c856533f84a2092c7fa533d9da23bb41228ea8a34302140fe91a0a67716cc2d88c94a6730df4095870f06954cde99b82a3053a400a99bcf51052e3c9299ad3351e860a5c78d533585460a747fa4f619ec20a5480e5333a08e437414a8f76a66323f4823829321b94cbe9958af5265b15cc571532b8aea162c65253298b0a15e456f53278b0e161453741058b0e0412992c56d15014c8e33b877aa64304f42b14a718b5629c298fc74f248104162c2856d15cd0406082810103ad4c7601c8074a6370a74821531989da156a98bc19f23ca056c13d5315801a004c03a5313883205740eb531182ba0f32987cafd0b562bba971c5d324ba4b8c00f448f8fbe19dc3a785ab0eed030e0ad80c3091d4c367fb8f45051241b2967c133259d49161ea826724894c2e0c6916ea6130ecc8ab930790ea220a982c0852607199c13c528f87fe4a3a915c1eb245548f62e5923ca603175c3cc52ff82ba3e3297ec53d0e094bee17280971e2d4a86965816925420f3294dc75323d54a464679290a2cf02c40ed927301b3459c06c48278fbe07a494d481d82661c540dc886f06910876062821d0595034e01a80a881a313b42af40cf82a210440ed80d102ee033c06988271032052a068c821103a20643ff80d102954bb69768163060d4be63188700a5a71a9c96952f7839a) (ReplayFast.packedGroup 6 0x153c2a685eb1056229c25e4ddd8f1a385414f8d829b6f024c9304d598c6a4e126a9c807013134e667a80930386072c2f28d531a96066c6a6858f1a72141c5a24d399a96354c67a8d4d0b1e17940ba8d411a72322c2dc8c8f0f1a36dc6ac4d3999ea141c6a64b23964634c414a8d389ba3163c5ed4db7854634c2591cd050a7a2c8c6db8dd1051236326e8cd050a0a14f429b8b231b6e37441448d829ba337441448d769ba31974310802d089e223c44c8db91b0e09fc6f04dcf8da203ec1864db788ea36da591c5370a7a14140498d050386072c2f28dcf1aee36346c38d830c4200b4227858f111e224c45488b717b635ac36880fb061a0ed40cf8d7102ea17041fa8b229b9f14f46828dc1852a11d46ed45f18da217c2476c89b11d9000632b88ab0ff222744498489000223b26dfc76f191d36c62998cf49b5b179c2f48cbe9b5314d427e4b4d8bca2d3464785ad192936662f285e91b23023c33884969b1f1e3c2ec4d898da20c3205ac013015102ce05980b50fe536161da84049a9f17946a74d7f8bce17946774d798bce17942f4845f08c2181c00984969ae70ed42014d63a41e1bba6adcaf7155e1b9457a4d5583d202c4174924c91b323646aa8aeb0b722bc26aac5ad0b662bda6a7cad915b616b45324d43816e49fa69ec68509b134ee2f38ad69a6b12c43c94d338d0a1b02696c5e70bca16ac2da8c829943179c2f28c890b523282693cd15085534863ef91c323ee1ae268fc75326964b82212c7e10849345691088869a0b36446f28d05052a347a682c297096239da616cc2d1a3d33fe026807499ef03f428145778aee307227ec5e70bca13f267ac6cf23e513f607e84fc99df112c8dd4ceb9a1e482c67a4cbf809e1182616c5e70bd211ac687847908c2013c65e4bc58faa1dea5ddcb4d16af16ac5a24b138fae1d3c9324a7183f6097246cca6914e229aa44ac533088921663f5874490af4ebc9d6483f90ea0ec241ec2891d9920de41b832106463a5a41bce9b066e3a9a41ac5f709d520561da91e28fff0ed413d46c38eb216722f9c2790c0e089a2f8c3b50619121e03e8657090d17be1a7822889d31d6c3ca44a5869e0c2a1cec7272641083e42b883e841b20dc44a8209806618bc227411790ba0f641048117041a083c252839d06320c7c69e439d8c5e00cc282839d0d862eea1cec62f006614141ce44a58c5e00cc2828d3b1be60cc41ce43a98b162d5a1cec6c317890bf63f185ec841f2c4c682420d822e082442e83d9041a083c1d482fc841f18bc0198419082e083c9cb82fd26fe0e7217ec62f00661414361862f0066373c6af420f8a0a357c67f8ceb1a0603b418f8231040620dc40a93cc841b217408b862f0066082428283d9094a33fc67580ed063e0834693820f22f20bf2106c6c7063e03b46af8e790419129642e8209094a33dc2a48419082e4e82252c4a5272e33bc6e044a5a72e35e21d4c4a51a760cdc701439d873a355418f8e00873b0e741458d32873b0c7c1458dac85fb106420d8417040608b420286f90739083e28284190836105c08c816d05f9045e104850510ba0f646fb8d091a86045c9cb8db3041e0a2c71e42fd880e1be41cf420f81da0c7c6af8cf71c861b1c9da820c822f37dc6af8d43041e0cfc703831f005e383408b8bc50c5238f46df82871b65045e7068df71a8603b418f802f0a0a106c20b8831106e20d4454881511b2046408b81731c6a0bf4721839f0c5a1b1c9e242fd81da14142978e2f0d9213a2107cd5f276a00bc18f80ed1abe30b4107420990ba0ea410487fe841f17cc41882030be217bc17e883d041d17ce41d88590be530b69cb93a88fff34241ec8df71a860c7c20e87ff177e4e5c6d98ddd1abd0836017862d041a080a3ffcd430a4a147c7218cbf1c6908261d4885d07b20824675852307b233fc18f862f0066357c3618e79040510f63ff88808413082428d82090a46353c65f85211ab5082e0ee929e84134e5c1048d33272e36b418f820a841b106420b8837106a205446c8119270e1bba105c41d082e300c5df82d11b5108261048d5f041a34ec7018337083a372c1578bbe8413083468a84a504120834714420981da18bc019843d1abe07dc20c841d0d8e1b0c1018c2d0412082c1038bcb04d209ac3fd4d1584fe34d2252c321063e356a106c419082e1294106828b080a1e346aa420d80fe357c20e828b1a2a0c7c0768c2d177e18bc019843d03ee081c10693b2985b106420d841d185a099c5e34d158832105c9bf8e00894b129467b828b1cbd33de20c841726fd129614584a519df09fc6f34bdb81ea2f6a65fc419082e065c3c7840697b71b2427543a990ba0ea46828bdb272e36c25edcbdb05163872468d3ab11a1312e318870697b736fc6d8827f1ba12eee6af8203045e37421d4c85d07522c4e14382a119ee367c69043a990ba0f6458983d91bee0c646af8419083a2f6c6d983a91bba2eea5edcdbf054238f25e2cd5f040608bc14393971b512c4e20c8bc517b634ec18c8bfd07522c4a5edc419082e0cc45fe83d518052f16143852316274e5c699485d9ae611d46c74813806a4e7217fc2ff10ba20ba3e6c1191026224c22746ff8c1e1bfa32cc58f09d513a62ba84e88be7083c2f982fc87b319641ec8cee8ddb1fcc40843d9a736106420d841d082e0c1c96e83090032))) (q (q (ReplayFast.packedGroup 6 0x11cc81d524da32211ac811524b88ea40825d6cbad248f491c14d82991e4d491e78e829d2051483e2639190a06317fc2fe920e975b17fc3de87b5095e127c3cc8bad05360a047f7808504f20b047ef823b2062491c5dc83f91619491e17582ed249610e40f88a0307f227925d6c7bd0f6a1e6481290290d5e0a147f3808519be09e41608fd9047640c45dc8b0d0b66491c5d6524b97220fe45815229a06a11e475a522183da03aa907c2c1044e47de0098278a3870b0413b5031814a40c49088b8d08870bb44fb40f5888603d240ec5e1103946f606292d6a37707fc94c518383ce4932262c66909890c1630a8304a2f716ac98f5179a66e4cca8b4c7d3264545860ef934ea28f1d949504e6b8fc2492a16ec1e705b9207e1ef881e921f4dd44874dbd85a639aa652c1031b7915a62b48ca481b307a406c4cb78b5a32da32cc5130cb134b6016844e994334b465050f3882a4eaa878c5ad26753f462e9925c9f9317449144ea787f2494274dc1e9249d37ae3f791aa827304e46f54cf787da33da44ac63511293a5e0ee92749cf3077c939488d8fc6223273bc53726f939b62f291609b4b269c6d24e6b859e2462734c4051cbf10340ae83ce9cb74cf4120824f1d65393692d82749c8700dc0914e39806e4a9a71ac72725b538a62e48e289c5f1c3c1a44e2d810a02048a14e2989da386a70ec7e50e89386e0af85a09c0f00e403844f78eba13da701c05708c138060e281bd033513de0af84f70b9a168227cc015026e13e26ffc5d30b9a14026fdc64108c537de3e587c30bce04ec2b08df380a6075a6f5c21906c9379612682532689377e6ef8c950b022bda6efc5790b0e2b826eec1ed0176075a6e8cdd106420c7c7e44dd19f6a0cdc8784dc39b8643cc19b8fb69b870c8418f8fd09b834dec5ba4ccd9abe08cc1178ccc9b7b072c0e48db78daa0c326d4c5e9017e075a49ec1fb088e19248d7493b927624f430c4d8f8e564cac9964d8d916a22aa6acc1eb03c62bd26a3cd471ab2300c0868ac69ab3044c0878aa69a8f298c58f8111166d34e60f081e514a132968a38af5228e15ac652433d85f60cf2686c69f0c31036617080af01b2470a485c7e3121533e633b87d30d6d33de175923499d702c434784c099bf021413d4cd98f6a1ef43c94cc98fca1cf265bc153196d32e60ef817a996f077c0be4c9f8baa066a64cc337064635aa32cc0ef0cb131be0268070985b00bc8bd820297772eec5a34b23876a0d8a41ac58f106a36e24d3c46f134b269c6d68d7d164603944d282951bbd2c8e2f484d91b5a35f43e487b71bbe1b042588295134911fe01c847e935f15c460949a98df210324d3c47b0bce17a466c920b199126962f385e919d5232e12c91f4915f021413c4577915e15dc55748af8ade1624555482d985a3432415c34f061120962f285e9010e125a403ccf91b32344a3fec1e922d1197e731858f1cd503d607a86c905fd00ae32f802b1a0a11d424c8d768fe7209446a46938dce326232fc02b052a341432f8d791bbd197e24c846b1bb517ae15182891b8500ae2f58295005617ac25682a31bd5196e07d811e8bef085c16545eb805617ac2568d968bd70a746b445919b5a35f22a7c1950bca14ec6c744e38cce09ea015c02b08af341423d846f198236b46a3402b805603c422b854f0b2234143db87c50e7a36a4271858f08f611bc2c9ccdd1b5a392a2c8c0f10056115c2a78da91a0a1cbc2f385e51cde163c2c285731939153e682847b08de153666d8dad1c91001e2c784411b72227c3fe87f9105a001c275445781e200ac68287b70bce1f142f4873d09be38b4723872f09c6163c719846f08ae389c304845e89c7179c2f28c9f195a15c457744e18a7e048a26fc4751a0912f601b847f84b233fa22bc5e70bca33da078cd0508f6337c6d6846f1c9902ce319916a805734145918cf51a7235640158e691c7214240498b231a0a34e46ac80b3005638e425c802d0c4233d4734807d0386072c2f2844f111e226445480f109122f6c32e8dff1b7a373c1da8c15033e386c1f98b4481e303c43188d050c4233d473484410bce17a425e89a718de269423f845701ea138c6ff88cb0da218e4383867f0c31115e68287f308ae11ac72644bd89c21fcc22b854d1c99115e02085e70bd21182078c1f51b1900ae015850719ea146c719402b816633d4015858f01e103ce3338688805733d401580f19b0e0a546f0402b812612e405981c303961794078802b033e38440ba8b44805717942f38c83135217a4638863100fa11043c68d770e0e00ac30486d11bf6374407a88af0012010422b91bd1c4d03c62f485e518e2322c04984b90c6219d4059807d0dbe070c0e585db0c4200b4227888f112e224c44c88a9100e22dc6dc8dd10bee196c27580f101e612f45a285c10132067c3b487d5016207a41e887730e0e240c3688cb7037112f62f28c8b012612e40b681750b722d343c68dc11ae102ce67a8e571cb638b4310802d0a1e113c44788a91b6e398c31880b317b637f43688ddd0e0d02ce72d8cf51cae143c731802d0c42113c44784430bce17a42c884bd190a31cc4d584df09c202cc2a78e490c76115c46587f30d2601ec25f887f0cbd153e2f385e908c2013c23c8cda897b33d472b8e5b0b26110c65c85e70bb617a42d58ddd191226bc63a84e10166) (ReplayFast.packedGroup 6 0x8dc94f91ab037a4e74793825d164717fc2fe87c3009a0b048e18b230455285650a82ed18814e763da934525cd4a7e5d6904305ee08dc9ce929f00d63c9c2ff85fd04ba45e416091c304560ed48c4846527ed4a7e9ce9043046e3c9c94f8a30a73b0bdc0728bad25ce0bda990c2eb05da28b2972c2eb05da28ca5c0c1610e1108de17b9043175a1ed49e593c70f86110c5b380bd1e4e4f8c8189321046e03a49ce8075001a496c1da836117020bac97253cb85ee410c5d687b5279600d48d593452332231a9e5c2f701ca110a127c24f046e3f7217bd043175a17fc2fe87b50f860bdc9ef91ab037a4f2c12d8f270582470c13c83b500260d8c1154beb97d60b4c52a4a15a7fe28544e68371139d28561be838914294ffe5128ab306de27829e5d3cb27bd4fc650082ed176d4f7e13193dea7c74cd480e53df88864fc499642f7a0860bdc13193ca93cf279c4e5810d140931066208ab317ee0df45584c4198820e241b88abc988331041b78af8a7971ed49a293b9a55e242217bd04304c60bda518ca3105d60bb416a8a0aa5cb2dec53d836f16dd2e3602a822897032e345c0836b16ed0bde5d690432796110c5b392e50c0617fc9dc803d11ea039c9f182f6a7972d9c22185fd1d52406c9f184732032039c6fb53b996ce110c30087c3279623d49f1836506c24ee496b5229a452411a9e5d0171d5211e480d52e58f6a1f0c39f86f727961032793d3df1e4d0bde9cd92d725ca337a107c20f05ed410e82193ff22f2483c9fb53ffa08603949ff503d86463df2807c10526562bca7c4d03d1f120c8c80753ffa0862eb490792e727fd4fde23793f697db2fb41698a56a767020c9d9540599be0fec03c5403a26e0d9aa00d3f920694b9e8c380352766461c3e587c9006a231c97353ffa7ee11bc8bc53fd85aa0b9c3278b68a7f74fdc8bc846b25324fe614e8f1ea7ef3c8414e903aa6433f7c14e8f12941f2a1c5ce857d1761242650782ed05aa0b9c4f94443a64224241758442a7eb2b742c38c90a7e700d49f7c0bd085a33fc9d753e98b961e4a5b3cb6705d60b541738b60a66f2ec42c38a86a0874cdc82185ff0bfa4fa493053eb88e63c829f4c5fd27d2097a9f3c169079d410e99b8bad0bfe17f482193eb0d522d9c21693e726594fae99b8bad27de10b49f59194a7df2eb499b80bd27c64b5c9cd86030f961f243da87c327de18d439e93f1265a075c042803d22c60e8a9f8c0e717a745e423d917296cf2f4c5c682d116cd4fb602c82269d433a8411d8eb2a0874cdc5d685ff0bfa410c216932d27da410c216932d27d712ac9f553ad80aa4eb29f5c5fd27c64faa821c2e705aa0bac5b093e320864fbe2fe86371d5a37dc0f683a50dee10329f6c6a927cf22bc263936ea0870bac17393cb17162c0c2558451094e45e45c386af0b6e410a9f2c58b13bd4cde5d6933727ca097c2fe93e6a7cb4cdc9f253eb9bee3ab29f3d3a927ce097c2ff85fd14620e4c9b791f704554fa69d493e785824dba9f2d2af141d4f8e2fe903127524dbe9f1936f050a3fb42398feaa66f0b5417685ff0bfa1f2c3e493e9085a4f941cc839304be4ea49f386a904562844265936f0016004c02a864f266e4ecc0eb4f279fde0a0c79353e58bfa4fa417382d505da17fc4f993e51bee4dbc35782850cee4cdc7f68a0307fa337a9f2c5fd20624ea49f253e985ce0b5417682eb13ee282c12f93a927cf0b049f2d36f0d5e0a147f6537f81824dfa9f1ceb527c30a1475153df853a0a1478a5339906e3ada3eec7dd03c64ce29eecc250b122ac2349c6e50d254e6e0e3939b05894f6e0b4815f0815283e9ed89ff059e283a9edc2d305ca2d9a9ecc9df05a62a7a5e1ca1b05a62f0a974c3b706194b9697281cd25d14b963e587c90f86075c9728366a7af0ba450d53298b0e4ca25f3cc6905a22f9a9eacc0905a22f0a9e9cc250b0e2ac29e8ca9f0b122f9a518d3d114620b445074bd385c60b3c5e95321a64224244ff45698ad24f360828d8f192537de3538df6a79707b4052932ca78f4d1403b51a38e1e04ac8d153c5809a012c1b340b5801602d2757c46f1d5d4ee61da813506194ede3da87c30e814a66823929920754ed61da8cdea7670624054485b8076216a6fbcdfb08be004c0628df724b60eec16253aba7563aca9d7c075273b1f2c3e48013234a4e7496b53ad86aa08a2756d3ad1d5a11a475753ad88e211dc81653ab88e240e29d4c4c700b2118a9d0c7c30f6a1cf29cfc47720654e761dd925aa6df411c9278eb4a6734ce49b78426a7370eec045925aa70f1f2c3e4830b06120edc07f81d6a6ff0214162537d87fa0c329bdc19102414cb6996934f839a03aa9a2c1f12355216e0c8885aa677006405453338ba21e4a953c0a508192eb65d692a70536409a996c5ff0bfa1f2c93a80eb1b5202f4354532388d240e2990c2e905ca2e3298fc4771d554b6e0f680a501d54b5e05e82c4a54f2eb482348c39186238435852a188f20394755529f858209725ebcbbd07ea2f5a94cc46b206949fe16086a8a4eb06ec0e380eaa4e703fc185525183da0662926c04f08c52eb62ff8bad24a20a6c14292471fce12ac042902104f21a9c160924d04bd49465d685ff248e40a42558281206a3fbc042827905824942932c6a71bf5498626986a8a4bb131c6fd525184be11ac907903aa49f)) (q (ReplayFast.packedGroup 6 0x18c47c484c11bee31444f089cb0d4e50744e7870f13aa178c4e686750f6a2774a1083d126861f643da868b0dca29f44e3915b273a2742a10c9dd2422271c53e93438d0e278a53ec3f328411ac62dc8e7907ee4d0a260cc511f120084a1182e705aa1ed40f8843907a219d43de868b150a29cc3ef86a714fa1a1c24e84ad151623c4541917b091e06a4481890110fe2384260846f0d614dfe9bf925aa847314417382ed1391508637291dc93df27bc5864a5797720b9452b4b27a84650845935423821a043c60c4f118dce0444788542182222d22788cf93052a3c427bcc2951ef14e763a893712739347e2098d1ea83f0b541768a04a83b0e4c109825ca8371ed43e19417872a1cfa7f8cff105063ca24f7c2e513dd4fc61728a4ea6730b9c9f84f8f9636043c5f84ee38b122d1a6e1cdc31f1e3b8c8244837906e4ce29dccbb705ca295250dca1b208531460108f8918a2506c9dc4f33a82e3c6c13f8f32a82f0a541418fe4962f27bc1698b16a7734ee46288f890042505ca0dc6311bee4f8aa0cc2831e3d4046808932ca82f505c01086310f861ed47c493450e7a0e82a0bcf8918a21ed49a2839527c5404605e87b503e210e49a287bd0f924fbc487800d24b5314601086310f861ed439e8c510b160b9c2c38bb29dc70c8c19b901098a33e24010863118a2162ca0c8df78f6a1f0c1cc873e99670b541768a10940f0b541768a0698a33e243da934526a6162c55981f108720f441c9941704b20da403680210c6618c433a86050c0617f43e587c90d161f0c16a8c3f0b0e2fa405e8df725ae4e6c0eb932b0b0245942ad8c9326fe09b42768c51195a0bec9708687095a21dc43c8cb30a92218c47087d302120ce4358829508de11d47b54c3f8b0e30fa759ceb306423b8aa0bd4171f12098c1cc858b2833161c1768a50a82f00847c4932d83e212c49964f89804218c43da87c30e7a3e22a07d41715993e26a078f8927f9505e17489dea82b16145794f8980423e24a0793e2a6974d2c1d75413826e1402a07c0210c621f0c3da82eb281e1cf46355411a04611ac8104c6b98d62b2aa07c0210c621ed43e1873d05d64fde2c393f6a81b07141b3540b825638ba90fc1df07c2487aa04c5a30b3a058c45051a78fc6469c4464f8f9b863e3a7c4c631274137466e88f88a80f423413f9032a78f097c109939f873e098a74fc2d505d608de2c38bd084234e7c75940218422181411b8295052e17f40108e9f0d4e49349e342118c0a08440728020a7ff4ffc16a82eb15254ffe56682d1153d4f7e2c28aaea7974e6c0eb4801900201a2010c605004208dc9ef93cb04bd4ff6579858515f14fde2c28acea7970a5c13f93ca990f15c464353f38066113a9e5c2c127954f8e2c3858b19614f7e3028237052a09fc14b80210bfe17f412f93cb115e4ea441d53cb8bfa3b3484a84732752424a9e3cf7708de3dca9d7d16f027d3a7e3028e9f04214e1e0519162a5d30f040eb4c6b8b1631aa973c10303ad18fe3e187b50e89116631f8458a4cb05a40b08500842308dc1089264a58304f41b252af9d0e3ce42398f3aa4cb0a548a682970bfe136435384c704f2461c41d520f8066080a8fbc03918dd418e7219031802a01c27abcf77278e3dba41dcf771d2a11cc7b94211846e08442ff85fd1e5e0a5c13f883a9e5f1ed497391872422034a5c8c435235607bc205483b89564abc35488af098e2e42418c7bd0f6a186e1ff879884234abc518420f832e33620c0c213073d008611b93b90302418c0108295052e45348188f2f045e07c4996920f1ee6011c31f87b508720f4420f80cd0bfe083c156827707fa0fec1da8bb117722c345bb8f5703be0c7c94f420f841e0842010c295052e45348188f2f045e07c4996920f1ee6011c31f80e10f6a10e49a2861b0f961f2416a8211107620c48fb917927fa4fbc9cd802103ae0e841a88f56a3ef40c43da81f108724d1430085ff0c360e549c38f57004201d49d791f68043008401b8203063e3c3a930c10325d147860ee83f111e5418e0c0823720c608bc9e548b19162220a891c1010a01418e99b82eb1df329ec581c587171506069dc8181046e09fc14b85ff0bfa49843da81f108724d149f987b503e210e42fe84ab160637dc7604ee582a64b049774ec19d823bec2348ef89d8311dc2389122960717f4102903127523b048498473212906065b38237277206045818ee520c60b8c1008c089d833b348188ec0a0c708dc9dc8b6703022c0c7729336a0c3161c5d84ee584fe0a5c17582e71716039c05e86030f961f2404e80a31dca08149cd81d722ca2e2653d857117113b9607285fd09563b947608df720c211b48314ee58bfa40c49d48b919d9a423c2369092960709fc14b8293210e40c482f822f16062ec458684af0f7a1ed43cc911b0b722ee2581c2eb17162c0c25787bd0f6a1e6488d85b917213a7e2ff85fd24c120de41b8e9f063e3b92478d3db0b45060605293b882ff05fc0d2818090431b943e98821104623c448191e10ef61e9493247f38bba1fcc8b053cb852e453414a90311e5d4f1e2358f72a087410c5bb539d91f21dca8eec5b91cf247748b4529f8b7239e48da8180a4cb1abc39b4a1b85ca286a821c2ed13e9279617382ed13c9207e3ea881e975b118c06282c485ef4fb402c9264846f1ed45d6904305ee) (q (ReplayFast.packedGroup 6 0x16942798a8d02262a5a4b7d3ef05a60ba45494927804225bc0bb8bd10b16293c169892515862fac493920114b21a6c51c94310f6a1a2c69c8a510faa2fa44f881ef22b64a0c6f58a2b07a22acc5c883690ea2099c51292d902560bec52483af09ee21ec526815721e52fa64b781770b16293c1698a5914a22b0c5f58be90afa29027c4c3f924de31468ac936697d30fe401082d314a234e44928927240239e445e887324de28ac7be8ab3149a1ac414e917a949f162c0bb8a4e97a325c45f4897118a20ba45e8858912e12fa616982d10b1228ba508c01308c525c64b88a1105d22f524b8c2d305a228ca4b7cac302ee162c5f58f8917d200844b78971240215f49998be09f13162c1698f8897231ed41c98cb1172146a656193e29efb05a48d44d8f812649d26adc5c526b932c63da87c307260c0c8d581bd06c531a67be82851f212b0e0bb82d515f5293e2c38be890cb19ac13b41778d3a4ce46588af3196205dc99c82eb15950cf600980c524b508de63482e9149d05de99c869d19622bcc658933915ea0b9c0bb91c90f6a48441e8915b19624ce4353868b0fb22b4c5428d5b15ee2b0c2f1941d0cee1d4455d932d0ee505de65893390d3a2bcc9958cb126720084173823702ee1ed40f8843907fa0f44a1d86a70f7a1a2c3e18af512822b4c5578a8515861f648ed93650bc6507455d870f1a3e4bb457541778f6a4cac0f88439046e0ff417383d1268a0da4658933915ea2abc5358a8515b62b0ca0e86e70226054455d833d05f6219442f882310ce21cc71783ad034e0a0c0bb423785ce4cac658933900421ed40f8843908162bd44a08a85046e363a995ccb126721a745798cb126720bb44ee4cb1a6721a742c5932b19613d5e9fd82951ead4caea34858b28764ce435286a700421f0c4de91db28da511499544f98962465211bd41d0f6a4d14a1d86a5046e232ca3284f8a8db4ce42c5946b8b02324aa34c2ed0b164ce45284f0f852e0a547875467821a0444596546584da4b5a9dcc10f16e146a62e291a8a673161c35286a700421f0c99c943b0b0a252c8ed9329288a0412976c5c709e64bb436e4237a8761a9435387c3232a028c04e82371cb54ce62c3869d0b0a2be4821c2ed13c1238e16088e29ec34cd47b04f9b852e09fc7cd4a1b812646524f7d04305ce286a4f2c9e513dd295e99c93b89407295c17382ed1405518e3c68706a8c310140cf53a98c824ea2a2fc01708c55176304860f0d51516e2eb868519b151660b28278a6671bd43de87b50d0a4cca067c3dd019d24162dd890481eb07e407a53018f7a1ed498051d182a20f748e854578076047aa2ac6610d11514e2e981a0a8a307ec0ff8360a89f19ac457544d87264d12686c6a31a19512e3e1944489f31a9c3e191db09f21c22a24c3811565511e109825ea88b13bca21c55f0ab604ec231444b8896111c2ad544185f20f2aa1fc1ff08961b6c30c543d806a01d2a1dc1fd03f64b5a72dd1650ac1093672d824d2679506ea0d82d317a150e69269298a86f2ef41698a16a86b032c0eb54338b96168a9a5c2fb269550c6a1882e5059e2842a18cb6905a62802a09c5612826156aa17c08904f150b60888b0495f7161c57d542b8dc61b9455449058eea24140bd54298dd62aca996d32d11f1508ea1482cf284550a65e882e316c9509e2c58bb2a84b509417182cf1525509653982d114f5508e1688b8aa843508417182cf17a950865b482d1171d4536122822f1d7d08de9d4924d04bd008611b84d700413f76128823904863f72793c27f1d9928168a68f26846f08dc50280210d3a506c2c393eea83728bc506c2d114194fbe4e582d113a54d0e2538636846f2814010869d046d40462e7923e846f0ba4169823715252c8e1da8276940b2c8c80889dd140a16144f0532d8e1e4dc2808c58b0b0e2c8c5028a509f13161c5284f2f939631462c48a0c8d6304343584b2385a6008434e8b23153a28142c28aa096470084169869d0b0e281457dc58b17d128160108a050d061a6c2fe87b51bee0e649a08635086a06f4131825d1e5e4934591914d27f5282e406887a93ef162455949f395f627cc17182cf141527ce57d89f305a227da57dc2e505d20b4c5b04a058042281417282cf0d3a272c2c38a0c95db04f41b34a05804228144fe85871391281634e82d314e627d62c38b648d630fdc94f44c189820b941678a04898327d41698b5e84232dac1698a0280433e241088c51098200843188df727f908463da8f890d6207c421c83d118a2130401086750f7a2a1c1678a9f04222bcc808915b07fa29b457d81df093a12b48bd88f115d908465588a8704021ed40f88439268a18cc318860128362be4329821120924fbc372800f006e2bec9be8dc28d6331442608ab11f12008431887bd13be0b945438df715f2277c57981e90d0e1f6c33a8afb07ea1b942bd917b0d622b745768a6d1c5215bc572512b85ce0b5453948379b863744239883689831ed47c4934303e210e41e884c1268a0b5401086311bee314433a87bd22562bd45508687265a2bf412c849d095a4b5c478826515de45ec247874f034a077c47c8a6f10e6456c1d98ac4a2570b546288021273a1a1c895539d8b0a2a72895cf8909824d0c01086311bee314431985fd0d4e4cb492685851ab6193c8958469225d4d0e17682d50042) (ReplayFast.packedGroup 6 0x49fe335927e824b064c092525386fa502a34ac69524a5470e33591c2a0231d6480852c18e4e4b0292fc64927d911261ff92fe85ff112492f41f983f20bfa7aec44925993d6e7af8f5d08d63d6a82ad0ad214e11ac8544231a0aa08c480142f78c860bda827c235209d5206399873521bd4f2e007801500e9453e14793caa297452ca40914f05123d4a298c5310a42148c7d75487a90e0a8c1488fe8a90f3cdc1458f1e851f0a3ca3f8f1d05163cd2a3fc2a328fd5216008801700e941960278dfa908b211412b4c87990e32427edcc5d166e16b462d44cd8c82133492648b5838a1682448c8b511212f7e5ef8faf0a4e3e8a5efc52b0a52431a16bc2d705e22f7a75ec0bd01d508ce75e8fdb049608cc83251ff8c860892643cc8715ba2b962b28ae4990f15f46434eb98fbe47fc35b4ea19d423ae29b7d36f08552e962b88ba4a90715ac5d148c38fbe230c2f6527f8c8649fa79ec29f1e7952068a5828b229d51fe14882a51fcd51f676e824b200951b6a36829105463a8aa3dc549265151e69b792329da342b485384791da14dbe90e936ea29b143428f91329f97149428e850b1f953a1e1438e869d7b3af475882351dfd3f7678b8f7f02e240023fdcf2504663cb2023c0470ff53a1674282351d2508fe792823f1e253f6e820823f1fb53a867ee914d1d4151de5b18b8705be2e72a3ac4b30f253afe31690e09d773aec12482311d7d3aee75d8eeca8e7092c119905aa38b190c1134ebb846a3aea8c7d18f0c5a18bc86346ef8d8e1bba298d0c70a4a3e8a092c03b0a62049275cd1c51db63ae475251c5a8e647147ea5473849608cc82a54719db60924752546f911e22642444eb9849608d475c53fb9dba3a941458ec2a69341d485b8287200542f685e8edb1dae11ac76a50bda69211cc23c90bc93a30f5c9fd457393a215cc2c28ba2a69f07749a75427a84e16142c38a88a84f509c542546d9d0e0a2c741483d9d2a20f475a546b858228aa8d6c4cd235951a66fd939d002a1402879c6db21e5519685390a908da3b42a2cd459219211a4861545988de11d485e5415a0ee5052a22cedb08ee430a999d00320ea0a2c86e5139a0de0a2c7fc50719ff60a2c8385077a27241dc143900495274ccc5495415a0da42e41458ff69a2b1f8468a9234a7f705441054a9399622a4a9f7cf670546409a9e5cf69210e0a24814539d8f861904a218b90a2471f2c3e49122a6534ca43ed8adb0afe2bd2215c7e108554e1e2b08104a6df1f8435b534f8fc21acc90e9232a69702749c3533988a651647c653339962078c0ee8a6a9efb1ef40b08f7d079d20fe41f8e2e90fb1044387837105f62354438887d265f38bc996c1ad07614cae2e38792a5db01c412f40cf8256033a973d18704bd1e862dd87a0907f20fc4344c5198a249b296cc3dd07be2cf294fc85510d9496e54c810498a70fdc629521784c60d5412f51a9944a097a8c6c2e117b92ce62d58b3889df1f2c3e484ef242e08aa8bdc26322c309748acc03518dd43f607d9456a1e7041c2804459808e1162512c03500e10dde5128377071e0df450f4a25946627841ba8a24a12b1b943738a429f7703f429f4f8fa8ce3e3a7c4d1ab037a0d927bec7cb0f9203fc9734f27827a04125c0c16517013b361b1825906cd26ee4dd8587128d396e0ff81030e1134e6368830a89df01542774d1f89e2157a658c1eb03be07945314be997d211d423d8ef097d3442c23b8ef497a319ac13e4bb3a016097a5d3ce3502092e46320845e967706f49a74a5d8bfa297259ac4ef04bd2b0e87e8fbb0646438a54ecaf3153a2b2a54fcb3d0b5a319a54ec2df15390416082932e953704e41824a998896396a54ac3d307d20fac59a4a939596076459d48d18da22342539c0fb1d0129762ff86a889df1f2c3de87c90f6a13ba262c4c50971020e041808103ad294601e80a8949f1f2c3e482c105864f2a526c7cb0f922194a17918c9493002c00680ca876f040c1db830680a7014c2314a399e4e3ad2515c66b04f127c617d92ce93b74dbc13f8297212a424c2398ecc93ab03ac05e8b6693a32ecc2b68ba69263022c0eb44efa3e208aa0bbc93102ee13bc4e88af905aa2a824e8c93102ee274416a939c93a324c42779414939f29ac0898aae926313bc8d449278a821524367870089df135c27749158a7e03f408f48d1a87e15123edc58b0b0e51aa2d2c38916dd13de2e2859c89df008449384f705a60b544f08913122a277c90084ef13ba15ec99989d689df13dc49382d305aa277c0108913122a480416789c913c205dc4b789e30b4a271c27789dc8b4b278c3e8869b13aa178c20a87b50d16456c94189d107a227345c8875104ce273c387934a89df249c27b82d313c21f4416a89df0d3627542f180211226245490082cf139210540bb896f0d161f0c0ef85a513a232c44e7870f0af615bc4eb89d91efa13bc2af89db0252054c3a788d08b4b16e49378f8910f60a74411921e89ef05dc4938aa1153a0084497893113960bb454f920105ca29cc4b784f70af64ccc54b44f78d362a543ed85e3125e24c490087b50d162a8c2d28a5d03de456c9418deb15220f445468b9106d21d4454792d90e1e2a6468f84f7153516960f4869b152a02c4497893124021ef434583f9012e39e494f88bd117e228c8d984bf196e458423e8a9b029a))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc56f81ef268229fc3f691ab06d210ec55c915b158248441e88aa905f60ad454b87510402105c3b6826504d209ac6138ad10fa20ec497081af035a06940a6815515b2179443d89d7008e2b7434e82c710563fca023c5e305f624dc3e986770d1e52d48ce88df11ca236c04a886310d621fc9b8833b068a33ac38887130dd2011a43dc0bd25ae450c0eb86a517191f468e48ae10d662b7c0f7934114fe1fb48d5836908762ae48ad8ac124220f4455482fb056a2a5c3b68265184e2b4443c88e10fa22b743478cf88fa31acc56f8aa90fda456c56081ef08762ae417d91ab06d221dc43592cf15ae4724570934114fe48441e882b5152e1a748a182c7039a4574a22476da3922b843598adf03de4d0453f87ed23560da421d8ab922b62b0490883d115520bec3a88201075e21dc43d887910c62314426833b05521dbc3b6867715ba135c56d89d703d217b215ac751059e081c13382b5075e1eac43c8855056d1cb62fe86090e0d1ace39591c915c22aa4381942b07ea1acc55c8853158205741fd928315ba19dc89090bb05da275c256935e8d6724c48e48ae115520fd4a15872b0e061f440f7843323560fec3f78adb15822b742ee84110ea219dc3b9890111d2238494f8a7f283a2a5c34882d511a61acc39690b0a53f0e1c17390b0926347245708aa928561cac381839314fe08044988add200e0b9426b89d692630b9c803485387be06d215ac3e30ea2099c15a81af03660ecc9a6834a90a309d40448930856b0f8c1338751056a214c428886b10ea4bcc1a55255a53e0d1a47dc0af0d2223ec92a80daa4af0e5438e8744a1db076c92b508fa75e075a721cf8721da0c7c7e34e3d83fa5282717d17d22b9383671a925f2581375e94981989b6748043604d09a90e423c81a82891edd045e6eb81171c7a36cc9cb829d1a1136ce08b8e3d1bae0a146d941179bae045c6cf82811b6523ce00c88ef801a047a08bce0d022e375c6cf82831b65045e20c84171a124e5408b4867a2de390a42fd40b1e1605cc7a2404783ee011a41fc7c90f6e12a436047378df23322275c6c509d51ab65438b0d021a2dda0dac37105f61d443e886e510ce217c47c833b0ee606d443b828b075d06d637287510fa20bec1b8886711f21dcc33a870f11de1cdc996883f11e621ac9298e2f036a21f434586ad0b0a2b2c579932f8fde1b0241fc37105f620fa433c86710e64cbaa7ed25f0192532a8f2c44902ba47940ce803b25493e361fe8f8ca9f71c6c2ad54f98df61bcc30c54f7883a1a943e754f382ce53ca043c035010d34fe70c8e0f0a5234faa7ac1f108654af60868c16892b1d7430c84950b45386e36686cf1c351e862dd92bd0f4153ce0b1801ea9e3160456944f7892213daa77ccad0b162baaa75c5df0bba53aaa76c57f195953ae57585811915489e0b492268ebb1d743b08618a9d3177c2f085dd1939539e2f185e10bba122c63b54e5807249da87ed0fd1ae9538e01b92768b7f227c45b85bea9c300f48b554df8bc2177462783e3194d37a614a8de8a9a75364a6985bca9b71faca5950fd852a37626c6c19121f912162f185df090916f62ef85dd29b513962ef85e10d8a14442de8d8d09c916f62ef85dd0ede14442de4087810e007aa6ec085003d536e3b785bca9b3178c2ef86570905121603e8484a9af05c42df44e78bbe178407784e6a9ab1214a69c899116553463f484348913195c24451a783d6469aa67c6f10dee3432a66c41b0e3a1f3aa5dc2e92975532e02c94caa2771c6c39f508d859e0b445b74ff19fe20a5413f8f3ea11744ec1154f879f0e0cdc1908fb29d8f422c84684731d8d20ae36a882aa997192423154c980ce01944e652f58e461582806c3bd25e93e1e7c383232019531e34e91752987530c16354c58daa0c22a14cf7f06463fca371c3bd08151b5e37194288da71b5c36987cea987030413d54c18d9a1b2c3e754bf83b60fe404b817ca97b1d6c1e754bb83ce0fbc8ab54b98236047490442bb83ce0ba41ea9156816f02dc15d54b78e321c5c30c54b58d1e1adaa58c1e7296152ce38d873ca9634d6406d54af85ea10aaa56c7ed268940f63f287929e333c1c1918f189fc740f47f154ab83da49443c8819aa9531bc466454458e361582827c5fd0c02510ca098501002a118a76ad0db0a36431a11ed44508f611d476a4231a09e08c4124823d1fa9529e22f8b91294b19143e754a3a5660b2c3538b90a6d74dac00f9209009a0b2a82dc64f16ed0906117824120b552860fd82cca93f17f48b5549d83ce455a37fc6310dfe1a22a4dc6cf09f54c86a4d82e92641526ea4d8a2c94ab0ba452a5145a28a0f9c1ea8bfca28b4514601549b85d628fa990d32118bd52669728c6ca8bf1834a2f53d7a7ae30241768a16a7af0bac9eb54978c12014a5efcbdf2182436c2968fa8a92b14a485f54938bfa181c344504fa15a413c7fa4517a182434428b8fa89dcb076c1fc80971dc952463318688a91f0bc434786b8907f069c0d2883ea65b2214440886b10e64cb41a4548d8f7a1ec4360548b8ba21e6aa01c13d1c6a45f492f9402a6130b441ea82670fc21a44a4582b9035206bc984548b90a246dc43a88810766069491949a7934e3412a44cdeb037e45d2a05c17102ea3e829f6cbab176a16cc58552ff8ca21ad2966cf51051241d28a5ca052295) (ReplayFast.packedGroup 6 0x466c559811315be0c3c19d9215093a1714478433ba83a1fbc9409285037e17dc394430f89da356a15bc6d5061d05e60bc8af4856b14140908bde82f31a7457c86a715aa1ef434587df02ee05e457e82b70676169c2dc930f14de057c91f935f08fa278405884bf114e228c40788db253a1adc0498771033e0ad40f78ace856f05e457e81770d3a2be43538ad50fbe178c3de868b07a20ad45678cf90cee239446d88dd118a21fc4748e79091e29bc57783fb158a4d9c9b885a70b6a0ada19dc17915fa05dc34e8af90f6a1a2c19d83498cee3ae219dc1df03d629bc9088ace82f305dc34e8af90d160cec1a481790cea3ae40f481eb13c2471c567417982f229bc19d930086930cec0bc8a6f0f7a1ed44a589470b4e1e643cb863126ca476c56f8e1b0b522bba19dc17914de05dc1e88401056a2b3a0bcc7bd0f6a252c4a381790b4e16dc2d68adf15de3f249b291db0f2613cc2ce84a10a7d05e60ef81770d3a2be43ef868b1296251c75c85ed117a22fc46488732366222c67b8acf06760f441fe8ac51566487c0a891d105220a8c0bc8adf075a0c8c2e8936520890cee33a87bd0f6a1e642e585d115de2b7c0a9817902262aca15acaf50d4e2b5434e8af90f7a1a2c3f185dd1ab2103c915922328f2222444085a710fe0ad457e930f0b721dac2da8a6f119e0ade56f923f1c5211f4573855109750ad633a85a71296251c66c93652651058e0b184f50b3d06a68b7812281bb18bc69640d781ae06a406e42ab8a3e14747d742399abe330c11c8d6681b302c49b640b78d3a34ca023c0b713ae036453f804700ca0aaa023c0d914fe2aa410080b713ae011c53282b500de004c05492fa856b02dc4eb804714ca036453f803525f50aae06c8a7f1552080405b89d701b2486c53f426b84023a9206cc0d915ba09ac56f82ab26d212c415a42ab816e275c49c893504d62b7c06c8add05562a5c169804714ca025c56d869b1bee2b448b38ae10dee1bc490042b5816e275c49c893504d62b7c06c8add05562a5c169804714ca025c56d93690d0a12b457085b91e9d0aae9a081c307321fb420b869d242a5224341867d042e52dc30c94c10e7d036605b89d7008e299404b82b5152e2b6c75380d915c243b415542b5816e275c0238a65056a2b847538ada856b2b6c1358adf0fda011c5328417126a24e415a85a70b5a2b642f28759056e1e4c37b86f123b61f3c38d94b7057b1244a0442b7808e299415a85ad15b21d642f280b713ae0bb404b826b15be1fb420b8935127219d433f8687104e52dc56886a70f9d0ad605b89d7008e299440583f315510aae56085a70b5a0ff48a38ad885531fbc21a426b8e564ca205bc0b726510556a658e3482670c8c80340b7a6a629fc099826503e2105c55480b715c208040aa8add05ce0aa405e92d70876471c1648ab907fa005413583071fe50aa69a98a7f155202dc5708201008e29941f9813304ca07c454b826715820ff48f3845323da05841ca830b1572182410382251fb105560998265238248941fe8a9704ce2b0205bc15526a629fc5548201008e29941fb813304ca105c33b82e7295a0e5405b8901109a0aac04982b5152e02f496b9195009a0b2205bcab906d229fc17386770fa62aa40238a6507ee0aa4099826503e2105c9b3877725de2b043d2874915b217940b483cf05f2465c43d9227152e081c1a3886d10aa02dc2458ad0856b1a44173890111c233e212ac7ef268904ce09981f108764ca20becd3119323672099c04714ca105c49a8939157205f457087e902662b748e0934515520f441fe83691582054417d83ad10ee21e44358855259e2b5c2f3825506920d1c0d9820524062a5c1038a7f26a609a415a87cf0e461c7c90686c0856b1a2c0bb82b884d31e04a46425582fa2b843f4813315ba4d141b48ab9155247041fe8ac105f6011c532815107a20eb443b886b259e2b5c2f3887910aa105c385870f15be4d4c53f8269152e1a7490a87810f9d04ce0be8ae11572011c532932926a62aa453f83f306da0b9c100826b02661eac3288255152e471c1fe8ac102a20eb443b88791086213412b82a700b6286a12ac207056e210412a426b8fd207c455482fb04d62b02099c17d15c2011c532813302a20ad4560413382fa2b84994935314fe0b9c55c81f115520db40238a6507e6105c15e8a97017a471c1fe8ac1075a21dc4358349068e04cc102939a857b1a441039255056d0ad63f481f104d70ff421c417d8552135c56e87d3157207c40238a65082e24d449c83f90cee09ac17382d514fe2a5c9a980bd15be05dc554870f06e2214c37282cb15820814410877b11fe21ac1a581a7035a04cc0be8b811b1d0aa602382bd14c909ae5548ab909ae2b7415a8a7f0cee011c53283f90fa607c41b682010552212c423884d10d646dc439890124da2b0413587ed057a1ddc3d2890d152e10e40238a6507f21f4c33b82bd25de2b642f281f1024229fc1008769082e0cec9ed887b076a50a219dc04714ca0fe48b482bd8b722b6a135c26b15bd0ad60238a6507f21da49a98adf056a048455487032856214c85d8faf20f22b0418f83b521450ad656f8aa904d71da43728703200d09a61038345068e06cc3d582bc826704a40998d3b03ad011e0f786b315be4d0453f804705ca0b9c4eb815589ae2b72023d1c915c2)) (q (ReplayFast.packedGroup 6 0x180c68f844a8c0715b4225c6030896182c2c3858b1379182e22589410b0a252a301c9b10c2a180c308860b0b0e24ea68fc575128133de3a787d70ee9330e0e587ce997314ec0914c998c5e483a635c71d06c1317e0ae83c6986745fc2ce4bf78fda10d25e7c53b097119763dd87b10e8101fe03f865d28dd09063dd8794846309041184bc5875e37442358dc295df0fec5774b7b86ae08a2414c1ef26811fee095841310524bc211fc23f04961fea597c67726cd2c767468e871d05241684e90db06424002225c71b08951bae08986eb12092be63cc87bd0d812bd6064879c95df44f49084aed872a1c741b181bd08752b9e2fe86091b652b763728ff09187230c4fe4ad589a2532a563cdff03352b163ac87370a012af67df9029066e448254aca9506660c3a54aca951f260c747c04a9586360cd48094a6f96ea161c53a4a6d8ba2151a52ad2d31bf60b2a374c6e92996134c03b4a498b164f7a51fc63110ed28ce26994ca943707c421d46e98dd2013c9698dfb059602f403b46e98dd201da4a4c585182d0efe9ed83bf23a923962648a488dd31ba4a13804f262a50f492f88e5045d25163228727274523f62fe88fc91cb0a54141829d11ca1d3249cc781292524de16a8afe926b4fdc63549318b0e2a2a486c5b903be4902374c27d09ae0394074804f24ba36b45b384170fda10e43e786e9140a1e0447fd49311fb134c92646e9a62a09f426b80e9009e49746d687cf049e10e45b3427d8c8a1c6c9d1424f8cde0ef413e42418482093c37448e5a6063f4c11d8fec8e17013c98e422f91ca08bc38548e59e5a091478943af9f0e0eba46fc38111bb0dbc5bd48d38c621cf2467c5c51eb9232633086630f9d22fe45f8b6691870ba45c548c1810650d245fc44302ee154245ec63110f71b3c38342f185e228b243bd1db0c32199c8a1486d94660b8c500486386b64ba2426cb2714da044c5584573a01e0b9c2b9484b8cc2199c91648478bfe4efa420d00d085e1f3a138c2710d4248b23d5c491020e45f23b8c7710f560dd41b78c08905715f46514827826e0b6a410c71b1a3d202e37886f70c311f463f692568f572ac41b58acc8f4b52649728a5485df28fc1778b9c8eef1ddc7de85211f811dde2918525221d0bbe1778c5e85e70bcc17a8b8689d31fa4274477197ee2af41c08c328edb3f1c28e8fc48ed7191438d8466888f07f40278447006a53723a6c74d047609147ef474da08e08bc833474b8ba2152216dc71b0abd0b5e16b8bcf05b6317a389c2cb22ea1c4601094548bdb199c2f6470b84763c92374c2411fae08ec80d4241848a0902359d01b0e5e407a2fbc047158d17b6271827701120b2a2a8c0bd059513ce3338cde897f53e4a5944bb87a212ec1499246897723f4802829f1ea512463938aec891f428c18f8fae875f390c81b434d87be0bec970934d259d0d2e717920a868f03a48c343458986532a19dc32106660cdc7d8430f861e0c7c19890ea861f3f0418c8fb881af48c406b41ad86ea0b7c9b741a78bfe183c3834179963a2a5496c8b2e829f149c6964129834e2be4821830f034e2be40948179238e053a0bcc179017a450c13282cb040a069c57c8129083a0f441738a8904262afc19d91c9268a0ff40d68a6f15660da412c8ac502a20bec8ca83ad1c5a21dc806886b0f9e4d542f38ae68677069c0a78af8861f069c57c81290fd2053a0d6c3d102f202f48a18265059604a48e4934507fa29bc5598ac502a206b217fc9a7298106be2f39288835b0da4102870b06ae2afc17d83ad269a0d1a0d3c129016f1f9c05b412982522b3c0d382e913c1069e0d78129029f0bac567412995fa2bd40bc841d1296251c0d689e1017a07c416591430252053c3a487510e9e2b14577826d0bca05a40eb81a71cf229ba0d3c05503e202f420e83fb08660f2c1aa80ff074204fc12c92952329053e0bc80bd2286099455982cb03e22bf457a894707ea0c3c73c8a6f05fe23fc47c886b10e6053c19d9240829f08140d381a507662b141fd915b08661edc89e836926260be41ad8345157d04a60d689e115ea2bf446088bf10d623a40a78a6f02520bfe5598179017a0b2c0f88afd0faa251c1fa830f0eee169c2da930f15be057c0528fd126be46540cd83fb097a0bfc9a241298e921d44562815d07f65104094414f917e23a445e8873118221ac0bc81ad13c202f48a1826515662bf457a87d50b7249b41fb8ac5061e4bbc3bb8aef02d2053c094430f8cee06be26b8af8825305e405e82cb040a07c420e87a50e9e2bbc2f281d702520d3455f92c306aa2a249a282e70fde2be20a7cafd02f206b44f080bd117a2acc1fb8af50b72077c45f88e92366228c16581f10faa10744a28949061e1e943d3874f0e961d3457785e503ae0d2c65c817f035e053c14e8bc509a61ba426b8ad515f249e4461434b825222fc47488c110d6081418a8323069645a455f8af906aa0952187c3f711d246cc3bb8775053a0c8c0bf41ad95ea07a457e87d502f2251c17682e515f22a24a0e8abf061e29bc94181ef07f60f446f58ab3158a0da417d8751035a17b419dc5a70b6a4c3c56f815f1fa23d7408241ad918222f4435887307620ebc0d68265068a0814163430f95fa05b473c91b515fa29bc1fc85b9019a45443f78179297e32dc90f817f029a2bbc56285e50eca) (ReplayFast.packedGroup 6 0x22046a1843509aa25620dac999131a1f5c168826718a227441518fe682d3054c10381b9125e07f43eb82d103ba082ca3f8b12829b07fc0fe83c702ba05a40dc814d036a0b3a0a6c1ff03fa0f1c0ae82b1012624bc15982d103721f5c0a683c90e92081c105833b067f19d4a0a433ba4ce078c49542cf859e256a159c1fd040e07ec15882b306760abe10381fd055e3f9c843829728290abe49781fd055e5052159c1ff03fa0f1c0ae809300e6255c0dc8169133216cc1af8981029a0f243a48207125e10540fd84b721ce420c82e899b06860acc3ea87f285632cbc103c1b900e607fc0fe83ef07f23a1462f8956837301cc0ff81fd133e06e41ea83ed132a317c4b141b9925e01cc4cf82d103fa06e44b582b1040e26141af928b13290ac64978073133e0b443cf41b9925e185c0ff860503fa25f40dc899504ce41ec7f382fb0642261484483610e0106e64978073133e0b440fe906d067e0da4039899f125e0b440ff81fd078e05744b181dd084622240b489b70bbe0d7c4c2814d00e6267c4b181dd12fa24bc20a801d03f600444a6811f025604340dc82b11f2d0cfe4978073133e0b440ff81fd067e099c4ca8169078e0d7c0ae89b7029a26144b185df03ba25f41b583411112108a19fc073133e07fc0fd81fd209a41ec83e833f130a0d844e2838f12990d06497841503fe07ec0fe836b21c6416483e8341056206e221ac7d7293a3a5c48b43ab925e07ec0fe8ff71fce0abc7ec436183fe07ec1cb8c6a85b326542d5898c859f16ac4ae41b58b7216cc4d94073859e1814309807323821a240da42cf85b21814309807323821a2449781fd12d20b3ca0a435f83fe07ec0fe83c9078e1eeca06433ba09a3f64145905e85e324bc0fd81fd04ce0f8c82642d98c0a184c03991c10d1207c430b81ff03fa4d4c21c87b10e020f247c382d904d606d4178897a85b31814309807323821a240da89c284d7029459741b5925e07f416a941480e724bc0ff86050c2607f4039835f04d606d416c898306761ae44bf86890cee0f8c1339086867709ac0da807306be0b644a986050036184c0fe80110d1202a41fc914e85b30d7c941880912a506d60da82d9036a185c0ff860520122fdc38042d992f210d43f689f6836b09ac039892f082a185c30283990e020d8434887d3036a246c5598933015e1c3c0f0833b05b225cc3a886ab03621ebc46a885510e247341d592528d5724bc34880af03c20b8420a8dd323450b66497841503fe07f40b483c9078e0b644bb433b84d60cec1fc8950867707fc0fe833a836b01cc1cc86050c2e1c040ff801d03fa00440da8a95023e0cee35c8f86836b01cc13583990c0a185c3808361125e06d417081ff03fa0bc435c833b0dca42ea19dc1ff25aa264a178c1ff003a004408f82f10dca0cec4b08947021a3e120dac1ff003a07f400886ab124a06d4372891d05e21ae408f436192260d843fd8922922725ec941895110130fe471e47fb925e02bc0ff81fd06c2250c4e081e110a626440b486b9078e26d44af814d0bbe16cc1fb87fa86c307fc00e80112506047c54a8e3c84d709ac039435f83fe07ec1c9836106be1ecc0de843684d7253413589c50b1226fa16cc749029a177c8d1426b87322fda039c92f0c0a184c0fe8dbd00e61a24a0a407385b201cc1358065124238f2135c913123101ce16c8011002e01cc4978dbd03fe006c0fe880904d602a458e8929078e06ec940492992aa025c48e426b83fe07f435c8011002e01cc404896504d625ca404c92f03fa0f8c1338ec485b3004400b8073125e36f416c81ff03fa24a470d81e91bee20248db894f0d7226541338d4309a2268a4a7c929003607f400880a912c6025c58e469590fe1a52490c1ff03fa0fe41f189650d72253a355c1ff03fa246c1ef83f7123a1ae448b42d9937e0b644bc81ff03fa0f7c1fb898f0d72257216cc967125e248416c89bf0d5626e471ec01b00224a0c0548b2e8d57181430986ab0cee1a2485c492f925e07ec0fe92d71c793e4e7c983db07e625527c9c97307c225427c3cf8712e60f8c4be4f8787ea0f6c4ca4e3d925e38f47c384d893ef27dc4994f8783f607f48af4f81a97a100a7aec7d729753cd61ea83ed12a9244e032806712253a164cf83e3130d08fe11f8e851d0538f606486a71c793cce33a914a965f07f45978f2d1e3a0a0c7f34f2d84fe0a5479a4b2f83fa4c324b6c1ff223a409419090e6925f25b42c3892e8f3f07ec828477b8fa619dc3b9430f8fa62cba178c1ff061e40aa0b4c16905e11de63bd879f0ef13c4e1cc80769de30f2c1e3866f115d3ae6558867715693a1e9e080e5230a012c0248c349cf31af435f94c08c4318bc31090029c870aac7d44e2f8e32192a70dc96b00ca24a2285c5210a16449242fc51d0a36141c89345b18b6216ec2db8cae85e7217c90342f183fe07f43b283ce85df0bbc17982f113f1349e3f08d269bff37fc7788473221537fe236846b1de937de05782d301b5374626784d89b1f1fac39f483da8da20f26adc7bd0f2d356623c90909177174445d4d3b8e3a0d9268fc7bb0f2d26f6174929c93630bb435b494b8456097a35dc6bb099d25062ea854692771fa49a246b987f6317a308cf330c2118561c28391156518468358ff505123d0a286c50d2249182e2838fc28c071f8416f86b88897))) (q (q (ReplayFast.packedGroup 6 0x306c1f3843918c525f62f28c8f07ea3052000c4fd1c2e12ac24f84b11c22385470f850f0b1e00045ed92a51be913760e585a70386067c2f2898109ba12ac24f8e1112fa385226ec97f130213741fa89830b5e305a4c1c5e5183d26064bf85a70386072c0ce84fd033e385c4c0849f0962197c1508d869303179465783f5183d13762f385e5194e32bc26e8c9492ff169c0e181cb033e1efc3db84b10f3125f62c7850f191525ee16f9478900f33bc6f045eb900e25ec6cc85eb1b2e0a446b2497b8cbe0a8c4ba49799c2a37f40c8831f1a95201e6928cf31a320a2c2c7880692ef163c68c49759b06163c6c3417d8bce179427e8d7f293605f24b9c1c30396066c4168109005525b673783371b0d253e0f5894e92d7187c3118d9c92d3174437c91fa92cf19f4341857692cb19fc34388788da7105c3f786d292c7097403b4925924a04dc2ae493f8b0a24fa4b0c75927d124b678b8f4106423d52453d0b11fea0c8484b4017802e0eae1d5892d0b0e259a451c0251f89054e2d98152901f07a405782e10fbe1a4445388a3101e236c95880da92bf13b42ae495d9f5e3e741908f7e92b73db44acc4691ee1255e3488d2692ab18c4a3144f589ea046c2a0495380ae37ca4a8c5b31dc9253e1759478929b0ba48c149478e9e066a4a1c1ed014a174c499c8d1033524ae047867104f122c610289a723e11666052925082a7054c2cc88b123c124a60f491d6924b156c71a871f0615248e01f80fd0a6a048a43bc6412949112e22588769243112c51f480b8896202a48fc44b15cd12fe22584be923b112ca7c40878896021a24ac44b09291d76225875c9237112c6d94919889653ca48bc44b1bad244e225936a9223112ca5c48d588964a52468c44b252521e622594b690e3112ca67485588964d2a427c44b1701207622592969013112c72d47fb889634323f9c44b26c91f76225935a8f5f112c971479f889646823bcc44b23b51d4622591ba8e9f112c955470f88964832384c44b24011ae622589108d63112c8df46ab889646e233cc44b235d186622591628c2f112c8b2460388961c2200fc44b003d15de22586188a1732cc5f544138826412a277c5771565135678483371e7d114e78c8f28886b0b045024415852a0a5c7b74413852a0a5c7bd413382663fca1d5c22d03f6521475041f981da1b1c0fc43618392330a16cc60105b10d7e28e850a86871a443014341806e32e217fcd5f05fd0cfe3ac932a84d709ac75d42d1949e0b42167c617059d0a1e30b82868473333411c433b8eb250ca0a7c62b029d0c3e0f394ae860b1c5ca5442f1810a403216ec44b055a24bc90442d98c122342168c66b14990b3e3908a9a85671824a2542b183b21ac2157c3f923b90a3e209881c850f1c84182426b848e51ca133c5252299082e32184ee82d30dd43ee414d8c4e19e2039c16900e609ac0a6417f89220412039c14d00e647240bf41b582ae4a6a0bfc17f02d224bc0fe820b251505fe0b481ff03fa01cc229892f050e24741338991036a261c59787e102fd099e49781ff03fa01cc2298287123a0b4c1334287829a02940b48b2e84cf1a14a0a42079e620a1c78b4169829a01cc8e48168836b01cc8e4814c82d305a40ff81fd00e6114c0da83e712e506d61ea816983fe07f40398453130e0f6c4ba4017802e07ec00892ec829b05340ff81fd00e6114c7c981fd282a12c4597414d829a0a0413f83aa829b07fc0fe807308a605340da8169130d06d60ff81fd00e6114c497801b0022081c054891d12520b4c798414d80e606d48e381fd029a0f847f38073125e099c16882d5052e2674342908684cf07f40a683e120d9081e8e38072829b06d40ff81fd00e6114c7c9892f029a257c16a81fd20d905360ff81fd00e6114c49791c1029a255a0dac1fd00e624bc00d801101520a3c0da895d122e06e44af82070d0a07f479e8fee840f01cc0fe8685229d06e634887df239a213c4d841b587c22cba0b4c1ff03fa01cc229892f029b0b4479a906c80e706d40b4814d037201cc49782af0562099c10342b192aa16e44c742af92ae16e44cd4207840e24bc0fe82d120d906d6103826b125e06d413381fd040e01cc836820b925e0b44169891e836b01cc0a6898703721f5c0b485a7040e263c16c815f26be2474597892f02ff024c16e4169829a01cc49781fd02fe261c168833f125e01cc0a6817f130e0b440b48207037242d42e6898f131a07ac589417f840e24bc0fe8267210605fc105908682ff07f4103892f04ce3f9c14b833e82d305341038073125e07f40b4895712aa0b449454169829a081c0dc8073125e07f40b4898704ce49bc7f3908310f221cc42a88f9061e267426889971a860a5c79684b7210d05a60b4814d040e06e449781fd05a23a5c4448881104646dc439926f036a0abc148828f051605fc81285c50966262c2919020855f24bc16881b91d2e2204441887324de23a4157820703721de436f814d12da25ca157c92f05a207f4a0a8207041712dc59741b5829a081c49786050c2607f46a18989036a421c2688688836b05340dc801b03fa004433b828f132213540544169829a081c0dc8073125e07f410581b500e606e4103814d041624bc0fe8169130e099c1789083056212dc157420b925e255c4ad895505a21d3c1339245261221e4439895f10aa) (ReplayFast.packedGroup 6 0x25ac000850502fa04b46b48ddb046a4fcc0198897107232649d88333066e37346ea8d8d08ad05f63e487b7273104b66d28d05047607543e482cb029a169c3df87b70bd212c43c9812d1b2e1abc3b78bb904be039426c412d9b4a07543e482cb029a055c68284b10bd213640728297025a339a0abc4ab1a0a25ac00085050bce17940ab8d6919fa08d40158171066e30b407680ef100e37320abc83f1a0a169c0e181cb02ae00ac0b8810903360a5425485a70f7e1edc3c98d970d5e1dbc5ae41578b4e1efc0ea87b70bce070c2f484a909b21e4c69280eb0d5e1dbc6d68ca919021154687414d9be2367414a827f1a56372414b93051cfd04b623c8e40822b11d466b407f8c9e19445874001822a00042f3807f025a048422b810d016302c45a3412f841a3262096c1150002353a08ac507022a33d4000812d1c6614a40908d4c825b045467a86350a3e4e146a641158f6e1efc2d3812d0f26127408a412d800204bc0968b4c825f17942d8812f0b5216bc5ac412f8bca16c45a985b516a1045608a8157025e13f428e8d5d0a5205320abc5110a1e05362548e46825f39bc29384a91c65045633a80010b4e1efc3db81c30bca17a40968b4d0f2e1a141e88115025e2d1c59f8b45169216542cb868f129e3f6c1fe8b31029a0b9c58293410bee3b8c5a5414d882217a459f868f168e1f7c2f38b4303a2176c3e286b72522236c386871510e62d2c59683b1072a4ae2097c12f0b5a17944bf412f8bce17a46398c8508aa19d4000812d169a1efc3db85a70f2e1a1464885e51916165403f85e918e61a3c2c783d1025e05347ed83fd189a055c0be8a3d05da33ac8d886b482fb17a4639868f0f6e176c9a9944d192630ec3ec887c82af2e6c100817d1b0d0536175934e825f00040968b4d0d0a32442f28c8b0b2a01fc4d28205029a17a46398001025a2d343428c910d1e1efc3db85a70f2e0f4433a85e524923f6c1fe812f082231320a6c7c903aa0b541658bdc825f04bc2f48c730d1e19d43db85db0f8a4a443ec8c930e7e0e645cd82011ad104be2f38c850f6e1f1438687151926505c61d412d800217940968b57168d04b62f285b90b66322a08ac0011cce01fc0968d13022a2d1c0b881211a9504b66c183370642352c5398dfc822b179c2f281150b5a25f208ac0010bce02c62b68b4280ff00042f28c17182a16b459040018b4e1efc3db81c30396179421e819b00020a3c03f840f182d01fe03f80010162399c4c083371b0502c62d381cb038610f424f819a800301fc4c085a70396070c21e819b19ea000428985291cae128c71940018b4e072c0e1843d033612c42d381cb038610f40cd800119ea01fc4c080a5014e024c2f480b1022a25dc096812f029a127c32f414d812625dc2f4828b052e05340d38c63104a50146dd414d87a20ffc2008c43145a31543a981570766282c94e412d8b4e072c0e1843d033601fc24f8d82822b01fc4c085a70396070c21e819b014a024c00083d102da17942f48a3d18e6322c64a85c307fe100445b8c4d18ba235c3a9815701b204b46c18d97104a128c32a814d1aed02c62d381cb038610f40cd800100fe0f443b481a7104a360c73189830516305c6dd93b512f101fe4c085a70396070c21e819b014a029c049800107a217942f48115051e0b3c1a681f518e228ec4bb80b10ed21f540d3894d095612c462d8d771b2e50140188627089e01fc6b2434d859e045414785a70396070c21e819b0f7e1edc2f2834d02fa103e60a85ab1a6a306a1a6c2cf022a0a3c23e85a70396070c21e819b014a024c0008d9d12ea25dc3b784b11b2d0b3e08a828f1302179460b8c8b0b1e07d40be896c851f147c4c041f5822a11f467a89748263115460e41159302147c2d381cb038610f40cd80a5012600042f28115026225dc6454131822a26042d381cb038610f40cd80a5012600042f385e90b1e16542cb812d025e04c42008c1b191208042b78ba1268217aa098c5e70bd2316462a8c03145a0cdc195831f040207a4058828f170e15bc6178c61072e382c67a8e08825f0f443f1812f181e355450c412f87a20cac18f888d111222044068873233e04bc4de8a4307fe289a097cc7507fe311a096c3d1147a305c64a832b063e0ffc2008c4d18ba0ec417481e7260e108a08ac981005e07d422085a70396070c21e819b014a029c04f800102da179c2ed85e50bd2260c51e8c1718e6322c642832b0402163c240859717360b3c62e840f025a04c409786ed02290b3e2f38c850bca322c1fd8c4d069a30ec1c982cf23e638224c1c7690b4e072c0e1843d03360294049800107a217942f485ab0faa328460a8c7114760804058856f173217ac4a6934118b5260621e845692ef0f442f285e918e228ec64780b10802316c3f1894c8bd717942f549738c56484c9f945eb992632342d58c9a887b000427e81910212169c3df87b70bca00ac4bb8973087a4e1431a86330f2634ac6df8d24887b10f42f549738b4e25ca4bbc4fd02122602250d385097110f601589770b4e00ac4b984a11a25103e20780b11eba079c21e49818056141c68c497f8bce25f62b68c8289bb34ac1908d008003072c2d381c3033e0674053897f09ba00044be85b50b521edc0e185e518460f9c21c8c6692fb072c2d381c3033e0674053897f09ba00043db897d0b56)) (q (ReplayFast.packedGroup 6 0x513c04288af04ea260c14d82931b26123c4c2848101a600d40ae8ef106ee062c4b781451f2125d64ba8bf886ef09d40ae842100e612244ba801f01f60ddc0ce82d30bae2f5a240c9850976021413a88af0c0e0a6c1498d93091e01cc12d8eb5090225bc0a08f91257600ec0c18ef100aa25d42a644818976021414d82931b2610840de81bf09023e441939436930b12ec042829b0526123c8ef92bb01a63e4475a8327028227341698a8c93074da44c18bf71461260e25d80e504c526064f982a9121125fe4bf848f891e0a4c140829b05323f9480e93051e3525fea7a942112fe2d841c18b5e92ff53d4a10942507124232247d01504fe0a5c14a907d21f64c147ac4133891e04ca43dc6350a6621ea089c97f1302273408989c69303043c08889e892ff275c50c810d13d525f62378f4892f307b40ae819a92ef0cac197900692eb0c04139801e92db401c8a490e0859f43648678f53059e434a4b5ca491565254e791931b2001253e48c85a0929b0b2c0248a24928f03fc09f448f866e123a487d0712195241e7b09335215d236e244807091af185c2ae48cd8cce2c8a464c55b0209230638d944290fb0414025855c88ab11545d18587150111562b6845490ef27f42b689fa88ab11545ca486789fa0c2a420c84110ce3dcc144909290cf0a2c1518f38902315d465347f98cda125a362c75d0b450b3e077817100520b3c40881188cb31b1432c45fba00e3ff48028fd520023ffc0fb8004888344dc91b8cee800b189432b84410b1e1b1446685fb113a1fe400248638fba007c281809d1232124c04848518926167a420cf2120760a447f5483f82c2007a41cc575174515662ac92a8906b397c1e4482d83da137a27bc4ed09ed2096136816524e2450a403c63308951c363868243048a3c123eac3b5226d1f3e11a86b124b9015602a805103ad1f2608386db094904962968fbf0a2a149c88b812522351f160c181d68f7f157c09b81228f6f00dc19a479f8c2e0474700476388761fb498a843d201a10e23a9c41706ae0d542ed874f8116075a38ac71d282d1c3680390df04963b7a377c2c117a11bb60eb88d106691b5629b88bc8da74374862847908d63b7483290ca8d6f3d447a3847908d63a248328f488003000436946b18002254a347c0012409197e00088768cab00044a3462780023a1a2f5c0011cf117a600094c48bcf000446045e5800223222edc0011081170e00088628b2f000484741a9800206a22cac00110a10ade00082b68b270004a7b45918002219a2b7c0011b6d020e00080828acb0004a60454f8002529a2a6c001211514e600094cc8a0f00046ee44fd80021b52275c0012615137e000931289bb00043cf41018002040225bc0010e9d122600091a48903000461a44578002241a21ec001121d0d3600086b0868300043b14335800245c2199c00122dd08d600087ce83af00040eb41f586d23794126947083872b2c2b28ac882fb05f40e18b9b0ae22e5a0e1c57d290505f653f8a810aca2a12098c001030645c2096c00112a6118a08ac00103f61df43c1867f23e215da000cd0508ea0002015c3f1234d00061a680010056179c2f48cbf1c4e0454078c56d0b0e2aaa000c00101e205f426f84a719ad045601585e70bd204c4608402b8f6e00ac3e2873d025900ae68281f5022a07d4015800101e21e3c0e185390c6a1c1c368817d19a107d668284df000203c411a85392705072e31881f48057070c00080f106660cd40e5843d0662115c015853b068203ec09081931a0110f6682834d08ea38420e5c1cb06690d3600084a701e10cd619981c3000203c40be8cd3198e33441988cc10a7603ec9c7802b19790cce1998d9d1c460cc40e18e051aba0004078802b069a34aa199c333038637d46b883371a8203ec00080f1005610f46834333838600040788333066a35ac69880fb005633cc21ec19328ad108e00c827a882315b456b41c383860c7418d83191b3a00040788457005614ec9c88cf28387070c18f8d0508de164423d8cc6822b11ec08a440193ba27642b789e083870be40e1840108ad103e00592c6880300ac00080f10a9e0be4200832109ba000407884110a9e103a208c001096e03c2207cdf10f6e1f1439e8d050f92179c73f86c10d5e403a200c02b19e6000425780f0838710040e18d708803350400080f10a7600ac9c88d06869b00ec0c9865a859f22644548834851f0294518423b86de30c2000c001040a269a0eac037023d070e0ea8e2306323812000c0010386072e6d68d7d08de34120e1c001198e05f623d8d0480030004682412d8bce0412000c12d000208ec6d8846f08f605f42c981c3093215320e1c4a90956163c0e18dad1caa0a8c68741c38b4e072c08481c30336179465e817114d105f62f385e50b0e15d464e817d1c96163c24c8e4882fb36b46bc814302f90006096800108ae14f411dc475046b11bc2f385e91c4e11ec65f8cd6841b16ac58441f58cce1e3434441d586420ccc6fa41d182da354a0beccdd0b1e336a002c489000a13aa0abc62d06421bba0a6d3f324b23262096cd0512d6369400085a70f920754165814d02ae04b40be81d11aee33cc0158109102e151c6bf8d6a83a30a54416417d9a0a00042828d691bb633f411a93f30056225c19b8839193104b66d281d50f920b2c0a681571a0a) (q (ReplayFast.packedGroup 6 0x12a420e812513ae27643a884b113a2274c092840513d210324e9cc272996274a4f4c15d13ae0ab449781250cce0afc1368293095a160499087af031a15224ecc9d7083a049405e84b1244210344e8c7810f0e27424ebc2c10d4e37ec4e9cead04fe11b24e8c2350e364acc4e6cead052a256e4ad89c588f611bc74747718ee218424e1c5ed058d27063338576937f269405e841d081a10140f684df04da12b44d985971c0126c605e812504b2154438987c3136126f661384d89373107415f89a509c6075c4dbc019027d1a4e34991c9109a04847c182951e1926d67b18295203d1cd67f682831e491cce4da87350e663de482449b58d660a547af872f1ec51b9e1768a2e89ab09fc14a84d48daf0bfc47b46938dae1a4c52082ed192d1a4e37382ed0d263062373d09514311b5e36b86e714b20bb465a49b3855a24bc20e827b0c2e267a373c6e70dae30ac1768a1c93631e3466449a789d606340c2898c934b0eec4d1c08b09c5267e1dd81d6909b044c1768b27109a011a4cec7810f0e08d24cdc2d517791566054801309a2118a02bc0570ab126660e2884f0b29265e30187dd01211f2e3dc87cb0d8126564ca910b08de441a4cac46908ea444a08ccd630231264e30b8e02932301cc42783cc88db3b1c2368d591d9111b6235846d1d95262e43c873e931337fc4c4910692eb1a944ba49838ee24da45fc49818c8e2dea47ec96f0d111dc63b8875105d60bb450f836f142d1d463a882eb281d1d464e982ed15990a6e1028d5f09fa0d742f2857685330e241c08982829b1f943ca4125824a053414c88fd13161d4414d84ab20424b4c813931f08d62604811906505951d46092814d05321d4447e84ab131648a494c8981009e29524c5c14d053223f4255898b2042456498f498b853605343a8829911fa12ac8ac922891fb0a640a680e50956262c14d88fd1d55262e14c84ab01ca1d440a69228928f0054489475189620a620cec1c7037e0672050c0bd083a02840ae844909be1d4402a8617128d0dde7c5837692eb1f0c3da802102ee1984a2a880b0e7d0a660a6924709520a6478f847512e90a660a68975029a0a644c59246931f1c74664494d809e532c52a4921a5a61362149c41d0c6224841428688829b0a5c149814d052a3da488f8991024a263c9698293029a0a5c88f82951ed212ac886846b08f2445477b90651299263e149814d052e447c14a8f69131e26464c884ab2219264623c80e51ded263e14b8293029a447c14a8f69095644342358479222a3bdc02c8a24931b04fc0eb4989a22611e4779498796de0bac5bb4981818a28924b7c87906990dde2a39320850b1e0c2b242818a924c82092c12506ee491c1408285053612ac9144285824a0ddc923902705023aac255847920410a060928377248e0a14140829b1fde364c0428275130203944578607146213442559438850b04941bb92471ade40a41428fe7010a09d44b7898181ca00d406981ef02ba236a4b7c12506ee491c072812506ee491c81482851fce22bc303902714621344255924d28210dde1bb812512de4c1425a8981130e0a047f684791d45261e1bb812512de4c1425a931f13010dde4b780e506ed25be0928975024a25bc14c84a908ea3c7a4b7c12513150dde258812512ea0ddc4b782991d0611e42548f1e92df0494755847913110dde0928377024a3c74141896f1fcd260681082811fd125d681382991e490dde140829912de3c52092c297052625d409280e5029a447c77b84ab08f244320a6c4b112e904964ba829704fe0a4c1bb84b1210e447ca2788af048a188c303860f0cde12ac8868981265e24241cc8393095e473c4239121024a053455e832122aa43a24c0ca3108f23bdc26884ab249a4434235911492eb0a4c14a8f6705260a5414b89751ed122ee1a793a686ef261c45d80e51302491c1bb9027131712a49254989895240824c0c981130f22eca7a826309ae2d9a4c0c8bb01ca0a5c1bb82951ed20ddc7b38975895211d47b248bb9176098c4c048fd88ee408245dc8bb12ea23f44c0497592ea22ec4b7924692eb260445d897511fb23f412e49858a52053247ec035009a23f24bac37711760a5c14a8f6912df461c98148fd915e0214303896f04e922ee1bb88fd1fce0a1414190291e3a12d4810931f06ee23f47f382831e3a039445d826311fa0ddc7f382831e3a458445d48fd86ee3cb445d826304ba01340728a251e5922ee1bb88bb1fce0ddc1418f1d050a40a44c09027096a4a8481048bb852e0ddc13f90871e5a260484284b5210211e40728ec486ef0a4c140829b05320ddc7f784b11e29123e458822a8843013c512437792ea135c4ba94f506ee199c13b9303003200349828299091e1084149898511fa1d6c8f4811f1e0e22ec6a348fd96ce0a6414986890c66098c7928f1f08d623f4790498592ea53d49ff848f0842162c4c1cbd505aa31b24bfc8590e8618c443c497593020ddc240d303230e098a1bbc29b091e108414984bb1b264cfca2788af0cde0ddc4c094f512fe2d9c3f5823528461c6c5c443778976021413a88af0c0e513c24782930536260c1bb94f50902096c75a8975007a11dc81a497585360a4c75a84bb12de016481d84ab08da40d24b7c073003e08ac0b083011de112060428275115e01cc01a806b109e25d477843778976) (ReplayFast.packedGroup 6 0x23f499787ef085a0004134885680030494071869d11fa4cbc4d2825f057e098c2168667042a084c37183fb09e6138c4dc800d00320a4c09283fb01c61a7499784a9083a098c21681d704be08143f783990dae06540918001136208d2000c0e30d3a097c3f7932f09520494131820507321b5c29f800109da1d9a371c0e30d3a23f499784a9024a097c15f8263085a08143f783990dae085410982170dc6102c9948771024a1a74997841d0fde0ccc341873291fb038c05b841d024a101412f821301c61a7413183bd042e0ab4497839f26d21fac1d7873d0e2e259a42bc3fd13b21c3a371c7810dc51e7691687b526891d46156892f02ee1a840a4c80b276d05160a481451d391ca608088a08e43174425c44e1832e01e221ac5230a4a147c8944293895a066a09fc65f08c504a639287210aed038e156892f083a049414980e3025204fc12e8263042e08549568a25140a10d426c84e10fda20a48c38071201a00e411a871704fa1e7433891fd0ea2247431b44e19ec2507450a440190ae100209fc0e309c20a4c5e9825f042e04a41cc8177237a0494216941d01c60a4c156892f083a38b409f83fb137a4ab42ed88fd19be201c307803d0d561ca209fc129073205dc716825f042e46f4092842d283a038c20e80a9001e4ab48a185db137e04fc39481d70c1e0eec66f49bf81c604a41cc812510b64ca420e81771c5a4ab48a185db015200f44df83fd0ba2478c2a0855313d126fe14980e302520e64092841d02ee38b495691430bb602a401e842d08160eec0eb8057100d23f61fd8189085a107415f85db19be075c307916c8ebb1d74426c9190b451d4642681210d251b9e7cd8c688cdb0ab449786a50d4224749d044158fca0ab449787390b26202a159c66d046908de4638489144904a607187510b0e08dc17586e681c70a4c47e806d00d6038ca0e935303e205dc2a8821711964d143f489d722f23d84620864f0251038e20a88fd00da02f414982ad125e107407182b304ba085c10989bf01d2274440e81d713860ccc091853d0e85274650282ad125e0494206840304de202c3a149c3894e3802159c06b00da02f4156892f083a049412c92d32736154401081770ef245ac1cb89d1056607b42cb894281c7105447e8293024a038c4e18a1704ba085c05282f1055a24bc20684030fca09bc259880b0f25285e05289d081c723f403680a502ee38b491680e3017a0494201826f136604124ebc177245a02f4156892f083a0494716810511aa26cc137840a92eb175c2024415852625d420a847522f1105620a940093a30ab449782590aa21a8435287c3024a10344058cc893870ab4497812525ae48b410b821311961ef40108779276e1b443788e68937f2fe47b0497581ca23f6149825f11fa46542558a33100d23f612f8293137a098c09288fd278e2f4c05282f112ea10324decc272996276a4bac7e5083a0b041d7947491fb097c10a8263017a0a4c156892f083a04944e989d7100e4acc4258e2d05e24f1c1d7871b199210340f688d4909745e48b98479082a4fe491448079d5a0a5c76047a58e061c141fe85ff19bd1cce156892f083a09bc1dd857703ae06bc09f46939e1e3c1c14e8f90875f1ce439d823486ef028c00f4293855a24bc4e88377283a0ebc399825d12ea085c10a89bd0cce0afc1498a2500e200dc01c8743142a26d43498771895a1522399c3af13a2138612c8920875f0ddca0e89d1055a24bc09280bd10964d4c0f881770aa248b410b88cb052646ac3c380f30c66039426994cb0f4a1ccc094c12915660dbc61f4377875e13841bb825d042a084c10b89d1100e28943b84807855a24bc4ba8667057e0a4c3a143af855a24bc1bb8975075e097410b841d09c2212c34388fc8f4b1e9414a8f5a8f4b405c80d846b2031138627087a50b161d42270c37704ba085c156892f12ea107409280bd1096138431988070d121e043c381af0209138609282ad125e0ddc4ba922d134a097410b80bd10960a4c4e8806d042a084c20e83af0f021e1c3c8823501ca03a40eb89bf1372100c09b855709c252aa4dfc0bd055a24bc20e826d07fe180c3db81010a8a4ca24d8c5570a7d0ebe156892f06ee25d491689d100da212c12e82150426049495389be86ef2744156892f06ee18cc22283af0f8605dca2a87f319910ebe01c82590aa24b14165437793a2096409289c313620e5c9eb8a170f0e1e443c683770092013c19e82c507fe0ed42078bc486ef4f5c969812500e228940078037075e41945e29197060e0ddc1da84d4875f00dc007841d10ce370c23a83ae942f461c092939b055a24bc20e8713081a06fc0628a0b80e228944fbc00f095a19524e1c9d104b205dc163812513860ed41de82cb018a154420e8071006e27dc3c3878d046a0e7c9eb8945178927de4e8825902ee0b2c062855100e200dc3a882c7144a199c06081bf0f4a04949cd82ad125e1a2431893d7081a3c443d7932093a312a44e849d9835e26e24e8c12513a2098c1cc817709f210b4217825f042a084c10b841d13a6269415f81d7096227643c083fd046a478c02b89e98f3a13624ecc12513a6269420e82bf03ae199c10281770dae1a2430089d9046a1ca42ab84ad0a7e4ca24ecc9a5077a40348e9840b1372003400c85cd03362144276812293a3097c10a8217278e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d5a2b9c21d049a000409280772796075426b81f1017a4c54158806f22f21ba40bb83a10ae60b2c4898f61081647d401c8c41076a17f4304864f0e022f1455942e792d21cda158c24d000210740928085118e00d4a1e8cff27361222126c21d00de049417386ef02ee4cbc092821d05ce1bbc126919500de000415846ef8fda2bb438a843b0dde0ed40f7877f08150b9e10e824d232a01bc00082e7043a4654000806f0fda485419e915d12411c4e358846085cf05dc99782b194ae45e48b986530c9e21b403189fe849b08740378001024a0bc415882e70dde05dc99784d925a603241d1824c8ddf1fb421d839511c614e21d1c42d0ea50b9e158821d0002049405e81f1143605dc165875304990ac610e806f07464b4c17382b105864cbc26c45738fd20e848d542b18746049400082e71d420214049821d22ea4d449bf886d13ca0ff44f78a0305622562173c12507464e6c178821d00de107405e81f105961f0c3da87cf05cd0e8e000806f22ba0b9e2558806843b000410e86ef00ed0876173869d074608740378573024a134419e94cb08c611841658607092203043ff43a3800201bc17392150fd615cc1d1433da2f20cf48b943a3874623d47b046ef89ae0b9a2b9c2e700de1a7400086ef0ae60874255812509a2201c23184612996181c9da84908ddf039403b457380020b9c03792150fd60e8c126c24d284d0cf6377847310760a5c79042e785ce000422180bd00de04942b983ff014a175c8f1922109724c74026833c8ae704942b984028ddf0a5414e9179249e45ca2b9c00108860b9c05e82ad125e04941de857309a61bbc0108177060a1de2377c2cb0dae532c5d346d78fca14e22b9c001024a0b9c17183bd088602f4037839b09f20b2c2b98bd3087a3d843f291528ae7000422180bd05ce0e6c27c82cb22ba01bc27944f98d4a1d42173c001088602f409282e70812029491086e9262a4f2c72686ef122600e447b44f38956039440342e7824a0eec0008443017a107411480a503da488424486e9263a23da114c40d024904d65438589176d01be092806f0f1a1e043c3866700021a1c09a83fd09c6004c0608229274205da114c2ad125e107411a82cb0252191c11442e3930e0b8c1738c08826b049403780010d0e1e343c38667055a24bc09a82e590f21cf209ac6850d0e04943c08787055a24bc20e8177117e22c42bb81af0ae501be03781350d3a134425884ad024a1fbc4d28001055a24bc20e82e503de0fec0cd8deb09c617b4006801300320304a6581230dda26043a989a7275a08d498c91d485cb04940378683026a1fbc000869d095212b433382ad125e107420583bd130a08d409483a11bd606fc389820513061b5c207947a80df03cc010949309f204d4000841d024a13cc17281ef07f6138c2f6800d0026030403782290ea60932172c2e505ce277c0798021024a102c1de88c314ae1fb411a871b148e15c49f848c393be16249f844f381e618c4010860113de280ca49841d024a21b446181ef07f6138c27985ed002600640608229061a1d4c5768a570dca0e244da48c390da03cc010812508160ef446187ed046a1c6c4ac89b105da2e924d8c57113f5230e4368a570b122562436c9c905da2a1a27cc4d7017a1c4c09289a5083a04d40f881d700020ab449784f9292603cc37491f50c66215447b4135824a10141de826d081a26943338001026a1a0c26b89851186199c0928405077a2694136886c930b1a74156892f083a1fac43c823491870e9403b824c90db04942068001026a135c34e8683055a24bc20e88c30d7e08d443c886d14f616245c7486d85d227242c4886c826b0ab4497841d2926110c05e81ed014a1c4c075805503ae08a425681350ca9260e45882288c5f18bc4c2495993fa0bb45d84925a32e2492331d4191fd1038e79082831fd50006071869d0cc64cbc000915f23de06fc6f5825911a712a44e9466381c6049433188d3242a1f9c20248d38cc6038c092868508091d7e957827f0e6a4fac741466381c600048af821723de071c34e82ad125e107433187e7297a485427e870e8cc7038c000915f23de0144331875f1b8a28123afc66301c600048af82130d3a4da49cf466381c600048af866323de014406081bf038e4894156892f083a0494505840c8477301c11d8aca8cc70004071915f0426085c8f781c70d3a0ab4497841d04c60e7c3f58663079e13f44b346638f76234c149c66304ab1d7c2bb400181c602dc00080e30d3a0a4ca0e932f0cce2564a6384e3042e09548c3495985260004092826d077a038c34e89470fde107499784a909a212c44ac49478016251a4acc13f11ed095690188cb04a91cce0d787230aed0a4e0928405077609b41da840d0e66000407182ad125e10744ac917504ba06fc0e680c50526289403889f724292566092840504de1ccc00080e30d3a085c10982151196289403880370072260c4ac80e30d3a260c092840d055a24bc34189670ba6249c37988791b1d260e4c18f6092b30ab4497897f265123f6307827a91ef215c14a88f71ed611bc7b648f788ea256242bc857205a11bc819485788ea4c8a399c4d701c5070e0e186e38bee31642b88c5c85271ecc3f58ecd073d070e0e1857d0ad63192134c5eb11ed0006071869d055a24bc20e812504be098c10b8213042a) (ReplayFast.packedGroup 6 0x27cc19e8a0513b649740058013276615640f786e6867b0004108944f14560cf4009925c85d701bc10887eb0d821a5c3de82ed002e247c000825f05d64ea4009827913b5130600082ed00de0844174c177265e161417442eb84be098c175822a842301bc34284f905da0004260863113e6084403787ef082e005c092867d10f21af425884a9046a1cd4357c66308ea1c52260c00105da13e44f9821100de1fbc00b868306b319f41724269802626da108c06f00020bb427c89f3024a084420b82688423000417684f913e601bc3f78211235607bca1884b1095212b43729303001a006408f947a842313e400082ed286212c41ac8ff109821abc108435980de000417684f913e605dc33e8125085a1fbc20b835907411b967f887150e621842108c6e504210d664d2942f0e6a075c1ac82348e231c543978ff08e1f197c232871f0e1d15ce8c492b289f301bc34184b1095213e4388826089f313e41c984a9096215ca331c66304fe0a5479b4735877a09da2c2c58512e113e6254825f09f201bc34187108e2b1cd413f82951e751c4603786bd0d7e08146af82ed002e0004092867d09a2532c3ff930304ee004c1de88b1046a04a411544f980de1a1412f82051abe0004092840d031e062425a84f929964acc9d3813d0992075a174d41b05d22832176c4d700dd0b4e1768a2905a62f32176c2ed05aa28221d6c27f075908a65038714826b2fb417682d5142501be0378001045224243888001045201bc48481250e9a0fec09a800104be4e9c9d287528e9b0004114890900de1c443a6475fa7b20bb416a89ca8ea3507c5e1474d800208a403781250e9a24241fe81350ebe1d8a279c4f30ea11d8e000825f274a28123afc12500de08a400b800112121d343f4878d0d0e19fc3af84fb89f6142a3afc39913151d360008229121201bc388874c8ea32f0c9ec810d162d1d3600082291212098c1148001024a102c484806f085a10bc3a6813500de105c000812504be28141dd83bd08791d36092840b29260494037842d0002242409a841704be4e9c2a683bb0ea51c5651182d3179113ce17682d513cd08a609a806f082e000409281f1167649d407584d3017208a41fd91c90b2a1d442548a04845304d403781f101d602ec2698b3b082e00040928715026a134c1148125081613cc03781f101d602e405d92750ea212a4502833d0e9a0ed424884608ea304d403784170002212c9819493025a1ffa279c71100dd08a609a806f03e203ac05d8001024a08a41118ea109e51c563f483fd0b2a28143a98781027d13ce23f89f505aa4182114c1f101d602ec93a841704be098c1158021085e452c49c88b0826b04d4000806f04521c44484417f8fda1c5209ac0a500de08a450d817703e2105c00081250e22037c25884d309e6532ca2f8ea110aa04d40eb87e907fa32940bf474d800217cca7e89da86030c043ee47118726098a09ac6ef0e2204d2114c4ab04510a5e14b8a8c826b04d45d846e78d62119406586aa89f713ec9f282d327a113ee17682d51e5d0a5e5508a8f1546214c548422980020a5c114890888ff44ac543444380aa088a14bc44300de105c000809d014a028c23f8ea109f212c4269945f13260b8c27d82750dce0a5a27dd45f000204941dd816109f6007a388c2d516d22bfc5b28a7d16d51bbe5af82d516ed1b9e23d8477280d13ee20786e70d5a0b548958aff021a2d7a23fc4430002497c27c4443800208a612f93a709f105ae171808302d501be03784fb09522f4a037c06f0836000451884fb16ce049412f826310960e5c1ab847f080a134c22194cb077a1d4a037c001146213ec5b3812504be098c10293a71abe1d4c0378229274a1d6c1da824d073e1f94458822b0026103c51583af106d08a60008a3109f62d9c12f93a70ea601bc11445ef83da066a2b9c00104be4e9c4e644fb895600045b3825f146228cc27c447f88fe049227cc0011d5a201c13f930508d911fe3c0878705d5110e0bb87f1046910f6458854c85d708146af8357072e05dc11a429794720a5c9f04021a78606fc01042e381ce037c0eb424da7aa0bac4cd421da81213ea037d3c324ea48840f68021a85e181c2a64001800201bc10e8021244a01da010c001043a01bc010857300ed0086000821d0dd201bc156892f024a110c91692d70f6a1ef401081770d4a1a84026843d0ef20b8c12684f9101612f42f7847f178915ce91692d703e21e740bb86a50876232a10ec06f184e1d44000806f0e221d343f48125184e10743c08573043a1a9427c842d0dde4e6c09684b10ea51d363b1806f0002110c91692d705ee1d7c3a647118ec61c423ffc46d0506256a3b1c06f22be234c3a6475f93a612d43a9c75f052a0a0c39a80e308e63a8a388c06f184e1c443a8c74d058e0b14352805313b51d3603789bc8e2301bc38882c70ddf01bc46946af84021cd41288e8305063a8a2b9c7e900de107409287810f1a1c540bb82c7228608d40df835723550ac60948234849b10141818834843b1074163914300a2260a037c001049a1ba410e812500de1bbc5d3406f849a0874000812500de0fec03b9315017a09ec9a8860723e90a76009894680df0494000821d049a1ba4037841d056201dc9e581f109ae075434985730ec64e6c244931d0d5e08be117829d0e991abe8bc86ad0d5e)) (q (ReplayFast.packedGroup 6 0x421448b1840a22c23d0c1d90f411bae49c925a87ef0fdc375499f8f762b122edc4170bb506b634881ac93370ffc8f245c38836170a4ccc651291d264e3939402824b04949a4498d9efe3e641448f0a930f462410f943e8197032c0eb49819ff243141518f468edb00047bf8fad05463c2a12ac51b04a910d621a876c92e33e8c7fc831f21350956290825492d3431c7fc83371f45256610f917492931c2429c46db8db6499489b49478712318249fc38307022b7a49cc9bb0b1624fa11dc23b12722abc1b58aba92730dd41c08bf4926f040c0eb416182c20b8a373c075009e1b9a490c36b070229da48fcacb0aea319247bca6b0aea2d3a47aca6b0b022d1a471d3a704bd236e30b855e91ab1f9c48f86c10d2e202c9d0424384864102469c71b1c39234607480e103ad1cce399823491971fac48f4133821204ca461c87905ca1df411a482d87720c221d6c055044d09260af824886c31034416840484a71ef43cc424983920d840ae83ac848f230c1249027048e3bd2124c24904a63aaa461d0f9202a092c77348bf9f021032458cd5f116121d6701925f26ae117a437c979080921b6a59853305b521a6039819f034200dc46848619232167a425d347160920ee0e280910c31206e1468b1f07de2ca2403c41b0c32007c0eb810306cd141e0d78aca845f141c117480195b22b6c2d58ae088ab115486487ff88f63b5a3eec489131916de2db85b5162107d60fa933c8f9741fc7af828920350e3630a838d06fe0e1c567438d871a2aca14bc137052d0e361c8838d154d1e7604888d102ca10223b1cf55200e0a2483c475f9ff2431c190909a8ea710640eb475180023d1c7fc828920dd009e01388008e9b16a45a946e7a62a496a046c08d1232125a1f0c0010dcd05e61f081788e6b42947fa82a1215d1cc69d086c08a9f1fac39e87c70a9d1c7e5b9856d16e9153e3f5873d29b6153a38ac075262a12241dd82748a9f1eec2a7415582aa1242388c105174e532c248470f94ea29ec1c18a888ddf0ce435784190cbe1abc1dd812c8dd342dc769847921651b9e34790c48dcb00049fd43e187da0fe41f08c448d5f09dc13a860714211ab68018ffb08d63fe2146c3e707e60fd459e420780021ab4103829f051a3f82103c001040d1ab6000930c8d27000425d8ff71e8a0a8c85c468f800244e2331d2f50455161631c863d0c76118c829450b800241ac85782911e8513ee4a48ab289f318a475f44f383c227b21e7c03523320f3a26ad325150911fe04784b888a74bdc8ba43cf918e13e21a0c3b50612183c66f42e982ba1012169c08b04f50a5e278855c84ab10d47e64237895e40f2117c0b90f5d01be20c82350682095202bc7bb05a50006037805700ee01bc072806f00ae000403b40e3933e1652000c0e300ae01bc000812527964c54a428a0504f209d430384190776490c11784d716ce11fc0f883fb096e0f3a071c05700de1ba400093152606038a02bc06f024a015c14b82e908a61f2c11b445389620ba211bc0352766461c11b42eb8fce1c3c11a42e9852e015c037800108a60ba49b482eb14090ba614b805700020ba2229c29700de00048c384a926061aba175d18714550b563f38d32853316e459c429789ae015a071ca050952038a0d7c56d1591015e02b806f000206bc5188f13082e1fb43e891d904ba013424741af8002015c9a993ff035e161c5f342838f1a18c4126c5e50d1106be0008e9e8257026c46a4057800213ec082805714e20004037812b050606bc0f88417140a266412e8f61024a114c1da83fb23123104010850a835f00049ff824d0532241a02bc125000204ac141806f140a0ce40fe806d02ee041426a841703e210bc1c98999046a06bc17581050e4607c420b9329000228140fe806f05aa03840eb861700ae13cc28591c915f60a5a285d17905aa01bc00087b70d26193c5598aa1021a2c62279c1fd04e615dc22888f689ab04ac0378283140a07f4000839f083604f407480e11332075a229c001140a09749d2813d0b290ce6337873485a719cc094428385a60a0a175d3e327f90a0e03780350002049451893b3230e289420b88c7091104d63b293e68257000409282831462142c19c81350f1a47241fe875124d61d7c1c486e5072604aa09ac001050601bc8c39303026a0ce428584c10dc904d60008283026a0ce451884170a1605dc092842f05d62b743a8433980020a0c092806f146200d49d99161082e10b446d428389520a0c09283390f0e1e04169806f00d609741028d5f08a5038e38a866308d6038a229c177046a01bc000825d116208ac4a288f6875b17943b3428385a60ce41d68393024a1e3400083fd24d61e1c0bb84170bd247240f8806f01c21edc141871115650a0e7f884d508a60a0c7f143ad824a0ce43c0878702ee0e7c20d823504ff1c9c08240e381c609fc14a8f388673524c16984a900de134c92688f685a7039403742298f6e51ea0d2c7e70d8104ae037805b000204941e8875f0a161d44279822902560b4c17d925310de21a440d886110ea052c19c81a50759156631885eb0e0d13e601a93b30d1d130631888470d110f3e3778693021a24dc356433d8d0e19fc09442ed82c2075c07f83ce85d7159497c42118c261814344406f80de08443e582ed002e000409284c10fd6247c360869b05d6) (ReplayFast.packedGroup 6 0x414a13896b0db618541b68387157e2e9c8c4917d2582532c3ea8c268e17000496846b3862e3fca194c0bd285d091e3a1896b0f721d0c123896b284e1854100838713c2019475b83291d55091e3a1874d12d6509c3858247040207c41fa8ea90d6647b40338afc90030cb47fb47b980021c7a385c70b284d1d36a7a838c8e6b0e44186472f80021cd238fd13f21491c560f887ed086d1c2e12383e712691b6e082942712d63834305c615070e284a1e4c3c9079609b441f450d8b6216d43a64025804a143428f860a8a1b009428688a2886b1b6c400425584aa10d236dc5710db5183e30789cc82a7054c5d546e78f061df415846db991216ac641407580ee039403a466d9ff611bc801456b8f8e1ee439e4507831e06240eb44df942e12f63978ab280af1f0c02b437d8bfa4862159cab305662acc5b6837d14e91106186945d0add0e4607f8936870b191c4ce949286f7208434c864a85b319b42a8423184622a12164ca7706d629ea118c23114b50ace1c8837a80eb000403a423194ea29e440f8a8a830f0e1446f41338c6217943be868880ff15ac6434075a62a01dc03f9485279604cc03a81d529ea06544b94075826601fc01b8075009e4f2c09181870e8614f4a2c4187826601fc01b8075009e0e34856846f215104ce03f93cb03aa01dc074803700ea521409984170912061421c87b30fda1b9a099c07f2796075403b80e101d200dc03a804b09be048c67f9485074a0e6c38e93c5097a373c89b81870a7e12a44fa407f826600e467f931d009601fc1598d3b0e1608c403b94ad279651143a18d390e3e0b6450242b38266521401c8cff00fe01dc07480e105660e6c20b87ed0872110431a84450de6272c07484a900720b22220c07701d204cc9e5807f007212a49d0891305931c548a542b382661c2c03f931d0096511424c84a7279612a438e93c508820acc5068d8885674c7438e93c5279612a42a184450c022834186413380ee134c28382c900fe0384159807709a6141c099807f01d21cec36d839b082e10e4a2c804f24ba464409f85650efe1c1a334cfa30a1e3e9a164c507026601fc03b84d310560b24a2c804f0ed6493470e860918950b2607489b50e760e6c20b843912aa072c33482c925ad20ae03b813309a61b6a283c13300fe01dc26985068ee30e2c55445078e861b6c1cd87ed0a0d1b6e43e841b027a45f40aa86db11a1141e39e827d28b10b6649088dd0a0d093e91b9136826701dc269887d00ee134c099877100fe038412782b3a95a51649e5882b299634e411888ff26f2241a127c07f0e3601dc26981330ee203a49bb873b0566013c92e94cb249a181c1278541097213b4817424fa6ee14bc8be839b0872093c8a5413380fe1d0c9bb877127961cac03b80e901c204cc16c830d06160d440eb83c1229523fe4d8847512e121f665f94588ee301dc03f87710df251644da88fe80ff4ca44db807f0e164c74299887c80ff01fc1d0945922ba26e203fc9b7136a01dc03f84d328b201dc070894d197e0554506899280ff12b431889270f1a068417991c7074a0e3403f90ac8ea734e43688103820603fc3a98308936f26d450a803919fe26dc1d08a1704622acc3298a7516da0df485649b7936e285250bc9771fea3e7c19b90b08ca72acc329905a942b1dc42a28a15141a44da50ac95d12d50acea7d93190a5e12e4159849694270db455f4a118c2a0dbc5c14a0b8662282a506d14b076a1a4a505c31f213128261c2837f06da2ada503c78d29a125ce20b81d503de25cc8ef4a059fea3e7c18f90968cd351742b242b38cd20aca4b9c1850ca912f620d84bc826725cc099876c93db08047bf497792ee3dfc1968fae8e1f1e348e3465b9ffa0cdc7d245a593da400a25ec4bd0cb60d9a1c6c38d0e1e16941c794488b4b16945c74a038dae0e6a4ffc77f13a5274618287791185196e01b89d10cb527de1fc83ed181925b63f6871d12d927d68a586931c9a063426f49f38cde19ac1d749ef86fe0e142fb437b86f62a924f6cfab066e437a4f4c41b0e3a17924cfc73b133d2576099895c859f0b3c7d649e793ce4404234910293cf11bc23a90fe93171f944c549e58fca1e5a158c41b0561277e5968b3714ca2d240d68b1493b7309c8f18af4937f00cc4df482b809e253470684608ad715ac5728af28ad715ac415424f846a154412742d785ae51da4ecc2a32195275e027925c92e714c44b984751301274e3dd87b10e7927460f684b68a4b149476a48c38fca230a292c5210a3a4302155c2ab1c86149486d49cd8c021a224b9d0032186437c84f86c712e501fe03f8b5b0ca62c32397d481215a1cbc85849cb8ef20b2a4e1cf5120060a7c85b49bf805a3c5a4ded0f721f211ac87a49bb867a0d9a40bd0071e2e205c7f949b98462509a164d375009a4dcc05e82c8936f1c2c5d349b589ae01da4d8cfab20060c7c84f499f8e72179448e496d872a3e22209c41312d9243e000890e822b1a1c08a47558eaa267a225c9a7089506b60f181ac922f01cc48b45c980024cca15fc0012315008615f802089eb172427a49998fc226624b3c00120ed2146000941485b3183c16c482d800233e235cc9a70d710a9e00082a6904b1b6441644f78ec213da0b3c16710a103060608824904326c44b34137826e20824d8c4d7002d269ea1d80168853))) (q (q (ReplayFast.packedGroup 6 0x19fc3994a0ba0162572433cfa114163fda38cca5910cd108e2f2842287130c1466487190d0e0e22287c5270a1e4352392c185023d1c363868f288b271c942c94389802e0e22544c5e50d5116ee2ee85e10bc631da2dbc5b70b762ed2121c2431dfd25464a894449397202c43c85928b5f00ec09140d583ce4d6406a4515a1a2145486d45ab895a12742cf45a98b5616a461485af183d2636000898c930300044c04131839204c24e0c9a71395030e04f80c293670fec93e44e987fa13a2010c1c70041232e30688ca858719ac161499783fa270222ac07508a91e76009879c82d7039c0b54987936609e2050c09b01410c8e0368996800b1444002429b83fe0a6a098c1bb026107e619181f8926b261c960450d9776143449a45ab8b56305a225c44b1ff12a1e91b87592596138a4a8c1c5039a2542542c9c728a9112e859829f1e8d0fd6a49860f08950dce1b98c1487b70f9c1ed83f51889046e08e811b003d0d8e415836294fb199c99c926a83d329f482b41e583ca07a2161c2c3285d237ea2393028af715ec27d43cd8f66237a149c29307990cbe1978ac2863b4294858831d212d2a0e1c88306891f123c12f409182b602421bcc379226d06b66108c0517e62ab40d68bc0950310f412f4051a2ba2bd40284a7d9f2a0cdc7ea4519a1a23ea428c90da94f30e7c53bd17d020929ce0bc899494df06340c2848894d3444488c846b2211299e007903087730d4c1dc823494b310641834969a7420e7a2d2c96908ea169252bc4751e8d293e4939328923f1ecc48f92a8949b11d42348e4e949316440cc4a4787a239aa389cda90e2520e641c8f4682c310640b04a4184be0e9251fc25f073e402c26987108d731ae49d34a39931228cc12f4875892221d2281c53f145e140a35ccc270d710316a5180c50192118235cc6b9299617f45d642b383160aca517cfbb0a91153620b83930a9a097a2dbc5b710950b7616e82c487bf0f7c1ee8c52945309441228eb0944749d42a648e38726238a50fc39316691dde28281210eed287685f90c70a22430250dc5170a26525250ac1fd042e0b044b74a1384be0e5c9d34a11869e4eea18dc31b14163fca507d2b322fa4e9a504cc0318860f7459b49f586ae0e7a065c05506aa032a35ccc2729961ae4a4b82c493c308ac1cb822686cf097c1cb854c8497400486b824b1db103ee4b981230c3203ec1b348f791ee161c2b68a6680a3497c11191ff00a2133a4eec8ad232e15024e6c45b1c691aa63548234938f1ed46ad49b98f66347a4dbc55b0ad126d608b847708ea33824b9c00d1b451aa645886a892a3024430b47978cf21e5a42fd2dd22aa1b6498843c583ae0f1439a435f90be0d7a2d5cc1b0b5630522d4c5a90b6a308a489c9130855212e4258b9a926f1ecc48f4509a2fa15a21afc35f22521424899493596b216bc5a84921893a374248fc7bb0f861cca489d21d0d692446184945d0bd10f7e5ac83df1665237e3dd87c30f8e1cca081c103061519be26a915d15e9108e32f857687872d1c04b8a3c856f19bc1e18423056d23760ca91fa91471f9c57c45bb8b762c2a197c8a3065e0c5c7d848a39f820c54875487d899204b23a7c0890e9d21ee007933a90ef020c95d483f826a24ac913483b95be17dc1c18aa88aff0f0c2bf48399ea211e4744482b839a20ea305c1bf1222066a037c64b00dd0ace08d81830d62007a0edc1db13b907a60f481df138d0abe157860b056508362dc820c90431e4491d458384b6091a0d7c91f0b0e06ba164c6f50dfa15da157c2c90565061e15781868af72acc2bd8583155d207e40f9178830f061c9bc481f88f60e2a400c001047915fe3378766808f011c2c0857f1511011e4008046875b22c41d6470ba9961c2a400c58b173d1f2e1c8830a8f7314f45e7471fa27e1c7c40090ba8ef7159497e470ba582117c701864506c9135635380c9059910a626a858710710e2e76e8ea505463a221c4c67f0aed0de691b90f286e719dc3e9895086e3221c47086da86db078c21542c985922a241b88a7685930e245084187830e0b22157ca09055e2a9c1b98aa4855f0e2c1bc8bee848f091c0fa942684d745f48ae855b0aba191c5c64247855e18fc8ec824709ae1fac42c85390e360db4214820104d653248ae8eed08de3baa214c36d10ee1ee403184d4848f091c157836d0ef6080438593d30ca23bb403394c9155e52b4214477b848e0abc3bd87cb1c3a1be438d817c8f970db43dc847b08ee440425587cb1ebe03cc15191048f733bb423a8ee909563a2c15184a91ddd1dee31886fb0dee283c6ef86770e9b441438ac47b1ddd0abe0fa82ae885300042bc858715522ac455386f925fe2ad4473888b08511c2e3858c25155e19dc2c08c290df2305a385c5790b0e2aa437c8eb88c2b0fd430a882c8db7000433b86b48c2b1e9c3bd42af848e0abc53791d90c2a2a144e485790ada29fc54086f90e362a2c42c83f5150e3a9c8bb8a5b0b5638a454142af89ae29bc36f800123b21b6c1e88615150a2a1c2bc856d14fe2a0437c871b15161d1415787ed14b629ec7148a830b56488a30ac58706de18543e88b7e8db71c5430a8a8514f615e42b6836b07ce29fc5408a7717d21be443d917c8c2b0e0458142478e86091ca13870b12d50db6754847b2035091e3a1836d048d0e1e04b8cb686db) (ReplayFast.packedGroup 6 0x10a43f694b2816701d44004047813a07c420b8001008e048403a812303220ccc8ca80b30479011e0f884390fda011a04ec037007607c404e8441072a110c750844103e21fb421c83ad007600dc20b9275167636a48ca800b08da1dac511914a88db110401b803b1676511404e84288883110404e83ad007607c401b841724ea2cec6d49195007e003400585950be6000450683a1154a42f2220c3ad0076452a04ec417006e00ec93a81f1232a002c9a98393013a11041be854c8883465420b91c70fd21dfc24743ad806e105c26b83ad26a6027438784c0875b11b426b803f082e00dc01d927503e22cec6d480eb07420eb4a49805312b50eb601b803b232a105c93a81f1167636a4008800f09ae471c3f483fd0f0211041d689ba88db003426b803f006e00ec8ca9303119a105c3f6812109aa52cc20b927503e22cec389846c919b105c01b803b24ea07c459d8da901d6465401f800d09ae472446694932606014c23648cd8076047401b81f1082e4ca43f6915b0c8e452a00ec011003a048a309c71b232e209c664860f0615125e1838309003223f200dc6130036125a465c693141a10121a1c2df06864874915484d9a0635b41448dae909714b40974733974e2fe22dbc84d0a01094e3da8252841b16dc42541db841a2c2c5da8ba309da076a106c20d0b7216b45d484ed175d08365838b1109da08322f4c077048d162626b89fd0b1228043f580170bd227ec46586c10d2e12fc2bc89f88b13135c4fe8589139117a626b856d13f90bae11a83530bd106e66cf88df0f021e1c175878d0f22099433a89a70e66000435388cd09a62f7c4ae8bbf183228640dc8c168e67367c46f81fd14b226744e8866703fa4c0ca178013123e133a175c66703fa1a6c39989d1260650bc00982eb099d27460628af4934f208446fc4d101e521d62eb81a0902f04bc40b9000903f116c2b041a383463b6a3fcc2891d850d5e1ab82248e23000440f4647967603ac05e859489432a3c9d54385a4be21d20d1c1431f55058604e8385029a0e141b384ad02c2027407393530942068c14644a186ce0e142548a38870b05841b3809d072e0e1433f87810d0e1e1c250864703da06145404647813a0d9c26983850cfe1a1c250839726a6282c12f44a1934e27421c2c16106ce135c04e80e7072e4d4ca49838508190f062eb879a86cf0d9c323869286cf027446f87e50c8e1c440f68ebd02c206140ca84d3072e48841e08367017208bc2fe87f90941237e04e9353080a058438881950c8e06140f68ebd09a60e5c91083c104be0d9c05c8021045e17f43038609270a455425c8135092d1c4604e935302c22a34090464781ce05821c2c1ed1535068e0f69275033d039e01d80a501cd027604e81a302c24ca4269825f03f608bc1c28647069e1c42323ca15073d08be59d927503da08bc910438584be49d4479840f070a402c1cf88df117d0e1612f927509ae07c48ca8a1f070a15320d1ca3f013a0e4c0d1914a878318341e041a38346097a04ec161007602740528a0f03e20cd40e380bd03e2097c471854d0c8e1baa507c161073e097ca23839f06ae00ec052811f01fa027450786ea81cf037c073833483470e7c01081a295373af41e0414d80e633244e9896502991906320923694b31e1c3c08a5894470ce416882348c8319048d64a1589ae07c48e384b1292646541e0416182c2097c2698a11a996256a0b0c4a902c1282e0fd84d7081a0e7c3c3878112ca2a223ffc34f02050f06511825e86ef0d441e081d682c3097c5198161072607c412f836101d600848a543618956256a11bca9b08de1ffa0b0c361046e05844e9814d014a12ac5564161846e0d84073825f03f60e7c90b944704322144041859502c20dda11bc25f14660d8436292a713a608da362cba7073d193e3de82f124590d86349825f06c2402c32780bd2442100c1da93a12459193e12f8361141a28422a2c543094e15121b0cb3b24ea097c32786c5017a48841b08403117e0ef4137903d26862852362c64f072e097c0008b3b22960ce40108361207a129c11e464f84be135c0008a0b156645e432793dc8aff0ceca4986c489fb13f42bf82349037206c7d14a9d8b0215e454e4aad851a2fa24b0c00128b11fe64b087f90f251e563da87bd0f292aae1da8a828967022c4f9827a855714c425982aa954f1d0c70e870693471a4c4d1820688cb197c2324aa589224d5c2334aa388c2117c005949e816702cc8b5914b0bfe50ba550c1fb00b2007a149c07305250a961528eaa953f01cc33c89e48783022c1e088fd0e691c661c8871890373eac23c8e98851b0a3440d4a298df2522a4adc00121792106269845e8f9729f407947198f96517438c483d908211a4684446d9d5a11b4144895a89ab18c437c873b0e720932166d2b3059a13545c841338f761ec409942bf857e20f42398840848728a41214a9b9db611c48644a95952a2a7c2388a9a8ec34d748f1827b0ec2167254fceb31e092a6e81c912f064243ba54ac46f08f62a3c77083211df9110e20b9275232a110a4eac4d713a92a461528f24951f11ec7574a8d881a100c2e8875b2079076e2d985b9175507660ec81da85330a6454f46218c423fe431190c291b74b3480144f1803213c446d49259c6a24924fbc3191f39242e601890b182d206e4fb881a94b3)) (q (ReplayFast.packedGroup 6 0x2cc079838d03960e740a691c700ea09642568a850aa207221cecd9f0f021e1c03a806b09a612a409f8960871b12a440042ff82c20e6a160c9e526510a1625880ea83930e7c074866724d629f4a17841b0392170c14041cb8c6203cc0e586310cce07f43c1838d0aee1b44142820505fe0b043e54285850a18c40fe8667071a0b2422285770da201d403581cb14fa02f452a8960871b18c430487830efa22c422a81cb0cce367c1ce865f0f9609e400c8ba71a710a1614281cb0c6203cc1ce91c7039618c41cf83a5288e2ecc3e542858952134c0e5863101e61e0c21b839d0efa367c1c68285046a265c322895a871b000493f8ed104c20e3222ac0bd13810e763c586f903fa18c43f286670efa272c40588b10ce621e46cf87cb04f224ac11a865f150e43cc00c800110e234e41ce8e1d072e3a8422a46738c62199c3e5827900324c5469c83970501198e3858e348ad7532c140450380023eba27fc3130a05116e22d94fa882f100c205841713390a6e8c4829b2581020600b81cf037e073404080c7023621da26ad3a70cc50f6e0bf8988862f426485d831721490f6627887bb0f8619cc1e6431da31a3242188c1930f3508e6188831c839f00040e7811707b608e42908dec8473073c42e83db1bda024c0e783d91b96073c08b8321025e08b403a8238839f073c1ed856a839f4ca40e787c70a6a13521edcda1136a368408b8833149905ce00089531e9e0a8c86c40ed81da05cc29480310f990136512804d05010b4e49284fe8333337c169819887ab148c28d8fa882ff0f6c0bf8c0d07aa30020bfc3e307de2fea044c08902fd19be51e922314590f1e0ae885f078d19ae9a08b9a81f303e4392436786ce0e92319c9150e9510de0f884368c37040443146138c2650b45804613821a4ee22f9c2690e9d0d5e3dd87b311620d5a2abc9370ab5153609e86b88a4b03948a54515800241ca260c78d0981143e318949128aa0ebc26045038002428a27dc25900e90c3e0c7887d0a0d035e17a80d7061d13562af8104871f20ec1c7893f128d0e3e559838f180511ce3bc8bd088971e540d242418f66090220ec6f11235103e3ad861a859b0b3457a4373840a357c3bf92a30d510d7e4ae8c27036b28645df8c15183206d45fe43399122113a161ca1d0a1e1452140c25d00e904c620d86190261095613d82750c0e19ac20e834c845319743c9417fa01a0b0c11a4167845a01d40fa412d8fde4852028c6010c6218cc341812d016612c41148473050212b424e84d90d4e2bd40288549145e14fc0bf923902ce140c2a98c2704da176a0bfcc2711de138a0b3c001138611d4225405188e6127405986830c6608a414084d90d0e12b409686310c02059c0289239067247e412a405180a20e64090947a80a31a9c0bf866f00a217b20b3c35f0672059c3b08c2686732bd419c812106e605fe0bf932886e70314309947a86730484000895d1836306450c837316410a06059812d0502103c97585f2850302cc09686830c6618c419c8687081a0a342568777050111ce34180b308e628c4319812d0d0e123e206828d24f642da239c633016608a409686830c6217f4256847307260e64a3d840f25d6252a239c0770a990ce634386310c6614c409684b1081a0a342568fa105e642ec7fb8549066e2c82114c229016618c4221825d009a4bac0ac42298bd202ce25680b283930ddc53e4103882e027419a40b3825a18cc3188103082e07c405987430392110a059c0b302061fb420b863113a64e8411a871b0c6617f442089608167040c3188633025a105c0f88229072602ca114c3a102c207260708228820718c419c8103083615ac1cf410382060ce409686330c6205841d2839b13a64e8436b840d1559040e19c812d0d0618cc31886050c0219d407280e901c201d40e487b704b21524000852502060e7c239873506a2213c4684473892215a2081d3a1072e0b2c08189df12ba0bcc6018c19148e2efa19cc12d0c62110c07280e901c207243db8159800211b2096c159025a12b425886310c661a0c343849d08e607243a187f109a607b43028601088603840e080750336067c0eb806d04ba13ac202865502460c8c91b826d0a7e0ce42818557151111ce0ac84d3096204b43198631039211cc8c8896088e707b40b089d504790726318841b0ad6367c5fc839f109904b6258841702b207b431986050bfa0724269812d12c1072693a81c1903a01d20acc6830c6618c43008473096212b424e85f30e1e070420b8f1303de26cc39a84d9039207140af8159091e1524280835f0002257427d448fa5d6123c02786bb0a05072624486c6838312c425685f30e1e1a1c26a81c903821064a30470f838e06fc02486c7a5d6066a26ac68308e6180431884b1095a17cc26c849d0d0e01d4533918704b24b4c98184d5073e0c2c4e993a11cd2133ca7181a089ab11cc2f980750d0618cc25686010c0a12c426c918714ce127434383970fe21b1c0de870f1d9a0c3426a89d7009e0ee497581a08e1f1f0c4a284ce8d8f19540ae8405134517ce31988008a9b242411e44d595ea28c4a2c44738c6618c42568472891f00dc83144738e86110c9948549006e01d4637825c88db1d0c26f444384c6091a08cc6c701da0462220c075048d0eb62398cea8263037c09882e2808f011c059853d284e) (q (ReplayFast.packedGroup 6 0x1ed435080b30d26100c13689870e7a4f32050c7432651026e04d80bd083e02840608551058a02cc20285d719b1030605e92db0426028404d81ed017a107c27d881d01ca075c060860309d625d470040c183da02f40eb8269018204ae05980c5893a0242060c1ed017a107c48484051c021e2489d838f120d028604d81ed017a24240508551058a1a840cc40a183da02f4484809b0142084c10a88bb018248840b0812b09560cbc0628aa90a1a0004a3240c183da207407288b4813707b405e815d013624242cc409b817a4b6c0f680bd12120ffc20f80c1013609b44bc849b083503060f680bd12120fbc06084fb0426085c10280a10c060e44080825b245a02cc806826f0c6e15dc00086dd142e1c5c0b443ef814a129c4bc425ba8d63df2060c1ed017a107c2a882c50f861ed413680c100d601b420586ab12d21cfc2b440c182c2096a050c3d10142184c1f740a1883e451435283d1018202841f7c3e707de306a050c1ed017a028422492210722180a352c3ed07ce2c82309c0bd0aa20b14059879482930524426450d87020dd45f84437817a15443e082c4881701ac036880682d32aa4559816917e10c1e54b858717b90bee20585f705f6162c5f042fb8816237c9a98b630fda2efc0f884370002080421d843922b62f1c1838bcb05f63fca21bc8df26a6102c5df85f7162a04340908b63000227b2205c8df0bee24bc3ed81f1017a4d4c03a80eb0fda10e4327843b295a242405284af093e0a14309840b0aa21a9421b440b817a01d4075864f121221744588055086e48b41d783bb207a102a21bc6a1000210dc7d488f10a19184e0f8935300ea02f43f6843b01d610e424f84ab095e02943098001122a4dfc11983fd246e143248ac07522ba42f2488c05510b924260d48037007603aa3edc7db0bed23f60008a1691bf317428cc5870bed0d2600083488a232c145cd8b8700562e82281c51911be3e9c288850284cf099c7e5850291e711ec7e748ef842e1f32471d1f704b90d9652083648763467c1d881511689237e28c85130a56435206cca191832300c06c8c0e85ff2e4c5ce8b8701b227e208bc11705fd074e08b81d2860f045c18345f3822e17ca30dc1170c350d9e08b836691a3045c537430f822e0c3a3a7c1170e9d155e08b8556919b045c52c4161822e0582175c11705d5119608b846486ef045c1bb4647822e191a117c117045d1c6608b87189187045c55544fd822e13f2259c117096522ee08b8a828773045c1dc4423822e108a45ac117149103ee08b80fa856f045c15b4633822e18ca39ac1170e690e4608b8390849b045c126412b822e04aa099c1170265224608b89f28e53045c3944507822e141a141c117050521f608b899c90ef045c4cf4863822e23422acc1170ab1217e08b88c281c7045c07147dd822e1f720b5c11702d50b8e08b82e2827f045c09f443d822e10f242ec11713050ebe08b83ae909b045c4b74055822e01523e7c1170f9d1bb608b86ec8f6f045c3db46b1822e1ac232fc1170cbd195608b86548bd7045c2f545e7822e179a2f2c1170bc9165e08b85968353045c0d44595822e16522c8c1170b2115be08b856e8107045c0414565822e1592420c1171b5113ae08b84ea8203045c08044b7822e12da244c1170911115e08b8456869b045c1a646ab822e1aaa19ac11706690cce08b8332846b045c11a41d7822e075a2b3c5670b0215d4642456795c6159c56d4723880e143a317c0d109da22d2143c2870aed16c628790b510ce42cc3178ff68a1b143487885b1191e16e464545298a521c8a41dc31306563edc7d9846b1f6920ce8c390bc903f1d444c6895d102d1f4e03a90bc83c3078493147cda986270208ac11702291f1e0009003054243723e2c8f304f51f0626b86a724fe0972015c5b900551e761a290bc879f045c1e7477b822e0b4416580e28eef08b403a8ea08e4b114429f47238a4e140a287c0011f41072e08b81ca862f045c287423984720c5a314c6290c464372159c26304be0acc45d88be8e2707bc1cd43a9a64e0ea453544358ed2488c2da8434822f00046b38117095212ac6f382a319f5045e3898475022d1c4e0008de28e1f11bc86546e782ee4cba36ccf0108f644d2363d2750bdd1aee00090b68bab20b433b87d323950a9674182a51d690ede4988bb4860f135c18383b7122203fc6d445cf80ea3a62013c0012185000e9c68003004d11ce2ea85cf21e5074e0e281bd039a0e441a891e7060d02860f680a08113074c04441cf807e4f22040c0bf0101039e0e780e6883307f423942cd81920b32176c41905d913c600784f0878b1f041e242b78f620ada313c1cf0c4d13760e784dc8d531c8c40f41d983be0762059c4d7016502a601d80a90316073c3e2441b801a1e72065c41b01950d8ea2883628567238c13140fb80760aca00ec01d01f519ce50982628c6718d43bd412b83da04aa050c1fb01410f1636c83c486370f4418d42b78f7a0ada1e4c0730791182631886e68b8700044e14437901640f21cec6f92079075640e927483971d3c13c41c9a91a135c00b87e70f261bd448d40b3871a02cc079839d00ea01b40e581c90e86367c33381fd020a4ca41e68a59000213c4236825d03aa0ffc8e1439d83960e340e48743016603cc33384b1095212b403a80e9262e01b431993288393) (ReplayFast.packedGroup 6 0x55e06e84d1052a177c2ee81570b9a175c2e98cab195e322c29180d10cee355a0abc0dd01a20a5422685df0bba380425c84c309160dc4a2294ee81f3034414a85231aad037606e85df0bba178c63c85bb01a20a54226849b01f213b42a040f98bba178c06880dd09360a5463980f90a36354207cc5dd0bc631cc5698111182103762ef85dd0bc631e40af85bb052a113401890110b9a167c25c84ed117903460ab817b01f20a5422680310d9e034481f82fb09a6005c06e812086734bac13140dd8d9e17340af84b90c620bbc8a080dc85f70bec018817b01f20a5422685e30bba31fc19c86d509710ce62ee80d10bc631cc0ab87a9036206ac3d185cd16820fdc60842fb806205ec36780d1207e055c07c8295089a1d6419d85cb038a12e431882ef0f0619fc03983cd0aee108c97a417b81f2055c0688295089a00c40bd86c30b3a12e43668c4a82f7055c07c92270f5a1ea42f185dd0b4e172c2e6817b16822d6459984d116aa0f8c2ea417b82ae172c2d38109006600c436f87a90bc606c40d587a30bba0bec0bd882312061dd463f84d3012e294a17dc1570b9a172c2ee83df17fe055c2e685dd0b960f7c1f28c2881a3055c07c80310a7614dc2ce859f0f76071406885bb09a204cc3dc415781f200cc01885e30bbe177463c94eb09a61ee401886310bbe17745258e770bc232742f18c7915d6018c2c58cad0de653ec22d845d132e4bac6658289198903e62ee81570bc603e463985e30bba53c20abc03102ae122c73b41578986126c1b880f90bbe17742ad94fb0aba1eec0e285a129da322a07cc49b0062177c2ee853706e203e426194fb0ab615743dd81c50b4253ba07cc49b006214dc1b8917d0bc6177c2ee8c3718f226849ae84f718920bec2ab83cd02ae00c429b833906e2178c2ee89a118f6177c63c917d186e0a541a2939d09b20dfc62b934503e210e404e80f9119d0dfe2f185dd15a60dd41bf82df0aa22f621bfc7ad035611d4693433986720dc6a7394e8867317742f184d1006214dc24d85df18f24d7462484f722fa30dc26b8017093a0bec1e6948d0c5d0bee01885e30bba1bec37e8c1118fa214c63f42ef8a6e1b3c4aa429580660bbc24c84a90062368414a82d79aae0a8c6974295894e0a5416b82a31b1609b46c042d79ce209b473042958a3e362c1518e70841345f4380839f06fa1b343f794430d3608d20abc7b10c5d03763548494806700c40198ced05f63684685403381ba00cc28280310a66345c27388ab113a126468894d90952348a019c03301bb0bec685403380624e0c65d847b1a3900c6104803102ae0b5c0198d2301ba129c24c8d1b29a63442104c03102ae00cc06e84a70a3a346a019c4ab0063055c16b80dd041200cc28280311a1638fc71b852b1a8a35d4150937b1c1d00ce019803188ee00c2019c20902ae0b5c06e8d0b1c7e0a5471b40318412055c16b80dd0062342c71f8e3700660a56a69849f1c5500ce018820906fe38da018c0dd0a420dc410482d7006239c46c5803304d2106a018c37105ae037420580310672339416b80dd00620ce414a8e75006a0374018833905ae11ac93b8e5288170a541b8841105ae03746ca8d2f198a16f497593cf1166013c6b087f5081635ea208c2d701ba00cc19c8d570c4e33921b8c0dd0412055c68d852706e200cc678429588220a5421580e50002333a215c15705f5104623b84108837127c72c43398c560ce21b8c0dd0c56055c16b8d231a360ce619c85bc852b055c68580e519a909a647694d88413055c16b84af0936348c6858d1129b2226444782090a4203720abc42b02ae03741b8841b093618941348294883700b4312844f086e224a0abc3710836055c24c82a31b010cbe2f185dd0b7613b46394157883638ac215837101ba35d40ab8e3109ca0cba0abc49b1c6e1dbc2de88b911d60a7c14881571c1e36d43ea8df8883710ac06e83710836129c2f18487113e10de45b85bd086d10ae1b8837f085610de1518d8a88570dc406e8521094e106e1518d74882300046ec440b8bc6178422c43ef891201c21bfc51d01b909b603e85e30bbe5354136437185ae365416b8de8865f126c71b42d785ae12a425880dd05de18ac290826905f711d468e4209841233c2177d0fd1a150b5e254849d1c560a5623a8e5c84db177c2ee94d684d3121444d8d2c81bb09a473e84a91c8a366c1368e65095a12c47398d29090a2264447851b01b909a66cd8269052a11dc7224295852a12ac6944295852a37ba134cce904d20a8c694426d84da1264722426d88ea39ea134c03501ca178c2ef85dd05160a8424f8dc71c42399403c84ab0322138432b816d1c8a39cc24185290b7d01ee03d807d0a29096e2c3841084af0b5c17782ad00cd033e0868b85019e2df20f5c3711eb90666340867b10bd026e56d92bd168d019e04d80671736161c53f406789ae4fd417d81690332019a0b4c1eb03c62b6a033c2fb000210ac44388e100ce134c0b4406785f6000421588851086019c328858704ae080460b419986fe1dc20b4c99915a1026e17d8307013600040b4825f146608da0b4c169017a13ec0358a55270651620b4c169270602f482a84d3129905a61b480c1042610da04dc30705f624bc04d40c18a1a2ae41b58aa88137026c05e841f0142058403684fb01ca03a42a882c50f86))))) (q (q (q (ReplayFast.packedGroup 6 0xbc05f91c904a606240c780c90d42105407c93c68193094c0c78189017e047412f80c904150476129818f017e062407cc4891449032612f92170106032a062c867063627dc7bf402f8bae00ba019d28f12e64c0a017c02f0d0a032405f803323920314017801701f21f944b2874081f328c426f402f818a1e6c08e83ff005e03e489b9189020903e68fd815b018a00bc09c80c9017e00cc8e48cd90f3606945188a1707fe0f447368503036a151c7038262805f00cc0ad879b07fe031401793bb04b900be06480c5017e00cc8e48cd9034a28c450b811d0ed205b45fc90ab21623fd47cf90970c5a14ac01740c98192055c3cd818d030a03e405f815b018a098c00b819f14ce19520cfc0c300961d3a0abc0bf006603140ad80170192067c93581ab0f0e06140c6878104ba098c21e8055116200dc0ab85e50d0e030c14341ab8066067c93584b1040d067e01980c502b602fc240928e819302fc0cf84d8806700cc05f86a70d3a1362019c5d7006603240bdd48d232503263428033818a175c0ad80bf01920ffc0bd801709b2309c4ed91e303564b4c95984b9042e00cc71680a70c2d06aea72826282f705ec06480bf002e1a1c466810482f7032406285d7017e005c08e896510f904763f282288193175c3cd80c502b602fc25884d903424b4c10a8338818b06c40d5817b01920474062815b2392175c66c81b7030306fc0c082ca836f066c0c0939a836305ec08e91c9073e02fc0cf8a3107fe03140d8895d226e0d4c1a8855f0bae150c2b441b1823a25aa0d5c17b07fe047406291c90f0e1e040d587c305d600044ae839f0e4e13ba0d5c19f02f602fc000887d018a03243c88e0107fe0f4408e84a917be1364343849d0372131c91e882106be43cc0d8419f8d0a516c0d2417b8192031443a40c9833e0ffc0649137035612c40cb91fb02f6047406280bf0956250426c9137039a13240d8c5630ad10326255817b018a06c405f819f032e2f7c0d583ff07a2127c26c90110192369c3a5835e836306ac0bd80bf23924ab451841ab833e04748e485071e4e0e7a0cfc4b1078105ee34287e70896083c360411d823a02fc1c4411d9992175c8fd40c5818a047466480c507820ffc2eb80f9035647241cf892314ed047646e82408097012c97540c5817e005c33f8687018a1f9417240c582b606dc12c81b1033e04740bd80bf002e4724805839f278e29f41aa82190dda046c0c580c4836f175c0d889b9033e047434380bf02b647240db839f04be005c8c394e30c324e1a0dbc9b9138e2a7c12f94e30c9506c6343867f095202fc0bd815b239206340c2878703ae06c4358848912b506c600b92eb0361067e343867f017e05ec0ad80172392067c0c681850f0e16440eb81b184be0d54172839e833f1a1c2eb80bf02f6056c4e3849d1a7a133ca71825f127a0b020bdc4b10bae43943c087870d0e19fc05f8017239234f4265887d056221e41cf415b888247241cd898f0749055e05f8017067904ae4ae834f142d02fe05280be8233286c3348516805f00bc08c40bf8bae055c0f680bf02560ffc32384a92295055e05f84a902ae07f48a5415780ea01ac03680bf095207b48e481c11266055c49191fb1992134c53c828129962322095c1ed00e6175c09540bf8bae02fa095d0e5033e070491040bf800207b40959221017e02ec87283ff0c8e452c3c38781027e42f2095c07500d607b4434815b01c213ac0c283ff02f612dc09581ab8972478c8a5417b83fa236c0b7c4750ea1056e2eb85ef034249d40ad8075038208b440481fd0002452c4c687510f1a25745ef881682af368464f938281f3064418840dd80021d8a06dc63b20a5034625887eb0dee135c00b841c8067062418740318ae61ae2016c031005a0344671403188ea00ca016c02d102600c401984751ca1034623b8033806200b4068802d0066036c4098cd481b700cc23d8e3a81a312ac7124033895600b2018c469005a12ac2378e3a805b17742ef802d01ba2d4401985e318f2134c04b8a4a805b0a5401980310dbe1ea42f181b1035606dc3d185dd02ae169c24d84ad0b8a172c068922701f205ec6398c95005a313426984d102de28f46488775120623e4480880d10e623841d98265184e0c1c18e936308f2036a07cc1570b96171425680dd0bc617745a08b4716b203e4268867716a903460ab85c501ba00cc2ee817b065e134c1e1402d81a200cc14a802d1a9209a46ab417b82ae12b4068803305ae148c14a415782ae135c06e80330bc617742688b41012e28da0abc0dd052a113401881572472122c26984b9002e18c4099857f259616740e384e30d9e1fec267815f04da13b42a986ff049a1fb40bc840902f509b63d481b10bc2177462794df148a328c16691eb17c5057e31887830cfe197c2bb41578002037401985e30bba2d04569815f093a124c0ab829104da0cbc3b08daa82bf178c2ee80dd16822b4c0af8295089a00c436f87a903621e8c25c817b02661e342ce8c7f0f420cba136c00101a2043c69b417b81a20a5422680331c26143c69f826d1c31057e068803302de05d46a8415781a200cc6ab81711ce1037601880dd09a6134400b81570c621274256817b02be15fa0bdc03102ae034425681a10f1a0f4433a80dd09a21b7c3d687a90bbe1e8c2ee8cab195e1dcc48088e11059) (ReplayFast.packedGroup 6 0x1b4403f800f10a224ac01e80df065222443908704807b0ddc3a940198da201fc00788510d2600f406f80190ea501fe22a80bd0ffd00661a881ff0b2a0c041bb400f801e1e3c3bf878d01260e743c285390dee006403f94e1229501fe3c7877f0f1a024c1ce800f0f0a14e436886f703fe1c243bc807f020e44dc16986410a0101fe3bf878d0126003c37b87850a7200640ff86d10ff64e741f08469121d006636883b50be2006420c400f81261bdc3c7877f0f1a0e74368830b001e45ac9c9919724e60b6c1fe83b5115a00bc1e88025000203fc26b806700fe2a4c2b381c30d220d0ca3c84750d1d03fe3c7877f0f1a024c1ce91970da249cc16d93930dee0c2c007916b0f0a005423283b500ae20f2049c09327261b44185800f07fa0ed43c7878d03fe035438289dd073e2fe4082850b09460f6206ac6fd2651024e0828727027638d48be91370f1e1b4408380930a0248dc26687050c6a2002049d17d0da2041c9be87850efe38d432f8727027607fc3c6811d0faa498437e87f30ff6493438582b30749015e368802f10f60c2c3c2877f03fe015c04986f71291024e017818910f6015c06a878509a21b4418580b507fa4984049921506b604e206ac78f0dfa0722049c05703120ed48af8785005e1344368887b061602d41fe92610efe1c140008635031e04fc1e790bc80af00bc0c4887b016a0ff41da80930f1e015c74080ff03021bdc0c68c27247228c48798119060e065c8d4877716e22e7c5c383830eee2e7c5ce8b8713f20f842e487d9015e11e406a4197805e062443d83b5031a309c0c085fd0da20c2c05a834f06b6089c13180d3068e020a0c6c1810dee03fc017818910f6015c368830b076a1e140c6834f06ba0dcc95a8440831b1bdc43d8e810da20c2c1fe83b501261e3c3c283d10eee063409d82c707721c9c518825d1142046417f418d90f61f0c52e82dd058a00d40e683648303015c368802f10f60c2c3c2877f03fe1c140c0853881ff03fc02bc4ab0dfa1b44017818910f60c2c05a83b503fe127c02b813b000206320c7c25d06a204e20c6d25d144a42f20c4c02f0da221ec186413983e6179a05fc4d7002e1c22043c6b10ed500ce156892f0ef100be8e480bf002e00bc043803300ea091c1cd83a50e721f9437c86f70de2062409c818d046a0d343ab818f1326087c3e6418f82fa1ddc4288693043e369a09cd1c9010e01d412383a500661f9409c418d831200cc9804189810e02fc8e48075048e0e940178033002e235439c813b030321c426c41398bae103a07fc63529c100ce017878d0efa1e0c3c58087017e005c8e484b10342450407f839b074a1b5c4f486f9082a202c9de8033238a373c9ab40ff810e1102067c11504b9021e01780870c621e343be87830f1602fc00b80cf0342081c33380ff0da222b44cb86090c86164c9738a2a81ff021c333802f0f1a1df43c180bf002e112453e827b01fe08d43f9897281ff199c31887c30d9623bc4cb40cf8962021e01780ff0df204140178087019e04ec3498851010a03fc37c80bf002e472427881390e5e2fe471a92c1014e2a8209cc0ff019e02fc00b84f1245e00bc043813b10a21a4c37c86f50bae47241cf917d1c6a39dc223819d02721124252825e827302146d382131c99033e000802f01fe1be437a85050bae08b48e487b3251a103c06781810e4e2fe41848907095604e20c0c02f01fe1be40824157a142401418f8fac819f09fc1cf402d805a033a09dc7850efe08d209cc9071fea429c0c88a05025d03fe07f85d7010e00bc05f91c9027204ec04281a10f0a1dfc11a9187019104ee04f914a8273021c01780bf239204e48a588510312063c3c2877f046a03e40644139827203fc2eb8087005e02fc00b91c904f6181c2ff8757254622441a687e50a72098c38d804d02e6241c3b6851f0182070a09cc5d7010e00bc8e48449251e0ffc207899b141a02143f292a304f2060495b8bf90e5d03fe2eb8087005e47244b980ff02724a8c09d827b04f206044cd413ba29606444284139805e02fc00b87e50dee1ce41d7840f04aa1dfc42840ff817e4ef419c40c984c6097c1d789f4810f00bc05f801701921a8c34f82c9010e03fc4b985d7027239b46d084c4827300bc05f80170d9e1fec353811d0892219431a80c3247a131208ec473106244da07fc0bf002e00bc0648871239203fc09c900b04c604748c3946a8273032407f80870d3e1a9c12f811d164621d208ec02f0da202fc9478a67061903fe04380c90d4e1124432914a810f032401781570c0218d407f811d010e064409c4087823a063c05f8017005e1a8c34f82c910e247242658507224604043949011027a04ec043939e81ff1a9ca27928f061a03fc2eb82530996141a09cce6d017e005c01786a7289e4a3c351869f059221c434d8001239204741e88197023204e20abc0bf002e00bc353944f251e1a8c34f82c910e21a6c00091c90ff61b3c736811d07a2065c0c8815729c204620abc6d10d9e000409cc38f036a2814284839e823b1a9ca278850819302fc08e80c922f50476064825d0bae20c48e1914a8193175c01780bf01921bf40e484d88193175c08e80c90002055c09c815b93ae51620abd269005d04e612f80010f3a12e208ec5d704a620c4064800d22961ed43e1808923863932064c5d70f7a)) (q (ReplayFast.packedGroup 6 0x63c39e4181810a29420bfc181054a0a8c14f8ef682d71014017840282a3229c0e386b3200d053e7fc8ea508f2400a098c23508a606b48af412b99220bd462e41038fca1dfc37b89ca81cf1f944b2823481c705fc4ca40df824200bc0d340c5824207b40d440b5881a094a051c5a912150276448880a80f7065c4f3405f8666137430180ea808f000ca7a402182a24b7a001c07b0006011c010813107410086023807b0042021406f80030742017c72691c30745017e03d802101be07c40238003074207f41dd885503ad011e0f8800300ea01ec059802101be0214000872b072a1fb40e98439008e0bc41a0809d038a244472683fb1f1a017c39c87cf046d017e03a800109ae257453a8b7716022de433b8edd200a3eb485090e100be13e4101810f27124e0204ec0b30ef6075c07181bb077612cc8f182ab095e12ac05a4021800601d403d80b3000207c43498b3b24ea465421788410dde08da001c00304be01ec0f88393004203ac042946b02c200f41cc8001014610e48e387b1108e25ac4578cdf018a46f404e83c88147039c001825f00f607c41c9802101d60214a358161073210bc2b287a5146607c414b80eb010a07f496d80a30c2e261c4af80e304de05aa073c00304be000495982368007000c1cc839300f602cc00081f109f601ac03680e101ca134c34985850ef6230c073807b0166104c0f883930d26230c3bd839903fa00044b5810526522574496821f0c2e141408182a3011e065425c89230bf5039e07280b303fa25ac08293290c2e023c3dc932901ca00040ab89430752047c2538005031a0a8c7ee400380f602cc00180e522f1000e03d80b322f201ec059826d01ce058403d81f10166037c01e8085073208b400080cd085e097c4d890031f563b6ca3586290aca1e9428281a3000501ee03d812b22961b94255847707c104ae03d81f1050a037c2548751033e000423c88da81bb04ac0f4407b800207c426b80cd00ea13ec1c9839925ae09dc21780e101ca134c8a58719098212a4256849d01ba1d444df896b125a2574482807b029e040c0e8889684ef0394103413181661a4c059800100e60e541c984d703e2037c042837704da194c062809d026109b600087c7216d09a6471807684ab03943494253895612a43494039807253948c386ea849318fc717424180e620749af423185422a42054c04f0151058e0b18c32845f12a44b042298aca0452111c5d10f160282110c1211a8e083a10fd005064242820fbc54d2565072e090850e835b13f43b2856e82331f9419f40f595d215b457b40b990de0682002c4a900ea04647a98f3301161a4ca7284991e96195c7a88f170c460964795863d009e02e452a84a709a6218c7a784610d5e155400283a7076a3d347858f41063e03d208cc4a90932046486782a31ff9046603a8259009e539405c8a5509ae12a407484a709a6118492691910c0e18e4222850522f2452c0b98693039609dc3778b23027a155441f842f03ee087c85090d30232163c71c8413064206b20fbc2a30cae18747f98fff0d92001a002c97300ea38e47aa82591e5607dc7a8863d0a6a3d3400284991e95087e0009004843307b4499421782661e0c2b2815e842b280c1d241c7865a13fa0ccc7eb0d3a485410a84d7002e1fac90a81990cfa25fa0ccc1990fd6485426b80170d0621dc1ac419989ae005c3f592150c0e12a44bf81991e2620020ccc69d09ae005c0cc87eb242a12a40e384b1051a10342e1800124f5071e34e821f09ae005c3f5921512fe1a0c43c819905ca15941248219123a261425885d3038e45d48f789590442085c15b871307362bbc3d78fd123aa233c2f9421f8fd619f490a42198fd6485434e82158cfa135c00b81990fd61a0c2ac82e4838f071c305420f80023e7a0ccc19911a902d615685490972019c28380b484171ce409d86f10dee1de20e9c22d0eee457403a81c3800208da0ddc85d0c9e088a0dcd34509b106de960821b053506d629690c282931a1c33f814883634b9c981419f80023a9407f8e8901661fe20cbc4d30ad50346052822e809753ec3679412805b012c00084ab005a42f2025c19f095e12ac26b8077009a3c4c26b84b10fd64854068822d009a0e5c533804b1a72065a0d5c4d70bd1067e25887eb0e6106761ea851f1f45065ea4680010d82513c41a8e6902fe16c2016c4d10a9e12ac26884d70842127c25784b101a20674a6585830fd6065c1b484d7002e08f448d86c11d42523490a85890df651a45c8923f1b8248dc11889930b0200b4582419d89ae108426894cb04bd063e3dd871b08c9047608e818e832f1594367869b2739063e000818d92fa3d420c4c9c51ee211c474941819d2a3a0c1508e8c823b000426b811d030212d4a728f5108f63a220c0c23d009e289452b8f50823b000426b811d047a013c5128139a2f2047e23a8980823b5394255871081530124267404ba30e012c9758049015104660ab82ce820f22a432c4037806e4bac468811e81ff00041c540f9806a461c9d988c701f1034e04280d28033006437b80d4812707fc43180e101d2213c39a407f821a0fa42874019803206ec0de82e300fe003c349407f803206f40dd800f0125006600786d100321df405981d300fe024e05982e3040d01fe05981c70e6a01fc258927480ff264403a40198032) (q (ReplayFast.packedGroup 6 0x1bc08689ae80df107c2fb80e7073215c40378b9681cf083c20f85f70fa215c461c836f182503760308121015a107c2fb815927ea04c45a38c17021a037410789ef06de2e6c61d92c1283a0814183831d00c623ea06ec10d073201bc5cd40ada7ea018451e89eb01ba02b452140dd81ba0ff403089eb0242044c50c83f30a1d03760308a2713d604840898a1907ba143c00080e712da2bb4102800f01b9039e50c841f0bee28841b781250732039a030c1ef025207bc030866b0263107c28c4061a7ea000420f85f7005e04c403086510b0e305c4f786db04022112098c587192904a6414843b01cf074c4fc406f800201ba071d3b70e82197407391fa80df01842e7403b82ca031c01d84a904b21344508403b834205740b280e309a21af435f86830cfa135c00b803b077204a4248846100dd00ee0b284d701c61a0c35f81a70342456c33e86bd002e0e7c43c806f031e000401d8475096212a4098875083430574054816a82bb12c40b280e3095a069c01784a909a2135c0988683018e4a0c0d092eb04be532c1ed815d0526086c1e3413182ca04c426b80c726061344254918714224b9a098c1650332059435f86830cfa1a740d3802f09ae005c06381a9278e0e7c0d88259025204c20d4c165034e00040df869d0cfa06a425484d725060fec13d85ed299620ca0dfc165018e457c10980a9073d06c653393c6835313440b240f581ea161c40840e3818e038c12f80590952256a071c0c704b2013c07181650d0619f426b801701520e7c3f5887905ca17ac1bd40e382ca031c12c867d034e1a0c254804f09ae005c017839302524f141bd830302d6038a0d3c1650d0a02a400084a9091d066e91b923f08050596063838d02ca136412c92d3095212c40d880c282cb031c0d3816101660384074806d093a12a425884ad0336000c19a81a903fe0e443018323038a059404983c5080644dc30789e514f106a61168001056a207a0d3c4b101660c5c0cec78d040d066e05980c7005e12b424e8211014a0c5c0b040a5814a01ac03681c101c2090410c84eb0645062e0278464830b090c125416f96760b6a0acc1d903ca13ca092c1210226083a076c65112ad032e2e9819b05d2514a061c16f034d02a605480c30732031e03a838c818702a400180c30d0a1a0c25484ad018e4a0c0008a4f006e08f2063c00101861a140548003095a12a434193290196249a061c4a9095a02a400180c309b2005c063822f098e085a063c0a90006030c26c87e90cfe1a1c06384390352062a063c003005e00043f48781018e03b412f92c928f503b612c823c818f000c00b942707421ddc15882f7174d030e25680c3015212a418b947a818702a400b80ed03de0154256805109b203cc0618207020a4ca40c2879f018e046a076c0a9062e02a425484ad000251ec00180cba59208f2054c0a9140e534449d8443006e0562054c0ed024a134422080ed14e2110c02881250c1e515434480f30cca309c26980a9019606fc0ce8963144a4e8c115829b0862081a065c441088603b4092805128aa1a2433280a909a603cc61380cb14e210cc8d587b312c601c40eb81cd11ca4e1a0ebc4d301e6183c0ce803103ee49840eb41bd8eee509a0dad25f22ba4acc49a917c81db03b422041a9837a1aa4082419d8ff62482076d4930bfa12a422184d7055212b406580ec8267510c082412589520004221924d28b1032e06586310e85032e9a081bf295a005c3f6844301961994330867d0bca09f46e840ed806e293a065c7ed019501e61ea819d218101ce0ee85ad05f900ee01d80730d0a01e401685c280e71e340398079a5f21b2c367803b0c6208240824073807617ac254803b005a1ce439d85e509ae005c31880bf0aee0ebc039878d0ece312c1df8417080a16ac27a842d05de2b1a039c631007602fc1d7802d1ea20ef483a8289200500ee25481330c6200ec39c873b21860934141830500e6057c23490c8807704cc260807300761b4418b815f045d00ee85b909f095212b4801831901da0c5c01785c3024a00ec059807881db435c86190b7213e3eac31080ec806f299c01b4193925628ac0544191909e0bb43ee418b80e61e5a0c1c69112f503ee51e89eb0b5a28ea065c8790e89021e86f81b51f550206a3e8251048a3ad202ac193010203ec0c5818300aa09640f1819100e600ec04f811b0352032c043839f255a19cc1478236810f062c0c180fb00aa0644039809f0076046c0408397010d032e0c5818301f6027c0c9808104b2078c016839f278e13440654193813e03ec0408191031610e43d9839903060154039803b02364e2c3df856881f7078c0c1818b00760fbc12f8080810f4e2c28440818322064c0c1935f0102021c0f44081810e027c0c58183032201cc01d80fb0742136430c808103ad03ee994808780ea0d8404f819100e6060c0c5803b01f61ac495285af03524e2c07b84c9104e119c1a5808726ae0e6c3f6873d005e1cb20f4c18b03224a041d240c7818e075a0f1c1910326060c9af41df987a0dd457841db84624fba010c3dd004102760fe809c83a31e0c11441198df204620e3c0031e2506ee4d48a8c835b076c10641a78002236a0d1c003127502b61fc81df0b7219dc1a487a71219017602e80ad2961067e34881e306da349c444846f0d2906561328134831f) (ReplayFast.packedGroup 6 0x1ac048858714b600ac53d40919616054c5c5408d80d212a417383b700d7129c035408b80d201140028161094e12ac0028b3b030a0b6c214404f80d2129c25584990952134c00292751676022ca65804f288a274c2d18042811700142558b3b008a058403484a905ce1ddc214854b0e3606b42af408180060e7a034c04500d2000c53c40698006001429981610749017e16f819e808b00141318005048d008e269802306d2011402f8bf90e162e9a02fc04500460da425584d3000a135c0f881b9232a2cec07587b30176017c2b0870b06d2135413082ae80bf0414022c0050952008c1b487431b42051431f91d9295a129c255849924ea168c2f786d911b2387436b80c9030d010e47b80f511b216e42d985751939008e021847b0086008c26b805f266e011400184ab0952000499886b500d2239c4458425028e29ea034c4d7266e244c77c405f8952001402f40458952441400284a90e29010e25584a9000a03fa011c081095212ac00280231eee11ec74a40238956001425480ff0956368400284a9004608b4253849909a623cc021807d08f644c2021c0cd0286010c4018805013205c40b9404380d2010c022847b20ce532c8964081800a12a40b0874c80f70ff410a406d81721032035c0050309017e0408f02809f47ec39b404b84c6509a023c03b04b9006e05782e112510016002801b01ca011c00280e5009600f4308404b81c203a4025816d00ea01b419a801b12d600044bb404b80960ea402581050096001403a806b00da039407080e912721aac048849d2295012e002801b01ca011e3a1803d8076452a002c001007a129c24c807500da07f4035804b10c2011c001801b09a602cc07280e101d2013c2a1805f000a022c53c94fb072e165a027d16b265246444e994fb207a06bc2b380f5086a0fac078404b80ea006c01e8499094e07f4035806d01c203a4080804b22d64ca430089d30b6d012e0728075016600f4253804701d207f407081010c060014001806b00da14d410c86930376000c3624047807a006c02380a10a6a11b2023c281032e00f425381fd003601d4035806d0e860414050872511ae04145d385570c0e09c4115403d81ca02cc09c401b80ea01ac03680e501c203a400d808d0096011c01e81fb014a134c25c804f011e36442cd8760809f134c25c808f1b22007c080894e807b012c072914b009e011c00d87030096023403a806b00da039407481fd007a24cc23f811a807b0a0400180470036023403a822d01c203a43db828d081a00f400085b0808f01ec00d804f0e06174c02382810006103203dc01b009e1c0c2e98047081a13ec00d804f06fa134c381852f268a1ecc099404780ea01b400d804f0e0614ec07480e500d6245c023828d0036013c1be84d3249a02344ca404f803602ac37986fb014a07f403a93530096006c046806b00da039402791fd123a134c3dc924d1286024c301827300f5024e03a806d014a07f405a804f0df61bcc8fe806b01ca012c3dc894309a649348ec93530036023407080e9072201ec42781bb079501ee2038a72809f01ec04984d3014a07f403a93530036023403580e101d232fc0278753047617cc42b805f107603c2049c0a503fa012c00d808d00ea039409b8603011e032c324809329f5032e05a828080f702d400d808d00f502d605284fb05b203a403a93530096006c072892b0f72032c0dd869281571cb404684d3249a2582052c04b0a49024e29784b8809f0e5c10d82488097033c318801b009e1c1c38b86cd00ea01b403584ad093a00ec538872d0eba134c23180b3014a024c9a9808d01c203a402581910155013e26980cf0036127403a803b14e202cc035806d01ca038407486f3009e01d405980e101d2006c24e803b14e212b405287b7016902ae203817914d226f411d80ab053216b42dc81de819f006c318849d00ea00ec53880b3011a03840748703095a02943db8926809f040430d832312a2013c92640b5811a1502049c49d00ea00ec53880b300da039438e882b06c61b44049401b81ca006c059819c8037039400d877f0d25006e072801b0f1e1a4a00dc4d300ea01b405a86f924d21f940d1802f01ca12e43cc800f02d6006c0fe892b0ce2040a00dc8bf026a006c42740b5816a033c27d801903460e7c24882550f0a1dfc0c58ba6819f02d40d181970e66039448340b5a6521bd403a803b019d02362538da101ca023400180b90169023604680d700ea18d4269889514e203742ab88c1108d0376253807500da01ac53880e501d2368449980b526820412046c4a700ea01b4035860d01ca03a46d0808c81af01d403684d3094e368403580e501d2517c231808d92660df49a980b4809f134c65f8645038a013c44a855e809f19142698cbf038a183403a80e503aa013c036891901ae181c0468649097200ec14040d78bb214bc2af40ad8fca038a055c0ab163e297c1ba8b1a815702ac531836b14c102ae1c0836f165502562bc856680df273c08781111649018e2da85b90b0e299202ec871027500269fa8a3d00c231740958c1715b628f40f383e72466221c470888311d22224406888510321f844d589ad0702018c0f0805d01ae06cc05583c3012a052c017810b192a002430a81eb105a187c370864d0d1a20ba030c06101ba02c4030841f0bee02b406e85670242)))) (q (q (ReplayFast.packedGroup 6 0x16b43cc8c150042017404b80bc80431c6c15e8098802f1bc437b8016801b1be40068c170df2015c0068c03005e2c843ad8bfd07ae1d6460a80810b5a3a6c02c93f4801b1d6c37c8057005e00340328a08801b1be4017877f03961be402b802f004221cc440875b0efe0034015809f014e1f8c15d40218efe1be402b802f004201f2035d4671571015e02b8060804300bc37c875b0efe0084015c12100d5008601786f9024232c43ac875b0efe1d243f180650a1e00ac053836900420ec421382f911122314045807300fe2b62045c6f701161be401780b1165a27340aa402b8242143c05383b1004200ac7c78ab8814f2b040868b3080570be48c4802a80fb31745a3812100fe2b6a032c3d307d22cc2010c02125c22d12031c05d0105005e00c80168027004c0c9405980325232029c019265d014600c86c0806301f40328a8a803b006400e80310c6212a407984b1018500c601d87430062006400e9493045e13240294031845e007400c80c701521fc401d825d00324ea402883f501ad0076000801d0952516200ec019010600ec056825d006219fc343801d2566029c263887d00b208e425e40598cfe1a1c01d80ad04ba4acc05380310032020c263887d0c9250fc25884a904c6016401d822300c61c7c161802f05e629b459040318d0e006401d878d022a074436880830d4e08bc3e58030803b02b401d87e504ba1a1c33f80c5003a02ca056c03b0446036405686f10efa02ec11740d9800219fc343803b284e1ddc25481b50fa5035e01d825d274e00ec12e81b72565035600c812c81a7093c0b140d1a70612e2035cd471412143a00bc01700d5017600b805c8007000c134400980060022067c003024901860018060815b005c0564037800600da066c00301f5032e00181808073000c01c40c98006034a062c0170291030600180f8817b000c06c40bb802e057a05cc0030cdd02d60018e06809b000c02640b3802e262a055c00314cd029e00b83cc814b000c95f40a380061002050c0032591027e00181128137005c25f4099802e21e204ac0171531024e00b87fa8123000c8c3408d8006216a045c0170cf1020e00184d88103000c50c4071800601c203ec00313c501de0018a3480db000c4f540178006005a035c7eb123501a600c936880cf000ca72406380064baa02bc019025a00fc0d2914b0d260ff4432403f895e00640bd806309ae01dc221802d01aa00b43f384d1016e018c26b8017003200fc02b81c912360e849b086cf070a26da031c019034a00b4268817709565164a65906504bd007e1cb810502aa0e4c00f8019005e232a00fc0a709ae0e4c09e80630e4e005c54c8ad509ae005c0538393027a018c3938a990f56007c22e84d7002e1c9c016866315320554805881304bd018e04f81f30105017e9e3839f0045013e00c9360808f008c1314045818217dc617836f1805010e03e80ef0fee36e201fc019114500ae2b3809504b5008e00c936110b2008c26b826900321b9c0ad932e8047135c03b825d15aa135c134873313cd0066254801912c100763be88b08033135c01d85e915aa011a00ac793104a1e6a008c121041e0036037809a800700040014005837628a2001c003000a08f2001c4a9095601140158015001a007400c802300061a4c39d8739007e002c00884a709a60014036877f041604ec09f8a2b057d008e04080448033000400e8015007e00ac0228003094e12ac25484d3000a008c00c8155154608da011c06d0d25007600a803f008a000c01184a7095612a4002801d13a640f4036817f08f6076a00ec00502c2000c1d240158056011400184a9000a49a41b38015005645ac022800524d2129c24c84d313a618042fe8003022e1c74021821d04ce4ef400e80c5017a2782021d17d02aa093c8274015805645ac30085fd008a0014934816100060da4253849909a6135c0338257055a010ca658227044a0d5c71a8015069e013c4e98cc92812048c41b80a2809f0114002800309520d9a021c02b2652135c0228005005649a40b0800304ae4fd4033916b0c0217f41b484a7093212a426989d3207a010c027923f254a47e44608aa30dc62a540b480ed16e1013e0228005005649a40b084a70952274c81e804309561b1a021c4d7008a000c015825727ea019c1b484a7000a2a4c28882331bbe018c0768c5c80230044302916a8057001401581fb04be0eaa015c02b094e001425580431d2211ec7ba404380be00ac03480450006129c2558499000a013c29986f9008648dc0bc84071ece11ec7464043895600140b78042809f01ac02f802b00d2011401184ab0952134c00281610a8a0b9c027854b035a08fca65818880d7017c0158069008a008c25384ab093212a40028da10a6a058417389d3009e167413588d9047e161c9f6405f800a0342027c0f508521dbc386402b800a034403480450006129c2558499000a013c6d0873b0df200ac03588f7008605d40b892370e4500ae034804f0de614cc022873b00061b7c2288369094e12ac24c84d3000a135c045806b035e23dc3eb83f123c200ac44188e919ee1dd43a483af0b3a00cc63c8aeb1956017c5f2408b80d2013c37c80450e7612ac00280f500d72cec436404f80d2013c022800502c2129c4e9808b09b601ac0c2842880d70234034804500060da4253871b0c5e) (ReplayFast.packedGroup 6 0x169c00280010ba2129c090857b0a62002c485401b805e174409084a7095e169c00280010a62305c0138b2101022aa404b8c0b0ff9003e0069328800b0074010800f004a12ac0008109003e006c002849f095e25747fc865b20020de48c08fff020e223a012c02102120004007802f004a094c50b895d229628346b984970fd210b41a9808906ed00960078021000204242d2400f805e003c01284a910a2032c3494025800200840078025005e00ac7fa8ff71ff200ec3e389670976032423c8ea480570004010800f004a00bc19890a50076214434980c90dd1003e0008021021200bc007878d02ae26c401582a305160c7c8348f410192032c767847912e100ae01584ab001e0084084800111fd00ae01080010f1e04247ee8009005e0ea2012c315064e0cac7fb800f1fe500860178021004a0084000820f00563dfc18983251f3a003c287402b91fa008601d80210eda0084000803b002200bc7bf828b1f320324065881a804300bc01080050241002e0058060804f002c9fa402380164cda010c0210242008429e80a11001008602a800b0076452c3498021005e008c4b9870301be40341d782790d4e020a011c03b22f214f408f40218076008405080fe804300ec8bc80210f661f0c39c863300450086005802700b600ec349914b004210b4090840d13520e9437a813b0dfa097c049927e804f00ec8bc80f7039e008e23c8980804300ec8a586930e9e0b4409d85db0819007e19b801a802b000c3a181f5009500160138023003a1744017801f000a1f941ca8001002a257200fc0270046007c2e8801d23f63364010800112ba00e42a191370f921d6c12f807a804f23f4011c02f0046009622080a104c5008e2e8801d004200bc046802309d21fa43c987570f8a00f2011c021003e14d400e802f037629e200fc5d10a7e00843a580fd0e8e0074390801f00460094677800102a1009601380010049009e00584c30105009649281508047000401d87210042006426180372179008600e948a803f171c00f801d0f35007e00e833f0fd205ac000801f004204d40b5808d1419008600f85c70046008449181270ec1008e38f803b0f3500863ac85c70042168c0cd89a50fd20cfa010c01f231e00bc05285c70b1a1da42828815011e1d7c4968151120a1d84696803b09da224c08c88b70b82025c051401f8b8e2574069848b0031006e86f801b08ea431a00dca1709563d5401d80110546401a00cc00b0105004600890dd08f63b72008d0dd0022019c3874011a1ba11d4862400b8032004403a801b00160e942688053299605dc11b401b801600440de4019802206aa005c7eb00a2004403a801909a2000400d800b029e1b4c151883880171a5c34c87bd09a21fac0e1813f08be002c04d92692741006e008807500350046008802d003e0414008804f006a02444098094803f004400dc4ab10010046008801f04c6066400d401f802202dc00c8023003e1a4a00dd44701aa0e7a00bc63d01b5004608e801b08de11ec008801909a2097ca6584a105463bea008c0010022019c00d8019031a19b423789d8802300040488021009e006c116801909a2004416a80530d26452c4c0803704f2005c235876d0c0e211c4ae924d219a212c356401189a21a640084021803201a4000869b13ae1b4c35b82a30d59001e02185130bea17e4003401b808e006c25580208037006c00c800121b9006e000900300420a8435d8001003200fc00f801b0b91007e0cc80d509a2103400f805e803700841788085011a009c01f822d115e28ac13a83b50036370c043812e804300648bc401b875e211a00bcb2308ae3612008d459249a08f2006c14d0013003400880090dee1be400e80170efe000434994e100f1005e00d801d0dee1be43f28021002e098c12f88b129c202748a54017802200743f28799002e009439c8062804b006c37c88d303ea05f2010c00d00220084004401b803618fc008801b0de21bdc05f803300121be40178121038e009454e8078804b1bdc37c844480371bdc37c8445005e1be400d8121001200441d780ab0eaa0092010c00100f1006e02680170dee1bc437c8aa7013200740088083091a0342008c0110f1e1be401781210a1e0024017857900dd00460048581002200242bc8aae80230fcc01786f9001200442bc8a6a802315f447a400d805e1be409040098df200bc02b802100120f9c1f98b368013006c2d3800d0fca002437c8057075e14e401780450442469c008401b801a1f9400486f900ae14e4022800d00120ebc3f28235005e1be402b80210a721c6c00e8799001e0f4409082210022033c058820f111a043403588851112220c56b886b1046212496789f1063e029c1c3809715b2065415340098dee1bc4049801d001a1f9400d85a70f320f4437c8057006602fc00093f5060e1a2c0178a9300121f7c015805922ae060c0368881015e4db48db8291057101661e885a7246a222443f8059019a01dc943847d0335016691a8889101a345423d88a480571be437886f7017e1464004401b8df2015c37886f7006602fc00093f5060e024c345802b0012488c05c880f003634841d68c5480571be40108057005e00ac1f38b3680570fcc010c6f900ae00bc5908c0307da1be402b8c03005e2c84040800d0de21bdc3f2801d182e005c9fa8e9b0b4e)) (q (ReplayFast.packedGroup 2 0x2d404882a30eda01040248ffb1c9a10fc1d38a0d1fe612647fe8005094e05ca002c0290002004415191790c3a195c00381f91ffe225420940038006005400080111b42241c07f876d028200141318167004619dc0184005800a25ac005801d001a00244ff903c80171744005878f001d002e00d8369005e) (q (ReplayFast.packedGroup 1 0x140018001002212ac37482a1029d001600180c1100212ac001c01d0d2604e48bc800308f603fa001c067000645e400084fb002e452c008818d006e) (ReplayFast.packedGroup 0 0x74001800510a2000401a80710032004c353829c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31691 : (runProg 6 (evenMask 217) (s31691,get4 s31691 0) p31691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h104 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R (R Z7211 u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u22 Z875 22),Z4782,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1542,(R Z5531 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2527 113),Z6442,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,Z7434,(R u65 Z221 65)⟩,⟨(R u22 Z1078 22),(R Z4931 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1886,Z5836,Z1886,Z1886⟩,⟨Z2790,Z6713,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R Z7649 u116 116),(R u65 Z447 65)⟩,⟨Z1273,(R Z5059 u90 90),Z1273,Z1273⟩,⟨Z2134,Z6052,Z2134,Z2134⟩,⟨(R Z3013 u90 90),Z6879,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z697,Z4426,Z697,Z697⟩,⟨Z1406,Z5244,Z1406,Z1406⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6203 u82 82),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3212,(R Z7040 u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R Z7238 u82 82),Z35⟩,⟨Z962,Z4831,Z962,Z962⟩,⟨Z1617,(R Z5578 u90 90),Z1617,Z1617⟩,⟨(R u49 Z2544 49),Z6531,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z284,Z3668,(R Z7499 u88 88),Z284⟩,⟨(R u22 Z1094 22),(R Z4964 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u102 Z1956 102),Z5856,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2847 127),(R Z6748 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4034 u112 112),Z7732,(R (R Z508 u76 76) u90 90)⟩,⟨Z1297,(R Z5108 u90 90),Z1297,Z1297⟩,⟨(R u44 Z2150 44),Z6094,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3057 127),(R Z6908 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z722,(R Z4634 u112 112),Z722,Z722⟩,⟨(R (R Z1444 u76 76) u90 90),Z5297,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2344,Z6254,Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R Z7084 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z88,Z3508,(R (R Z7287 u82 82) u116 116),Z88⟩,⟨Z981,Z4887,Z981,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5650,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6564,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,(R Z7527 u88 88),(R u79 Z340 79)⟩,⟨Z1168,(R Z4995 u76 76),Z1168,Z1168⟩,⟨(R Z2002 u40 40),Z5960,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6777,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z579,(R (R Z4108 u76 76) u112 112),Z579,Z579⟩,⟨Z1355,(R Z5168 u112 112),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6128,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6946 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z745 79),Z4722,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1490,(R Z5426 u90 90),Z1490,Z1490⟩,⟨(R Z2373 u38 38),Z6342,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3256 127),Z7127,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z158,Z3564,Z7360,Z158⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4908 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z1813 u100 100),Z5736,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),Z6623,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3829,(R Z7566 u88 88),(R u104 Z386 104)⟩,⟨Z1192,(R Z5041 u76 76),Z1192,Z1192⟩,⟨Z2096,(R Z6018 u116 116),Z2096,Z2096⟩,⟨Z2972,Z6809,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z656 79),Z4182,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨(R Z2240 u108 108),(R Z6171 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),Z6980,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4749 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u22 Z1508 22),Z5492,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6380 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,(R Z7215 u82 82),(R u1 Z18 1)⟩,⟨Z925,Z4801,Z925,Z925⟩,⟨(R Z1550 u86 86),(R Z5539 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2531 113),Z6472,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,Z7443,(R u65 Z232 65)⟩,⟨(R u22 Z1082 22),(R Z4935 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1896 u38 38),Z5842,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u86 86),(R Z6717 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z459,Z3881,Z7693,Z459⟩,⟨(R Z1283 u90 90),Z5068,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2138 44),Z6062,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3017 u90 90),Z6886,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z705,Z4482,Z705,Z705⟩,⟨Z1410,Z5262,Z1410,Z1410⟩,⟨(R u44 Z2261 44),(R Z6218 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3219,(R Z7044 u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R Z7246 u82 82),(R u1 Z40 1)⟩,⟨Z967,Z4846,Z967,Z967⟩,⟨Z1630,(R (R Z5583 u90 90) u112 112),Z1630,Z1630⟩,⟨(R u49 Z2548 49),Z6538,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3697,(R Z7503 u88 88),(R Z294 u86 86)⟩,⟨(R u22 Z1098 22),(R (R Z4972 u76 76) u90 90),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5861,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2855,(R Z6752 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z512,Z4046,Z7765,Z512⟩,⟨Z1301,(R Z5114 u90 90),Z1301,Z1301⟩,⟨Z2154,Z6099,Z2154,Z2154⟩,⟨Z3068,(R Z6916 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z728 15),Z4653,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1452,Z5302,Z1452,Z1452⟩,⟨Z2349,(R Z6294 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3239 63),(R Z7091 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R (R Z7291 u82 82) u116 116),(R u65 Z115 65)⟩,⟨Z985,Z4892,Z985,Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5683 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6572,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,(R (R Z7536 u88 88) u116 116),(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),(R Z5006 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u104 Z2010 104),Z5968,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),Z6784,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4115 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1364,Z5175,Z1364,Z1364⟩,⟨(R Z2188 u108 108),Z6139,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3124,(R Z6950 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z749 79),(R Z4734 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1495,Z5440,Z1495,Z1495⟩,⟨Z2381,Z6348,Z2381,Z2381⟩,⟨(R u127 Z3260 127),Z7144,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z162,Z3574,(R Z7398 u88 88),Z162⟩,⟨(R u22 Z1031 22),(R Z4916 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5747 u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2738 113),Z6660,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3847,Z7586,(R u104 Z397 104)⟩,⟨(R u22 Z1196 22),(R Z5046 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2107,Z6027,Z2107,Z2107⟩,⟨Z2983,Z6819,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z660 79),Z4242,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨(R u44 Z2245 44),(R (R Z6180 u82 82) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3177,Z6990,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z767 15),(R Z4754 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1512,(R Z5504 u112 112),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6395 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7192 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R (R Z7224 u82 82) u116 116),(R u65 Z22 65)⟩,⟨Z940,Z4811,Z940,Z940⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5562 u90 90) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6496,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z244,Z3635,(R Z7458 u116 116),Z244⟩,⟨(R u22 Z1086 22),(R Z4954 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u102 Z1905 102),(R Z5847 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),Z6727,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z475,Z3886,Z7701,Z475⟩,⟨Z1289,Z5072,Z1289,Z1289⟩,⟨Z2142,Z6071,Z2142,Z2142⟩,⟨(R u63 Z3031 63),Z6900,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z714,Z4502,Z714,Z714⟩,⟨Z1414,Z5267,Z1414,Z1414⟩,⟨Z2301,(R (R Z6224 u82 82) u116 116),Z2301,Z2301⟩,⟨Z3223,(R Z7051 u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R Z7253 u82 82),(R u1 Z44 1)⟩,⟨Z972,Z4856,Z972,Z972⟩,⟨Z1648,(R Z5604 u112 112),Z1648,Z1648⟩,⟨(R u113 Z2572 113),Z6547,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R Z7511 u88 88),(R u15 Z309 15)⟩,⟨Z1141,(R (R Z4976 u76 76) u90 90),Z1141,Z1141⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5869 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2880 u40 40),(R Z6760 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4064 u76 76),(R Z7815 u116 116),(R u15 Z530 15)⟩,⟨Z1305,Z5131,Z1305,Z1305⟩,⟨Z2169,(R Z6104 u82 82),Z2169,Z2169⟩,⟨Z3086,(R Z6932 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z734 15),(R Z4680 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1470,(R Z5307 u112 112),Z1470,Z1470⟩,⟨Z2355,Z6306,Z2355,Z2355⟩,⟨(R u127 Z3248 127),Z7096,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R Z7309 u88 88),(R u65 Z126 65)⟩,⟨Z989,(R Z4899 u112 112),Z989,Z989⟩,⟨(R u102 Z1755 102),(R Z5703 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2666 36),(R Z6591 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z359,Z3773,(R Z7553 u88 88),Z359⟩,⟨(R u22 Z1184 22),(R Z5029 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5980,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6794 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4134 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1370,(R Z5183 u112 112),Z1370,Z1370⟩,⟨(R u44 Z2197 44),Z6155,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3128 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4739 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1500,(R Z5460 u112 112),Z1500,Z1500⟩,⟨(R u102 Z2391 102),(R Z6358 u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3265 63),(R Z7171 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3579,(R Z7402 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1065,(R Z4920 u76 76),Z1065,Z1065⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5818,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2745 113),Z6695,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3860,Z7604,(R u1 Z421 1)⟩,⟨Z1200,(R Z5050 u76 76),Z1200,Z1200⟩,⟨Z2113,(R Z6035 u82 82),Z2113,Z2113⟩,⟨Z2992,Z6829,Z2992,Z2992⟩⟩,⟨⟨Z689,Z4364,Z689,Z689⟩,⟨Z1398,(R Z5228 u90 90),Z1398,Z1398⟩,⟨(R u44 Z2249 44),(R Z6192 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3197,(R Z7006 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z792 79),Z4766,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1516,(R Z5514 u90 90),Z1516,Z1516⟩,⟨(R u49 Z2511 49),(R Z6400 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u112 112),(R Z7201 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z7229 u82 82),(R u65 Z28 65)⟩,⟨Z951,(R Z4819 u90 90),Z951,Z951⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5569 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z6519,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3642,(R Z7490 u88 88),(R Z269 u38 38)⟩,⟨(R u22 Z1090 22),(R Z4960 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5851,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2837 127),(R Z6734 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z484,Z3982,(R Z7727 u116 116),Z484⟩,⟨Z1293,Z5100,Z1293,Z1293⟩,⟨Z2146,Z6080,Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R Z6904 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z718,Z4534,Z718,Z718⟩,⟨Z1438,Z5293,Z1438,Z1438⟩,⟨Z2318,(R Z6230 u82 82),Z2318,Z2318⟩,⟨Z3227,(R Z7068 u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R (R Z7262 u82 82) u116 116),(R u65 Z65 65)⟩,⟨Z976,Z4881,Z976,Z976⟩,⟨(R Z1656 u88 88),Z5632,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,Z6556,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z328 79),Z3747,(R Z7520 u88 88),(R u79 Z328 79)⟩,⟨Z1153,(R Z4984 u76 76),Z1153,Z1153⟩,⟨(R u102 Z1975 102),Z5922,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2884 u40 40),(R Z6765 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4096 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1309,Z5143,Z1309,Z1309⟩,⟨Z2179,(R Z6116 u88 88),Z2179,Z2179⟩,⟨Z3101,Z6937,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z741 15),(R Z4710 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1480,Z5311,Z1480,Z1480⟩,⟨Z2364,Z6314,Z2364,Z2364⟩,⟨(R u127 Z3252 127),Z7106,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,Z7332,(R u65 Z130 65)⟩,⟨Z1004,Z4903,Z1004,Z1004⟩,⟨Z1791,Z5732,Z1791,Z1791⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z377 u40 40),Z3823,(R Z7562 u88 88),(R Z377 u40 40)⟩,⟨Z1188,(R Z5037 u76 76),Z1188,Z1188⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5996,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u113 Z2956 113),(R Z6802 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4158,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1377,(R Z5189 u112 112),Z1377,Z1377⟩,⟨Z2235,Z6164,Z2235,Z2235⟩,⟨(R u127 Z3153 127),Z6971,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4745 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1504,(R Z5484 u112 112),Z1504,Z1504⟩,⟨(R Z2397 u112 112),(R Z6363 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3269 63),(R Z7177 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3594,(R Z7410 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),(R Z4925 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z1834 36),(R Z5828 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2774 u38 38),(R Z6706 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R Z7640 u116 116),(R u65 Z437 65)⟩,⟨Z1235,(R Z5054 u76 76),Z1235,Z1235⟩,⟨Z2125,Z6044,Z2125,Z2125⟩,⟨Z3003,Z6846,Z3003,Z3003⟩⟩,⟨⟨Z693,(R (R Z4406 u90 90) u112 112),Z693,Z693⟩,⟨Z1402,(R Z5234 u90 90),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6198 u82 82),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3202,(R Z7035 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4777,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u22 Z1520 22),(R Z5519 u90 90),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2522 49),Z6411,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3324,(R (R Z7205 u82 82) u88 88),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z9 1)⟩,⟨Z888,Z4783,Z888,Z888⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5535 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),Z6446,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3615,Z7440,(R u65 Z225 65)⟩,⟨(R u22 Z1079 22),(R Z4932 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z1892 u38 38),Z5838,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),(R Z6714 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R Z7657 u116 116),(R u65 Z449 65)⟩,⟨Z1274,Z5062,Z1274,Z1274⟩,⟨Z2135,Z6054,Z2135,Z2135⟩,⟨(R Z3014 u90 90),(R Z6881 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z702,Z4458,Z702,Z702⟩,⟨Z1407,Z5245,Z1407,Z1407⟩,⟨(R u44 Z2258 44),(R Z6204 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3214,(R Z7041 u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z7239 u82 82),(R u1 Z36 1)⟩,⟨Z964,Z4835,Z964,Z964⟩,⟨Z1627,(R Z5580 u90 90),Z1627,Z1627⟩,⟨(R u49 Z2545 49),Z6532,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3680,(R Z7500 u88 88),(R u102 Z286 102)⟩,⟨(R u22 Z1095 22),(R Z4965 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u102 Z1957 102),(R Z5857 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2849 127),(R Z6749 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4038,Z7739,(R (R Z509 u76 76) u90 90)⟩,⟨Z1298,(R Z5110 u90 90),Z1298,Z1298⟩,⟨(R u44 Z2151 44),Z6095,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3061 127),(R Z6913 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z723,Z4646,Z723,Z723⟩,⟨(R Z1445 u76 76),(R Z5299 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2345,(R Z6282 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z7085 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R Z7288 u82 82),(R u1 Z91 1)⟩,⟨Z982,Z4888,Z982,Z982⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5656,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6566,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3761,(R (R Z7528 u88 88) u116 116),(R u79 Z341 79)⟩,⟨Z1171,(R (R Z4998 u76 76) u112 112),Z1171,Z1171⟩,⟨(R u104 Z2004 104),(R Z5962 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R Z6779 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u44 Z580 44),(R Z4110 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1356,Z5172,Z1356,Z1356⟩,⟨(R Z2185 u108 108),Z6130,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6947 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z746 79),Z4726,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1491,(R Z5428 u90 90),Z1491,Z1491⟩,⟨(R Z2374 u38 38),Z6344,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3257 127),Z7131,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3566,Z7368,(R u36 Z159 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4910 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z1814 u100 100),Z5737,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),Z6624,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z390,Z3830,Z7567,Z390⟩,⟨(R u22 Z1193 22),(R (R Z5043 u76 76) u112 112),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2102,(R Z6019 u116 116),Z2102,Z2102⟩,⟨Z2977,(R Z6815 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z657 79),Z4186,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨Z2241,(R Z6174 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z6981,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4750 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u22 Z1509 22),(R Z5495 u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6390 u88 88) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7189 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7216 u82 82),(R u65 Z19 65)⟩,⟨Z926,Z4802,Z926,Z926⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5540 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),Z6492,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3619,Z7444,(R u65 Z237 65)⟩,⟨(R u22 Z1083 22),(R Z4936 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u102 Z1899 102),(R Z5843 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨Z462,Z3882,(R Z7694 u116 116),Z462⟩,⟨(R Z1285 u90 90),(R Z5069 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2139 44),Z6063,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3018,(R Z6887 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z708,Z4486,Z708,Z708⟩,⟨Z1411,(R Z5264 u112 112),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6219 u82 82),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3220,(R Z7047 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z7247 u82 82),(R u1 Z41 1)⟩,⟨Z969,Z4847,Z969,Z969⟩,⟨Z1631,(R Z5585 u90 90),Z1631,Z1631⟩,⟨(R u49 Z2549 49),Z6539,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3701,(R Z7508 u88 88),(R u15 Z302 15)⟩,⟨(R u22 Z1102 22),(R (R Z4973 u76 76) u90 90),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5863 u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2859,(R Z6753 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z518 15),(R Z4050 u76 76),(R Z7767 u116 116),(R u15 Z518 15)⟩,⟨Z1302,Z5116,Z1302,Z1302⟩,⟨Z2155,Z6100,Z2155,Z2155⟩,⟨Z3071,(R Z6918 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z730 15),(R Z4657 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1464,(R Z5303 u112 112),Z1464,Z1464⟩,⟨Z2351,(R Z6295 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3530,(R Z7292 u82 82),(R u65 Z116 65)⟩,⟨Z986,(R Z4894 u112 112),Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5688,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),Z6580,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z349,Z3765,(R Z7537 u88 88),Z349⟩,⟨(R Z1180 u88 88),(R (R Z5008 u76 76) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u104 Z2013 104),Z5971,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2940 113),(R Z6790 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z586,(R Z4116 u76 76),Z586,Z586⟩,⟨Z1366,Z5176,Z1366,Z1366⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u63 Z3125 63),(R Z6951 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4736 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1496,Z5447,Z1496,Z1496⟩,⟨(R u102 Z2382 102),(R Z6350 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3261 127),Z7159,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z173,Z3575,(R Z7399 u88 88),Z173⟩,⟨(R u22 Z1032 22),(R (R Z4917 u76 76) u112 112),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u36 Z1821 36),(R Z5748 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2739 113),Z6668,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3848,Z7587,(R Z400 u88 88)⟩,⟨(R u22 Z1197 22),(R (R Z5047 u76 76) u112 112),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2108,Z6030,Z2108,Z2108⟩,⟨Z2984,Z6820,Z2984,Z2984⟩⟩,⟨⟨Z669,Z4250,Z669,Z669⟩,⟨Z1395,Z5221,Z1395,Z1395⟩,⟨(R u44 Z2246 44),(R Z6184 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3185,Z6992,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z768 15),Z4761,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1513,Z5506,Z1513,Z1513⟩,⟨(R u44 Z2467 44),(R Z6396 u88 88),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3295 127),(R Z7193 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z7226 u82 82),(R u65 Z24 65)⟩,⟨Z948,Z4812,Z948,Z948⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5566 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6503,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z247,Z3637,Z7459,Z247⟩,⟨(R u22 Z1087 22),(R Z4955 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u102 Z1906 102),(R Z5848 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2820 63),(R Z6728 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z478,(R Z3974 u76 76),(R Z7702 u116 116),Z478⟩,⟨Z1290,(R Z5088 u90 90),Z1290,Z1290⟩,⟨Z2143,Z6072,Z2143,Z2143⟩,⟨(R u63 Z3036 63),(R Z6901 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z715,Z4506,Z715,Z715⟩,⟨Z1425,Z5285,Z1425,Z1425⟩,⟨Z2302,(R Z6226 u82 82),Z2302,Z2302⟩,⟨Z3224,(R Z7052 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R (R Z7254 u82 82) u116 116),(R u1 Z45 1)⟩,⟨Z973,Z4857,Z973,Z973⟩,⟨(R Z1653 u88 88),Z5605,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2573 113),Z6548,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3742,(R Z7512 u88 88),(R u15 Z315 15)⟩,⟨Z1142,(R (R Z4977 u76 76) u90 90),Z1142,Z1142⟩,⟨(R u102 Z1968 102),(R Z5871 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2881,(R (R Z6761 u82 82) u116 116),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4066 u76 76) u90 90),Z7839,(R u15 Z531 15)⟩,⟨Z1306,(R Z5134 u112 112),Z1306,Z1306⟩,⟨Z2170,Z6110,Z2170,Z2170⟩,⟨(R u44 Z3087 44),Z6934,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4694 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1471,(R Z5308 u112 112),Z1471,Z1471⟩,⟨Z2358,Z6310,Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7097,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R Z7311 u88 88),(R u65 Z127 65)⟩,⟨Z990,(R Z4900 u112 112),Z990,Z990⟩,⟨(R Z1762 u100 100),(R Z5704 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2667 36),Z6595,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z365,Z3774,(R Z7555 u88 88),Z365⟩,⟨(R u22 Z1185 22),(R (R Z5032 u76 76) u112 112),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5988,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6795 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4138,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z6957 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4740 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1501,Z5461,Z1501,Z1501⟩,⟨(R u102 Z2392 102),(R Z6359 u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3266 63),(R Z7173 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3589,(R Z7403 u88 88),(R Z190 u100 100)⟩,⟨Z1069,(R Z4922 u76 76),Z1069,Z1069⟩,⟨(R u36 Z1828 36),(R Z5819 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2750,Z6699,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z424 1),Z3861,(R Z7631 u116 116),(R u1 Z424 1)⟩,⟨Z1201,(R (R Z5051 u76 76) u112 112),Z1201,Z1201⟩,⟨Z2115,(R Z6036 u82 82),Z2115,Z2115⟩,⟨Z2994,Z6830,Z2994,Z2994⟩⟩,⟨⟨Z690,(R Z4374 u90 90),Z690,Z690⟩,⟨Z1399,(R Z5229 u90 90),Z1399,Z1399⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6194 u82 82),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3199,Z7007,Z3199,Z3199⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4769,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u22 Z1517 22),(R Z5516 u90 90),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2515 49),Z6406,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z7202 u82 82) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3437,(R (R Z7235 u82 82) u116 116),(R u65 Z29 65)⟩,⟨Z952,(R Z4823 u90 90),Z952,Z952⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5571 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z6520,Z2541,Z2541⟩⟩,⟨⟨Z275,Z3661,(R Z7491 u88 88),Z275⟩,⟨(R u22 Z1091 22),(R Z4961 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5852,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2840 127),Z6735,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z492,(R Z3994 u90 90),Z7728,Z492⟩,⟨Z1294,(R Z5102 u90 90),Z1294,Z1294⟩,⟨(R u44 Z2147 44),Z6087,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3050 127),(R Z6905 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z719,(R Z4538 u112 112),Z719,Z719⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5294 u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2338,(R Z6231 u82 82),Z2338,Z2338⟩,⟨Z3228,Z7080,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R Z7263 u82 82),(R u65 Z66 65)⟩,⟨Z977,Z4884,Z977,Z977⟩,⟨(R Z1657 u88 88),(R Z5634 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),(R Z6559 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R Z7521 u88 88),(R u79 Z331 79)⟩,⟨Z1154,(R (R Z4987 u76 76) u112 112),Z1154,Z1154⟩,⟨(R Z1998 u40 40),Z5955,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2885 u40 40),Z6767,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4098 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1310,(R Z5144 u112 112),Z1310,Z1310⟩,⟨Z2181,Z6118,Z2181,Z2181⟩,⟨Z3110,(R Z6943 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z742 79),(R Z4714 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1481,(R Z5419 u90 90),Z1481,Z1481⟩,⟨Z2367,Z6320,Z2367,Z2367⟩,⟨(R u127 Z3253 127),Z7107,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z141,Z3555,(R Z7340 u116 116),Z141⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4904 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1808,Z5733,Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z6616,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z378 u40 40),Z3826,(R Z7563 u88 88),(R Z378 u40 40)⟩,⟨Z1189,(R (R Z5038 u76 76) u112 112),Z1189,Z1189⟩,⟨Z2083,Z6000,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4170,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1381,Z5190,Z1381,Z1381⟩,⟨(R Z2236 u108 108),Z6166,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),Z6972,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4746 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u22 Z1505 22),Z5489,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2401,(R Z6364 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z7184 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3595,Z7412,(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R Z4926 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5832 u112 112),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2781,(R Z6707 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z440 65),Z3874,Z7641,(R u65 Z440 65)⟩,⟨Z1236,(R Z5055 u76 76),Z1236,Z1236⟩,⟨Z2130,(R Z6046 u88 88),Z2130,Z2130⟩,⟨Z3005,Z6854,Z3005,Z3005⟩⟩,⟨⟨Z694,(R Z4410 u90 90),Z694,Z694⟩,⟨Z1403,Z5236,Z1403,Z1403⟩,⟨(R u44 Z2254 44),(R Z6199 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3203,Z7036,Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4778,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1529,(R Z5521 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R Z7206 u82 82) u88 88),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R (R Z7213 u82 82) u88 88),(R u1 Z12 1)⟩,⟨Z917,(R Z4799 u90 90),Z917,Z917⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5537 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2529 113),Z6448,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R Z7441 u116 116),(R u65 Z226 65)⟩,⟨(R u22 Z1080 22),(R (R Z4933 u76 76) u112 112),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z1893 u38 38),(R Z5839 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),Z6715,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R Z7685 u116 116),(R u65 Z450 65)⟩,⟨Z1277,Z5066,Z1277,Z1277⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨(R Z3015 u90 90),(R Z6882 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z703,Z4466,Z703,Z703⟩,⟨Z1408,Z5251,Z1408,Z1408⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6210 u82 82),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3216,(R Z7042 u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R Z7244 u82 82),(R u1 Z37 1)⟩,⟨Z965,Z4836,Z965,Z965⟩,⟨Z1628,(R (R Z5581 u90 90) u112 112),Z1628,Z1628⟩,⟨(R u49 Z2546 49),Z6535,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3686,(R Z7501 u88 88),(R u102 Z288 102)⟩,⟨(R u22 Z1096 22),(R (R Z4966 u76 76) u90 90),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u102 Z1960 102),(R Z5858 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2850 127),(R (R Z6750 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4042,Z7755,(R Z510 u90 90)⟩,⟨Z1299,(R (R Z5111 u90 90) u112 112),Z1299,Z1299⟩,⟨(R u44 Z2152 44),Z6096,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3062 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4650,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5300,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2347,(R Z6284 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7087 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3515,(R Z7289 u82 82),(R u1 Z92 1)⟩,⟨Z983,(R Z4890 u112 112),Z983,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6567,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3762,(R Z7529 u88 88),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),(R Z5000 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u104 Z2006 104),(R Z5963 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),Z6782,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4113 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1362,Z5173,Z1362,Z1362⟩,⟨(R Z2186 u108 108),Z6131,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6948 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z747 79),Z4730,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1492,(R Z5430 u90 90),Z1492,Z1492⟩,⟨(R u102 Z2379 102),Z6346,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3258 127),Z7133,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3569,(R Z7392 u116 116),(R u36 Z160 36)⟩,⟨Z1023,(R Z4914 u76 76),Z1023,Z1023⟩,⟨(R Z1815 u100 100),(R Z5739 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),Z6627,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3831,Z7577,(R u104 Z392 104)⟩,⟨(R u22 Z1194 22),(R Z5044 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2104,Z6023,Z2104,Z2104⟩,⟨Z2978,Z6817,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z658 79),Z4206,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1392,(R Z5218 u112 112),Z1392,Z1392⟩,⟨(R u44 Z2243 44),(R Z6176 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3166 127),Z6982,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4751,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1510,(R Z5499 u112 112),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6392 u88 88) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7190 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R Z7217 u82 82),(R u65 Z20 65)⟩,⟨Z934,(R Z4809 u112 112),Z934,Z934⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5541 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2533 113),Z6494,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3620,(R Z7450 u116 116),(R u65 Z238 65)⟩,⟨(R u22 Z1084 22),(R (R Z4952 u76 76) u90 90),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u102 Z1900 102),Z5845,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2808 63),Z6720,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z471,Z3884,Z7695,Z471⟩,⟨(R Z1286 u90 90),Z5070,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2140 44),Z6064,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3024 63),Z6889,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z709,Z4494,Z709,Z709⟩,⟨Z1412,Z5265,Z1412,Z1412⟩,⟨Z2295,(R Z6220 u82 82),Z2295,Z2295⟩,⟨Z3221,(R Z7049 u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R Z7248 u82 82),(R u1 Z42 1)⟩,⟨Z970,Z4852,Z970,Z970⟩,⟨Z1644,Z5591,Z1644,Z1644⟩,⟨(R u49 Z2550 49),Z6540,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3703,(R (R Z7509 u88 88) u116 116),(R u15 Z305 15)⟩,⟨Z1129,(R (R Z4974 u76 76) u90 90),Z1129,Z1129⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5864 u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2860,(R Z6754 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z519 15),(R Z4054 u76 76),(R Z7794 u116 116),(R u15 Z519 15)⟩,⟨Z1303,Z5120,Z1303,Z1303⟩,⟨Z2156,(R Z6102 u82 82),Z2156,Z2156⟩,⟨Z3080,(R Z6929 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z731 15),(R Z4659 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1468,Z5304,Z1468,Z1468⟩,⟨Z2352,Z6298,Z2352,Z2352⟩,⟨(R u63 Z3244 63),(R Z7093 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,Z7296,(R u65 Z117 65)⟩,⟨Z987,Z4896,Z987,Z987⟩,⟨Z1712,(R Z5689 u112 112),Z1712,Z1712⟩,⟨(R u36 Z2653 36),Z6588,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z353,Z3769,(R Z7538 u88 88),Z353⟩,⟨Z1181,(R Z5009 u76 76),Z1181,Z1181⟩,⟨Z2015,(R Z5974 u88 88),Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6791,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z618,(R Z4118 u76 76),Z618,Z618⟩,⟨Z1367,Z5177,Z1367,Z1367⟩,⟨(R u44 Z2191 44),Z6148,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3126 63),(R Z6953 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4737 u76 76) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1497,Z5451,Z1497,Z1497⟩,⟨(R u102 Z2383 102),(R Z6352 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3262 127),Z7169,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z179,Z3577,(R Z7400 u88 88),Z179⟩,⟨Z1063,(R Z4918 u76 76),Z1063,Z1063⟩,⟨(R u36 Z1822 36),Z5750,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2743 113),Z6670,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,Z7596,(R u1 Z414 1)⟩,⟨(R u22 Z1198 22),(R Z5048 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2110,Z6031,Z2110,Z2110⟩,⟨Z2989,(R Z6826 u116 116),Z2989,Z2989⟩⟩,⟨⟨Z671,(R Z4354 u112 112),Z671,Z671⟩,⟨Z1396,(R Z5222 u90 90),Z1396,Z1396⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6186 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3188,(R Z6998 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z786 79),(R Z4764 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u22 Z1514 22),Z5507,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2478 u40 40),(R Z6398 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3297 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R Z7227 u82 82),(R u65 Z25 65)⟩,⟨Z949,(R Z4813 u90 90),Z949,Z949⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5567 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z6504,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3639,(R Z7486 u116 116),(R u22 Z259 22)⟩,⟨(R u22 Z1088 22),(R Z4958 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1911,(R Z5849 u112 112),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6729,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z481,(R Z3976 u76 76),Z7703,Z481⟩,⟨Z1291,Z5095,Z1291,Z1291⟩,⟨Z2144,Z6078,Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R Z6902 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z716,Z4510,Z716,Z716⟩,⟨Z1427,(R Z5288 u112 112),Z1427,Z1427⟩,⟨Z2303,(R Z6227 u82 82),Z2303,Z2303⟩,⟨Z3225,(R Z7054 u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z7255 u82 82),(R u65 Z62 65)⟩,⟨Z974,Z4876,Z974,Z974⟩,⟨(R Z1654 u88 88),Z5606,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2575 113),Z6554,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3745,(R Z7518 u88 88),(R u15 Z318 15)⟩,⟨Z1150,(R (R Z4978 u76 76) u90 90),Z1150,Z1150⟩,⟨(R u102 Z1969 102),Z5872,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2882 u40 40),(R Z6762 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4094 u76 76),(R Z7849 u116 116),(R u79 Z550 79)⟩,⟨Z1307,Z5137,Z1307,Z1307⟩,⟨Z2171,(R Z6114 u88 88),Z2171,Z2171⟩,⟨(R u44 Z3091 44),Z6935,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z737 15),Z4698,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1478,(R Z5309 u112 112),Z1478,Z1478⟩,⟨Z2360,Z6311,Z2360,Z2360⟩,⟨(R u127 Z3250 127),Z7098,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R (R Z7317 u88 88) u116 116),(R u65 Z128 65)⟩,⟨Z992,Z4901,Z992,Z992⟩,⟨(R u36 Z1770 36),Z5725,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2700,Z6596,Z2700,Z2700⟩⟩,⟨⟨Z374,Z3808,(R Z7556 u88 88),Z374⟩,⟨(R u22 Z1186 22),(R Z5034 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u104 Z2066 104),Z5991,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2953 113),(R Z6796 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z630 15),Z4142,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1375,(R Z5187 u112 112),Z1375,Z1375⟩,⟨Z2230,Z6162,Z2230,Z2230⟩,⟨(R u127 Z3151 127),(R Z6958 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4743 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u22 Z1502 22),Z5462,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2393,(R Z6360 u88 88),Z2393,Z2393⟩,⟨(R u63 Z3267 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3591,(R (R Z7408 u88 88) u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1070 u86 86),(R (R Z4923 u76 76) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5822,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2753,(R Z6703 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z426 1),Z3866,Z7633,(R u1 Z426 1)⟩,⟨Z1202,(R (R Z5052 u76 76) u112 112),Z1202,Z1202⟩,⟨Z2116,Z6040,Z2116,Z2116⟩,⟨Z2997,(R Z6836 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z691,(R Z4378 u90 90),Z691,Z691⟩,⟨Z1400,(R (R Z5231 u90 90) u112 112),Z1400,Z1400⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6195 u82 82),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3200,(R Z7031 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4770 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u22 Z1518 22),(R (R Z5517 u90 90) u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2517 49),Z6408,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3318,(R (R Z7203 u82 82) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3451,(R Z7236 u82 82),(R u65 Z31 65)⟩,⟨Z960,(R Z4825 u90 90),Z960,Z960⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5573 u90 90) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z6526,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3665,(R Z7497 u88 88),(R u102 Z277 102)⟩,⟨(R u22 Z1092 22),(R (R Z4962 u76 76) u112 112),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5853 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2841 127),Z6746,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z503,Z4002,Z7729,Z503⟩,⟨Z1295,(R Z5103 u90 90),Z1295,Z1295⟩,⟨(R u44 Z2148 44),(R Z6091 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3051 127),(R Z6906 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z720,Z4542,Z720,Z720⟩,⟨(R Z1442 u90 90),Z5295,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2342,(R Z6232 u82 82),Z2342,Z2342⟩,⟨Z3229,(R Z7082 u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R Z7264 u82 82),(R u65 Z68 65)⟩,⟨Z979,(R Z4885 u112 112),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5646,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6562,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3758,(R Z7522 u88 88),(R u79 Z334 79)⟩,⟨Z1155,(R Z4988 u76 76),Z1155,Z1155⟩,⟨(R Z1999 u40 40),Z5956,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 Z2888 104),Z6775,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4100 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1311,Z5147,Z1311,Z1311⟩,⟨Z2182,Z6126,Z2182,Z2182⟩,⟨(R (R Z3118 u108 108) u116 116),Z6944,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4716 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1482,(R Z5420 u90 90),Z1482,Z1482⟩,⟨(R Z2369 u38 38),Z6336,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3254 127),Z7118,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3561,Z7349,(R u36 Z148 36)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4906 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1809,(R Z5734 u112 112),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z6619 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z379 u40 40),Z3827,(R (R Z7564 u88 88) u116 116),(R Z379 u40 40)⟩,⟨Z1190,(R Z5039 u76 76),Z1190,Z1190⟩,⟨Z2084,Z6008,Z2084,Z2084⟩,⟨Z2961,(R Z6804 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z647 79),(R Z4174 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1382,Z5191,Z1382,Z1382⟩,⟨(R Z2237 u108 108),Z6168,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),Z6973,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4747 u76 76) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1506,(R Z5490 u112 112),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6366 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3596,Z7423,(R u1 Z201 1)⟩,⟨Z1075,(R Z4929 u76 76),Z1075,Z1075⟩,⟨Z1871,(R Z5833 u112 112),Z1871,Z1871⟩,⟨(R u102 Z2782 102),Z6711,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7642,(R u65 Z441 65)⟩,⟨Z1259,(R Z5056 u76 76),Z1259,Z1259⟩,⟨Z2131,(R Z6048 u88 88),Z2131,Z2131⟩,⟨Z3008,Z6855,Z3008,Z3008⟩⟩,⟨⟨Z695,(R Z4418 u90 90),Z695,Z695⟩,⟨Z1404,Z5240,Z1404,Z1404⟩,⟨(R u44 Z2255 44),(R Z6200 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3208,(R Z7038 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4780 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1530,(R Z5525 u90 90),Z1530,Z1530⟩,⟨(R u113 Z2525 113),Z6420,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R (R Z7207 u82 82) u88 88),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R (R Z7214 u82 82) u88 88),(R u1 Z15 1)⟩,⟨Z922,Z4800,Z922,Z922⟩,⟨(R Z1549 u90 90),(R (R Z5538 u90 90) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2530 113),Z6454,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,Z7442,(R u65 Z227 65)⟩,⟨(R u22 Z1081 22),(R Z4934 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1894 u38 38),Z5840,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),Z6716,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,Z7688,(R u65 Z452 65)⟩,⟨(R Z1282 u90 90),Z5067,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2137 44),Z6060,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3016 u90 90),(R Z6884 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z704,Z4470,Z704,Z704⟩,⟨Z1409,Z5261,Z1409,Z1409⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6212 u82 82),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3218,(R Z7043 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R (R Z7245 u82 82) u116 116),(R u1 Z38 1)⟩,⟨Z966,Z4842,Z966,Z966⟩,⟨Z1629,(R (R Z5582 u90 90) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6536,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3688,(R Z7502 u88 88),(R u102 Z291 102)⟩,⟨(R u22 Z1097 22),(R (R Z4968 u76 76) u90 90),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5859 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6751 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4044,Z7758,(R (R Z511 u76 76) u90 90)⟩,⟨Z1300,(R Z5112 u90 90),Z1300,Z1300⟩,⟨Z2153,Z6098,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z6915 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4652,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨Z2348,Z6286,Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z7089 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3527,(R (R Z7290 u82 82) u116 116),(R u1 Z104 1)⟩,⟨Z984,Z4891,Z984,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5680,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6568,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,(R Z7530 u88 88),(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),(R Z5005 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u104 Z2009 104),(R Z5964 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),Z6783,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4114 u76 76),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1363,(R Z5174 u112 112),Z1363,Z1363⟩,⟨Z2187,Z6136,Z2187,Z2187⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6949 u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4733 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1494,Z5436,Z1494,Z1494⟩,⟨Z2380,Z6347,Z2380,Z2380⟩,⟨(R u127 Z3259 127),Z7136,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3572,(R Z7395 u116 116),(R u36 Z161 36)⟩,⟨(R u22 Z1025 22),(R Z4915 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1817,Z5746,Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6628,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3832,Z7584,(R u104 Z394 104)⟩,⟨(R u22 Z1195 22),(R Z5045 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2105,Z6024,Z2105,Z2105⟩,⟨Z2981,Z6818,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z659 79),(R Z4238 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1393,Z5219,Z1393,Z1393⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z6178 u82 82) u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3175,(R Z6989 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z766 15),Z4753,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u22 Z1511 22),(R Z5503 u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6394 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7191 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7218 u82 82),(R u65 Z21 65)⟩,⟨Z939,Z4810,Z939,Z939⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5559 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z6495,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,Z7451,(R u65 Z239 65)⟩,⟨(R u22 Z1085 22),(R Z4953 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u102 Z1901 102),Z5846,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),Z6722,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z472,Z3885,Z7696,Z472⟩,⟨Z1287,Z5071,Z1287,Z1287⟩,⟨Z2141,Z6068,Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z6899,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z711,(R Z4498 u112 112),Z711,Z711⟩,⟨Z1413,Z5266,Z1413,Z1413⟩,⟨Z2300,(R (R Z6222 u82 82) u116 116),Z2300,Z2300⟩,⟨Z3222,(R (R Z7050 u82 82) u116 116),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R Z7251 u82 82),(R u1 Z43 1)⟩,⟨Z971,(R Z4855 u112 112),Z971,Z971⟩,⟨Z1645,Z5601,Z1645,Z1645⟩,⟨(R u49 Z2551 49),Z6546,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R Z7510 u88 88),(R u15 Z308 15)⟩,⟨Z1130,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1130,Z1130⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5865 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2872,(R Z6755 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z525 15),(R Z4062 u76 76),(R Z7795 u116 116),(R u15 Z525 15)⟩,⟨Z1304,Z5127,Z1304,Z1304⟩,⟨Z2168,(R Z6103 u82 82),Z2168,Z2168⟩,⟨(R u44 Z3085 44),Z6930,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z732 15),Z4669,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1469,Z5306,Z1469,Z1469⟩,⟨Z2354,Z6302,Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R Z7094 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R Z7308 u88 88),(R u65 Z118 65)⟩,⟨Z988,(R Z4898 u112 112),Z988,Z988⟩,⟨(R Z1737 u38 38),(R Z5694 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2664 36),(R Z6590 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z356,Z3771,(R Z7544 u88 88),Z356⟩,⟨(R u22 Z1183 22),(R Z5010 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2029,(R Z5975 u88 88),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6793 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z620 15),Z4122,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1369,(R Z5179 u112 112),Z1369,Z1369⟩,⟨(R u44 Z2193 44),Z6154,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3127 63),(R Z6955 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4738 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1499,Z5457,Z1499,Z1499⟩,⟨Z2384,(R Z6354 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z7170 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3578,(R Z7401 u88 88),(R Z188 u76 76)⟩,⟨Z1064,(R Z4919 u76 76),Z1064,Z1064⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5817,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2744 113),Z6672,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R Z7602 u116 116),(R u1 Z415 1)⟩,⟨Z1199,(R Z5049 u76 76),Z1199,Z1199⟩,⟨Z2112,(R Z6034 u82 82),Z2112,Z2112⟩,⟨Z2990,Z6827,Z2990,Z2990⟩⟩,⟨⟨Z688,Z4362,Z688,Z688⟩,⟨Z1397,(R Z5224 u90 90),Z1397,Z1397⟩,⟨(R u44 Z2248 44),(R Z6190 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3194,Z6999,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z787 79),Z4765,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u22 Z1515 22),(R Z5510 u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2509 49),(R Z6399 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R Z7200 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R Z7228 u82 82),(R u65 Z26 65)⟩,⟨Z950,(R Z4815 u90 90),Z950,Z950⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5568 u90 90) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z6512,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3641,(R Z7489 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1089 22),(R Z4959 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1923,Z5850,Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z6731 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z483,Z3978,Z7721,Z483⟩,⟨Z1292,Z5099,Z1292,Z1292⟩,⟨Z2145,Z6079,Z2145,Z2145⟩,⟨(R u127 Z3045 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z717,Z4522,Z717,Z717⟩,⟨Z1429,Z5292,Z1429,Z1429⟩,⟨Z2304,(R Z6228 u82 82),Z2304,Z2304⟩,⟨Z3226,Z7057,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R Z7256 u82 82),(R u65 Z63 65)⟩,⟨Z975,(R Z4879 u112 112),Z975,Z975⟩,⟨Z1655,(R Z5628 u112 112),Z1655,Z1655⟩,⟨(R (R Z2593 u82 82) u116 116),Z6555,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3746,(R (R Z7519 u88 88) u116 116),(R u15 Z320 15)⟩,⟨Z1151,(R Z4980 u76 76),Z1151,Z1151⟩,⟨(R u102 Z1970 102),Z5902,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2883 u40 40),(R Z6763 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4095 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1308,Z5141,Z1308,Z1308⟩,⟨Z2172,(R Z6115 u88 88),Z2172,Z2172⟩,⟨Z3093,Z6936,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z739 15),Z4706,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1479,Z5310,Z1479,Z1479⟩,⟨Z2361,Z6312,Z2361,Z2361⟩,⟨(R u127 Z3251 127),(R Z7104 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R Z7319 u88 88),(R u65 Z129 65)⟩,⟨Z996,Z4902,Z996,Z996⟩,⟨Z1783,(R Z5728 u112 112),Z1783,Z1783⟩,⟨(R u49 Z2706 49),Z6608,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z376 u40 40),Z3814,(R (R Z7561 u88 88) u116 116),(R Z376 u40 40)⟩,⟨Z1187,(R Z5036 u76 76),Z1187,Z1187⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5992,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6797 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4146,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1376,(R Z5188 u112 112),Z1376,Z1376⟩,⟨Z2231,Z6163,Z2231,Z2231⟩,⟨(R u127 Z3152 127),Z6969,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4744 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1503,Z5463,Z1503,Z1503⟩,⟨(R u102 Z2394 102),(R Z6362 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3268 63),(R Z7176 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3593,(R Z7409 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1071 u86 86),(R Z4924 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5824 u112 112),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u22 Z2768 22),(R Z6704 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,Z7634,(R u65 Z434 65)⟩,⟨Z1207,(R (R Z5053 u76 76) u112 112),Z1207,Z1207⟩,⟨Z2121,Z6042,Z2121,Z2121⟩,⟨Z3002,Z6837,Z3002,Z3002⟩⟩,⟨⟨Z692,(R Z4402 u90 90),Z692,Z692⟩,⟨Z1401,(R Z5232 u90 90),Z1401,Z1401⟩,⟨(R u44 Z2252 44),(R Z6196 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3201,(R Z7034 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4773,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1519,(R Z5518 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z6410,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3321,(R (R Z7204 u82 82) u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3452,(R Z7237 u82 82),(R u65 Z34 65)⟩,⟨Z961,Z4827,Z961,Z961⟩,⟨Z1606,(R (R Z5577 u90 90) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z6528,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3666,(R (R Z7498 u88 88) u116 116),(R u102 Z282 102)⟩,⟨(R u22 Z1093 22),(R Z4963 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5855,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2846 127),Z6747,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4006,(R Z7730 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1296,(R Z5104 u90 90),Z1296,Z1296⟩,⟨(R u44 Z2149 44),(R Z6092 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3056 127),(R Z6907 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z721,Z4550,Z721,Z721⟩,⟨(R (R Z1443 u76 76) u90 90),Z5296,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2343,(R Z6238 u88 88),Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R Z7083 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R Z7279 u82 82),(R u65 Z70 65)⟩,⟨Z980,Z4886,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5648 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6563,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3759,(R Z7525 u88 88),(R u79 Z335 79)⟩,⟨Z1167,(R Z4989 u76 76),Z1167,Z1167⟩,⟨(R Z2001 u40 40),Z5958,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2899 104),(R Z6776 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4106 u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1343,Z5165,Z1343,Z1343⟩,⟨(R Z2183 u108 108),Z6127,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3119 u116 116),Z6945,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4718 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1483,(R Z5424 u90 90),Z1483,Z1483⟩,⟨(R Z2370 u38 38),(R Z6338 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3255 127),Z7126,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3563,Z7351,(R u36 Z156 36)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z4907 u76 76) u90 90),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z1812 u100 100),Z5735,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2724,Z6622,Z2724,Z2724⟩⟩,⟨⟨(R u104 Z383 104),Z3828,(R (R Z7565 u88 88) u116 116),(R u104 Z383 104)⟩,⟨Z1191,(R Z5040 u76 76),Z1191,Z1191⟩,⟨Z2095,Z6016,Z2095,Z2095⟩,⟨Z2965,(R Z6805 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z648 79),Z4178,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1388,(R Z5208 u90 90),Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R Z6170 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6979 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4748 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1507,Z5491,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6368 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7186 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3613,(R Z7431 u116 116),(R u1 Z213 1)⟩,⟨(R u22 Z1077 22),(R Z4930 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1885,(R Z5834 u112 112),Z1885,Z1885⟩,⟨(R u102 Z2787 102),Z6712,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,Z7643,(R u65 Z446 65)⟩,⟨Z1260,Z5058,Z1260,Z1260⟩,⟨Z2133,Z6050,Z2133,Z2133⟩,⟨Z3012,(R Z6878 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z696,Z4422,Z696,Z696⟩,⟨Z1405,(R Z5243 u112 112),Z1405,Z1405⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6202 u82 82),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3210,(R (R Z7039 u82 82) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4781,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1536,(R (R Z5528 u90 90) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6436,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R (R Z7209 u82 82) u88 88),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31691 ok31691)
