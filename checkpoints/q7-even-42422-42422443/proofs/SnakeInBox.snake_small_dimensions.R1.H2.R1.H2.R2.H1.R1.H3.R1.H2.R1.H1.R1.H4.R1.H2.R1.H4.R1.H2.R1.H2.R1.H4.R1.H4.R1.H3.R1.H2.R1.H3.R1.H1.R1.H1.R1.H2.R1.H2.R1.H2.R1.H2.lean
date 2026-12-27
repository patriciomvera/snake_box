import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s26927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 105565330604086) (lf 1400995) (lf 1400995)) (node (lf 62127843385361) (lf 1004423672310235144) (lf 62127843385361) (lf 62127843385361)) (node (lf 13872528070710259515496) (lf 1098979475154960440) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5033517067) (lf 9664364560) (lf 5033517067) (lf 5033517067)) (node (lf 100617462112403) (lf 123157382332460) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810525) (lf 129755191214188) (lf 1810525) (lf 1810525)) (lf 2056439)) (node (node (lf 14161191059) (lf 5637505048) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297269) (lf 900819986669961270) (lf 136901614297269) (lf 136901614297269)) (node (lf 6912794663) (lf 1099008066416705644) (lf 6912794663) (lf 6912794663)) (lf 3440925)) (node (node (lf 10477894764999764770828) (lf 7379508363183486566428) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98530627489893313900199942) (lf 1135030264822464584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 9002920912068589207564) (lf 1974385) (lf 1974385)) (lf 3342673))) (node (node (node (lf 1335435) (lf 123156242333724) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 138550948364346) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133605092909203) (lf 76972189941772) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255266907) (lf 129753378816080) (lf 8255266907) (lf 8255266907))) (node (node (lf 9887580933094851559428) (lf 1008911879311458320) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 1135017065582231596) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980386013) (lf 1004413779926663224) (lf 16980386013) (lf 16980386013)) (lf 17249050873)) (node (node (lf 83417800140907063963435012) (lf 123157785034776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 1008916280176607290) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860044872) (lf 990882087102545928) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3326251)) (node (node (lf 14832345237) (lf 9298059818845317169180) (lf 14832345237) (lf 14832345237)) (node (lf 57729796874311) (lf 1080987069696573518) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443662547) (lf 1098968478964940820) (lf 16443662547) (lf 16443662547)) (lf 3391835))) (node (node (node (lf 1351813) (lf 1835075) (lf 1351813) (lf 1351813)) (node (lf 8633913991695749628042) (lf 136352864600136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672278) (lf 1004403881905946644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619420) (lf 8117396148228301717546) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731956875) (lf 1008923973939544080) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 8043744282121173909550) (lf 134702322458773) (lf 134702322458773)) (node (lf 843877) (lf 122609103142986) (lf 843877) (lf 843877)) (lf 3260675)) (node (node (lf 14429642899) (lf 123159127375896) (lf 14429642899) (lf 14429642899)) (node (lf 138551351525532) (lf 8043708263219759530048) (lf 138551351525532) (lf 138551351525532)) (node (lf 1941613) (lf 1062924286098538504) (lf 1941613) (lf 1941613)) (lf 3359035)) (node (node (lf 1319063) (lf 1135030261869674524) (lf 1319063) (lf 1319063)) (node (lf 15772278987) (lf 9298140915524447191126) (lf 15772278987) (lf 15772278987)) (node (lf 112434676557187077582389332) (lf 765703207124287526) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3211625))) (node (node (node (lf 13745036271623) (lf 136354475565176) (lf 13745036271623) (lf 13745036271623)) (node (lf 12953444497) (lf 131955757547606) (lf 12953444497) (lf 12953444497)) (node (lf 136354475983048) (lf 122606956347434) (lf 136354475983048) (lf 136354475983048)) (node (lf 16980549853) (lf 945864780378947654) (lf 16980549853) (lf 16980549853))) (node (node (lf 10035389081661512728584) (lf 12080021528) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651826838) (lf 7896134304032744914996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 129749620613200) (lf 1925283) (lf 1925283)) (lf 3375377)) (node (node (lf 6107144219) (lf 100066027552796) (lf 6107144219) (lf 6107144219)) (node (lf 1581241) (lf 7896134315027861192776) (lf 1581241) (lf 1581241)) (node (lf 1135039063399416036) (lf 891802895568650252) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293511)) (node (node (lf 4362346525) (lf 11677630510) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 630578720997998600) (lf 1695823) (lf 1695823)) (node (lf 1135043461982748852) (lf 828760198977355826) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3506545)))) (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 125355399856260) (lf 15033876534) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513271052884099088) (lf 1099000913752653832) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 136905775554745) (lf 108862657855558) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 102260219002924) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718556701) (lf 134155385208948) (lf 68725718556701) (lf 68725718556701)) (lf 2023663)) (node (node (lf 14161240211) (lf 138546786959384) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780468) (lf 7896134305132256542774) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577781927) (lf 738671711876186120) (lf 16577781927) (lf 16577781927)) (lf 3359007)) (node (node (lf 10478164980977407000588) (lf 7379562406379015110684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127007486189767) (lf 1080977167783460942) (lf 127007486189767) (lf 127007486189767)) (node (lf 13577380161132323242088) (lf 9002956940865608237068) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277139))) (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (node (lf 133055269986450) (lf 990868890211549196) (lf 133055269986450) (lf 133055269986450)) (node (lf 16980599003) (lf 1062964971787092050) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731940491) (lf 9150485859658302554128) (lf 9731940491) (lf 9731940491)) (node (lf 12148170917) (lf 15033073708) (lf 12148170917) (lf 12148170917)) (node (lf 1135030266232520860) (lf 122607895380024) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249018097)) (node (node (lf 99516339626117) (lf 123158187737112) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953542837) (lf 1008926175781404730) (lf 12953542837) (lf 12953542837)) (node (lf 7315742763) (lf 7305739390291907379208) (lf 7315742763) (lf 7315742763)) (lf 3506479)) (node (node (lf 270359) (lf 9150512887853136592924) (lf 270359) (lf 270359)) (node (lf 1477237857281687560) (lf 981902372551442516) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16846315731) (lf 7748461254658811691028) (lf 16846315731) (lf 16846315731)) (lf 3244381))) (node (node (node (lf 4765048839) (lf 123157383241780) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 119860592590926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134423) (lf 1004413777510744084) (lf 14430134423) (lf 14430134423)) (node (lf 139105067245805) (lf 9002902921859335503928) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11745222795) (lf 9150566924451595370512) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 7084369478396991160372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876647) (lf 1004423676739420234) (lf 876647) (lf 876647)) (lf 3326211)) (node (node (lf 963870385950048390) (lf 119852807913496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 9298086860234290741312) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 9003001974662858768392) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3350935)) (node (node (lf 1269911) (lf 12885426220) (lf 1269911) (lf 1269911)) (node (lf 129206509461643) (lf 1080987070501879898) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104933028083) (lf 91270471614502) (lf 139104933028083) (lf 139104933028083)) (lf 3342697))) (node (node (node (lf 9740205143286557491204) (lf 123154966183952) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12886327440) (lf 131956025983066) (lf 12886327440) (lf 12886327440)) (node (lf 104576584825608357357961242) (lf 122608835395654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 120953259130960) (lf 1056863) (lf 1056863))) (node (node (lf 10805715085) (lf 13422362648) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 1080962874132299828) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315726437) (lf 115455701016658) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 10537361547) (lf 10469670940) (lf 10537361547) (lf 10537361547)) (node (lf 17248559289) (lf 9150512912042392404040) (lf 17248559289) (lf 17248559289)) (node (lf 7449960527) (lf 990882087370981388) (lf 7449960527) (lf 7449960527)) (lf 3195211)) (node (node (lf 10805813393) (lf 138550143057966) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929465358) (lf 90169081061384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130803) (lf 945853789289201714) (lf 16712130803) (lf 16712130803)) (lf 3277173)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 30239724199943) (lf 105565599039546) (lf 30239724199943) (lf 30239724199943)) (node (lf 63228026216531) (lf 122606553497612) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114361) (lf 945866983428735050) (lf 16712114361) (lf 16712114361))) (node (node (lf 13624500363) (lf 123154966347792) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 963875879145439276) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12839492372788973043740) (lf 122606955855914) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1958079)) (node (node (lf 46730922074131) (lf 123157382332440) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751532957909018) (lf 8855401025763917086774) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66527500755017) (lf 747687707224096776) (lf 66527500755017) (lf 66527500755017)) (lf 3490079)) (node (node (lf 121506572230805) (lf 8043645193033766928412) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 1008923978100293710) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248952557) (lf 828752501322219540) (lf 17248952557) (lf 17248952557)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 13825761358) (lf 10000343173) (lf 10000343173)) (node (lf 32438747488267) (lf 136352327729216) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995624981) (lf 1062926485121916940) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 1098999266364260444) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537279629) (lf 1008919575892967440) (lf 10537279629) (lf 10537279629)) (node (lf 134702322573461) (lf 123159664312364) (lf 134702322573461) (lf 134702322573461)) (node (lf 778319) (lf 1004418178912763974) (lf 778319) (lf 778319)) (lf 17248952513)) (node (node (lf 98966046916740) (lf 963880277192015896) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980074677) (lf 7896107289032050409536) (lf 16980074677) (lf 16980074677)) (node (lf 15906726091) (lf 8707691939896383438856) (lf 15906726091) (lf 15906726091)) (lf 3309875)) (node (node (lf 221199) (lf 1080949679992766492) (lf 221199) (lf 221199)) (node (lf 1646729) (lf 1117012562409111636) (lf 1646729) (lf 1646729)) (node (lf 2007157) (lf 8707754996888236507156) (lf 2007157) (lf 2007157)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 1080977167783411747) (lf 13355786375) (lf 13355786375)) (node (lf 16040452267) (lf 14362001492) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 1004423673115541524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 101162049732664) (lf 16980599005) (lf 16980599005))) (node (node (lf 13892968591) (lf 1135030261064368144) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 7600923348458071916596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 1062972121162809418) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 31338296188937) (lf 1080981565829988376) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564859) (lf 8043744292016778559552) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314358828) (lf 6789068428839538032652) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3473729)) (node (node (lf 1237135) (lf 14362001452) (lf 1237135) (lf 1237135)) (node (lf 1663117) (lf 1117024664016584816) (lf 1663117) (lf 1663117)) (node (lf 139104933028021) (lf 891806195714146346) (lf 139104933028021) (lf 139104933028021)) (lf 3260781))) (node (node (node (lf 900799099506311300) (lf 1008892088101863440) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281660560) (lf 16644833400) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407855819) (lf 11006632016) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 1099008059235991656) (lf 974959) (lf 974959))) (node (node (lf 1543675923) (lf 14630469656) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 1080987067951743028) (lf 66524279136281) (lf 66524279136281)) (node (lf 1941733) (lf 1099000918718709842) (lf 1941733) (lf 1941733)) (lf 3375385)) (node (node (lf 14698111123) (lf 131951865233436) (lf 14698111123) (lf 14698111123)) (node (lf 1876169) (lf 123158724771912) (lf 1876169) (lf 1876169)) (node (lf 16175194319) (lf 8707610877302113878028) (lf 16175194319) (lf 16175194319)) (lf 3342667)) (node (node (lf 15100813457) (lf 113261777895476) (lf 15100813457) (lf 15100813457)) (node (lf 131405532684431) (lf 891787499385962504) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 1098976176620077106) (lf 16577880279) (lf 16577880279)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 123156242235408) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 119859250413626) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 891789698409218060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615731) (lf 1098989370759610442) (lf 8389615731) (lf 8389615731))) (node (node (lf 24740152582155) (lf 1008905282241593360) (lf 24740152582155) (lf 24740152582155)) (node (lf 1482805) (lf 109956800512044) (lf 1482805) (lf 1482805)) (node (lf 123709890977949) (lf 97863514972210) (lf 123709890977949) (lf 123709890977949)) (lf 8658067521)) (node (node (lf 29138736029701) (lf 927841584031383576) (lf 29138736029701) (lf 29138736029701)) (node (lf 16845856947) (lf 1117015865104990262) (lf 16845856947) (lf 16845856947)) (node (lf 108807751488355205487820872) (lf 891802895300214792) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309863)) (node (node (lf 121506840682645) (lf 900805693018800156) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177416278150) (lf 1008926177123582030) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7852679219) (lf 945846091634065428) (lf 7852679219) (lf 7852679219)) (lf 3473751))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (node (lf 837765199679471754) (lf 117661166649416) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308438262509879316) (lf 122606553563156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 8117396146029278461990) (lf 2072701) (lf 2072701))) (node (node (lf 1140973579) (lf 1080943082922999824) (lf 1140973579) (lf 1140973579)) (node (lf 101716973625493) (lf 136354475212844) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827023) (lf 122608834904134) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 3691192343) (lf 1117002666804314136) (lf 3691192343) (lf 3691192343)) (node (lf 16980123805) (lf 9150485886046581620800) (lf 16980123805) (lf 16980123805)) (node (lf 16846250187) (lf 8707754990291166740488) (lf 16846250187) (lf 16846250187)) (lf 3473719)) (node (node (lf 778263) (lf 1008926173768138780) (lf 778263) (lf 778263)) (node (lf 12175328513094792527882) (lf 1117024657037197396) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867061) (lf 1098959680724140052) (lf 68727597867061) (lf 68727597867061)) (lf 3260771))) (node (node (node (lf 13355901063) (lf 1080983764853276739) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 16643981396) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950537) (lf 1062972117538930708) (lf 16711950537) (lf 16711950537)) (node (lf 17249050861) (lf 1098979471933636664) (lf 17249050861) (lf 17249050861))) (node (node (lf 18143082815497) (lf 927827290380009496) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968320663) (lf 8043681235024925491252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925351) (lf 120952655151184) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 10330428900450345598984) (lf 136354475212824) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1441187619047669792) (lf 1080987068757049408) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 139104396091621) (lf 747687707492532236) (lf 139104396091621) (lf 139104396091621)) (lf 3162439)) (node (node (lf 8191210140627507527822) (lf 16643981356) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1941725) (lf 105014769737770) (lf 1941725) (lf 1941725)) (node (lf 9298276040563618513076) (lf 990885387516477482) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3375473))) (node (node (node (lf 109960827576452) (lf 102264245534736) (lf 109960827576452) (lf 109960827576452)) (node (lf 92487031301390908245950482) (lf 138555109113976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191345281055680184474) (lf 120957285687388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105591)) (node (node (lf 5570453523) (lf 16912449560) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023577) (lf 8043645207327418089526) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876133) (lf 1062972122370768988) (lf 1876133) (lf 1876133)) (lf 3490073)) (node (node (lf 8043618171440365453450) (lf 900805692213264412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 9150566955237920948296) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 828739304229896204) (lf 16040911055) (lf 16040911055)) (lf 3178833)) (node (node (lf 352291) (lf 15033860148) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 122604673957896) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 945857087824085048) (lf 16577650871) (lf 16577650871)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 109963377180726) (lf 1466531) (lf 1466531)) (node (lf 1513271052884099144) (lf 122604674154504) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 13872528070710259515448) (lf 909835987386449990) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9597722763) (lf 117657408552976) (lf 9597722763) (lf 9597722763)) (node (lf 133602945179827) (lf 1080962874132037676) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725718605909) (lf 129753378816095) (lf 68725718605909) (lf 68725718605909)) (lf 2056431)) (node (node (lf 12013723795) (lf 117653515894808) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 7896107283534492270646) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911047) (lf 738667313829609480) (lf 16040911047) (lf 16040911047)) (lf 3473693)) (node (node (lf 85837127537679366701088780) (lf 1008905283046899740) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217785703672605851654) (lf 963883575726997582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856946281) (lf 76972793921548) (lf 62129856946281) (lf 62129856946281)) (lf 3162451))) (node (node (node (lf 1335443) (lf 1335340) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 109964048269376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605361344659) (lf 122604942393356) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255135803) (lf 134151425392720) (lf 8255135803) (lf 8255135803))) (node (node (lf 9887652990688889487364) (lf 900799095949033488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11363716797751741530132) (lf 113255335444524) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101304989) (lf 122607895183416) (lf 15101304989) (lf 15101304989)) (lf 17249050865)) (node (node (lf 83418980840614172431630340) (lf 900825483422728216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001260109995) (lf 123157785247802) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196226605860028488) (lf 90169081135112) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457325)) (node (node (lf 14832345229) (lf 927827290783072284) (lf 14832345229) (lf 14832345229)) (node (lf 44535120453641) (lf 1117015866715603022) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443662515) (lf 6789167512429386874900) (lf 16443662515) (lf 16443662515)) (lf 3490139))) (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 138551887888456) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248573974) (lf 891794096455729172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227553884) (lf 891813886658396216) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9731956871) (lf 8855401004873196158992) (lf 9731956871) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 1008923975952810030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 876645) (lf 945866978798223434) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 12282159239) (lf 1080977167783411736) (lf 12282159239) (lf 12282159239)) (node (lf 138550948823196) (lf 1008919579114192960) (lf 138550948823196) (lf 138550948823196)) (node (lf 68727060930667) (lf 8117513223126915891208) (lf 68727060930667) (lf 68727060930667)) (lf 3391803)) (node (node (lf 1319055) (lf 11677319212) (lf 1319055) (lf 1319055)) (node (lf 13893197963) (lf 1117015867252473942) (lf 13893197963) (lf 13893197963)) (node (lf 112434676557187077582389300) (lf 828753601907589158) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3228009))) (node (node (node (lf 40133315338247) (lf 138553498820732) (lf 40133315338247) (lf 40133315338247)) (node (lf 16174817455) (lf 136353804124246) (lf 16174817455) (lf 16174817455)) (node (lf 16644833480) (lf 122607493218354) (lf 16644833480) (lf 16644833480)) (node (lf 16980484317) (lf 1062958370959196230) (lf 16980484317) (lf 16980484317))) (node (node (lf 9731956877) (lf 12214255640) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 1008919578308886580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 129757338239056) (lf 1990819) (lf 1990819)) (lf 3457297)) (node (node (lf 3959644171) (lf 102265050841116) (lf 3959644171) (lf 3959644171)) (node (lf 1581217) (lf 8043708267617806041160) (lf 1581217) (lf 1581217)) (node (lf 1957999) (lf 909817294078165004) (lf 1957999) (lf 1957999)) (lf 3342663)) (node (node (lf 2214797329) (lf 15033810990) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139655) (lf 1004379691844468744) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147479) (lf 891810593760657458) (lf 8121147479) (lf 8121147479)) (lf 3539313)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 1026919682161262724) (lf 131953610063926) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1513271052884049936) (lf 666609717040283660) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16712130745) (lf 1062958374717325382) (lf 16712130745) (lf 16712130745))) (node (node (lf 13624270987) (lf 136349106503696) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 123157785034796) (lf 133603213631667) (lf 133603213631667)) (node (lf 1567320846287716436) (lf 1062940778773078054) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2023647)) (node (node (lf 14161436819) (lf 123156979630104) (lf 14161436819) (lf 14161436819)) (node (lf 136352328261814) (lf 1008919578443104310) (lf 136352328261814) (lf 136352328261814)) (node (lf 15503777959) (lf 6272559592575707807752) (lf 15503777959) (lf 15503777959)) (lf 3408159)) (node (node (lf 10478164982626875768844) (lf 7600923335263932383260) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 113812943986823) (lf 1117005965339295822) (lf 113812943986823) (lf 113812943986823)) (node (lf 13577380161132323242064) (lf 9003001976861882023948) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342675))) (node (node (node (lf 1409359877) (lf 12483584058) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 119859653066816) (lf 32438747504683) (lf 32438747504683)) (node (lf 133055538421906) (lf 1004423672578670604) (lf 133055538421906) (lf 133055538421906)) (node (lf 16980598971) (lf 1098993768806121554) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537246859) (lf 927820693713305616) (lf 10537246859) (lf 10537246859)) (node (lf 12148170901) (lf 131948912214060) (lf 12148170901) (lf 12148170901)) (node (lf 1826911) (lf 1062972119954849848) (lf 1826911) (lf 1826911)) (lf 17249018081)) (node (node (lf 810733704834072708) (lf 1116998268757737496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953542813) (lf 9150566947541339553850) (lf 12953542813) (lf 12953542813)) (node (lf 7181262891) (lf 828737103596027912) (lf 7181262891) (lf 7181262891)) (lf 3162419)) (node (node (lf 270351) (lf 963856087936303132) (lf 270351) (lf 270351)) (node (lf 1646791) (lf 123159664312404) (lf 1646791) (lf 1646791)) (node (lf 16846315699) (lf 8117396136133673811988) (lf 16846315699) (lf 16846315699)) (lf 3277149))) (node (node (node (lf 9597689991) (lf 123158725419080) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 15034073166) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16577650887) (lf 81370236452884) (lf 16577650887) (lf 16577650887)) (node (lf 139105067245789) (lf 8117477220718175928376) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13892706443) (lf 9298140877041540218896) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 8043600170231632674868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 111057654505546) (lf 942183) (lf 942183)) (lf 3350935)) (node (node (lf 31337759301653) (lf 15033073688) (lf 31337759301653) (lf 31337759301653)) (node (lf 516151) (lf 981890277923520576) (lf 516151) (lf 516151)) (node (lf 13429734148749317144620) (lf 1062924286098735112) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375425)) (node (node (lf 1269903) (lf 13422362668) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212746) (lf 1117015867520909402) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136905641320629) (lf 1062940782531280934) (lf 136905641320629) (lf 136905641320629)) (lf 3178861))) (node (node (node (lf 9740205143287027277830) (lf 85771570872336) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16107700398) (lf 136354072559706) (lf 16107700398) (lf 16107700398)) (node (lf 104576584825608357357895706) (lf 111061681037386) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 1098999263142838352) (lf 1007735) (lf 1007735))) (node (node (lf 10805715081) (lf 13825064984) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 8043744285419708792884) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 122609640210514) (lf 7852597349) (lf 7852597349)) (lf 3195157)) (node (node (lf 12550643867) (lf 117658213859356) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 9298086864632337252424) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 90169349570572) (lf 7449731119) (lf 7449731119)) (lf 3244363)) (node (node (lf 12953329821) (lf 100067638165556) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929432590) (lf 122606553464840) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130791) (lf 990889785562988594) (lf 16712130791) (lf 16712130791)) (lf 3309941)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 109963645616186) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026183699) (lf 747674510333100044) (lf 63228026183699) (lf 63228026183699)) (node (lf 17249018041) (lf 990902979702521930) (lf 17249018041) (lf 17249018041))) (node (node (lf 7453250302387237781643) (lf 1116971880478507024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 123158187737132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1567320846287667228) (lf 1062942977796333610) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 9445859000902036996286)) (node (node (lf 46731190509587) (lf 1116991671687872536) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957843482) (lf 1008926175512969270) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66528037642341) (lf 765702105733611528) (lf 66528037642341) (lf 66528037642341)) (lf 3162407)) (node (node (lf 10537361549) (lf 1008911880116764700) (lf 10537361549) (lf 10537361549)) (node (lf 118211393151111) (lf 8855401038958056620110) (lf 118211393151111) (lf 118211393151111)) (node (lf 140753663541484) (lf 891802896105521172) (lf 140753663541484) (lf 140753663541484)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 688163) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 138551351017536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 1062972117002059788) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 129753378816104) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537246853) (lf 8855364976076177129488) (lf 10537246853) (lf 10537246853)) (node (lf 12416622757) (lf 123159932780588) (lf 12416622757) (lf 12416622757)) (node (lf 1843423) (lf 990900776048754758) (lf 1843423) (lf 1843423)) (lf 17248821441)) (node (node (lf 810733704834072708) (lf 981894675969933336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980074653) (lf 8043681241621995257920) (lf 16980074653) (lf 16980074653)) (node (lf 15906726059) (lf 9002839845076273135624) (lf 15906726059) (lf 15906726059)) (lf 3326259)) (node (node (lf 516123) (lf 1134992876326518812) (lf 516123) (lf 516123)) (node (lf 1663051) (lf 131956428636244) (lf 1663051) (lf 1663051)) (node (lf 68727597867123) (lf 8117477200926966628372) (lf 68727597867123) (lf 68727597867123)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 15033720916) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 14630469716) (lf 11745419407) (lf 11745419407)) (node (lf 15101255881) (lf 81370840555540) (lf 15101255881) (lf 15101255881)) (node (lf 141304224719085) (lf 1098979471933440056) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7600842263877932630150) (lf 10469212184) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 1008911881727377460) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 1099000918181838922) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 10330320810210796666888) (lf 123159932780568) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564855) (lf 1008923977160769600) (lf 1564855) (lf 1564855)) (node (lf 139104396091627) (lf 666609716033650700) (lf 139104396091627) (lf 139104396091627)) (lf 3506497)) (node (node (lf 1826967) (lf 14630469676) (lf 1826967) (lf 1826967)) (node (lf 15906611403) (lf 1135039062526099568) (lf 15906611403) (lf 15906611403)) (node (lf 136905641205941) (lf 909820594223661098) (lf 136905641205941) (lf 136905641205941)) (lf 3309933))) (node (node (node (lf 900799099506311300) (lf 9297861653864642740240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107700368) (lf 16913268860) (lf 16107700368) (lf 16107700368)) (node (lf 120410684874907) (lf 14966620240) (lf 120410684874907) (lf 120410684874907)) (lf 974943)) (node (node (lf 1812111379) (lf 1835032) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 1135030263480287284) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906676901) (lf 120953259155548) (lf 15906676901) (lf 15906676901)) (lf 3408153)) (node (node (lf 12550627467) (lf 136349911810076) (lf 12550627467) (lf 12550627467)) (node (lf 1646725) (lf 1135017065582329928) (lf 1646725) (lf 1646725)) (node (lf 16175194287) (lf 7305739392490930634764) (lf 16175194287) (lf 16175194287)) (lf 3359055)) (node (node (lf 15101075617) (lf 12080283700) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998051014) (lf 909801897895477256) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880247) (lf 891813892295540792) (lf 16577880247) (lf 16577880247)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 1335320) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 15033909306) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438020456222074355730) (lf 1004411577950584844) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615723) (lf 115459727442000) (lf 8389615723) (lf 8389615723))) (node (node (lf 24740957888523) (lf 8855247882485865283600) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638579221) (lf 981894675969933356) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980353243) (lf 122607492726834) (lf 16980353243) (lf 16980353243)) (lf 8658034801)) (node (node (lf 46730922074117) (lf 981884780365135896) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550758555) (lf 1135030263614505014) (lf 12550758555) (lf 12550758555)) (node (lf 13282196226605860044900) (lf 909817293809729544) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326247)) (node (node (lf 10805813389) (lf 8043681221830785957916) (lf 10805813389) (lf 10805813389)) (node (lf 1035945575462789254) (lf 8855419053356566134862) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7718199347) (lf 990882087907852308) (lf 7718199347) (lf 7718199347)) (lf 3490135))) (node (node (node (lf 1155205) (lf 14631067738) (lf 1155205) (lf 1155205)) (node (lf 1053944579064422562) (lf 119860189937736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1531287651155091476) (lf 1004393986301149204) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 68727329366109) (lf 9002839861568947552294) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3154255887) (lf 1116971880478834704) (lf 3154255887) (lf 3154255887)) (node (lf 12148056213) (lf 138553498501164) (lf 12148056213) (lf 12148056213)) (node (lf 17248821469) (lf 1062958370959122502) (lf 17248821469) (lf 17248821469)) (lf 3195139)) (node (node (lf 5838675991) (lf 1135017065582231576) (lf 5838675991) (lf 5838675991)) (node (lf 16980025501) (lf 9298059838636526469184) (lf 16980025501) (lf 16980025501)) (node (lf 16846250155) (lf 945830694042075144) (lf 16846250155) (lf 16846250155)) (lf 3506487)) (node (node (lf 516111) (lf 9150566931048665137180) (lf 516111) (lf 516111)) (node (lf 12175328519691862294538) (lf 1008926177660452950) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528306044981) (lf 9002956945263654748180) (lf 66528306044981) (lf 66528306044981)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 1117012562409111587) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 16912449620) (lf 131403384971407) (lf 131403384971407)) (node (lf 15034138824) (lf 1099000914557960212) (lf 15034138824) (lf 15034138824)) (node (lf 17249050845) (lf 9003074058645175894072) (lf 17249050845) (lf 17249050845))) (node (node (lf 44531361882121) (lf 123155771523096) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 1008916279773954100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 122610311200848) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 10330428900450345582600) (lf 138553498501144) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1441222253865320504) (lf 1117015865776078912) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16175177957) (lf 765702106002046988) (lf 16175177957) (lf 16175177957)) (lf 3211591)) (node (node (lf 1318945) (lf 16912449580) (lf 1318945) (lf 1318945)) (node (lf 1810573) (lf 105015306608690) (lf 1810573) (lf 1810573)) (node (lf 1135043461982863540) (lf 93469495066666) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3441009))) (node (node (node (lf 1138699) (lf 105562780467216) (lf 1138699) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 900818886352863276) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675162) (lf 122610311790684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105583)) (node (node (lf 10134659219) (lf 98959536521240) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242404404) (lf 1008911881861595190) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1892455) (lf 129749620686943) (lf 1892455) (lf 1892455)) (lf 3522841)) (node (node (lf 1286173) (lf 85767544471580) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 9298140907827865796680) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911023) (lf 9002839847275296391180) (lf 16040911023) (lf 16040911023)) (lf 3211601)) (node (node (lf 417827) (lf 131953475846196) (lf 417827) (lf 417827)) (node (lf 62127843434569) (lf 945830694914506760) (lf 62127843434569) (lf 62127843434569)) (node (lf 9150697582724241866934) (lf 990893084097871928) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 98967120789636) (lf 113261912113206) (lf 98967120789636) (lf 98967120789636)) (node (lf 1513254010252492816) (lf 1062924286098661384) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 13872528070710259417144) (lf 108862657658950) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403029131) (lf 119856431841296) (lf 10403029131) (lf 10403029131)) (node (lf 102816485367955) (lf 864791188308672556) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398294557) (lf 129757338697836) (lf 51133398294557) (lf 51133398294557)) (lf 2056415)) (node (node (lf 14161207443) (lf 119852807585816) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184565) (lf 8043681236124437119030) (lf 136902151184565) (lf 136902151184565)) (node (lf 16040911015) (lf 630578719991365640) (lf 16040911015) (lf 16040911015)) (lf 3490077)) (node (node (lf 10478164982626875818004) (lf 8855247889082935050268) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821732469624815622) (lf 981897974504915022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722695761) (lf 1098955282677628940) (lf 62129722695761) (lf 62129722695761)) (lf 3195219))) (node (node (node (lf 729663413244969092) (lf 11678277678) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1035927981061849222) (lf 113262583201856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133055538446547) (lf 945832893937762316) (lf 133055538446547) (lf 133055538446547)) (node (lf 16980599027) (lf 990907377749033042) (lf 16980599027) (lf 16980599027))) (node (node (lf 9887652997285959254020) (lf 8043681215233716191248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416622771) (lf 123159127375916) (lf 12416622771) (lf 12416622771)) (node (lf 139103322218653) (lf 1004418177973239864) (lf 139103322218653) (lf 139103322218653)) (lf 17249050849)) (node (node (lf 83418980840616371454885892) (lf 927847081589604376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109979) (lf 1135009369000935482) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925227) (lf 1062939681140604936) (lf 1925227) (lf 1925227)) (lf 3359023)) (node (node (lf 8117288054694580748428) (lf 7896134290838605381660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 1135030265225117774) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880275) (lf 7453313349478921994260) (lf 16577880275) (lf 16577880275)) (lf 3539291))) (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (node (lf 1351139264859291660) (lf 13825114190) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14430134471) (lf 1004411578487455764) (lf 14430134471) (lf 14430134471)) (node (lf 14020088513050675347548) (lf 8117459206319666413624) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745239183) (lf 1008926172962832400) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 9150566940944269787182) (lf 1499191) (lf 1499191)) (node (lf 827459) (lf 1004418179181199434) (lf 827459) (lf 827459)) (lf 3293443)) (node (node (lf 14429642887) (lf 1117005965339246616) (lf 14429642887) (lf 14429642887)) (node (lf 138551351476380) (lf 8855365002464456196160) (lf 138551351476380) (lf 138551351476380)) (node (lf 62129722712109) (lf 945830695518486536) (lf 62129722712109) (lf 62129722712109)) (lf 3473723)) (node (node (lf 1564833) (lf 12080021548) (lf 1564833) (lf 1564833)) (node (lf 15772377291) (lf 1135030265761988694) (lf 15772377291) (lf 15772377291)) (node (lf 112434528969722038816768052) (lf 891803996690890790) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3260777))) (node (node (node (lf 40133852274697) (lf 9663873040) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174669969) (lf 138552827412566) (lf 16174669969) (lf 16174669969)) (node (lf 1794139) (lf 122607895871544) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 990907372917112912) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9731956873) (lf 12482723864) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 981883680853753908) (lf 1515577) (lf 1515577)) (node (lf 1089999768121016482) (lf 134155384815696) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3490065)) (node (node (lf 6107389979) (lf 109961632350236) (lf 6107389979) (lf 6107389979)) (node (lf 2105537) (lf 1008919579651063880) (lf 2105537) (lf 2105537)) (node (lf 7584211023) (lf 90169349373964) (lf 7584211023) (lf 7584211023)) (lf 3457353)) (node (node (lf 4362346521) (lf 131953073193006) (lf 4362346521) (lf 4362346521)) (node (lf 61028331806795) (lf 666607518017028104) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121147447) (lf 909824992270172210) (lf 8121147447) (lf 8121147447)) (lf 3178869)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 136351656640566) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728595) (lf 1004384090159480844) (lf 1728595) (lf 1728595)) (node (lf 17249018101) (lf 1098987171736354886) (lf 17249018101) (lf 17249018101))) (node (node (lf 11476885643) (lf 138548129792016) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 900825483422728236) (lf 133603213598867) (lf 133603213598867)) (node (lf 1567303803656110108) (lf 93464864358442) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 2023615)) (node (node (lf 7748434236364146507923) (lf 819754091852234776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261812) (lf 123157516812342) (lf 136352328261812) (lf 136352328261812)) (node (lf 1108016365720617126) (lf 7748299118475156291592) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440927)) (node (node (lf 86322065875085) (lf 864776895999770652) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 1135020364117213262) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577380161132323209296) (lf 765702106538917908) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 12886237248) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 15033958464) (lf 58827026571307) (lf 58827026571307)) (node (lf 1089990970954113170) (lf 76972794044428) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846315739) (lf 120957285761116) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321394720901) (lf 7896134284241535614992) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443154611) (lf 138546787287084) (lf 16443154611) (lf 16443154611)) (node (lf 778331) (lf 909835982755938374) (lf 778331) (lf 778331)) (lf 17249018049)) (node (node (lf 85771907383428) (lf 927851479636181016) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980123835) (lf 1080987068354396218) (lf 16980123835) (lf 16980123835)) (node (lf 16040960235) (lf 8117396129536604045320) (lf 16040960235) (lf 16040960235)) (lf 3227955)) (node (node (lf 778273) (lf 981870486714220572) (lf 778273) (lf 778273)) (node (lf 13490512009) (lf 1135024762163740756) (lf 13490512009) (lf 13490512009)) (node (lf 16309182643) (lf 7453376399873705295892) (lf 16309182643) (lf 16309182643)) (lf 3293533))) (node (node (node (lf 10134560903) (lf 113255335444515) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 136353267253326) (lf 11745452199) (lf 11745452199)) (node (lf 14430036119) (lf 122605479264276) (lf 14430036119) (lf 14430036119)) (node (lf 16980599029) (lf 9002920936257845018680) (lf 16980599029) (lf 16980599029))) (node (node (lf 11745222791) (lf 1080987065535823888) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 1008906384169156660) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 122609103339594) (lf 942187) (lf 942187)) (lf 3178761)) (node (node (lf 31337759301641) (lf 981902372551442456) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 123158187900992) (lf 516143) (lf 516143)) (node (lf 13429788193594314407980) (lf 1098953083654569992) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3408193)) (node (node (lf 1564827) (lf 13825065004) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1135030266030424154) (lf 1810635) (lf 1810635)) (node (lf 139104664576181) (lf 801734203166572586) (lf 139104664576181) (lf 139104664576181)) (lf 3195245))) (node (node (node (lf 9740205143287027277828) (lf 702640712344371216) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16107552912) (lf 138553095848026) (lf 16107552912) (lf 16107552912)) (node (lf 121510733439131) (lf 122609103831114) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 129749620686928) (lf 1007727) (lf 1007727))) (node (node (lf 720655664502898824) (lf 688152) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 1008923976355463220) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 1062964968028889170) (lf 7852630117) (lf 7852630117)) (lf 3277077)) (node (node (lf 14698127515) (lf 119857237147676) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 963880277192114248) (lf 614467) (lf 614467)) (node (lf 16175194347) (lf 1062939681409040396) (lf 16175194347) (lf 16175194347)) (lf 3260747)) (node (node (lf 15100813469) (lf 105565196386356) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 1004400582565707784) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 97867541577778) (lf 16712130775) (lf 16712130775)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 113262180548666) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438020456222141603906) (lf 765688908842614796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153058410315284664) (lf 111061681111114) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1155085) (lf 7379508356586416799760) (lf 1155085) (lf 1155085)) (node (lf 8929061900174174208146) (lf 1080969471201902636) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101305051) (lf 97862910869554) (lf 15101305051) (lf 15101305051)) (lf 8658067577)) (node (node (lf 29139004497941) (lf 864791188308672536) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824107) (lf 9150566945342316298294) (lf 12550824107) (lf 12550824107)) (node (lf 66527500738633) (lf 801730902752641032) (lf 66527500738633) (lf 66527500738633)) (lf 3211559)) (node (node (lf 14832345243) (lf 8855301932278463594524) (lf 14832345243) (lf 14832345243)) (node (lf 1035945575865450695) (lf 9150548944137946316878) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1990771) (lf 909817294615035924) (lf 1990771) (lf 1990771)) (lf 3408215))) (node (node (node (lf 1122437) (lf 1335380) (lf 1122437) (lf 1122437)) (node (lf 90068884532266470469812234) (lf 113263120072776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 1099000914021089292) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 134151425392744) (lf 16846119099) (lf 16846119099))) (node (node (lf 702640716170477700) (lf 981863889644453904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416622741) (lf 1117012562409111596) (lf 12416622741) (lf 12416622741)) (node (lf 1827035) (lf 1004423676470984774) (lf 1827035) (lf 1827035)) (lf 9482761497348356702400)) (node (node (lf 98966516703364) (lf 123158724673560) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953493661) (lf 1008916280579260480) (lf 12953493661) (lf 12953493661)) (node (lf 16040943819) (lf 891787498379329544) (lf 16040943819) (lf 16040943819)) (lf 3424565)) (node (node (lf 778267) (lf 8043744272225569259548) (lf 778267) (lf 778267)) (node (lf 12175328519692063694914) (lf 136354475212884) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528306159701) (lf 945837291111841812) (lf 66528306159701) (lf 66528306159701)) (lf 3195235))) (node (node (node (lf 13355835527) (lf 123159933378650) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 1835092) (lf 16040452263) (lf 16040452263)) (node (lf 16711950551) (lf 122605479460884) (lf 16711950551) (lf 16711950551)) (node (lf 141304224719069) (lf 990893080071340088) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187857) (lf 85764859985944) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 9150449850652492824628) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 115455096930384) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 10330428900450345598996) (lf 1117012562409111576) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564847) (lf 8855401031261475225664) (lf 1564847) (lf 1564847)) (node (lf 16175177963) (lf 7748299120674179547148) (lf 16175177963) (lf 16175177963)) (lf 3522881)) (node (node (lf 1564815) (lf 1835052) (lf 1564815) (lf 1564815)) (node (lf 14832722061) (lf 1135043460572610680) (lf 14832722061) (lf 14832722061)) (node (lf 139104664461493) (lf 93469494870058) (lf 139104664461493) (lf 139104664461493)) (lf 3342701))) (node (node (node (lf 109960357789828) (lf 9664036880) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 115459727548498) (lf 138003407855771) (lf 138003407855771)) (lf 115457138689183988937637950)) (node (node (lf 3422724115) (lf 16107044888) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 7084387493895012302902) (lf 66524816023605) (lf 66524816023605)) (node (lf 2007269) (lf 122610311299164) (lf 2007269) (lf 2007269)) (lf 3424537)) (node (node (lf 14698111115) (lf 138548935098396) (lf 14698111115) (lf 14698111115)) (node (lf 1876101) (lf 8043744296414825070664) (lf 1876101) (lf 1876101)) (node (lf 16040943823) (lf 7453313345080875483148) (lf 16040943823) (lf 16040943823)) (lf 3457359)) (node (node (lf 1008911880453062800) (lf 117659824472116) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 999912930287337614) (lf 1004413776705437704) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781975) (lf 909828290805055544) (lf 16577781975) (lf 16577781975)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 15033720856) (lf 1335431) (lf 1335431)) (node (lf 127005875298439) (lf 131953878499386) (lf 127005875298439) (lf 127005875298439)) (node (lf 133605361377491) (lf 909804096918732812) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 120957285662800) (lf 8389615707) (lf 8389615707))) (node (node (lf 24740957921293) (lf 1008908580776525840) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864371) (lf 123158724673580) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832853149) (lf 1099000916571226162) (lf 14832853149) (lf 14832853149)) (lf 8658034753)) (node (node (lf 46732801155093) (lf 123157516566552) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845856939) (lf 1008911882130030650) (lf 16845856939) (lf 16845856939)) (node (lf 13282160193960349040712) (lf 90169080938504) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162411)) (node (node (lf 14832378013) (lf 1008916278163341340) (lf 14832378013) (lf 14832378013)) (node (lf 1035945575865442438) (lf 9150566958536455831630) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577896691) (lf 90169886441492) (lf 16577896691) (lf 16577896691)) (lf 3539287))) (node (node (node (lf 11074183301) (lf 1835043) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981793255562) (lf 15034024008) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 1004396185324437524) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 891803991053746214) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5301739535) (lf 1134986279256752144) (lf 5301739535) (lf 5301739535)) (node (lf 16443154597) (lf 1008911881324724270) (lf 16443154597) (lf 16443154597)) (node (lf 15101304993) (lf 1099000917913403462) (lf 15101304993) (lf 15101304993)) (lf 3219847)) (node (node (lf 5838921751) (lf 113255335444504) (lf 5838921751) (lf 5838921751)) (node (lf 105565599989916) (lf 927847081992372288) (lf 105565599989916) (lf 105565599989916)) (node (lf 15772246187) (lf 990866690986868744) (lf 15772246187) (lf 15772246187)) (lf 3178809)) (node (node (lf 86441664369572614215221262) (lf 1080987066341130268) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 8855419057754612645974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528305913909) (lf 8707854076080038838292) (lf 66528305913909) (lf 66528305913909)) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 1117012562409111619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 119861129461846) (lf 131403384938639) (lf 131403384938639)) (node (lf 16644833494) (lf 105014501867558) (lf 16644833494) (lf 16644833494)) (node (lf 139104664527069) (lf 990900775847329862) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10035172900632860393480) (lf 360472) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 9298059832039456702516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 6980100176) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 1269787) (lf 10469343260) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 1135030264285593664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980517101) (lf 801730903021076492) (lf 16980517101) (lf 16980517101)) (lf 3227975)) (node (node (lf 2214830105) (lf 109962840309806) (lf 2214830105) (lf 2214830105)) (node (lf 1941645) (lf 105015709261880) (lf 1941645) (lf 1941645)) (node (lf 1117027414004498612) (lf 1062942981554536490) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3457393))) (node (node (node (lf 2885787659) (lf 109960827043856) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319406406267060242) (lf 927840484519739436) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956933029609626) (lf 11006705759) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105567)) (node (node (lf 10403094675) (lf 100059182366744) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364184) (lf 8855301946572114755638) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7047274567) (lf 129757338239080) (lf 7047274567) (lf 7047274567)) (lf 3375389)) (node (node (lf 15944730714125) (lf 123155771654172) (lf 15944730714125) (lf 15944730714125)) (node (lf 56629748359175) (lf 1080987069293920328) (lf 56629748359175) (lf 56629748359175)) (node (lf 16040714415) (lf 891789697402585100) (lf 16040714415) (lf 16040714415)) (lf 3244369)) (node (node (lf 1351843) (lf 136351522422836) (lf 1351843) (lf 1351843)) (node (lf 44535523123217) (lf 1004418174752014344) (lf 44535523123217) (lf 44535523123217)) (node (lf 2039929) (lf 101166076461112) (lf 2039929) (lf 2039929)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 125356406513826) (lf 12214501430) (lf 125356406513826) (lf 125356406513826)) (node (lf 12396716465226540187664) (lf 1062972116733624328) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130805) (lf 990900780679266374) (lf 16712130805) (lf 16712130805))) (node (node (lf 11476770955) (lf 15033565200) (lf 11476770955) (lf 11476770955)) (node (lf 133603213615283) (lf 963870381587218476) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725718605853) (lf 134151425392735) (lf 68725718605853) (lf 68725718605853)) (lf 2056383)) (node (node (lf 12013756563) (lf 15032746008) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897460) (lf 1008916279908171830) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577781959) (lf 8117197971152999383048) (lf 16577781959) (lf 16577781959)) (lf 3522845)) (node (node (lf 10478164982626875817996) (lf 8043600157037493141532) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393167559) (lf 123159127425102) (lf 118211393167559) (lf 118211393167559)) (node (lf 70926084153425) (lf 8117513225325939146764) (lf 70926084153425) (lf 70926084153425)) (lf 3227987))) (node (node (node (lf 1089541) (lf 12080930868) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 12885590080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119861130453138) (lf 1004418175020449804) (lf 119861130453138) (lf 119861130453138)) (node (lf 16980599019) (lf 115459727622226) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321394720907) (lf 1008916277358034960) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973740181) (lf 117653516222508) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353181) (lf 101162049855544) (lf 16980353181) (lf 16980353181)) (lf 17249050817)) (node (node (lf 99516339626131) (lf 981890277923356696) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227823600260169882) (lf 8043744288718243676218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 1098968478159634440) (lf 7315742795) (lf 7315742795)) (lf 3457327)) (node (node (lf 270363) (lf 1008919576698273820) (lf 270363) (lf 270363)) (node (lf 57729796874249) (lf 9298276019115222040654) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577880243) (lf 828743700665794580) (lf 16577880243) (lf 16577880243)) (lf 3178845))) (node (node (node (lf 4764803079) (lf 16912769148) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 117661569302606) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 909808494965243924) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025498824900700) (lf 891813888269008952) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 13892722831) (lf 8855419019271705673744) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 9298140893534214635566) (lf 31339772796967) (lf 31339772796967)) (node (lf 827427) (lf 990902975072010314) (lf 827427) (lf 827427)) (lf 3318163)) (node (node (lf 14429905047) (lf 1135020364117164056) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 9150512907644345892928) (lf 532543) (lf 532543)) (node (lf 68727060930605) (lf 9002956938666584981512) (lf 68727060930605) (lf 68727060930605)) (lf 3506491)) (node (node (lf 1826977) (lf 12214255660) (lf 1826977) (lf 1826977)) (node (lf 14698504331) (lf 9150666042126304673878) (lf 14698504331) (lf 14698504331)) (node (lf 112434676543674628493180980) (lf 909818395200405542) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3309929))) (node (node (node (lf 9740205138888510980100) (lf 810727101253746704) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817425) (lf 15034171482) (lf 16174817425) (lf 16174817425)) (node (lf 51133398278219) (lf 108862657781830) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 1098993765584617552) (lf 1056891) (lf 1056891))) (node (node (lf 9731940489) (lf 12885426200) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 123157382594612) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 1004423677276291154) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 10537361555) (lf 113260167282716) (lf 10537361555) (lf 10537361555)) (node (lf 12953526433) (lf 8855365006862502707272) (lf 12953526433) (lf 12953526433)) (node (lf 7584210991) (lf 945846091097194508) (lf 7584210991) (lf 7584210991)) (lf 3162443)) (node (node (lf 4362346513) (lf 136351119769646) (lf 4362346513) (lf 4362346513)) (node (lf 61028331806791) (lf 1004384089891045384) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986667575) (lf 97867541381170) (lf 7986667575) (lf 7986667575)) (lf 3195253)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 90169349496844) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956283577) (lf 111061680914506) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624369291) (lf 900799095143497744) (lf 13624369291) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 927847081589604396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1567320846287716380) (lf 93465468461098) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 1958111)) (node (node (lf 1220629) (lf 864790088797028376) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1008923976489680950) (lf 1531963) (lf 1531963)) (node (lf 66528037642343) (lf 8117233999950018412552) (lf 66528037642343) (lf 66528037642343)) (lf 3473695)) (node (node (lf 10537361557) (lf 7896071240443822080028) (lf 10537361557) (lf 10537361557)) (node (lf 118210990497927) (lf 8043744299713359953998) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194349) (lf 801730903557947412) (lf 16175194349) (lf 16175194349)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 13423108168) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 131954281152576) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327672045651) (lf 122604942589964) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 1062970469345230940) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940485) (lf 8043708236831480463376) (lf 9731940485) (lf 9731940485)) (node (lf 134702322573477) (lf 981902372551442476) (lf 134702322573477) (lf 134702322573477)) (node (lf 778327) (lf 108858027147334) (lf 778327) (lf 778327)) (lf 17248952545)) (node (node (lf 98966516703378) (lf 109956800512024) (lf 98966516703378) (lf 98966516703378)) (node (lf 12550840477) (lf 900825484228100160) (lf 12550840477) (lf 12550840477)) (node (lf 16846266603) (lf 828737105206640648) (lf 16846266603) (lf 16846266603)) (lf 3277107)) (node (node (lf 221207) (lf 123155771981852) (lf 221207) (lf 221207)) (node (lf 13490512009) (lf 123159932780628) (lf 13490512009) (lf 13490512009)) (node (lf 9224480056519836713138) (lf 8117459186528457113620) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 963883580894396494) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 138552290541646) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 1004418175557320724) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599021) (lf 990893079265935416) (lf 16980599021) (lf 16980599021))) (node (node (lf 13892706439) (lf 1117015862554853392) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 9150404814656219037748) (lf 101717107957911) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 1062960569982378058) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 31337759285257) (lf 123159664312344) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 1135012667535818816) (lf 1581247) (lf 1581247)) (node (lf 13429788191944845590572) (lf 738671712144621580) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440961)) (node (node (lf 1826971) (lf 688172) (lf 1826971) (lf 1826971)) (node (lf 1941707) (lf 9150666044325327929434) (lf 1941707) (lf 1941707)) (node (lf 139104933028069) (lf 828755800930844714) (lf 139104933028069) (lf 139104933028069)) (lf 3244397))) (node (node (node (lf 79174032212100) (lf 8043483056850111528976) (lf 79174032212100) (lf 79174032212100)) (node (lf 131954281660560) (lf 16107962480) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139083) (lf 11006509119) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 9003002015344788996178) (lf 1007711) (lf 1007711))) (node (node (lf 1204243) (lf 14362001432) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1008926175378751540) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443613413) (lf 1062972121699680338) (lf 16443613413) (lf 16443613413)) (lf 3293461)) (node (node (lf 12550627475) (lf 15033663516) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 981894675970031688) (lf 680003) (lf 680003)) (node (lf 16175194343) (lf 1098968478428069900) (lf 16175194343) (lf 16175194343)) (lf 3293515)) (node (node (lf 12953329809) (lf 109963242962996) (lf 12953329809) (lf 12953329809)) (node (lf 113813078204559) (lf 1004403881100640264) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130743) (lf 1062947379601047602) (lf 16712130743) (lf 16712130743)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 12482936890) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 1004403881369075724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056315) (lf 1062960573740580938) (lf 2056315) (lf 2056315))) (node (node (lf 15944059559947) (lf 810727103401459728) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061901273685835922) (lf 927851479636181036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103322218715) (lf 1004418177570586674) (lf 139103322218715) (lf 139103322218715)) (lf 8658067569)) (node (node (lf 46731190542357) (lf 900819985864507416) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824091) (lf 1080987068085960758) (lf 12550824091) (lf 12550824091)) (node (lf 66528037642313) (lf 828752500516913160) (lf 66528037642313) (lf 66528037642313)) (lf 3260711)) (node (node (lf 10805813397) (lf 7600959364060951412764) (lf 10805813397) (lf 10805813397)) (node (lf 963883583378350214) (lf 9298122896727891165262) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7852679251) (lf 90169886244884) (lf 7852679251) (lf 7852679251)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 688195) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649227) (lf 13422461000) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531274456545771540) (lf 90169886367764) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 9298289549712696230074) (lf 1099008062457282668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 123154966675472) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 131956428636204) (lf 16443187381) (lf 16443187381)) (node (lf 1827031) (lf 108858631249990) (lf 1827031) (lf 1827031)) (lf 3162371)) (node (node (lf 1237015) (lf 1080973869248479256) (lf 1237015) (lf 1237015)) (node (lf 16980123829) (lf 8855337980866691924032) (lf 16980123829) (lf 16980123829)) (node (lf 16040943787) (lf 7748524298456525225992) (lf 16040943787) (lf 16040943787)) (lf 3424567)) (node (node (lf 188431) (lf 1008923974744850460) (lf 188431) (lf 188431)) (node (lf 12175256455500754599946) (lf 138553498501204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867093) (lf 990873288056635412) (lf 68727597867093) (lf 68727597867093)) (lf 3228003))) (node (node (node (lf 11208417415) (lf 1080983764853276707) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 16107044948) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868617) (lf 1062930883168428052) (lf 16711868617) (lf 16711868617)) (node (lf 17249050869) (lf 8707854095871248138296) (lf 17249050869) (lf 17249050869))) (node (node (lf 9346855575561) (lf 900805692213133336) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 900818887158333492) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 122609640030288) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 10330428896601853558792) (lf 131956428636184) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 1008926176184057920) (lf 1581121) (lf 1581121)) (node (lf 16980484331) (lf 8117234002149041668108) (lf 16980484331) (lf 16980484331)) (lf 3547567)) (node (node (lf 1826959) (lf 16107044908) (lf 1826959) (lf 1826959)) (node (lf 15906463885) (lf 105013293342740) (lf 15906463885) (lf 15906463885)) (node (lf 1135043461982863588) (lf 945849391242690602) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3285391))) (node (node (node (lf 109960827576454) (lf 98965710602256) (lf 109960827576454) (lf 109960827576454)) (node (lf 92487031319406406334308386) (lf 138554572243056) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029675210) (lf 122609640702034) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105595)) (node (node (lf 5570207763) (lf 16643981336) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 7600923349557583544374) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443547813) (lf 1062970465587028060) (lf 16443547813) (lf 16443547813)) (lf 3473689)) (node (node (lf 14698373275) (lf 810733698323677212) (lf 14698373275) (lf 14698373275)) (node (lf 15302459524) (lf 1008926176720928840) (lf 15302459524) (lf 15302459524)) (node (lf 16040943791) (lf 828739302619283468) (lf 16040943791) (lf 16040943791)) (lf 3490127)) (node (node (lf 319523) (lf 119858847760436) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 74773166686216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 101166076264504) (lf 16577781943) (lf 16577781943)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 10940022812) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 136351925076026) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410953375891) (lf 1004413776973873164) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 11006705744) (lf 8389615675) (lf 8389615675))) (node (node (lf 24740957888517) (lf 8043645186436697161744) (lf 24740957888517) (lf 24740957888517)) (node (lf 64324987412501) (lf 1117002666804314156) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766813) (lf 891813887665029176) (lf 139103053766813) (lf 139103053766813)) (lf 8657969217)) (node (node (lf 46732801187861) (lf 1116992771199516696) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845856923) (lf 900822185693216826) (lf 16845856923) (lf 16845856923)) (node (lf 13282196222757368004680) (lf 945846090828759048) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309867)) (node (node (lf 10537312397) (lf 9150485866255372320796) (lf 10537312397) (lf 10537312397)) (node (lf 1646665) (lf 9298140911126400680014) (lf 1646665) (lf 1646665)) (node (lf 16846332147) (lf 1062939681945911316) (lf 16846332147) (lf 16846332147)) (lf 3359067))) (node (node (node (lf 1220741) (lf 1835171) (lf 1220741) (lf 1220741)) (node (lf 1053944578863022218) (lf 131954818023496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834326425623) (lf 1004400583371014164) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227619436) (lf 8707755006783841157158) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5301985295) (lf 8043744265628499492880) (lf 5301985295) (lf 5301985295)) (node (lf 16443154581) (lf 123156979941422) (lf 16443154581) (lf 16443154581)) (node (lf 1153045214564941984) (lf 111057050402890) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227907)) (node (node (lf 12282159251) (lf 963883575726948376) (lf 12282159251) (lf 12282159251)) (node (lf 138551351525556) (lf 7896134310629814681664) (lf 138551351525556) (lf 138551351525556)) (node (lf 9224444023324234301610) (lf 74773770665992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309881)) (node (node (lf 1319067) (lf 1117015863360159772) (lf 1319067) (lf 1319067)) (node (lf 14698537163) (lf 9150566962934502342742) (lf 14698537163) (lf 14698537163)) (node (lf 68727329169461) (lf 9003001981259928535060) (lf 68727329169461) (lf 68727329169461)) (lf 3178857))) (node (node (node (lf 1122313) (lf 131956429054064) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 15034138710) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644751560) (lf 122606687911974) (lf 16644751560) (lf 16644751560)) (node (lf 16980549869) (lf 1062958370958999622) (lf 16980549869) (lf 16980549869))) (node (node (lf 10035389081661512728588) (lf 11677319192) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925142) (lf 927840484922605620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 14966128720) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 3959660571) (lf 98966515908636) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320480) (lf 927851480038883400) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16980484325) (lf 828752500785348620) (lf 16980484325) (lf 16980484325)) (lf 3260743)) (node (node (lf 2214830097) (lf 113261375242286) (lf 2214830097) (lf 2214830097)) (node (lf 129757137682572) (lf 115461539487826) (lf 129757137682572) (lf 129757137682572)) (node (lf 1135041812513980596) (lf 1098971778573565994) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3482023))) (node (node (node (lf 5033271307) (lf 113259361976336) (lf 5033271307) (lf 5033271307)) (node (lf 102816619602099) (lf 98961684070444) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956382669815962) (lf 14966620264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105535)) (node (node (lf 12013707411) (lf 109955994976280) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242387992) (lf 9150449851752004452406) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 7047274535) (lf 134155384815720) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 51129237020685) (lf 1008901984511967260) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 1117015866312949832) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8855513644349823500462) (lf 9002902897670079692812) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260753)) (node (node (lf 1368227) (lf 138550545711156) (lf 1368227) (lf 1368227)) (node (lf 62127843434513) (lf 990866691188293640) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077753) (lf 1062950678135930936) (lf 66528306077753) (lf 66528306077753)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p26927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7a36bc7490dad1cce3a487328d8b1ebc36247ad8f5e1eb236ec7af0db91f763ef87dc8eeb1f7c3ba47658fbe1d92393c7df0e4d1c8e3ef87228f1b1fd43c647358fea1cd23cbc7f50f2d1fa640188008f43200c3d0474390061d0a3dcc80f0f711b2640786c88f3f203c3cf4793901e1e4a3b9c80f0ee51d0640787408faf1f5c3f447ab8fae1eaa3d4c7ed0f511df63f6877c8ed71fb43b546db8fda1b6a3bdc7fd0ef51ece3fd87b28d6f1fec35b47838ff61e0a33ac8150ce91ef640886748f77204c33a47b9901a19d2267c7b9099d1ede3db84ce8f6b1ed426747b38f66133a388c7bd099d1c3e3dd84ce837b1c440de470d8e1e06f2384c70d03791b2638481bc801f1b2400746c58d8a003a360c6c1001d1afe35f800e8d771aec00746b78d6e003a188c34906210c4e1a4831288d312b42344441895e1102221c4af08850fae25883ea876f0db41db43bb86da0eea1dac36d076910661b784189de7080478b4135896a04d276ec2011de508160fe8204843714ac76e40cd819a086a762c5ad1d893ae61a48eb89d5b0dac7564e7b807a39ea12fc35504bd081e0fe82068473080411c423d840208f211dc201047511de25a847687eb12e41fa43f389720fca1fcc4b907f10b761a982dc85c30d4c17042e386a60b8a193c351064d08960ff8224844307fc110422783fe089a11fc201047d095e0448256851f080c147429384060a4a10fc1ff043d114625b845085b70d4c16d42df86a60b7a14bc203052d0a461018290852b080c14a42418402090223fc4b508fd11ee25a847a88f312d423c447d896a11f225fc4b3097d3c762798eba959f080456742c189ee0b02105c1fd04153ac61018eb09d2b0d4c74a4f1b90062004320470b834204ba37ac7f50de9088e28582228ddf1c2c0de41238f5e1bbc0914f198e761e6e3d8879a8e6f1fd439b4f17849e022411e4f159db61faa789c5090c290976349825d03b13c4602d850b0739032606680c900493c3e78185929e1b288c47482ed14053c2e0f0815f03093c260ba80c103b13c1e0af84af1e0e103c3cf87a1101e200c37e8795030a06a422047078eae1c1a783c1650c46103c2344f05806a0dda781c56f0ada13923f9c7f50fe53c0678088e705de238a780c2f905e2280277fc24d0475352627c8d489dfb19e434086649df716b477d4ef19de223da77dc10b08513be62428bca9def1a8c75a8ef59dd21392779c53d09c91c863a487209de328c41768a0c9ddf04042154eed896e12cc22e4eeb896a12dc2124ee98a121414349427983f609e2773c10108513ad63518eb49dcb13f4023851f1dc701a4770c7c70dab1ebc36a4d81806201d26bfc2e1028601d256acd7f1b020f8c6c24acf8a7a024411f4ac98af615dc272423583f201f411a4ab5919e02744df4913956a26ec04e88c8921f1c7436c490d85ea24344878ac905f22b3a487c2ed05e22b52486c2f512262434177890e9dbf0d442cf85a3064d3b760fc8081046908360fe820c841713e4020820a9db71ebc377420580720812106c03904193b6633085da9a9301041044d479a9210d42188d469a93350c2198d489daf136426d86368bc3142c2f04ed58d0e1a0c340821905c6074412f421b8d0e1a0c10d825e87ef12cc06383f69da71acc25f4ed18ace0d3405d82489d9f159c2a3858a9d931a641ae42c183fa0b047644ea580fa3a92766c6250d421a4a765c4b9096e0e72395c7fb0e553b2601e820a9d8f031c0764ec5821610b2164c34b05913b0e02a80d10739088e0ff805b04aa088a392c80f0e493b060e281d501d91bfe40186fe8c4b189c31284e49d7f14d42bf4ebd83fe088a2f0c1ff0bc11d9e25c80d10ecd3aee01c82089d73188c0b283109d6f0d443198eb58ada1a4a759c4b506a218d43494eb18b5a042c1494eaf8b3a13942f585dc9d47133c751854e9d5b140402483848d9f1ff43674eab8d461992754c793101e1bc2753c63b0a9d3a9601480db01453a8e3e587fb0f653a8631d84350b8d3a7e2c28e9d8a4e152a74dc5290486152a74cc31b03b11f3e3f687ce9d2f135c269823c9d2b17e40a382de9d27006400980729d2310cc07b81248ddb1f5c376455182b218142a6c6f90f621fda09ac62908f504be09a8015025d01e604380b480ef01e4008807689871544261854c9d1b39dc0954e7d810e093411e4e7781fa03ec0ec47139d1a1c4a3b3c57d07ed001e10182b11ced000e00380031cf91c6e25c83f68d971b2c38d47618f5e1d823acc7fb0ecd1ae635c87589d1f1d64746c7fb0f7d3a2e1ee8e209d1314a42938dd28e3b1fec38e4e87856a39fa742c75b0ed139fe1b0830c8f1307f473f46c38d861e22741c00700023a0627e83828f83147c35ec6bd0f8139fe15d82048e5f1b0c397475b8d7a1d6a73ec527077139ee0fe82b904091c7e363871e8e2b1ff438a4e7983fa08123b7c0ff02651b1e363876e841307f41044aff8ff61c4a495c1fd0419247e08081328dc71f7c3714145828205140124915828604fc01245e180b608920ddc1bb0362187c18986430e82203c3ff435f868e0d7a2edc5e109aa176a17ac2f5123e0bdc1758914923f0bd457f82e912550bd617a82e705e6247a12bc1ff04ae08e273bc0ff0b460a4a73ac05300ae0762739ce731cea00a46a74e759a1239ce015802d1a05) (q (ReplayFast.packedGroup 6 0xd727f9c2b51fe54136080812ca097134c824c4df0bad411e15f85daa08b119c20c4f0183ce3c02821c7e50b85410678a81248a9714a42a547fd8a521ff281ac46707753a160238e8496fb2df41ee86910cfe164c81a503f89fa16141d0851ca07b019c808cee10a393a161f183829d0713e475d400387c6000c7428e8298bb1dac3e14b7d98ba2df47609010a07713f428e50399d0a0ee281bc01106ed40d61aa834f04d540ce2d08428a063006c00882bf026140be3b0870ea02b08ec80a8238a05b0684096502b81f21ada814c54d02a91976277865d0bad27b64f689eaa04f011c03450258bfe27f2811c4df0bb14086008901f803604c2120c35106aa14f404882409f233e4428f501d8a521eca80dc52b077106f625880bf037940662cd87b2a02f0d4c1aa850b00b6089a80ac4d90032089a62ecd4918b9404e1d68f04a0230d541a78268a01f3ddc0c2500d8bfa118a805c4fd06fd40262c2854aa00f1114028839aa00b020429583baa00716842eb5001821616b414b4fff89ee0822406c14f10193ff61a883551ec13fee2d182909ff313cc1064ff78dbe02927fac07d01493fce1a9834f1fe318441844f199e323f527f7c351069e0cfa7f6c08704710e161d284fd008e0e127f5c4451dcd3fa608081309fcf13d47f2c3b11e09219e06d88669fc716642e249ed91c20bb44f64b7d86a60d54027821e96cb0d2430f87b8914f2df45b283ff114d108621084508b4f16ac2d34fe18c3e190a7efc6af1e0d3f760bb863508f53f6e06080c300493df63528f7c8623057c30f83109fb307cc3ef4fd78bee0b8a7eac5e7027a0b2a7e9c22b06253f4609d85e308813f3e23e896c9f9b2454012828105bd3f2e2438485176d3f2628b8a789f8f151c3234fc5828e1142543c5e30c05042609c813b150d0416084810503b13f0e0f2869905e60d727e0c35102d607627dfc16d078a11f27bac0651ee9233e5e888cf07fe2e8a7dec57d01a20fe20b2c22b02c93eee0cb8e769f7305240ec4fb7807e04c27dac0871f653c9679282449f6714cc11e4f6f9ede037a7d2cfa502e20a3a7d8c04504293ebe03281589f4b3ac47d282909f5b13541064fab8a7608fa7d4c11503ba06127d3c61d0c853e667cc81849f4b16ac23d41bb845606ea7d1c3c702ea11f27d0c3bf1f4136fe2df811f1b7d3e8633b867b1f3f11f47cec1cb0e353e6e31181869f331c143a34f4582be187c7a281868e131bd43844f978c4619027cac037016911a60b084689f27072c23e4f918d7a1ed27c7c1ed1ec53e3673b81309f1702fc1148f6a9f131bd43a7835c9f0f141c1cd48038c52200a1c5c38b07e93e1637f81869f0715742c94f8189a6137c2ee4f7f89ee081a74bce79040e004c74b4f7d894212fa7bdc1ed09463d8a7bcc35f030e3dde3828752894b1a94252416782ce05a40124f75827205627b9c5a11dcd3dc60ec82d504bd3dbe371870c8fab13d42ee46df8dbe1f52780c6991e013db62f886928b4f169c3494f6b8ad609227b4c03d12553d9e363870e9ecb1a2412f431382be187c1894f638d5e12fa7b0c53304753d7e27a83769ebb1a647adc35f0c863d663f4874c9eaf08ac18940e180ca03827aac6bd0f990fa61d983e89da3027476847e38d3e1f8a7a9c6a509423c1a768c0bb0456037c76887250dc13d461ae8eff02b13d3e48a82e09e9b18d423f4f4b827a110a780c35f1e02037a146c62f02de0a3419347e39e521f8c2c54f498f3e1bf2408c1170bce20427a3c6ff0ddd3d1632186238e0e202a0b2c1650c460c4a764c1871d92037a7a1c04f1d793d0609d81589e7f1a641af4f3d89e6081a79dc16d08f93ce62b283e89e6f142c1cd4f35839603b2235c161090e18742354f338e922022401c3bf08f91f661df87668363187c401856704561f643928741036209220ddc61f0c8606ec3ff872504913cc60f684a3097d3cbe0bb863508f93cb61c383f49e57045c0c247a582a61bec3d24f2983c21a7c1af4f278ae6164a780c6e50ea512962528f009e4b1c8c3a84f238ece09b2790c74d06bd3c7e3ee858c9e2f057c0c34f098aca0dec1f547e38eaa1f8a783c1f1097d3c060f684be9dff1be43a94ef7834612fa0d8c1b106253bc60b0861d1dcb103c2344ed386c20d12767c56b04953b2637187029d6b18742344ea781620692390c7210e213a96025804d03b13a86362870e8dcf037c2c586e70fc501be2b883f8805f00bc05a801900dd3a062b885929cfb02f40704d7f806639e240ac10b0b5a0a52409c1ff1ded09761aa825c90231214783480f86a635fa406c3a51dc9200e34b8ece900313b475047fd89da3a9a3fdc4b51e11189e3138eb48feb07fc77f47ed9e023bc23efc4b31da51ec61a38ec88f5f090c75247a386d63a023abc2011cf909261a68248846707e411943bd86da0ef21bfc36b06fd0e161b5838485970d2c165421583ee0852109c1f70425092e1a6824a87730db41dc427d83f609f213dc1fb04f509de0fd827686bb0d1c1ae435b868e0d6a1acc34706b1105e1b7841687030dac1c0438386d60e0a20ac36f0829106e1b7841a88d712b423543e989620fa23aac7570ea91bee3ab86fa8dcf1d5c37341bd8f6206f23c7c7b10f1d1c163d887048eef1ec43bb47498f621e8a372c7b10dc91be63d886f8801f1d2400746df8e92) (ReplayFast.packedGroup 6 0x836600820d1969300e04a81d7038e3f9c07684f5007e0ddc1d59087096612e435f846717df335c5fe8cb101b60f8c45846bf812a075c0e38fe701da1afc7f384f503a612cc34584b5057e197c2ed85df0c22168c16f8aef12a62c4c1748ca301b62fba559d087012a075c0e381cf096a314462481a5189e119c5598c031fce2f9c62680ed01b621ba601cc4918a2421c6278467012a02740eb84b3038e12d446284f51fca03b2559c467096612d4559492b88ce4172455c2bd1255083606d83e3115e22aa088c11109ea421c675836f041a315401f82bf06ee04c4097839f01de03fc0cf8c9b185e07ec6548c0300520eac66f8cb901b6011c03386cd0d6e01fc03e8c90999b036c45b4ca99fce0442106c111041a12cc25b8fe708ba300c308814f195132466488ccc99eb01242808382822342bc1ed8cf5022233fc342867d09660f7467e90b78cca18ec5db50afa15e42d625984b721670ec422d50b18d861b02857cc03185e04440eb81c719be03b406d84b3116d42b625b84b5084e3bac00d84db1d951afe25984b51189044667f820d096612dc25a90ad18aa046c2198435022233ac67a8ec508b60f6464d83db07560ec467e81fb079a30bc66f8cb9180633341b5804700fe0f8c35f876b0e4142b667f81d7096612dc0e3908919d610bc67a845b07b60eac1d88c2f19be03b465c8c0301b622bc1f183cd199922be25b84b5097222b420788ae9923426464850ab82f604ba854c4d3047d429625b84b900a20eb41cb509d81b60f8c45749ad812a071c0e784b5021e05fc0d28467086226b23fec2430ff9426625a84b9212f024429e83caa12b168c14a509181b621b2846c6610951419600c80b4841b4234106909119d50836106906507b630ba832c4b51dd6137c25c84b7084e007c1e58ccd06da136c00d8ecb1972422462a85a119fe3bec64d829f03f603bc26a84b3041a419431c84a902f600b403f81210dd21adc0238fe51805424684b84b3081e252a832d065041a1a3c33e84b30972337c2c983db079a33344a081d70966071c1f18cb912ae0ffc1fd8869126a0eb40765065841a198c259895a841b083467a84b3096a42644a94ff99eb218fa63fc1c7039e41947fc81a489ef0c5419f420d8966256c84886850cfa31fc10690670cc9083663f90a518aa427467a84b3038e073c27b820d185e069484a50a7896e12d476250a5a13a1a1433e8c7f20ca0b0433250a181fe3eda84fc0ff0261427684882b318fd3c5678a85c6a1270adc332509199ea4274848833b096612d446d8953090a252a848d093213a33fc65484b312220a848488c54a13b33d4259909d212f12cc25a8952a12733d425984b52126425c84f90a12147236c4a9848712b5428625984b70ba2117284fd093212e33d425984b50676254c259909d92b64266241894aa12f12cc488509398fe33d484b829909ee4264849509b8b46177a84cc29909ee3da284bc2990966236c63f84f7041a30bc0bf8f6918a942560bf88daa127071c0e781a5041a31fa7b5c0bf1ed54246342867d0b6219948328c7ea11f1b6c368508d896612dc4a74f1f9e3e1d42845cf590c811f163eb87c4a11312dc25a81009ddb185477650878b423baa080c101084d421633181a10951419e27982b3040d0c261b08308a0cb13cc7b4503589e63d6e15d8f689e6f178c09d869d05f20d743a786f50f2e1fcc0ac8443074a181279ac6990c3a3d6a76ec05b1e6d3a7e08284289d2306fc79a484d8d563c1a3b8c0490425170603f90348987345414f8d08882f133420c4235806a010411a8d2686fb0f8c4554235a10a00d40208597086608d41e783d901ee346c690817f08ce10643c387a9091908d684284330b2e03dc01a8041002a0dbc1be84db09f6349427682350986105c3c386c30f061dac3f288011a420f3468e8d1b0a4e1c8426783e303ee34642858d10898710cc2cb8373006a01040138011087a17043f287eb0eb23b6c748817f1a420f3426145c189da0dcc83344c39a3a346c39083e107c60e5c68c423589da0a6414f8d15052a0c3c18a8d1303f208d21bec0350082349401a80411a3a00d40208d23004e13b4842837306ea00ec0098011081a16141be83cd1a4218ec2e087d10986090c76e8d128b8310cc2cb80f70fae1b0c2e09065082d0df62768d1b0a4e1dc4390876d0eb21f2c74f824306fa344a3b8c3e107c60e6468c437d9a3601fc68e84ed0866165c07b836f0e5e1b0c20b843d073634641f187210ee21b1c84382390ece21345af800f06fa1c3a843c30f062a345414f827a9dbb0f7c29e8edd047e08f418e831504a216bc84385f10735421e779823f07f23f741e55085806a00fc0208d08a1071a242c95081862a08fa83fc62908ed41f61268fb2814701fc051507b88c641dc3548692a0f305b423f507788c617b422d5075849a08f2839c4ff008a084a838c31505291c8603f8527077108d62948721046941be27e83a5008e0e0a742c4fd074a3a1211ac529048608d2836c4ff1f6141ae27e83a50a3d41a61d385850a391c5638a86baa0cf1714832c43d0bfa117a7e2c5f91f89418e15b85daa0c30adc3088ed8a0bf0adc7f84f7983c23de282ec0f90b36106282dc4ef0bbd416630885dca0af1d543fc505584f61c463998710a0a71a74828c6030ff21d541ae504f8d3a))) (q (q (ReplayFast.packedGroup 6 0x30be1d88f949847166413c4c1b853e318a600c0f720892f8e07b80f5192d17662d185d8935b41a4347867d09662f8c76589ad0a82164c6228c72935b2f8c4d68fe720d2421c6398ecb021e16d40eb81c7039e30040768c1b07c6308c1e681a5079e30cc8048cf89847407c60f4c1b896612e45c34c01896a12e41ed83d107ba33e46688be719352f8e2da9087096612d425c820d18362f8c6718c3307b60f4467c8cd117ce30ba5f1cc35041a26b48348be318460afc62c4be389d216d481f87bf0d7241bc1f18c1117370f4463649ad9fce421c2da84b509722ff44d6820d17c60f741ed83d11992301c6008bf517f216141f18467173526b68438fe717fa3b2c5fc89ad180e33242c29084935b0f741ec83cf17c630044d68bf4a10b12cc5d9506985723b2c81bc4b314a9407e06d888099df13bc2998ceea03b0adc73f441788ce105c2e0500982fe424278cc5e7027a3c642204f95896e12d4775842709aa00541bb4f6987c62e1a765cecb09aa13d427c8eeb191210cc63b4ecb9fca16d40eb81c709723b2c7b483db079a0f6466480ed17d630446368c85116631ca7b4cf6918f610c463b4f69a10e31ec21a8c889d973b2c78ec2bd04153b2e666870e9167036c1f18585116516d66a485b49cf70f642c94dbb89f201045e345b5896e12e42da4cff875632a267ec4f5178d33d681b839699df197c2b04ceb833e3e52104c39f06ed00ce019820899cf0e7c03a4cdf8762336e01a8ab2914b35244524ccd8566082a375c6cf0dd53326347867d0b25330625b84b907560e5265cc61508b932d61b0830698c32bfc36642a7854e4282452c4b70972229262fc0870479316e0cf8b6698b3067c0974c2b8dae1d8a60dcc35211213bc10683dd07b2309c615803f079e308c1bb8c1f08ce31441f183ab1835314625984b509722e6261ac2b91871303601d8376858300e462042b985720f6c15c820d181a39ec1604bc787560dda160cc1707b230cc088867d0d160b0430a8bc70b0a308a5e3c2c1186a04442ff83d90d1e19f42c99089184e12dc25a8bcf178e103c5dc4c4d83f213a480e42b9807a0ae2624c2f3187b3e240aa4be799a2119c67742b998a20ae462c8be718b618ec342867d0cca08346068039187a31061598e78987b316c088867d09661a2c620861517df17fc5ea4be7841a30343e9c0391ffd0ae610690351e3a3032106c20d079e0ae236ec01f002604b215cc20d079a2fbc61c820d213230f415c8c511892316c3fe87d309f23f9436e8c4d0f5e2f9a624c11105722fbc04a868f03ae19f40e39087189e3f9c2c98c4d17ce03b445cc58501b622e25f7c2b9041a00f45f74c458b0a2eca5f7c11121323184294824309d231cc80487d30dba1ebc5f742b98572316261fc36104e130ee277865f2135300e1b082730aba0d125f7d0b517d522e625b84b511712e261f18cf4918f0684461c2b5025d22e645c88c7081e230a15cc2b904163212428d01f10a123062cd82c704f121460188789876201d215cc789057232123c4c2bf0e1f19f43458eec8d8f0b7c3f6420d918208346a48c848827068425984b521190836209820d007a31b2106c413041a00f4639441189f23da201ec03d0f11083629388c1041a104c84481110d1e19f42c984110222161427484b3096e12d425c8d4918d2068478890a50952317c5f5863909fe0e9c2a48f550a3910462c2852706da13a425b84b5097213f41f18721172621445cd86c70e1e10446a48c7680070e8400148c1882623041064b6786c20ad41a248c1896612d484248af8a6608fa452c4ff09fa16d662f8f1118d1029685580a48827083462485b508251afe1b082728b6b0db408888a50d1e19f425b84b5097231341f183a107b231642c984e90a4e16143908b6710a22e6c5c987690eb21b1c1b886bd0f961c3c5c485190a92165420885b50bfa18e477585d71b75104e624820d0222311435f841307b23162209c4b9096e3c4461d90a517ce011401490ad189e07dc03f836d114a13a429384130f7e41a462644138d6e104c3d946bf988a42945f3809502221a3c0eb867d038e12d41ec8c4d01da31642c980db0b0a231a106c20d18a21afc62448a5896e12e427f84fd18763c4462246bf82221afc6278467012a075c0e384b5189a22bc4608c45214a2f9c07683a71149230625a84b907420f8c5b148af989a02540eb81c7096a12e41d583b1188a2f9c076909c8d7f01fc1b684b7096a3b1461f8eeb084e07ec26d84d501de006c7f28ecb17ce3114626802907c6011c35d875b20dd083635f809503ae12cc0e384b9041a42244608ca907560ec40768bef0d7e08344608ca9180610bc4574ca9896612dc22d48af99ca02540eb81c707560ec465e80ed18120f8c06d88ae98071afc1068c031181229606d88a499370f8c5c248c1a1123314669842f012a230427883de9183330404a81d70966071c7f288c08fcf1c240a947c18f821f9a648c0311567013c03a420d812a0f7c8448ce7199202540eb81c7097200fc278837719b63f941d580ed04191afe35f8ab298ab14cc2b04c2f87c62e62601c467096a294a460c0ed199a2fd235fc09507be421c0eb84b3038e3f9c0768c03198a33045fa86bf01b622dc25984b7081e2302601c09503ae071c7f380ed09ea00fc1bb83ab210e12e46018ce719b6) (ReplayFast.packedGroup 6 0x424e341867b21253c7e34f8f1f1e512c6634e815f1ef1236e08b88da8e8b1d143938f6a92b3256458c82f91239235e0f281e111ad2cd659a911116b12c5e58b82ed12ad46be07f812c84971c941254b238d3e1622490c67b0d1217462e8861492170efc1fa41659216241c4a9816512412afe5548b23175e059455f51ad815202bc48a48db8d3a236c17c916a9e1707040e880ec91b71c144908f0b11b546760f281e111b52f4630f815f17a144ce341816f233a0c9a5e8d1330c852c664ac8b1896ff2f445d183fb16fd46ae40a8fc4a353012410a4f2b89123caa24cc4991e75468634e91a0a34f467401251498aea0e1c8a451a5821610aa8d1c1bf097d44ee34186892275468634a8b5ca33f24d41fd8940a1db1a44347868905c60764876919d8d221a3c081910ea3371a7c1ae51998a060e728cbc5a30525465606383f4a3271a7487951918186017287ac69d21e9463e2818394960704ec09c8b02a31b24a40ee8992987b04ec61e518b810a020c0ec5189807602d274cc6910d1e45ec89e8e98a227041c18b828e8887178c1bd91130885461e29b823ca30b02340ec51838046138c215518191b6047c488428d80460a34781517f866208ea8b4c2f122d145ce17c916c8de345cc37850e98aba43a28bec019073145ee29b823a8d971b2c839514d8276178c17b914ca05340a430251698d2a077408b85b722d145e608b89f2a2ef107424d847a859304e42f282c8a2eb00741cc515583c20d7282bc1e10f62415c8aa517382c21b228b8c4db09be15fa8b7c11522d707748b5835ca2db045c0f284890f6245ae3a787530dea1c14884516982721794895516785be0b740a18ebca2c70a2c8b182e2a2cb15743325135891244d28b1c1c9064d45862968560a2bf07fc10182dca2bb14dc62f5109a21205525b2cb650c3e1ffe3ff8640a2b712bc778861d0f421ef28acc48906230c440af8f989d9715e47655157822e10da8aac6950b6e180a8a5c14722963f128a9c4a31e0d4546348868f1cee04b28a7c2f3187915362a69008987b079461e514d823a16f4895514b8b5a0b8a8a4d1451f8930f608a8c3ca28f00dc0965145840616b4272514385060b7a4bbc51713ad23ee4bb88fb1202047c46a51418b42177289fc49b08f916e62de85b914b544f6044823ca27711fc0e48450a27304744b451378c3a058489ac6412267188c0c24f5182763d42898c5bf13f91d0e7e9815f0e8544be2dc85b713e51d0e3a186eea25b045c0ad449f893e3cea895d0290c0544a600f801b01a5449e13f8e94a24b051c171512383e63df2574c13d088126c63318fd892f726c44bd89849363045408b8ae892f704744d84977a24625ec4bb5123822a045c53f51218cf61a241828614a23f0c0c30a511d9c46365c14f8de69e13011c1c28c2b9856019a754cd830bfe36123cec32d066e0a523b8c7610ee11e660df847a8eeb103c22046fb9d5205620d5c13906f6179c22187990f3a1dd437d8f0903560562367c0670d771b3c35d511b88fa11dc0b88428a2333bfc80451178bc6110a88ac49708f9444e0db83eaa19f011c867903aa2230fec5a1432186420762384c70902a9443e08381d8a21b0fec552510b82ee05bc2154e6d82b215343014e5f828e0b82038c01b00e135066a08e6d074a397a3b8c5010ee106a608390ec834f3184839418b82c23e6c7d34189862a0b0a0adc189034e062a0abc15b0352055a884c1af0309441e18a8340a20b068c1a25071855a41c24a8c43d0291250e4a8837b12853d460f28f50a1b7021486d5103809a1142880c2b31afd43fe24d8664a1fb05dc19350fb80b63af287cc611061943de27f90730e271c4c28e44c38986349a87ac1e521e70d7482b8604962304ec09c8b10a1e305dc0b68342a1df0164226839aa1db0c5c14a42c98dea1cdc3f982c902aa0a7c30150eb8d9a019a874c6830cf6128433250e788b610ac22850e5847a438e009801900e941960089064a1c3388c14e8de6a1bf0bcc4e450dd85ee271286dc19301691d8638c87611d59435e4e690d71395436618d823ea1af0dec4e850d585e2271a869c37b088543464e389d905e22372867cee100cd43362dc8e5aa197007c05a497b823a25ea864c44502ee11fa12cc2590afd431e0818292a18b318403350c380a20e62860c0f5184542fe00c823c9d3f421c74f4fc78d2e3f1a7bac1e31ee93bde0f68ef69b7f12246df4c018862300281fc4e9207d06f61a681bc9e130fec7844ef1890a3bc2119c243046510862f884209f7f12747df50bd83c23cfa401c49b10051f7e0f787dea177043c15c406f818e01ba85cc4fd09fe38f2857c33f21570d140b58326a14b005c781423380fa14a411942c98bca0b22458c4991f1d229e45888a6a13b05b423d4e618542349a6a2c6890d0616bc7814d379a8a0e9c1d08d369a8b39841d18d44919b18b4466509b80b20e5a5d0c1c903820692466c16d083a127423d48b191620ff42008ba0916322c41fd88cc8a6b14d41e550998a060e62848c05503b142160f480c303b141a62d38294a08b12e406381d8a01307940aa4fa189223c5e3d48786978712bc5e14ecb8aea139267cc495077e3e8425f81bf038611f4341871a99c7168c2eb4cd1810e08fa64dc67b0d061992622c1e901623b1a619c1e11e2d256617782ed12b1)) (q (ReplayFast.packedGroup 6 0x166c13c51f58a4e0eea8f9c02900cd47c61ff8ae2a3df17242e78ecaa3db0d4c2f78692a263016c89851eb8bda18528f4c6af0ae212fc0e183f89ceb39d411351e790ee019447051318a160e627d5c31d1f553e662d382908627057c7cc83128b5316dc89845a58b52169434945f18be21a4c2d48450a3cb167c2ce8692a3c7077c04e81868c7b1874241863c9d9f02fc76751e18bd617a42724f7583ce0bb47c48f74a3bf14cc668458b8aca0ffc2c551dd8bc618128edc13b0bc61a741ae874f0dea1e5c3f990091fa210cc30151178276445a8bfc0d10afa45fc3b34faf83c63eba8ecceff2335475e35086648b1b0e1c7de406d8ce21632035c6a30b250006036800100d543ee87d8a36a3a7141c34951bb89a60dda2dcc5b92375472e1ef91c389e20dda8dfc4f906ed46ee4fe8a590b7e29e28dcc51713f546de0ff825ea2ff2b3c12f51759eca0b8a8abc4d106ed39be02a83968fc3079c1af47db8b7e120c2078e6e8887159434d85170b1a1f6c3f087970eee110a824c4ef209215828a5c5a10849450e26e9174a22b134426c8560a2133f64139510380a201ca87dca590a2e295a873c1df013a062a862c52f0ac1424e34186770b2541564d681109f7f299c539848712dd08ce29b82329f7318a488a4f718be6450a72fc5f92295127e314849e9c7f17e472f44218a1643ea0a0c14108412c763188fbe957f07ec82a4a2b86aa3dc2514c051220505967a981648447051c22d4165844605948e547d78cbe0b0a0b2ca2902ca088c50890e3060228ac198833b21261a4434787d703e2125c22a80e502f23a947dc4a11802a006c03a47d782ca088c49090e31456424c3eb856f0ae2430c344845b006a01d40a2801b142128a63eb8573044605940278a289457163c3ebd1b70fad28a619b90c48faf059411188db0446059401a87d721261a2403a801b009a28467828f5309361354873497f9c7e3882490c017003a01d246dc0512131204601891508faf059411185cd89e23c12125c1591dfe0d62027c04f238d088e1d881648427121453341659ea6059411191ca82cb3d4c19d833722220b9410985730b1e424c198896f145a120424d816484470cec10985cd0446099c7858f530b1e092c3eb8481066224843f688da8faf1a0c33d8665107e46d2125c68922860b841b888128447084c133858f0ae60b9484984810662088c185845908ae0cec888896f093605945008a5511ce28445148811145505961ac874f0ea61d2c37a87050e82059455f81172211088e2e682131d2215cc2c7917f0662424c24082b305ca099c348868f1e1615c42b183012372083c11191c70186421415a80ed03b607c43eb840d0496126c4bf8b4d152624a455e8b1d022e08ac6c6497f86b21d3c3a5878d0e8205948ab8abe8497264c1ac89a712fe1d2c05f824aa3731a248dc48db92de444452a8a2d06b229c447988db0ea546c60f88ec6a34f14141104b0f827204ec58751a59446290417c88e88faf0c2c12ccfc508b908ce2828258842735242e6833723a6275419b826b0afa08cc51e91bf23ae173471f8213234e0c142e691d3234e0c143eb85cd23ae27548d28a6e8faf0cdc11985cd04d615f406280ed03e207a42b187d684673524119516b822e45aa3d7c9c911ba0be44ec4233a3861ebc19b85cd0d1246c413591d7048e031407681f1237627544878e3f1b9e08cc6af51c39a92470a8ebc25104d5470e3d78213842646c46ff86890b9a0cdc8ddc9212385243e4878d029c7f35941218dd4921f090c68947af8b9a46c434487af08b246ea3d7c5cd2362084c06a91a7060a09ac1288e3e84671ebc48782329c7f0acc4ea8a6f234a0acc15a8e73048e0e7c69283ab1c7e019c3668aff1c6641cc6e551bb9e160cdc8dd51d5825a0b0a3ebc7d71479474e0f8826b23a3031407651c39e16470a8e7ca75145e0be447a51cb9242118a109c56306760cdc7a9826b0afa084c2a087d7a37e1f5a109c21323933d4c51e50c58d12406e8d9845e9e6f079479b4ea18102406a3ebc96f14de1f8c51644c7828e1172109c65f066e352434485cd23623c2c10982e101aa09ac06280ed03e2131a36dc0452189131e490839f08ba1fb421e8d5f1a2e37f40148f09075637ca109c2b30b9a469c18284590bfa46c431c82990cc60ad4278826b018a09441238e911e160e7c06a83ab06e60f3c8c8809323961654271802501de084c26346d180923a82263cd271a123484262c43514a9084e73986d1098e131426091c900ce1b3457f86b70426356403e8dc08da3472403386d30da21f5c36d85c31ade36847188ddf239b01f40bf80a0a39720fc5644e259c4a366c2198e30a34f469c2e691b11e161a2413091bb861646e615282e28b9b17348dd91b907b646d47ef883ea39301140238dc4a377163c2e6c3dd23761a0c33d8f5307b6199419b85cd107e2b2413551c78a0a3af28e2c50504aa3af28ddc3712375470e17087eca383165c2e351bf94de46f61fd8a4aa37702bc1ee91b90baa0dda8dcc6830cf60f6c33251b78afa469a8dac5d52369204e34886830d1e1a2440951b58b9a3c0a8d9c30b054a44928d8c255234f0cdc13551a5a34a090c6ea85851bb546966b585851ac945fe29b917ea33b080c8d34e3f808e011471f518d8b5a469271ec047008a38f2888d19d2319) (ReplayFast.packedGroup 6 0xe440e58b6d8efe11fa5b1d13b07e51d8e3b184ad092a294a3bfc62d0c6213923b1c455041212c47ec877b0ec633e45c54763841211547ec877b0ce612c40d68cf9167a1d8c49e47718ae21c6a3b1c2f9232515461e6820900e6321c25884af0ec60efc2a88b910ee22e5422c86f717051dc61e6820919e61d8c1df84af0aa212c45c88fd9167e321c5c184af096210d449f82f90f0915462a88763077e0f341048073190e12c43b888bf08ae2e8a3b8c4b108a6115437b8b8a8aa31d8c1df83cd041201cc64384b119e61dfc2298fd90dee2cf449e8b5f0ee215423bfc77f117f12c437b8b868eff33cc2588b870b6e16f42178435174a1dfc57147ad8d4645923c2c673035a06e433490288ef719cc25681ad0cd22ec44a48b4b05f243ca3b1c3cd06f21dec7ec84530ec608240398c87095a33cc37b8bb10ee225245b78b4b0aa333a417c84450aa20e8c65b477b879a082467984ad0ec62f2c643877b16ee2ebc2db85bd085e10d45e68aef0eff33a46298373067641323bdc76308291dc61048c871e2e0f3c67d4765818e0fe23b1c3cd06f208240398c87095a115c22a8baf0def33cc21a854d98a60ea601f837686f3082464384b1095a06b40dc84af171e2eec7ec8b510ec62ef47ef8f8f23d222fc4da8379129a15345df845916ea2ea4032811702a61bdc3b283a88a9b15342024763895e12b45dd8fd916a208246438763177e2ea42a6c4ad095e2eec33981b90cd216dc5e084a5129a26d408b82f90a9a18123b1c4ad095e2eec22c884d16ea100445f475797062e542db8b968d970cdc13445518ce606b40dc86690aa1171e34483ed08a1122e5b78b7b0b6e2de220ac39f08c5100e00b802302590ed65ce85b7173d082620183b5041201cc1d5901306ee0f340208415074e2fa220ac585244631aa201c403076a0eac0398377008231e2201c3b5075608242c28c8700e612c420a83a708061dfc3d59209086a0ddc01f8041186d10561da83ab00e6321c20a843520260ddc01f8be4882b321c27582090b0a18ec03992090f561eb43e887eb0a9213342e3829904163f945f443b5841216142458415190e12c420187790efe1ae43d583b51966482421a8c43007a319a245c07309151056039841509170e841d38fe517e1105610485852446105410485850962486220ac3cd1959101625684af17510ed61d0900a841308241ee83d9079e01cc6438405076a1de435c8759082a102461484350d9510567f284af198e2fcc21a8385188e32b401f8bc6876b01cc2028fe5190e105421a848b0ed21d6c36583b517ca00fc1bb839f0756402c5f846cb9fca12bc5f08c0b070a00fc5e38c1889173f9425884ad0eae30745f08c0b076e0ef41d3803f00f630541bb83ab1832402c7d9907d0ec6091c3658c12882b30a41da8bfe880b01cc6438fe5080a10543c287870ef61dac3d4848b0eaf0ed42048bf2891712c45f083a7091510167f284b1095e10146128be1074e1dc460c900b0ebe1d743d5877d0ed6122e2018581091510167f284af080a10246618bf3074e0ed43bc86b9070a1dc465644059fca1db43b487ab0ef60ed45fd8bff1fca12b4246817b02fe2f9401f904c876b12c41da4209841230c43ab8073190e12c42578fe5180a0e9c06d84050ef21ae43c18385082a32ec676877187562db21dac3a718f9082603984af007608243b4875b1fca0ddc60283ab070a32ea104c3db07a200ec0398209199e0ef464984b1095a0ed429284b1095a12bc6688c5f1e5e1d9c5c78b6308a62e623abc073096212b42578fe5180a0e9c62b8c3100760f441bb8ccf075632ec805875d0ed60ed41de852519261d5c6458c5f048e1dc262bc0731fca30141d38c870962036c20287790d721d6480584091976333c1d583cd06ee33dc01f843518ad122e25884ad1852307424583b50c7214942b050078a621392673c77d0eb931f606d840498eb1d6c8054c0f8b1e1a4a1dec4b1095a020429583bc86eb12c425684af17760e1c5cc4073990e13c4607807319f60e841d38cbb180a014401a8ce680e713e463e839f09f20e841d3807318ea0dd478b8c6b0b2e12b425792070eda1b0c20a841b086603bc63c902d186d320e90391ff241101ce1d383a1073e01cc63ac4d109f22fa4633900718e901ce2c283a707420e7c26b84d1095a12bc2cb83751e2e0f345ff8cb300a2430c03983c30d86486c0124c0f89f2321c9098c0f243e320a911c4b1240e100c910c77b0ed1487e2c284b107a2100c3bc8759240e31aa90ec6a90b25486e077841aa433402c3ae877d080548160289204990713e42788c82a42f006c0964feb876201da607c4f109f2135425884ad1906303c2c284030ef21dfc35c87590f56402c2048c6718d60f3463c8f170c76123c63a817f1fd630da881c035075a440a90ac4ad093a128c5bb521389f231f2908c1a1241b0aac0974409896212b42045209895a482220ac4ad095e165c20a4f17895a12bc2cb842f241a3c5c20a520f942204b2906c4ad0c7610bc245520b803610a2904c63b0915321e6a48c86a40f12c4256852707691e0603386d70f0148161d68074a01712c4257900a96db11145b6440980fe0eda039c4b10efe102406a8072a40705fc2465201876e47fe3ac87a6a3fb1abc7404381808e0e028fdc77d0f8547e62cd841aa3ef)))) (q (q (ReplayFast.packedGroup 6 0xc4c08d81cb10060754255807323ca0bd418983bf07e60e441c3811b03aa12ac03991e50bda1a4c31882108627046c0e880730d1215e42ba83f108a21684189845704210c4e344811b03a20fc422880730b42072c40182f589ea175a08dc11b05ea0e1c48542f582360c4c17a846302361a0c17a890b088a0fb423f817102ea127c83c857d0ae215d41c9815900e616c433781b5035a19a424d85110a2a00947f38211007e0ef42e5854d074e255c4bd8be48a2b218c40e8183104114465c089350306267220ec4f51d95106e26b84e30bad0bd667c811a84830be473683a721e908c61568e94830712247cb8f2a82370564039811b03061c6c1fa8575070e084627a8377002e13920c1c4ad0a2a046c0ac818300e505662bc839107f1046e0398673095a12ac0d681b90cd2168c20e85150a22046c2e5861108aa2bbc74a895316260ba45ee8ca723ca0e841f68c9e823712b403985a10b46165425584af02b2216c42e89550aa247941aa835306a22df41208bdf17b62f6417a8ac5162a2cac10880f90836046c11890b08aa312b45e580730b4215420acc0730b4212ac0ac846305ea47942a8c5c703820f3425f42f58b42168c2ca84ad095e0d3c1a98b7d17be2f6c5eb80f908363fcc3c58bdd0e660bd446041598cd206e40d684ad0ce601cc28885a308c6056425688f082b312b408b811d02b20b9417c82f11d2a2be45658335130d056603985b10ce612b40d681b90cd2180c3fb86f902b23ebc02f8f3110de3c1c1ea91b08a2b114c53345118b4616c4288441d80e6168c2d88673095a06b40dc86690ece1c6c1fa8571070e1074288cb7708aa24cc5bc85112256045c798899a8a230b941788e951609107603983bd095a15345e4885710b211545e783a70a2a144420e85951fce2fcc2938f67240d1076039841d077b01cc2d085a30b2a0ef22a6c0730b42168c2ca83bd0b0a10761d3841d0b4213547f3837707b22fec01f8bff08622f9220ecfe718090ef625684af1996326467480f908361e1c3b59207077a102467d8c8f1f6a30b20c1c4f506ee005c0c1440589de401a1fbc4f500e50dd60b8802486270efc38d427183960fbc23f4209895a299a0c1c3c109c901ce25884ad095e15440c1827117762e643b38073088a0fcc8ca857104d901ce2a88183096212b41388b99095e2eec189820900e6321c1bc837519d210cc2a6437987e60fd4344831183a21142138c55107ee0c4413883ab07e60fd434181cb08fd09c61fb855106f20fcc2a883f706f21bcc24d827086f30eac188427186220fdc18981830aa201cc64384af06f22f142db85bf17862bb41d585710ece4654890827086f3107422b8ecb10c216dc431431187ee060c2a88073095e0c4420287570dee2f1443183788def0c4c1048073190e126c37b4757895e1c6c1f981cb088a200c5e2440586220fdc0c1855100e61d5c202871b16ea072c431862908fd10161fb855103060c4424f840509362e02202c5510d0611fc1fb818306221d5c5b18393093e01cc3b184010936234443184048ec715441fb857103060c4424f849b17a51d5e24f84af09362f12188c18308b6154403983f7062220445ba43118aa20fdc3b18b630896122c189818300e606b434190790622212c4ce8b211d9616bc49a8275022e4562188c07303060c4c1fb85510eae12043b1848b16c6112c3419079062211fc1c984010f0a1014408c01706ed10160b88175037e101401243118ae21a0c0d6885f165a26f4765831112ad1e1634181ad103221c444e8ecb10d20c462d7811706211d8e039855103060fdc22d8445083a0fcc8ca85711d96212c40c840110bd1d5e24f86f3088a116a379c3f307ea1a0c7c9449f88ee11e43418f9c87ef0c4c0c1820900e6321c25884af17220fdc5d285b71746115c45f84b1030612bc5c88c8706260fdc5d285b71746250422b820900e60ddc01f849d134e045c629448b82ee3d321fbc183190e01cc10485510626126c258849f134e12bc2588b911282045c45f8457174616f43c28ae305f20cdc5a14313830612b45d7818309622e1c039855103060c4c1fb885316e90fde2b886830d1201cc2a8818306260fdc4298b7117663b2c200841d116e44ec23f85af018e0e4c0df8175233a10160578f051d8d0fde25884ad170e214c5d7838716ea44ec1bcc41d1d950c4e0c184af1755060e25884af03060c4c1bc8cf917050de61fb8459041201cc6438379097a1bda1bcc3f70d5612fc24a83138306154464384b1095a06d40d68669095e2e3c5d4894d0ece2b041bc84a3090212844da8bc1022e16fc575831316a23cac37f8f20862712b40d684af06522c9c557822b06250fde0c18209190e12b425783f7177e10144a685b70b7a2f0457584a5136a045c3c282f9066e2d421fbc1830aa2321c1da8cf9096212bc3ab43b58d4a2dea0c1c20900e6321c22987630dee204464380730412154422984550ec62e742568481092a128c24583b507ee2ef425681b5035a06e44aa89bb1192045c03281530de61bfc48981829023321c039820908a611543b18b9d095a19ec79886f7097a125424583b50ae22ef45e789551376100408b88c918a6031c8a88811006e03b25decc87095a16dc53643b5896212b41da4b9d89421bda5bdc49723463ee2188c27506212dd61f9871b088a) (q (ReplayFast.packedGroup 6 0x2b16303860d0d252b062f5850c8a031a64845835a842314041084aaf890a12245e64aa58406080431a8326940307948ec900892a7179c4a949a9a3d6116a2e8c6a10ba126964878d24932317bc17046c98d921bf40c0461b81763d1c8f14183895a045c0c146198c3618643da4441881e11040d78eb48c07179417786029317125423b498788ee06fc33b84be8d771aec034497b83ca466a4aac69d05f245aa4a9c40f15d1253e747906a9293151c7ae47e1a01e1f824a2c1e102c2061249fc1cf0d2524f615f8344926b17bc16e492d8a0246a2493c45b20ee1142492c5471fc1246e7188deb053a37ea48cc57107e5244e13f85d491b7425440a81070269236618185ef06a60b7c16e81d30286471434947ff8c3a3bc434a85b70f3e1ffa238c69308e22162464d0f1063e3b5a460c08f079522fe2b888da91630bcc1748a008a5b14b42978692915b16842ef432185aa0c82455c4d320451bee2f3813b0df63d2a24dc49b02690f2606583c8913f17242e784e484f7166413d43c987921c6a44ec5712331218e063877084f3166414e827890c3272c43a806511b9217e2fc912490bb18cc193485b812214f411e48598b4a10aa372c4f50bbd16e614c85b88317121c0c5458ba3563a521f4c4d309be177a06fc7530eee0ffc2b280bd07d202f41ff87530ea21b943ee80df0b1602542a083de90af12dc7b648558b4e0a5a429c2531d79213e18b8296909713bc455406d8d361d3c3a887f30fba01b4302481d8d3205842438f78903317cc17082e305060c32405c4811fb1200e61c8c1b19111d8e11c823b003e1d8a3fcc38723291fde26884db0bbd1fc6110821f09b242fa3c5c239011246123c2c1df1da11dee35991528ec7136426f829522cd1d5e89789fe8e6746347e2471583423f62378ce9508bd1b460f28f888ce703e48fb466f83ca476a334c5471e69197610091b68c630d4c09f910f0bab17bc16f428185020b6a2a8c6990d2a0bea2a7c2c713d5144638a906c895713fc28e449f83ca079c43443f18a52153a13cc4ff058e147c3df8aff0e5608540058278877b1b7c7fa43b59a9231ea120c1f900fa1ada020c041237d08460fb86d0838b0ffc55241b98b2e10620dac97b11e906b6242846883071bc40aa411b86aa15ec3494073896201cc08d84ad149101ce24f811b00e616c433984b1035a06e433484af092a3f640c1845308b22e0c59f8b95127e0be42888603134a1fe4458875523362e4a0c1c49f092a3f6408d80730b6219cc25881ad037219a432e8455030624945a38b3d036a262c28882e505ee0bc4568823115ed06d624f84950cba11540da80728307127c32e8455092a01cc0c181b5894a0ef417a4183893e197422a84951fb2046c03985b10ce619bc25881b5035a06e433481c5042209045c589a903062512120c49f092a046c03985b10ce612c40d681b90cd20ed412088d8876b127c22a8fd9023601cc2d88673096206b40dc8669076a090449e43b58bb616c4339866f096206d40d681b90cd2060c4a3905707e20b9411889188307060c318421196be2dac2a88996838b127c32e845500e618a47be81bf22ee1f5424f865d09561a947be81bf092e111c0e280730baa18a48bb83b5078a3d4c24a8fd906ee0844852857b04dd197624f84951fb2046c03985b10cde12c40da81ad037219a4257884f16c22e0c59f845f0d562134798893f115a2694200914f03062e4c5708b97236a3e0a320c2bf025d18c65c68ba716920be4288455196d245cc4964497892e04d21bac17506e9144608b912a893f046c2588a4a84e309c42c94209841218fa1fbcf9b0c810c4649a8957080221a2138c6a90d46175a08dc31107ee046c33d867700e618341df83f304e2111422e431182361a94355831087ef12b4533811b0d4a127c2fe831186220fdc039449f8236127c08d8073095a18345e5449f895a1aac53543f787ee175a188c11b095a18c42a886ab14d6154403985b10236168c31886ab0d66127c256831105ca3a5428882f905de246a288c92705e22be2188c11b0aa21aac03985b10c621acc24f85110cf219ec2d08311070e19cc25681ad037219a430187f70df219744938b33225639b47d7811700be227c6228990893f19cc25681ad0cd212bc5a88bbf093e414237bc6411eb2413a32ec5b10ce606b433490508aa318c4256811b0cf219ec03985a1095e2eec2a883108c6301cc2d0811b0cf619dc1df82708aa30e1c306846284e30fcc138871a86230c441fc411b8236154452a45c7822a2b9a2a8c11b095a153667c8a528a2312b422a8bb108a62dbc4a480730b6219cc0d681b90cd22d2c288877a8a2b180c78d87f08a230be41d38e6c893f12b42578b5105f225320eac6611fb1046e0ea8cf902350fc617790568237046c25684af14b90ef62cf85a121390c4e4db8117129d0826405875506bd075608d84af14bd071631484970d26071425f411b80e612b4255811b03860754063831304120ef42298455097e2de44648401179e15c48f2865d0b250ef603984ad095621544628bcb0bda115c5bb8401179215c48f286930b2613bc29784e507220f3c1f9420986260ef410443ed89de164a1dec5fd0236070c03984bf077a13d41e684a120060de21dec11b038612fc2fe81d500e612ac1f8844b23ca1a4c32582f48627) (ReplayFast.packedGroup 6 0x32241508c3888270b94345867d1dda02cc20983b4882f1d643c184168ce70b1c33947d385d22bea342c33904e519062598af08ba712d425b88031d8a31da0dcd1f5001a06e20e9c5291d4502ce0599036839f174c5c340b3839e074c21880b30c8230d20e9c1cf210e02cc0e98641189d074e0e784f50166074c8438fe717fa335c3428c2707a200ec662837707c61faa342c1d70966071c04a817f01b603b443841cf8fa61204342867d0cca0f3c0e747d3816640dc25984b5155e1f4c24189c08fa712d4259870f955e26e20e7c0b3096612d481b81cf041a1c3c557855d17911c3e25984b5137108362418485138215744de41d38e1e121462841cfa06e074c25984b5097208342428b9907f62ddc0e783e30fa610bc1d58cbc839f0f740e7420da06e074c05984b3096e12d438783fb136e26e44ce840f0fa60f8c6698cc5211208323e9c7d3041a42243f5c3ab19611f4e67890ad19791c3e25984b9134d074e0e98cd721123394106c4351869074e2178ce4839f307c0bf820c816712cc0e987d3129e2b9c3f587d3100a334c3878481039e071c41681a501660a846368c411941201624081cf038e20b41e881a48fa712040e781c7105a06943e987eb0902073c0e3882d173606923f5c8290766074c24081cf038e20b40d286850cfa12cc25a8ae7175e119c3f5880518ee33c463f90b717cd201625b84b5084a3eb440248298e1e12040e781c7105a0694218894f210e1f4c63b47eb876612040e781c7105a069484387d310511b9e05e85650a8e1b9a387c82d1869074e24081cf038e20b40d2870f055a421c15b87d3186a41540e9868b05be12cc6318c7718ca10c41638b0c8e1f20b461a8ca90fd600ac1d88beb05661c3a3f5cae9129e0a6424081cf038e20b40d2817b07ba211c76d87eb0e1e0acc152884510023212423c2990cfa12cc25b868b024a117442382a50c292ba625984b708b6253c24081cf038e20b40d284b309720f441d58cd319ca3da465e494f8902073c0e3882d034a12dc25a8c35086a10c467890a7084a42b47ca83d107ba30bc64e8595197a0e7c6698ce51a0230240fd836b008e044429383e309d222945eb4847896e12d4077842717c521162ca85970b323bac64b483b8026007c098482d833e20b241cc48314cd20b608790bb041a3042415c1e517fd20a6636846718ed201625b84b52112429c8a588028b6b011402385b484630adc118444190121d2440287970881209e2f38ae8903f1644607481b8aaa156c27248178aae157c8f045d387fe2eca2e5c5d30b9613923a1c2670fd91b2e07f82b1026119b64a783848ccf09243368f56802f199c00b88468ccf20a44138669048e1b2a00bc81b0cd220a44138247002e207c19a8268802f205c0f18839104619a405d8829104e0d34010801702f6027405a8b830cce0ca43a1882a8ccf05ec31c882d06822074333883a90532c4c172820303fe206c17b82e9108a24d44144b13982a19a458a83610656208c5898bfa982b008400b80b50cd2091c0fe88171046207c134809d06c2357a609c62921fd302e6e682431bdd30161218e3697ff04ec6244bfb83fa08046e74b2782c22c9a5fbc6ab1e610e76229839c8e8b08ac3a28fd297e71acc7984be1893a05b45f04bf180b242425f4c48721cd2f960b381a497c307a47534bdf819e00925eec21722e92f6e210876722612f661ff888697af40bc1c14bcf8b1644c471f4bcb8d1219ec30a4bc7823a0bcc09d911906b11d8605480ec8a4700fc7f445218ec224b2260c52309821482281c50323a52f0e011801702612f061df885e8fbf12543ef4bbf9ab2090c6e04b9d81ea166455f44dd8cd2091c10181ff09ba08045ce4bbd82ca2a925d3c4871e69092e0f2824a97470cd419b84e30406008c0fe84d7002e175c8ea4b9d85b6459c0e48681064d24fe0e6893e91b31ab446c4b6b8d3a2daa489c25116c5213e18089128aeb041c42742818c5244fa09fc13f05010f262ba83c880e701cc6254b9780e62fda5cac07319b92e4e0398cd8971f01cc6384b8380e630825c0c07319c12dee0398cbe96f301cc66a4b7580e632ba064c2470cd203225b8c487226d0b2617582c896d70be461e4b6983ba3caa5b1c5371d3115e62bc914896c30bcc8b74b49874a3c225a3c5a11d3d217e063871a9073080c0ff8139027620a442f8838965b01cc6464b2b80e63252593c4871f512c863b58ea0962b19a41238268962708ac4154b05892a3f6257cc85f08b92bde6cf829b1bdd2bb606a82728cd319a441f4aa58d463e0a418cde71bee0a6c6cb482582ca0cf2334c82515da20c41308f53018a197433d8f071e62120424a881f108620b44118847107607843344835840608040df81c3106a0c9a418c831104a1acc57b48358d061972418c82515da20c425091089063209440884591e62100c10181fd03fe080420d88311fb212fc0e081c322ea0c2c161881f106a211c6df8826906320945528aed07b20f6c4184af795da09ca418c81703fa0804411884310620ffc4bf481189ae2042576c1ff040215cc12f81c30d5e39ec25f4aeb8d5612fa552c0d10afa1972492c34b0bce1a5c8ad47738d2e2492333c1771549191e2bb825e8c8b191c333864487d70dec3b9879307d619c48694ae19d2202b40b34ad1888a3b72565c6a91e1d))) (q (q (ReplayFast.packedGroup 6 0x45f2670cb0304953376808800099b307a4197878a99af1b746754cd58a621c6a669cc5105bd333e01f91c28a5f14bc31b4ccb811a4362664c88b00ca2902663cc5105c5331629f84e4995b0d146568340998707a41a04cc1811a08fa613c1e9032602b43c08c26997f200c2ee4633864e18bc3194cbd8a8e3d1265dcef9176932de13f834095a3151c5684c7986a212e42e2c5c518f132ce31783269887310c3c54cad854a0c9a5aac65f09de2d16296856095fb14ec65649958c6a43f237dcafd16aa26545a2837b03ba1bea658c5991ab932be2af855718a10a1605480b1004a0d040b7828489c3138426b8560829300640a44cad863a08ea655c5a5085132a61e1871a889f113c1f781d8930b02744c24ca797c218da433c6ad10cd32963568f12994702cc1cd4ca1927a087a3f5c1e90349196e33e87ea8ca3194432d4c9fa236109264ec5590c9e326662884b8992f1a0418c82de992b014c1124825904a0d0214fce011bc20a7c6c842079cf2081c00990a899270b8417182a5061917462f783010ba1323e35087c0985b39e41038011185932362b982470cd20d5435491e10971322e1768a0e9913077c4434c85897219f4628822498ff0b4c25c4c7d83ea0c2c16881d88fa72b4c3e98928850b0a141934c7b8a5e31e631784e498ef215c2fa84e498e71a545f44c719352118a636c38d0a1931866308068986b2bec61a8b5a98d7227c5e54c6989d617fc33646338c661392633c5a518cb0414214465b8cb612e2631c31b03260d0262bc5030731314e6958e51074a390a628c5f70be61392627c77f06ea11f2307c6090c1e12e20a4c01f0291312e08e8156988f3f6422e45fb89720c9c2d385fa98870c6c0ec4c3d8c9e196425c4c398c16184c25c4c3798be134c75d4bf197e2076261ac2f1125130c60b29160889f016422741259e2a0492617d1e10c2909e67548d76816b17fc2758278810b021405a4c2d89a20892614c20f16fa169c16b852d09c9309e1128167122a0762612c6810cee1852265c4cb0a392fb65f68d9698430f8c60fd06f183b339c2034c1b8292076260cd1e10c81305e1d08e0a982b11341cb4c11808a13fc81e4c0f81d2038c0ec48ad89ea22b2604cd6d09d235aa086c1cb03a20432603c6250cc92ffe2b28f1e97fb0d1488382c297f70dd423d4bf98efe11da3dbc7b720012fd623c8ed697e3040c0a44bed8542388a343c68708f92fae2d3829297cf0fec4d3493f95b62b8c1fd8af08a7314e41e5447588ea24fa5f1c77f08f91ba63148178882f03dc0bf802d082e1ba40924bd78b2e300240ac8150f6f3cbc76241b989da149c1b684670b2e1edc267876b0d8606e21e3c375078e024a5d9ce1d02fe35925cdc3c708f12dde6b08e0b0486374258acdd91ad2090c717417382e605bc0124b13910e0ff4525444f889e3e1a586cfdb01d92ba60f486928fcf0d2c09c87e695a3058434b84871f4e3ccc75a4ac587562b42515c5b7091219124d6c0c904bd253e126885a8ce70a74339493d80ae014c0ec45b5853e43020c6c5b5031a076245ccf730b42115c2ee48b3806216d2452c08d03b1219e2f7911e87d313bc82d83e90b3a167c40f8560816702cc5f845038166140a40fc0b3103d21660598ac490ab02cc7cc452d816614b2238c0b308e1211e0598858864302cc190484581663e323c5c0b30f1520b60598854823702cc08d4631816618c22f8c0b30be120a60599068900b02cc8c545a581661692401c0b323c91fae0598e748f8302cc8f6478181664212376c0b320f5169e05985a68da702cc7dd469381663f02082c0b302091a3e0598a2a8d1702cc752425d81660972313c0b30c4d19f60598ee88c8302cc76645c581663ada2dac0b31d1913360598e76897302cc34941d9816607621fbc15f0c3e0fda25bc65f127912d61d183e3008e1e0420344b381662fc41cc43b5816607fc32486530aae3bd21bec4eb0f82171215cc02d1b210abe01580db2399075e26483b88013133426583b900120e0a0e3c4cd077104462d19070816742d415780b3076a1a3c0eb867d038e12e415c8beb182233fc1e6811118d231b41be8c8518e603b42c988b286fb02cc1ec83b4857302cc1ed83b4855f12cc25b845d055e1fac33e868b0c290abe08887eb01660ed4843868f03ae19f40e38641055e32941ed83d9182e328c0768593117232aa157c1c705721b4c4d686410b6a00ac05983b5210e0df40eb814f00d21b3457f906d058e12d464b83db055e309c076886719ad12d625a82b88da70e7c02044b581ee053c2da802b06fa02cc1da84b3096a01a436986ed024205ec8464641935a07dc45280b3076a421c1be8bfd079a01041b783d919922fd45fc839f180e13a42c285270c82147415787bf20322fb23f5c2c120ce1a3c0eb867d038e164c07686be8ba7136c2ee441380f608f21bec37d05323cf41be841305321a3c0eb867d038e164c35f8205220203b21bec29901660ed438587eb0ba6200c6448c3902220df46398433074202cc1da84b9079a2d7c1f18c6c86fb10cc05983b503ae071c25c83db07620f346088beb18e603b41be8c6c900712dc25c8c6919820eac2688cf48fd702cc1da90610827104c3728c6486fb036c1be441388261b9614c820a8827104c05983b50fd6198414c8c350536318c2d186e48fd7) (ReplayFast.packedGroup 6 0x2bfc49682c519ed0b3e0018593059e35242638b76859f000c2c9856d04ca160406a82cf082617f422c90e51a923f9460e897f19e2139c27e851923f6102a209c2cf082609940018593009e15b434482671a9200d41d890e51ef60d1480d8ced101e1fb2167c41304ca000c2c9804f01ca03ac34886830d12099c2c085290bfa352425a8c1d098e33c427484fd0a321efc35c87b510020cfc855834522660c5c6ac86930d163ab41678950900313f41b582b7054a356c6268cb11add1ed61218dc11d5a10f485944c784ca131a3adc3b121c514a61b582650006164c02780e501d61a24133858101aa305c6a48abf186e0c3415a8299056e0a9467884e909fa20046ad81f90a5235646b78d5d0b321ed43ad8ead087a1172400cd490d22090c7478ddf1b9a363407a8599005a0f3458a817f100210d48204c37806a35240044abf81ca03ac3489187011a3a340ec441384ca000c2c98165009e039407582670b02104c363c3b10d1212d401a8075060e3f9402684d521d9131e01a918700321e2225acfe70c29104e0b28d7f183a013c344830d006a39d442d800999da1fb41d8880e8007099c13285810cf219fc354841301ce000c00483219a92382a004cd3900123524142ce2101aa35246ee83d11c5e385a004cd3901d2038c06a8201010e216c62f8fed186e13641428047064200ec6df8c0f02de00948c882211c42002470b432198be136461b8fed010e00ec25a87ed1bfd0a167f68c5f09b2021c10080e901c600ec1908d31096a1fb2001c41301ce1abc35486a30cfe19dc33c826704ca160455f8d490006394406a8d190076374470481f909d2131c62d83d11b26380c015836d010230446e281ff19ba303c0c986c5068a0d046f1828505320adc18780f500863834360872f04f5131e6f984c70d8e303a55fc58104ca099c33c867f0d461aa4357841301ce000c72880d5157e352462d83d119e6349460f8e151a263652692c0d518b6387c6cb8d1389d200ac8674cf39a923474417c82f1a253376168830a957f000c72880e901c6035455f8d4919b233746078c1f07a21b1c6fa4c1f9c5e0f8c60f8dda8d8f1b143634cdd81aa038c0748d49098e37f427490cf0056330c6c844c7898e1fb266cce1f1bee13a427e8cdd029e365c661c19f173b13348a34abf81aa35246898d1d07a220be7178d1a8d8b064c18b83408007394407480e30006021c10080e901c600ec190cdbf1885000e62f84d9186e3fb4043803b096a1fb46f98c371fda317c26c832110b603540068df71bea000c6fe432184420c848b344b58402459c1908f4e88271aa4351867704ce09942c080d5182e352441784b508261b147198b77134a35b401490cf0bb3139c2758e37056e176485746c59c16216c06a8e331c4234946108e16882712d44178d4904ca099c35186a9182e160406a841316ee26943628c091ad6433c7398731856a0c32362c0d51af1104e785867f182e035442d84131ac2382468c8e0309d200a41b6852700fe330c6f181fb1822371418582c5061a407414c82b519b238346c983410b32430407a830f0e622afc36284fb00863af2209c85b1e16305c06a830b0826358c6818d65184235aa209c2c506d6216c33f80d51ae635d46618047005213a427e830d203a0a6415a8cd906820c3c74c8cf31bca365470c81fb218203d45ce87310a4a104c3624e9990b6383c2938cc31bce0c3480e8299056a33647118d9706820c3c5ce4e6d9ae639b46bace1f19e638526b9cd1b19e6347225ac82f1e16352413282670cf219fc35186a9182e160406a8d73096a38cc5bb89a51aea0b7c6b68029219e139c2758ce31c6d35d66a48d74896b35246ff8f0b096935ce4178f0b1a92099413386790cfe1a8c3548c170b0203546b98b77134a35d416f8d79181235ac86780271ce639de07f82ab026135e612180291cc6376a6bac6a919ed35ce7858d4901aa216c6b984b599861b1a001c0030969330e18a8cc30f1535ce68b8df71cee35d46b98d791812000c8674e779cee37ca264c3b1099120be132867f182e03ac07280351a923a3462183b10d5219e4133882f19ee33fe5598cfe82e705cc1a04e8f9a92090c7468c4312fe33cc6e94e8d806a01343c44e759a92035473a8df71abe39de6798df49ceb1fb401a83b1101e455c7a14e6d8052398e27490ce9a83134426d85d6982f35046a48e33182e38826a0cd411ca335246a5cd4b1ca238241d38d189ca30e841d18d229a97381468e83a51c3d35066a48c1d983a25fc5bb83a119e134e66a08d4b1cc60e9c69c4d4b87420e8c6a54e43983a25fc7198c8187422dda60ec39f0993438c11e84d31e09101e8d9830c801b035468e8d191a362e2460e400987c60b1464084070ef21ae439587590706002475084c91bba0ee47f68321001a0c3c13e8dee9c5f0f8c20392211d410016002827c9b7f24541854d11815e009260ec0e71a212e265c483e3183934062958d009a570d141a082a51329340604083e320722e221eac3d510c533fe8718915192533ee1a984e518a2169c8b34cf784ce1d0c1858cec99eb16647114cf387c61c84910840699e335ac1218dda982b08e40a4878a816702cc60a81d899db37fc6af82431b9d33ae57e8ce506a2140c672831b096533a60a385f904fe0b8a673c2170049339611d823909b2)) (q (ReplayFast.packedGroup 6 0x185c107850b08ba3f142068413085a2d6c8d081ad08462d5a0d6c64310121d245ab8b4d035a264a216c54106b23d7434c874d0fd218fc211842d0b6e2952216ccbb1375108e243820d135d104e8888b5d06b21d4c3a587490e4a104c2118b9f1d9e2b1a211c20d1f9626ca209cbcd08d227021d7cca706810e16001855b0aaa15741a98267075e31441d6838519a6207c205c3191dae0d0419f82ab17c10ebe0ff820309ba0b6c1a080b11e150e1627283ad070a334a1d6d1ad1e150e167b8828b067d0d7653c88f91466296c532832185f219ba142c003050a0b3e1ec8fde850b000c2ae858f0b2208bc1ee8ec108c63a44785826704ca0eac22e85f1107e206c10885f5043e19f4228801b0f020a1421542cb9006175a142c635068109ee6288cfb18f20c341a082b50fd509de01a9204845f000c2ad8fe4842317d4286416f89ca17d46364043884604d201cc13b049500761a985910b1e154c64e400586a20762001c081000a0074354800300723ffc1608614800705bc001800507b63f7c021416f800a007435485930ade1a0c740817701d2039c0018267073e012462b84b30076006c0c98377228e20941ed84d509ea442c0b78a5482ef19fc348859282df05bc0bb83a71b2e388c21a8e1c82ef389c6ce84311c5905be6a38d0880b313fc389906c803b000c1d58d49000605bc02c808104ca1084133801d19260c2a00ec16f003a0064008808104ca000c2108f4f0e8637fc00280e702de007413280030842004404080191e9e1d0c68b82670b0203546fe84e91bee0e9c52088e91446280c0f2869d06ba04e42f2874f0dea1cdc0aa82cb005630420b7c00502de0f44431416f800a039c00180e901c6099c8a19099072e164c33f86a3089a02cc4028ae1068205bc688404f80760512002c00302ee1aa42c9804f02ee1aa42c98e810bfa001413280030842160406a82111a9225fc71989a5074e13043e386d5045e01146e5422fa3e635b2108d1870032466422b9098831b0acc18641779a92020413280030842099c0bb830b042208bc028818c845f3c2c649421184ce05dc186808104ca000c21091b282ef02041328003084205dc71f82e11e1601640c6c89d0b261abc1d7846082ef00143a18dfe810319e484140059a92000c00286910ade15c40408177121e33c41d5897f074e3a4400184b303e228f20bbc265000a15c4001918700320eac84c4081800a000c027c3ad117d001600185930d5e0014021c3ab147900361a0834504fe0c9a002c39f0b261abc33f86770dd9000e0028003064100263be840a8007352400480e7000a34e4001859304ca45742c08284800b3524001859304ca00248ae80e901c6039c2b7869100de099c2c080d51a96003402781ff234e471c16281430022010c00c893d1c0a37440fc8c27104a0c3c18b81771bc614d4701836d01020844167872b000a0c5c6f1830f01d2038c39586b704ee03d414c818d1b2508462ca85991e0613d4706404f8006164c004800d1c1213a40738d191a9603a407186910b0203546e28c110056330c6c9400d8012039c001859304ca45746a580e901c615bc348868900de099c2c080d5001a07fc8d391c70286006400d893d009e08441e88c27104a0c5c0bb9167045e30846e98de504f60b3e3bc840a84f713f41b586b9189a0e142ca859b087a10b4708422f89fa0dac6ea8de7045e3a2427487cb0a9218e4692422f8d7231341c285950b3610f42168e1a842307fc34880d51a3a309c41281770a6a20ba027c58104ca099c03780030b260024073800d0d2203a48e3893d0032469c0a1915d1a96038c2b78d231c3e07fc34880d5009e309c29a8177104900366a580e901c61a4406a821109d20f44006822f182240ec01587bf15fe41b4162827b1842330c6ca427b99b2365c15a8cb4845f37246108dc6842345746a580d51a46387c1e8804f983e3852024c3db1fbd00266a480491c1600240248d391d223c2c00185930d221a0c13382650b02035402791a7238e00643c09187134a38cc6b68029104a0c9c13f828b068a204c27390ce809f0dac69c8e33009e26940238d6d1b96377401491f318222d2436684eb087a2bfc1208e3720da03bc81982c51c5203e407b8def000e367a027cd3910b6146471040498012000c2c982650b0203547288d49009e2ddc8c38019238e38246b084e91a3201246e2404f8b02099413380030b2600246a48e511d223c2c348868301aa013c8d391c7002200643c09187134a33c4412832704fe1dbc7398e62809f0dac2c082650012352472880d5009e216c4d2897f19e213f4731903f1af2356473987bf1ab61ae457f8c4d070a41b42ca843d058a3b9c6b385970b3635bc0038d5c809f39b46ac8d651712358a024c029182100261678d491c1609940018593059e131c6a4804f00de099c2c084c912fe002434484b5006a3524075869101aa146402481650762438c03a85350d1605b4695404981ca03ac3634009859e35242648e3304ca000c2c984c7009e16040048c090825002613280030b26013c1678d49099238cc1b586830d12099c6e58ddd03ee012403e8009061a0a640b282b7056a0a942ec8e371b3e37bc2cc802d01ea1b04108872f045e09ea004c0351a92099c00445199b962e2470b44c984ca1322263cd491c85104e6b8903b0f7e) (ReplayFast.packedGroup 6 0x5d45cd479b8efa206a142c5ab05091df600180168ef3135421544dd841e137230dc1df0c351d0e00182688e77077c3f0418383ba060a39cc1e518911c4e24287fe8e1f457c7e646f79e061432376ce9504324512133c003002e099a363cbed1bed15d62ba82c28d8327e417988f28d23045c2db91348d0f0b7c8af89148cff334c0ff82da8cfb136400c8ebc8cdf296451382f911d917d65168a7105f223ca2ecc6950ded17568af8f4e8b77256461a446f8fa611bc48882e7123911be17682f315990f5608381d88147028c36f8e9c86b7322c47c42cf88c20b2653988f314aa28b48b6896e852f1a647fc87b0851b16945fc42679e063312132c105108d088e63b84b882ef15cc8d3417385860cc414b413786320a42094c93d1d79049e1a28ae9067d046609381290049030e0f480b101d901d634e835a80df11cc23691ca803b0ab411185d48007000c00e89c504ce2724146858101aa23740f282f306b21d3c3a5872500de01d44ec869d0592030c02440758006099c4e4801d138a237417981e506b21d2c392806f051a01d409b81391322271a03ac9c505e607941ac874f0dea01d40aa406f8006099403789c281871a7417981e506b21d3c3f987971e6e20ac543911723ba3d4408c85bb219d01d608e89ce80df083c2108ecf00de2732024c9d11c7e271a00ec2cf051a000c13382650092007403a89c913b2272c06189d11e6e2372061ce3f0842030a03ac2cf00062754229807481873a548938fc505560d045f0918c803b000c41186a3003901d600189d904ce272446e82f902e50126167828d08de2ef403a826704ca118c7ef81f10d5e3dec024849507aa0f641a08ec11e163a44076845f212602042c980c318ae11445b1918d064d01d66a480eb1fce00d41d8807508c63f7c7bd83d90bb20ddc0bb82c309aa15d4345446f859e1d0c133800308de114c0b9c9c913b223744e8866f139d059e0b381728bb300c490742cf8d520a3400188230b96164c167846e8b9715b42b785cb17951566107822109bb2df433e428d8006099c2ac830d051a11544ea428d851a099c00185591ea613722accbbd051900760b2801d0b250f567ef83d5236112de2818ca2851b0a3425b846f1fbe1abc0f8826704ca39ec34180491d223c2c5b18cac8a532a8447f8a8d12f214068b68a9889cf140454944b79ef611ba146c28d0006208c13390e3096e0c3418582a5006a2acc6df8cff1fae206440d8080896f0a3487180e701d6017c172826704ca000c354803500ea12dc2c981770ac6461c34584e7068a34ac180842d07be12a422a89c90a5204241254529868e2404481890911fa241446a85e70d32456a273c16d032a10b41ef44b7851a1732216c5931d0214d2146c42d076212dc17280031046099c186830b203a0ad41528371075a0a342298a9309ce140655d890715722aa48b9897c89cf14a4197848109cd0a36001882304ce11740f886af1ef6164c1a08d4512260a32273cabb15722aa454585b70c3e1402216c3d91fbe0ec41ee8ec10aaa13c425b82e50006208c1338581061a0c2c54982b518a214a440f83412222185c31a842d15751376549890715622a04554842783ca2f1a146c995051a109a25bc45908df000c4ea4287850e0a2c183446983e203b21c7c38d071e313a20bc37508f1102e0e68686875f10c420b43258392024c48a42e393221172142c325020e0a5a117c5590aa616448f08c2f0c92207a106c4ef059506b623786368007099c00182cf107e000c0d6855d0aaa0a1411784e70d52156c2c091e1185e16c41718345068212dc1568351132a207c30b840b08c212a488883af169a24a41068993022e36aa205c3ad109d0ebe25485410bea08342808dab1382045c5db42e38d52000c2ad8555185e47842ae80b11d82163c40f84dd10060afc19783ae850b000c167883f035a08bc354826508d2182c001858f0ab6157422d8285068a0cfc1838eb318f21f041d684db08160b8c21084511dde1762142c1ad045e1aa430580030b1e15742a0867f06823acc1428a548beb428c2fa467f856a17661ec852888d306b4117845905ca1aa413280030ab615542ae858f107e47842ec8345067e0c1c7f78c451d6631e43e083ad08d2136c20582e308ae109410783d90a52043c33f8b4d16ba2d4c5ab87db15a519fe47981e506b21d3c3a586f50e4a055409d8b911d9e2b0a2facf5d12b5176600181ad08b220fc2c782650bb23ff457e8c388bb306b422b8301056a000c2c7845905ca08bc35482650ab615542ae858123c20f6429483411a5644441a88c791872185c1e783ab10c62b0410785d9169a2bec55e834b125204e42fa8b3f16a2263c05f81828beb3f5439d87390f361c9c4a98ecf168117662a0820d06b21d3c3cb8f5d179a2c6c5e28953176d14a605885199d221faa273c2650006156c2aa82011ffa2bf48f0881e89bb20fc1f48c2e899324bc5978b01098f04e41254469856e0fa2230c8f3145a0bb450444238aea2fc2209c4cd02590e163458c1a841b0e14106870e870b2edc2118bae850b25bc5338a2d14e607845578f3484f728b45388a1b163225ba0d6c003059e08bc142838504ce0c3415a82e50006156c2aa855d06a615042c083dd079e0f642c78f0b1d22218c3f582650b2244441a08f2f107e314413d84b91926))))) (q (q (q (ReplayFast.packedGroup 6 0x7240e8897a980b31441924bf190e212244d94bed9aae362c2198d8697cf1bec25c4bdf81f611425ecce9508b90c9619282de97ab29c450482f111e5096e12d913c8be7136c2f99166969319e45a44bd387aa0a3a5e6cd05046a34ea5a1c3f307ea19ec5a14bbd9d863c4412f440b81b623420b4c16901250a3626d840b05192ed65da8ada8cb72ef421a842f1b6904de09b91130cb52f1e6cb802d1ac92f165de8e65086636da5decdb91cce10c47354071802a01c2132c449088e09921fccb8907f12ed6578840111312e961a8828e973f00945c48ca897371a947834b43838612fa4dfcc7b22c50156044805501a5234645b88d1090623124abcbb5137e12245ea419183222a124a0c3ff168521a6434894107fe255a2bfc57f09712e260658bde905b0f544164b638bca414a0ccc5670aca277a0c8c199032207622bfc4dd0afd25ee049814480db01b44bd4b5d8d323dd23edc7db1d792d6e22c8455072d121e5b98999090e2dba5abc5a51dcd2d467e48a769583280c5218965158223a2500ca0911e629bc516813914012d3e0b6847895f32be41854b4b852245c442a4b1b9ac640146ad49bd9636209c5e24871937a21c41ff89a696931a04344868d04450016002829296833ef42f08a90967f140c27246e984421374315820f16fa088410f8ca109ba006400d86e88eaf16e43ab89fc967b1ac40844b3ba11e0002566c04509fe2b3259bc48912dd2b0e56189ca96332c7446684e4932b0d041558994914b02244524b13802a432a4c6c0ff1051122e4ca885b091522f618b82da916b26345a58487169d21b643688b5090e22f2238c44708e12c4638989d0961328244fc82e911e508be0ce822e8c6f1aa400180170b92173c78745cb8b96164a1c4c3890722116a104c69904110c8e19186369603000c00b85cb24392ba603288e695c32c4c51e432583a20c924b0c97305e225823f7c50d18f118063f7860095a337cc6e78df71b8634046fa4acd9dc614724f6c5a5084924be693829d1a292306460892e85cf0b9c4f64ac781a61332545c01b15152b0e43e809d12c918de29d8636958345a4520412989ba04a255fc1f123a12a568988a94841b06741064abd82122aee3578f2685d7282453882eb13f12ace10b810895630d9457e84b8955f375c6b382431c51099613281d8952b38fc1ca909b0a0e0b82548c57d152119f633e88e89523034412f467d94060bc4520423b849a0424194823b0cfa08e2547d18d05851fc612687f0951700640bc893c950f0894542c011242d2a060848273018a097a4e3cd6f180a377a4adcfbd04d9254e18c8636928f067c4a1c19d006d24de0d086dc924324dc2a3893a84af0d941b18afd202a45ec12b84b905b2310a01bc03719ae04b407180e90999244e826812d01fa11fa481c5470d2e2fa2471c2630841230646088f705d6238a460c2f7120522c62a38a5a9057137c82d42e791620b9a37dc251230d131e26389ee833b0d3c0ce44c992262902135c6ad04d5131e47482e914050dee46e82e9138d09ae354827284d320ac4e2424b9d960fca01cd101007206761aa810992b609a2037cacf0ecd00e61d8807701d628448718921006a3c1401284d30d1600e41858ab300ee000c13580e5124233fc6658f6480730ec403b80eb21c624845088035004a1a2c0268f0509ea13542698ab3000609ac13b8fbd2386039407380390d42304c46083df094e05e419881a9199645d41834039876201dc8718921142200d4012804d01ca00e4180812680730ec403b80eb21c624845088035004a1a2c0268f0509aa09dc073860b00721144037842a8073184c1d8807721c6284401a8f0509aa2acc001826b04ee3ef48e180e501ce0b9402f845b08522134798819d04a204245bb897f09920e847138e330072250c1fd8547128d00e6125803906f6254c59e424b84961bec1fd8b3e8497092c2638b1107f62c224a9c03906f6103c5a044c989922a0446b83590e9e1e5c67089171262254c4994a81966e2cc44c48b33167614a62078ad0821301dc001805f0a52042446e419d833a30e2506c473085520063158c8e89bf137c400480590c6045440249eb8ae6000c00b85550f36314410c850c938316dc14b49bb8aba09ca4d9cbd311a20ffc5d2499392fe27524c7ccf51bcd25f618e833e92f309a4793827292b7000c135419d9f56097a0cac19d032a07624acc6ab07b612fa4a8c37508fd066e0cd819303b124be4fe89eb05e22382496c73308b90f5608183d4923b15bc28642e791c60b9c473491393de0bdc474490f89de14b43248560921319342ef426588ea0992083d1970b4600160838103000a0a42482c9fd237227ba481c2e9141924064ec90dd11b923f63508614909b125442648d58bbe22fe8b88802913b14e429a87c090c7467c4ab482f95e247c444c482ba1be2372411cc8f060d206e3e0830690331a84617435386a632621adc35b1465204e2f7870e901f32dc16141ab9e5e0d02084c10904962a1454a8a8f03562a422d7c6890d0616bc7654805933a2f9c4de480189aa15823ffca6f17b2292a3f5c1dd022e12245e847e1892a12ec3edced709b91f4e16e85f30bad1f1e0b28c3c876b157c1da4441890611023dac2f718951d860018c308c071a7430145ab81821d82221c3fb088504de2d5813682eb) (q (ReplayFast.packedGroup 6 0xec47854791839222f2383c7070f2108f60ce825b047933460f58306997f23b4368c8d3023e238232ac6d12011025e04b86b68c97192c32a84dc82ef07fc78185730be605da648c69f22a931ce1d88c90988b17fc8354b898d523c9a38fcb8907e91706295821b0e3e17025a8c00311e92a0e5a88a429197078482743a5874a011c541487390da21cc24288ca9887365c0158d1c8e8b290c5098a350e8a25925a5d17b069d0f1e001828f22262d2c081904483af011c0eb402180420f1a56ec36f188504ae0e5812a8f7712143dd495983e22562429c05310a516ae1d885aa8403000c10049bf89aa26fa192d15f064911c62388caa932b26541a24ab189ea32fa1a7c34f156127ae2ad89ea878f00641e347e189421f8256ccb6f090e3cd253dcc4504ee1d924c0c89f23ad099e27283c504cd247e01f891e912b2b7444a898114f631cc56c4bc9979229ea1d0c3a11c8e0e8c69743a187420e9c6944bed97da334466084311b11334621784351aa932de2178d0c915f38944578da1086238aa457c42f086a36621aad1df159e32dc45742019996157c7a98cd319a20944299820106aa2d2422e435586aa30f2669cccb19de14cc1008cd30abe2062669cccb19a209441aa860b187933466658f61065a0422665c4f118a932de00991ca97171a845c5881899531a5c6544ab7a21a2ada5aac0030d5a2d5430a4b07866a2c1a640c3b1100a28f258bcc81093d20168de8cb68fe3201449f408d833a3bcc126907d0fe2042404682d1162d33163b38bea9793225404e898091a3073c4d9848311a22e641ff8bc89987352416141d780fe00a406d81d721d533066a48da09977000c7f5452d8396070c0d2439b9aee05fc6d343999d2a1bb471f438389de016c285839b08960e6480b81ff0c1a14b4272859f10ae15f421041d78eb21ae402383e303ae0e0a60ecedd152239bc60e4c8f828a30ba37bc55b0dee1e6a3edc6b104c61f6a621c1fb2055283e0a182da85e323e450782f114f1248633c86810d12323a378c273021215cc12f438b87161bc247fc003124223fa555ce9d00fe3fda0e6c3f304b60fd2095c1c9039a310a07ec0fd02552396472822b11bd1d8e356834f1796219c555431d8bde1d8c18e831511b132de0018a6e996332c489c895e996304548bc4ca98ace151c0dd48a5855a4252141c2830be505260a488a498cb1a0433c84dd18c91e9609d81dd090a1eec08b87a4935b007c00982371359329e27a8c0c994735246f84c9d89e23f9264cc8bb08b9313e2f788fc9607036c581451d89d214747aa8e9a8a23011416385108447088c6274c8f897221647c08eae8b1738fc210858a99170cc418644b7889612da603c4d909a63e046034c5799a2332c0d24be7959209ba59ac91703b11b7e54a8fc487e33fd436f83f08bd31aa42f44b1786ce0762583c32902f105ae0e5816b18ad25de7588fdd1f49218e7d591d68f77058477247a1800601da092c59901ea04923cac1e50bc60be482945e98c2a164c2f485eb0f351b862008d3e8a2b1a5428a406d85f201b21f5c0bd1cfa0fac37041b38bc618742078fd10f2a1e5c3d087bb03663ad211ec23d09711cb67d58be68c87216c67642ed80062cd4001886305da2c5c4bb8b068b871a6432144cf89da1cb4397872b0f9e133c3f285490a1e170a500c46114012cde59b8a54915322a404e899e98ff093411d8e9698f30d4c1854c7783be14da636cd43046a341a632c2d304412a0e0338ee120d500de0588036847b14ec11e48058006201253eca8314fa0fec53d439d873a0e6262fc6590c9e155c1114bc5a22a13c42708c550c65196e32d8bc4960716146084931850244545f1491788923192191c5a7064612e2367c36b008e1b3a09ecb03126204f448b421589fe085229ccc130a72199262dc3390211315e660825e989f140c1cd4c4b872e0e54008915696833bec1614aab905a0b0a551ca9915560fec551406f80de2d02399c7331d2931265a0810895e70f445794c3789ea0ea2341c47f0d0614325bec20f16fa14b461ac6590c9e30f412a857e8ba713442e94c3184aa31fa617cb4908a130a61509024984f091c3344c2188ee193c8784c1f842e464260ecedd04be2a448c7405d80ba059a487c6810cee243a60dc49f134a0e945bb4beb86c204225accb591c6613b471a4b5989d613a471b497787f62c2a494c0ed018a0422450c9d912ee272a24fccf11c65069e0d38000892705fc24941b7893e06dc0f188a0836f127c49440dd836e03724a0c8a112822d625d2cba517d52d160ce8b44967f06742968b3e8257063c0954bf186c200e22fbc5f702352f7e4d985b7039d2546343868112a12ee6296857e966f2cdc5394b8b913e478408d4b6d89ba089a579c3ab07e92bbe2f7832490df120c4374ac79a82400c5b6450d897214343bf48bb82623fa45ef410d84be04344d6484397e2073a409cb8b11760ffc5dc412d8dba2b1c09646e795ce2bcc2418aee8a6f1a5c373438b8602204a0b8c0cf0715010e0b8804284b714dc12d45fb802e000c421401d860200721a8c3510bf5305e0ef8ec88c370d3430d41b9885e06e2376c20318511b9e1ff86e68d1b1bb471f444f8d1a113a0e7c1cf116d060e1a581829123392c7228e411a0238e20e2cab7038a2242604c3ab07e525864b088d292f7) (ReplayFast.packedGroup 6 0x171e039861a8a7b01cc384451380e62d92276c0731edd12c603986ee895f01cc38644ad80e619d2253c0730f79124e03987b8891f195c32684b8891b24f411244098aba229a1c7ce4f1cae161472a438798620c2a1c0c3cf0b250de61ee86368627167c40f4073891e1234039839f172a402c1ee83d10eba2e042498b7a857b13bc32985570a061392039c073073e1232158d1610267216482441258cbe20aa039c133170601cc15882bd172605fc09284f5096212b4257831306e60de44d38821137226dc1df838f0de50de65c9812509ea12bc22c813520062de4218845313550c4e25884ad132e267467c899a857b1234092807309620e0418989a7170e047c15e8ae286270f3409284f506263cb41c380c707e60de400b85a11d950c4e03984af06262eaa1c0c4ad095e12542298ba9136a045c4a642b18562049415ec2bd171d0ac60bd807305622e4c0928fe7172e10243d386b90702123e5ba83ab091b01045c74409824a12b4247848d0c7210c427642b1824a48541e6849d094e0eac45684a3096212b42578b9906f22eea099cb83024a04cc1d58c3682672dd409284ad095e2e54805875f0eba1b0c3d5876b0c0a10245c08b7b09d20f345c982bf026605ec24786390bb63f9c2fe866d172d04ce01f8125095a12bc48f82b102662de459580ef23f113b64568b7889271dac9034381896212bc1c04125892604941ed8b8289272e4c24985131702321c0928b8307a2320c5bd4493990e04945c18435128e01ca092cc870a262e043108b93024a01cc01e8b8e824b2e3c37284350b8e2dec31d84930f561f443fe8b2d012214f40bf802d09da04948408b2a8c432e3c2898b8109620f340208dbb16f60e7c5ba8721172a31d43b445c780fe12c425692010b8d144e289839f07ba0eac5c18b9516ea402c3ae876b0c0b0f3c2048b7a8b8f12b49014513879e0f7464384f117062dec28983d91725144e25684090eda1eac1d48073086a480a287c6ab22a511ae0f48928885b1fb419a88c080a301441fc44199296171c4d7415594aa199447681e50006295c4f089cf02aa28dc21687530e923d4c52d846b12d2454c35590fb083111ae2a384a1148a1d9c1d9846b0a9912862b283fb0fc510b679f8f2914b612944b4441991da07940018a570d3e0d5c52c866f23361d3c3a887f30fba18147a986710831055633288ed03ca000c52b869f068e0d5c22c8a590cde466c3a7874b0dea1e5c3f9815523ba15fa20cc8b11645055622c866f14b20e7c476800314ae20cc41b80d50a1e144c2298a51085a12bc09d91171fa2178c2cb8f4102aa011c07b802b00ce128436685650f061ecc3dc8621083130ae0f483b1016224a260cc025083e2fea352cc6b18311996513826113c115fe2298a50894341bc0238c2a892f2b3c1ef442d94a223b43ca8a26826b32dc3328f53002e129425086a50afe157425f81bf085a0dcc22c8e81154a46d48a08cf5026a425c67b442d8afe32dc35284a11ebe004c2ae8ca707be12fc0df86651ea6005c5529093085a15bc2b691b5092e26048a04cf5996e12948918cf51dbe0cf267bc37300f20f7a67accb70cca3d7c22c85dc99e7394c72681d71c9133c66a782431b19335e00c8fab019932de66b857fa2460a2e7a9827284670d4c2bf850504662b2414586328b83368c6d58da91aa217046d246c99a8e330465b8d0e8ccb157c25084f50d4a19948918f53212609ca0a6c14d029e1b22677ce1f1c4617fc6fb420d8cbe08321e3d1230bb506760ce83c6924306744904413833a104a0a4c19d02912d560ce8b548447067411144b7833a12da12bc19d04ad00de0ce80368e5b06743964c5f833a317a09bc19d026d2e760ce8b9c977306745dc4683833a1a0a61ac19d1869245e0ce8916864706741914c31833a30c25e9c19d17a530560ce8c14825b0674096450d833a1432132c19d04c92d5e0ce8b56832306740c8457f833a15fa416c19d105911c60ce8470931b06744c649ed833a27b2558c19d156104a60ce8128995706746554a8b833a2a2a1eac19d07a906560ce8194921f0674487419b833a066a45fc19d117d30f60ce8c3c8f8f06743e342cb833a0b2a211c19d08450e160ce8384816706740594651833a194263ec19d18f9183e0ce860e9873067461c4ca1833a328260cc19d183124f60ce893c981f067460743e9833a0fa2459c19d116512ce0ce84b2876b06741da4503833a140a40fc19d103d21660ce885890ab067442a4847833a211a422c19d10891e2e0ce878a90af067442b45f1833a17c2414c19d105116960ce85a4900706744014ce1833a41123c0c19d0f012d1e0ce8b468b4f06742d346d3833a1b4a082c19d02091fee0ce87fa8d1706743454627833a189a320c19d0c8113360ce84cc8973067425c41d9833a0762633c19d18cd32160ce8c849147228c54c809d1331314e4f5830a87430e846294b35833a2cd2512c87b14460ff451242b185621dba66ec9d113ae273422189d88087007c7c085dd00860f2a070c1e301c1336651e8887080229ba46ac2550211034e0ce902101a621122e2c6810b891ed67e18eff0f6913e60ce88d4839b3ef442d81cc806713e40194afd833a093457e810906c60d94095812899af43a455240dd83be056c38087030dea1b8c06e815299a725c404e89d6917b))) (q (q (ReplayFast.packedGroup 6 0x3ddc5b444d78d161e22143c287196512ee01f841288472694676814f02250fe61b08d2a810f021c8c443cb91d223ac1fe886486f70a746ae434b8d02325c16f82ab13190b9e35981f30e1612fa15cd11d15cd01c62f5891c80a342745428bfa805b1a8440b84b8804f39cc3258fe7005a0f345e5802710be440c1f940278c9601c43308e73005a3f9c5e5921d184a009c1d8837709aa134c2688bc70696430c22a84bb097a1f0402882b9058615d434580e508450ae67f38c2517961f041d882e704c243942638b1706f629f2038c2b91abd01467f58e72805b198473983b11fce192c0138fe509a2134c26a84d7179630944c0802d178e0f7c90e8051077e0d2c22a86ab1e0e12fc03884290f3101467f284d709a60ec402886ab1e0e440c749807107f20f2a028cfbf0696163400d80508b1b2e7c2c68070805b35a40168d9a8cc33274739465789ea168c31b464b97e239ca199c7250e820cca323cb73165e266440e8b6e8c13181c3068b448b5f471c2c9453d8bde175226cc5730ae244a2237c2630656162a0cec19d018a2f4a1dac8f300ca28f212cc7d50bb6168409a825886cf0fcc38f80ff0b5d0d2e64088a6842b21c408b886880171cac57f82c71846002c10a42e3855a168c00385de814b00a435b86d9014909262578727049103b61b081ef13620cdc19c865f1e7a03b40728c8111661b1c4fc40ed86c20cdc1968339136207bc1b383dd01da3c2c05b82e312de27e450488f314362c241a58139022a07740af853c85c738fc17143678d4e07fc1b3826103de0ce45be8caf0dd10d9e1b3855704da09540ff86a70abe13943128c850d4e09b412a85a50672198c196836315160f3c83f436990060ed21b3c50909b230d2184c64908dd0b361d586090612191c2c782cd1ef60da43408366859b0b34097464789e2458486284b106d330e422e43678c120eac01f84f1079e005c15a812f10760da42c7859112320d840cb8845067e034c12987ee859b00fc1e7891906ce0424086823b04a60b340fa841286cf2a14131836702590da65a2836904e518ce41c8a72861318241d5803f09e2005c184855516920ad445d430989e212c422b85c5168a17e415a83088c130d846158b668bef23ec09784708b53176c2d48cc0831f00a427483a71605048e0c7819703b103de07b8122822733c46cf4097805a044c04b45dd930e11e2053c0a7122a066a2e7c4b9063220a22e2c3690d6917065278a151952277a050c0db014116360f48be48a9702f4276448f90460c320b7cb0b1faa2e42086c58f0b22005c2ad83730aaa1d0c247816f18062d9c1a082a5135a04347d5853f86a63234185448f879e0f640d5416f93da16940b742cd89623dec1ec8fd9002e13c416684db1ec606fc2c8858f0b4e123a166c3d90962163c1d585550b223f6422c84f1002e139429f86810dee0c2c3a182cd1da914fe22c8fd9002e31e229ac86d10e6122443744b187b24422247c633068106b618c81ac88eb0d2c1a3834915e90e6e433826309ea0e6c56543bd877a152a238cd491b2111be32984b8889f3a141f18b210eb910ae14c85db0b7204bc660441d8c12123c2e485cf159108861108ca1119215621f5cd171cc234221e0cab7153900360068c7f17f90e6e2d185f285f323e417c8a3286a304ec3ba40198022006455985d48667057c115866685a304ec0f1806505a10c6e7c284b085a30ff41f5425d8abe155c35240918ece3074048872d159e0c6c2274127861a0c1c2f782d1187a049a113c58d04d9064632587f6809b136c2cf825d044d012e025804d03210a566588cbe8523000c00b8b9e8513000c00b85c506a109a63c18bd683af11c4655884717c6111c23a41118746075a085c14d1052007c33883d482071bfc25840078cc2195c1348f070206118c2d182690cae198478381030526080c003864d08b617e42478ac91d96051c00182ad0c22264436f8bcf09ba042c199842a820709a400385a3055a06a432b864d04060a2460780e305aa040c3ce8111021217dc323889f0fa90a2633080070b460ab41018291052a236c00f82890fa90e06130833c8513198432f8288852309a419683b11e16195c003864d05221f0430888d513210cce75f8f2e8527173c23142698cbe09a2003c00705230ab42d187d4800f0ab47fd832d1fe2168c14980151ffe0a4432f8315070233b400f8333061e19844bb8eb1000e193442c88fb083a17021c0c2ad1ff60cb417342918b460ab486381a90cbe303c36142698d860ab433085a3040613d413482950522236c00f85dd051314d41ef426989ea168c156820304d23c0c27a921d0bb909a62d182ad0cc20e0414480ff04160cb418a84f50d86193433682030dca123c2ee8eaf0c1204d429f83c108de25740e282690736393a372c5a3065a13d41018be68703168c27a86c30cc2195c10183df0dca3c0c1c046e58b460cb427a820317ce19842d182ad052613d432b864d04061f0460383528d871b0c196865712f11b0e2d182ad0cda2c4c14a467589ba3af229ac6570c9a1f048f7889c883b168c101841d0a6919c612782388cdb168c19d86210fa919965408387021118de00180171e0511be2378cec8c4319342e485cf10b2316c30dc2470cd22b220a6c25122f50336066810880e701cc0a641b380e606ca302c0730fcd) (ReplayFast.packedGroup 6 0x20fc0b986a10aae157c0b28003102e2064352890f023604220b9c16508ae2d5407686890bd617bc183876480470e5c33183b1004607bc0768ec7188e0f5c3fc402382ca198c5cd845d0466193c32c865f072a128442b81fd0046080c0f08173028227e21cac64f0cc62e6c22e83b104021a2441283ab079e0f7479788bd1d2211441939183072908ce32786590aae157c0b280030bf23a5471f915f0f8e30f42bc833d062e08ca1cac3b106764632183c3b104020c1c42f83d71d8e07bc624430784022ef4076810882cb0d841ca83070f8e059432783cb18720c2a1e5c39502ca080400182d315010c1e1e583950cc62e6c327865904020c34183833d091e17bc2af8109107e30c42e3861a87970e541cbc33918550e561ca836118550e561ee800307620804748836109e24314656433b800613c41ee83cf07b23a44498431b99621b4214fc395072e136c905427f866e23020f0c40306762f0a0b8d0e11bed050614f847b07d9032e00b84f1079e1d9c1fa83f30496032c344867b06e60f6461f801702e200940a08b431971052e00f801303de0ec4586409183e61acc044c0911f7901266a48cbb1ef607cc13180030d66448c7ec848107b6125402488e315fa1c1c19481e1025e1ccc04486ef0296234c476886511e2238447786d103be02740b085bf081e10e20a5c3d9084502264ae89c511ba273c4ed89d313a22c9c7a48ef0809309fc0248fd907b2125413186b303e6000c1ed84812246052c18d886b12ca234c03289a5025602048fe80890166352a18dc003063623c44428a3b01bb045c06e431b8006058418d886511be027405d8c171d020f2a18dc16103ba045c0c287010dfa1e5c3c6879f08761bcc28980dd11060c6c44640dd813a019406e4513948628e418dc5b708aa00320a5c8ed12d228dc44089e114a60774032809d069a02ec0b08d1701ba052c18d427f80923f641ec84950902448c13180030d66114c22c859304fe158c377851311da25a444089e114a2181452946ef91f222344ba89e914ca29b4302c1dd027602741a680bb02c20c6a289c6950a2625ac4b681b311a5144e2db86950a2623bc52e81dd022e2dc2289c5b70d2a178c389851311e228640ee914d065227da024cfd9092a448c4ae804908a611644e789db13a62c4413f404992ba3f6424a91230006218446e8875139e276c4e981dd0dde045c0b0861d0c0a1e94024470795161f6a37fc74513b91bde7c782728de71eec33583508ddf02ec13189c28dd300ec0438085064d1b961d886df83e224a236cc00316a228bc4b8917314ed14e635385388d6f1e0408c46b58cf212fa338cd7b19e634ca24bc355092d19b614589c7053a302a253c7e9094d063e71d8d331cb639640c78e528b97000c00b86a907ba172a00cc0190e1d0da65fb812e80170a7400542918ca60da2076c00301d908f62b882908113022411e44e389d63112046c533011912de34084b684af093412b428d89c60a32010c0130041199e0448670825706fc095449983a2126226cc00309b117a645f84e48b9f0c143b142678efa099a18ec303063914460fb8510825b2a1409645c789b626fa0d9c48303650fc612183f08b7300d4636459d984211e220dc41b158d12de33c84b68943157c62f426584ca319a146c4d5051912660e0891688fb0d141a0831905850b5e5d282d70b9d11ee14e82a11b1d109e5e585e8880b0b0c4fc85b907db3304651829b053d012e0258d808627167418943b3900610121bdc36119d90a2e6af837b1add0786374822081bf23e44468a4f05a22992006ca7101be1acc0068f3112e50036538817b03c2003453a41e194e2037c8918a790d2e27642a38fd914b2120424a8a6b02c23e9c404870516d223da06fca7101be0fb41398f531856078206fc3ed01be28c453a869f14e229641458a7903c207b447b81e506be2bb43a9888b0eee128c78386770cf6117c213848314d605b45e08499213a233452683b3166a02dc79c442780823872145c3ed051629c206fc3ed14ea29c406f8a4108020fec4458a4d1ea607848a9867b14f5037e1f680df03c211ec4b940df94620fb453a869f14e2129447b8a7914b207941af874d0fd2109c19789d9143e1dcc2418a6b1856037c445442794e2296447b8a3113fa109c250447b94e223dc52c811714620fb453a869f1ea6222c1ff8a4d19f229ac0b084850e750fb6538827f9ef600364b98a59001a1224333400d94b225cc47b81170d5e171c0ae815f02c2287c5358635092a11f423d8f631fb20f140e08a31026a29e4215916d13fa0b943f6912704fe3dc433f82df05b63b9c006868907d9171e52c897311ee171c53584951fb228c42c686668873061c38384388b8f171c333c13514f1171e52c897311ee045c001888b0cda28c413189e713b202742e380dd02763324250c45314c5078653c8a3112e629d453881e1148223dc25088f70cce293467c86b48ccf0fec5ff41e194e229e44b981e114e229e45188973217a1d4c38288f7076207c453c897314b2122433341e191ee29d451881e10d32222c85e80df0d6b19b453540df892a33e406f8a4c8cdb05842c68a588ccf44b404a8928894325cc5388a3114f229d45208667149a27642a384a08ccf28c467c8a6b02c2163487d466191ea22240328a3e8c97479c4f7458da17a)) (q (ReplayFast.packedGroup 6 0x15a425641df8b02289c147827511da18e4252896908b22964337869d11961d3c3cb87f308a629448ee91170f2a3f445b581de83cf3abc18441a5888a0a7a0b7c1fb1bcd049e30985c4805b00b4093411b8eae0a54660402d87b200b2086ca8d15423cd454d403980722592046c8a30c8d00e651d8a2314862b0c40e402d811a3d8c0e181c11fb2156c2aa855d0d5e043401680170b1e00e4378835502de3144759811a82df00e42c7808d1fb204240868f63038600b43788355135a156c2aa830b1f56323208dcc510646331a01cc58f011a156c2ae86af007218441654039811a1abc2c7811b1fb2042401c90671ef6156c2ae810d005a0f741e783a906ee2f6c48c801502de0c2c22a8cab0bba22bc1478bcd0b72121c29a88b51a6e0ff411a89a3171a20745c2416f8aba27ac3178340821b0234016801708b213c409386af026a15541ec8f7b1fb20c2c086858f02120d4c10c8c7b068102360468126823712e461c8c6504c60e1a046c08d07b2419c70e8361023615741ec858f0b220424185816f059a0eac1ee845d166e2e842f889ea82df118c08dc11b06020c142ae802d110e29cc0b78a3d11e628b45ae8a0882df157408d830514e600b40db858f1872185c18082e50a82115c52a88f3145a2c3c14b8699086a195208dc08d023600b403b9067110e0ed468e411b811a16442c784f102360eac1ec906702de06942d285a70cb60ae20d2cbeb13d632d20b7c55d0599046e4019058811b2fac093855d04020f6416683cf0b2215cc1b0802d199a15040b7810d06820d140468f2f056e3efc0d289ed023506961ee83cf06e600b400b897b034905be093855d04020f6416683dd0b220d845d0816f034b15cc1d584570be2314a0b7ca55005a08042788361024e16442aa81e7075605bc4f5862f0c5a0c1a0b7c2010756150401684f106c2049c2c883cf07ba0f642ae8555059a079c30b86810ece15cc00b82e5034a0c1c2868b4f036e083c206847502de0e541ac874f0f2e297c4138a08872b2bec2f38b5282df05bc57d8f1916a505be1ac874f0e961d343cb87370fd226f40b785c30d320824249843507ca0f9c6d64307824e16442b989ed060d0696197831f19a20692183c201024e15741ec82cd07ba2fc41b0802d067e0adc3648bed01b6221a0f3c573002e14fa08dc8af169a22dc0f3811a8607121404e88c484030f3c662802d15c1049e1b08273005b0f741818361007208040018e9112522a040e181e9024e0a9418386590c9e00b2183cbc506810c0e1b0803904020f74181882502123a4414384f10c350c0e1b083dd007211aa016c109048e19a4016866485e718e42d442a386c20122147ca3704eb220403288ec83c328d443e83ff147d06d63b3810883271bec2c94157855a3b62094c05f0252055c19c83e9084d04a60da805f03d617ec0f0836104c6082c13a819300be1aa42c99093010215bc5e581290cae0f4401d8ca722ce33f41cf8b0915a109d60f08361041627541bd839b1611078619581eb04c62d2c18e85ed182906d602f804902af0c0c65a40dd83c2215202fca6f00be0374517405f851e23d452b805f141604e40da89fb023a1a6439c405f851e295c0da89fb0b7e23d408e805f1112078c1838a2f0d323f0c179874f0e6a0a8c13a8157001a0c348a68e9514c1055e02f8a5711ea0a3c0da89fb060e28bc7e1874f0dea0bcc537811d08b219840ab430794de037635980dd1e6225c20dac1b5066a0c1a19dc489013a44b2147c1b514ee0a3c183c97101ba29ba147c05f0d09077e27591c10f8a40ea0dac05f04e5037652b80dd001a05ec02f888919a6077c8918a770d2a12242db83f7143a23d406e8329036903768918a5714ee275c02f88890912116451f80dd11e906d64fd811502f610aa02fc9d7060e017c517833b065206d44fd828f12e22d441ca87010dfa1e5c3cf8a6f0fbe295c2158a6908aa1bcc5304395860e017c517832913f62d444b8828f14ee2c9c53487df14dd0cee02f8a2f04c227941478a77060e25c45a88a1d02be3f4c3a3870516d2295a183c05f145e0d948a98a6e851f3d4c537405f94ae2d441ab8a6f051e00348e78307094a29dc19d89fb061a04743da847100be067c36f433b860e0cec1978a1c86770cec5058a6f051e003418384a514ee16dc5a88357239e07c40f285fb0c3e414c2ec85e309062984534814717c205b43fd86b6867729bc147800d060e129453b85b716a20d5c8e781e516c50c1e537828f001a0d5c7a986d8851f295c0f886ab16a212fc7988f7d092a25c453b8a6902c21632119c6e3095d07f64eb83fb1399078614784d917a506768198b40806300c442841658d5a47aa049ce3f17a9008e27880030046158429883b102ca024c82484e107b20f741d5833b033a3f64372419d87621174399839f03c206747df8335185507863ab88c10ce1067652a800d14e6299c5048bd50b6e18742f285148127008c001809309de1822049c3b102ca115c22c80030046138426f8201184a13c41ec83cf07ba0dcc19d8d490ac2327c748819d185624a40e18093059228b423086c10bde00620cec1ef0d5a219c0f0832b066a067452a89f90c66246a0f0ce911f7e29544ea826103c20ca442e876f115d0786001817394de286c5398ca913c5046e5db8f35175d008e01186631736) (ReplayFast.packedGroup 6 0x197c050c0a101c2333a050c0e102fe379c6518d8f014210d41ec8dea814300b4161814115ae0e9c05040e18012445426f84e102fe328c0168de109e20f648b08deb01c2363c1618141086a079461440e187b237ac6f383cf09e2008c0168de1194617fc00480e1085e37a46048ee708ae114c46740e19bca37ac6f38023005a378465185ff0012074c6f48bf908ce03845d841e588b22b9a0e9c0231dce089c22b881282ff05fc1ee8d5c82ff05fc6c78009057e20aa0bfcde702fe074c68a84ef2025074e004802d1bc20e9c0a781d282ff379c6f18c9d1a2a04441e78de4801300b46f083dd1aba379c1ec8deb079e379400480a1993a3452004c07f0b020e9c0888de30142363c01f80090f8613042ff8cfd1945002606d8581001102861d380db005205fc0a78b3b0141074e2788c551b9a0f741ec8de71aba37ac06d8b3b055d073601a84d68373017c4e289f313ee27d44ff852912bd04760978471023a10620d0c2370e59065e2ff800c82c729cc2a389d482a31b740bc414982921cb2098cb5f1ed6055207ec32d0662123a07cc5170019034e5df8dca8173178410c8573002e116c2318bdb04d62e241d991ea816b109c231407d89e2175c189904880a3002c026894719b60ea42688051007e214c05a80c300f902d68d78a85025e1b7405a407d8752134c01f8197108a00fc0d0804123860cbc19a807d12fe1bdc4ea40b587160892028c2b5025e0ea47db84d110a61b4a026c00b009a02d415a812f033e231c6398ccd1c4605ec666802d1a3a35940148b591c42387431d83f115fa3752026c00b00a20f3c01184f1009a0eac0ff803f0172148c0978fb710760d9c0cb86d304a6034a05cd035079e01341d5839f0556388c07c8dd50a6602e207dcdd501f305bc6fb898f1c0a387c70785ff06d613f4275852b1f210146005804d00a20aec711805105560aec0b7804d07560ec41cf8b591bee263c7028e1f1a3a38842ff84e306d613f47c887bf189a14946ea80b9a0ea1fd419786dc80a301341d58051017103262848852817300fc8508523025e3edc41d90210e16065c07d86d3017211747ec84a5097e19e4343890d0eae394a05ccfc508a219e4340825316d90146850804d08b200fc385852303fe309402891d7041605c43738e1c809b07fc01f84f5057e0b8c49080b90c1a04bc7db80fd107640c40cb862101f61a1c02685de81730afc27a81ff12420eac01f9047026a3262052c1cb01923282034c4e91c41002e005803d00d2372204cc2dd118101a601e8069186e388a03ec497126e08fa034c131007a00fc1cf83b1075637dc7118e1f1a3a381427a82bf11721b2c27f8e1b1bce166c07c82c71f62148438b843f0e5e09f41878e0506d601140fb806918b23594052807d00fe37545678e0e80d338141b58c6f00d200a462c8d6480d313fc1638fb10e321b54022851100d2019c05c809902c605442764131807a388c05ac361056a00fc82f861119fa0962005c03f0016310415a8523005a16c401f82a702de231c097813102f6067c3698de7131e387c6e48e1b1c422d6470e84ff06de10bc31d81b91c1e073423280b512fe074c6ea40b5816a425a0e6cfa120b902d61f781cc8017002c15590a0801700fc0058e791bce00fc73c8df7007e39e470f829d007e17fc4fe8935016a39e46e440b5853a153a005c5b1021e0a6415d816f1bee387c6e48de7131e02d42ff84eb001613fc163839f05721cf43df87e5199e154417e82fb0a363f8c71081e50a8618ec1af8e1d0e9e0f343c68e0f086e0db4388867283271ac40c9407580ea1d3c3f98602859b0afc1f442cb856a316215cc5990016410a14fc87b15d2288a14bc09512fe036c4d2428f8ef20dda11ac90f09de0ac2119caf71bfd071e32f83e8820313c47f28100834b0eac0d24101820200b41f5820f07b20f3c68d8d091a4e348403f83af1a3e348c1ec8d211a1210d41e78d1b1a3a00b40e3839f1a96470c2228015033a27ca0e3c4eb1a2e17fc1198d1909fa071c62e851e84670eac51b41c789fa0f8c0e3837c8203083c1ec83cf09e200b41d4839f0756345c6918d191a3a346c6938d210bfe13ac27e807f07c6147c3df86b90eb20dfc1db843d08ca119c0808d1e841f0f74681411b825e046a02ec1c903960172100d1ef0c8104768c08117023a260a0fdcc2f08b9078e801845d2096323a034ce3d00d1045667187d281c309cc05dca5501761ab479840bb9102448c05d80e108b22dca070c0bb12d2045419480e1013a078c22c8b1e83c7017c4b488ed03ba03842a3869710163d12070c459153102ee476896903ba448c02f80bb01c2273c04e8537148903864768b8d05a211545d640bb80be10041cf88ed12d20454194912301762ab4592878513c2115404840bb88020e7c0ee81e315120d240af8455154e024409d89e1017608cc07041e39206153208ac96911da078c08a89f283c7448c52d896911da07740f18a7f112e017c481809d15ca14dc67c8ade83c723b41b0812f08e2448c17488ed03ba1ab402f8881140e17bc4e7834304da240c04e8a530a6e3acc2be8a4483bf0a3c52a845900c3077c52d8581144e23b44408061051e09d40f18833106e2964337904f0e9e1d543cb87f30afe1a641a391dd222e1e542f184eb207613f42d987bf0d7a1ae43d986190f46)))) (q (q (q (ReplayFast.packedGroup 6 0x254a018c3ab0ae200b42c880310a163b742f090ef0896207c1a58edd0a1600b42c885e1073213cc74a85a70896207c001801717b60ecc2ae8531035a238c23e805b0a163af40018f8f017100c62b883ab0b2215740018017005a352427883d907520f3c01885550ee2169c0e581c303a2139403884b705c20e4418c87b717e9006e1b9855d079e00b403e8427019e006a03ec84b0141006e2ae807d1a920f6400d8f63038606fc01680490aba3e3c1a2834108a61abc028855b0006203c23e81890b1e207c37885090511006e046855d00fa0f641e780031a92006c0288031231a2954052c01b00a2196a046c58f07b215741e78591051a1e6c797837307ba15542ad8003002e00b46a483ab01be023479d816d169e1a0424c850d08ba107c0528169166a00940f580cc814b070c296834b0149037e3fa823f0422007c2148174811b023409240cf804602366a4801b80c200b41d8801b011a083c52a804903bd023600d808d0142407c080401b811a0184050802d084e0034046806101420eac48c83dd019e006c52785b71add033e0468061014200b421383ab07ba006c56a85b714e60124065c45306b9006e0468373005a02841d583b107ba0e7c08080db111a16dc338801b1982053c432401b8036221a050c4f105c60b3400a408d8aba01860308009026a10241e78f2280e313941258507167d018603083ab12b5018600481350ffd013612a8bb8803713c47ad8e7700c100261ec91091a9213c4862916102660f3c27890c507b2013479d83dd0ac2458400b801b0e360f24067852d023200fc84f8008803715040e789b311a238c42df882f066a0cbc0db89411eba3cd400d404d87b213c48629161079e01347df8f9f1085013627883cf07b2013490691611c6202348e180711812073a046c37319b101c61ee83d909be13c48629161079e470c6048bdf119e115c1d883ab193e08543648daf17da04446d9404d89e2315403883ab00c20134038808d01961ffa046c01507b20134030808d079e00b401f84271232003405085ff1c5a3efc4ca836304c604b2050cb371c61023601683d900e201841e7808d0756327459b8e451c82392c72a844f1a59026659b8890811b13c400a804d00e20184016801718aa109c1d5853309e200fc36e904d191e1172030c04d07ba00b4038839f07b213c422984591fb232741d583cf026a12c42aa8f63038219fc3f6810106ba19c400685b700c1002600a83d909e200247ec812f026a3e3c0504009801227e2038cccf0029013600a8023199d0056018802d00e2198c5cd8015058600242788557009a27f44248818809b00c4016804d0aba005416180090bfa241401883cf005a01c43318b9b009a157400a82c3001213c470f893f013237f2038c031009a15741ee802d002a0b0c00484f1002e01c409a8557176a20644fe82791792023428b8e1e811b226c4c289d680e300c42ae8684809b01341e78023002e0e7c018802d002a0b0c00483ab026a032c4178e2304da01c4250825101f501c60188023002a00b409a801709e2155c40c845c809b1574018c031007200b400a82c30012000c1e783ab123200b421383dd10ee04043ab89f115aa036c71140398062000c0168015058600243258100806313c462a90c5005a00541618009215e0f647ec89f8803b3f64857401589e20054026401b8c3e2ca200ac0150046005c278858f075600741e7807d06e6115c22c858f0b22200c3cd807110b2185c1ec855507d20f7400b85b109e200b42a08afd180a00c4819801b043e098c0db8a73041228b2018c5410062098c19a8363166e221c4ea8ca102ba29cc322880912de1c148f14031802e042466b84171dae0cbc167401d805a1f5c2a981e6802b197c070800307b216c4278802d0b1e164440183cf038e3f9c7af801100260054106879b0c0e2164396861701da0e0c1f9801d1ef601247b1803108aa0d040ed81c1192e00b401c80df06b611c41d0808d1342045c49d40df8a82082451240398a8200e406f8209053e347200ec0e10b1e164410683d90cbe071c7f38f5f0022200c3cd80130c0e1cb4076838302fe098c00e821e82ff00b43a189eb147a11841d040ed879e000c1ee802d00e203b45ad8ae102fe1bc4296812482ff0cd4092cb371c3903b60da804907110386278804d8cbe243c15840318bba400c22a9032801300b4018814105320024092403180120a6409282990a460f6400484f1005a246c1d483ab079e0f74011804d01960a2c2ce80311fb204d4050cc55218a42ba018c1c5039e2344342830310e100260018017053200b42c785910012200c050822f20b500260168171079e0f74145803100120a7470c802d0282002414e8ccf193a0eac49781111c1900c6016814107b20a642918003079e16742ae891b01c23dec016814107ba0a2c1ec82990a460f3c2ce891b02e200c42058d1681c30a641a280491f7d02862c8858f05322ac2004cded005a378400480a10aae157c1e781351bce03b400b80e102fe206465184db0bfe196432788cf0a06092a076cde7014204d41e7855f001200b46f0865f004600b465185ff013203b45bf8c4f05d9026601691950ece217c21086890ec22f2c04c417f87ba35746f380a1026a0f3c01680091bc2005c12e80e1194617fc4678ab90ece09bc19c8ab481c3) (ReplayFast.packedGroup 6 0xd5c0c68e21015a00d42a380030196387c7a98a8281970d5c025802d031a388405680350a8e04d406540cd94663d4c51640a781c607fc025836117d632d40538e7f04aa0d14400833c8173151c7a988f8809700146a480510096036405c8d97019a035c0a78d4b11d1035e0028d1c819b0014066814f1a3903360028e910006237406688e703de09841b28ec7096612dc67584d10a0625fc3278b44819b00141ab86df11e502e60028c43073e008c1d58d97019a02b406a814f11ba000470f897f0dae01a457e87c91c42372406b8547034e02e42fe88f9048e0b1413f810881b300146a480510096038c1ed80c301b2042412380dd073e03340aa8d97029e234c70e88f3091204d447c40dd9a9204240288d97007600147af82470cd20f443b380a91a92038c06183db01d20144606815509aa0c6c32d8105034a2cd40ce8449004a307c2ba40d987b600ec1b28fd901b23d7c63840d99a920f6c028839f019a365c7ec804b029e23ca06bd0b90a3d012e6a48df6806b000c4eb800d13922374036800311420424123800d13aa237422989d106420552019c109000a0f6c55f400597e200141d88a1104ee03ac0e68033039200d407391c31e0a13541ef8a0d124d00ce0e48035124e11b4147400581ae0ec400181f10d562bac22a804b01ca00cc7a98fe71e0a12d426a850f109a03642f78005028206e206cc0e501ae07c457583b1009628443ad884d0a1e115435580dd1a9203642f784b481b30e1406c817881bb1aac34484b481b30c5c161831f10b101c68d2867d0fbe2a5403840d781ae3d4c0f880e100660ec466d810901ba039406c80df04bd038607083b103de035c3ad8a1119b6073422f80ed1c7e2302076cfd9092a2c1a070c0e701ae03ac01a87890d160ec4508875b006603840848fd90ef60f640958ced0fbe2c1c2fb40e181ba3d4c07580e50762336c019800304c2036454080df806a3f9c2098bfc81bb03ac01a878907622844344867b097e117c24a828f1451036607580350f121a2c1d88cdb01b219ec79840d9a37605aa06bc3b108c5033e32183de819b033c1d88bf101d600d4019875b1422336c3c481cd1bee033429e8a0f0f2200344528cee819f352468e40cd939602b42638f0d04c20ca419b89dd142606c452140b98db641b2056c00300bd029e05680a680c3006c03040b58d620cac06e40b38282216445540a38cf600a204bc6a9005101fe00d8b0080c7006c0404059862a042a02ac01b157900c600d8e80801f35240078e1e805f1a8c014c003003625e2007c0cf003635240349093000616040178039016a02e468e8029001e0e7c6a580311c1e0f7c03f852700b204ac03187cb0a9218e402a8b3d1d01015662581a500aa113423f80b3032a12f425440638eb20ee41f09131034a33946e48e1b062a011456e8de680b3033c6a480311c1e149c017803900fe0db405c8d1d001e006c0288d97005202d4034858112fe375474e80a3155607e43e5806301b205f404b871d0eb209044f0821b07760ee407880f5037a1d1c75c40319a9200bc05c8d1d00a2365c01c8029016a033c00d80690b020f3442d8bb312fe0ef46ea400f9a9201446cb802f007202e468e8029016a033c00d80690b0203343df87c90f861d643e78e9b1baa2bf442d8dc91c1e07dc0228c1100b243dc566836d00fe149c1dc800f01b2035c09c856b01e600c2066d03b095638142108dc8805f352401780511b2d00be1ed8d491c3a033400d84f5005e168431b8270805f352470e80cf07a2383c29380cd007600bc00d80690b02386c21880df0a9218e407087bf207633f470240e188ce352400d87590f0640141dd892b1baa01ec6f38193055a13da06fc7cb0f9a1e0c35e84cb1801033601780cf0036352403485811c4618ec1e88e0f0a4e03342a48e1b04d21f2a066c63b0a4e15243e686bd207612ac7028ac51b9100be067801b1a9201a48498581073e00bc1e880511c1e365c1ed8ca70a4e3874711863b0a921f2c3c18bd71c36111460684d5193d00be0678d490036020484980031a962fc47f383db005e37dc0668e231c3a1eb47bd863b17dd033e6a4801b1c4102e605c839f0f41033635484b48173006c6a480b50b0202e470f885b15fa37240fb84ff1c42383c274836d0a4e12ac3df87b30b2a006c040800302120d3c0c9863706e23a4a05ccd49016a006c2c080391baa387c710851d09f613fc7a18dc8816b352400d826301422aec2b9806b016a37dc4ea800d1c3e17fc711897f049a13d408a85ba816b15cc00d806b157602840068a7314aa418c2db8e228143006c5c4408d80362aea01cc0511aca354c78e80391aca00cc6828041075635f46668d851b0613ac6bb8279101901f60848251056e01f4326848e80fb0adc084825112fa183c8314039821e2f1c01580331a0900c61a682488037006c2ad802d1a9200c402480b507520b8c00a40318ab60ea46a4801505c616442c78d49002a169c3cd8039006215741e7891907b2000c0168ae11e623d8c0e1847d17fa13743784039806200e41e789188073327401c80311ca100e600d802d0006157443e803915863dec51e40718e66117a01cca35017a00e40248a3c8073290c7808a2280630eac2c8858f005a00c42aa84f107520f641e781a5152a15746a480390b4e1e6c281828508f2)) (q (ReplayFast.packedGroup 6 0x1c140398945022e2952039c019147a019c00280711d8e07bc08487d914ce01a44b7848514a901c600c88f300e600640388a3d00ce031c41f800300be01a44b781dd012a056405c85ed14aa02fc0b18a730d2e1fac0c58a1b14ce18d41df90c9121502fe47e8293040102e600c807108c501ce038801908b501c603880c715e501c600c8a55003223cc011807103de000c4ea80e300be01a44b78261015202545ce80b9022e292c4f180bf00e6058c59b83db1b7901ce00c800504c2278c1a681dd065a08e450d822b02be01cc6854071815202bc034801901c603a4038896f14aa23cc05cc117173a11c2038c109048e19a400c84610bea18c4673853c80d301c40f480050032000c06380c50182019c4ea80b1147a24a40118397066a27e4034841106e24284195823906f619b41b284f880d300640638067147a0e5c00281e9016224a40628519065601a2038c005018501b6326800711b1019e40280348033352400c405d9e2244c41c6839c803301740f88005003211a455f8f0b1d2224a4029885319423f643598675192e1f8200cc019194e038c0f880b10152019c5ce806c80cf02c47a9801900ce01740f883450d66098422f87df04421084399401981c607c42d58037003201b40588f5300ce046a036c0af1ea601740ff81f105860f54012893d0d8a1f7c5834019806e02bc0f885ab1ea6114c0718067168e176c1ed8fd9097e042433c8247003205543f684711bf610c46fc406780ba019c429800512b211a2033c00500ce256455f406783e22bac355805d1e26064408483290fc1017602e800500e23c2c17086791e0e0b6c10180670046116403680d703e2055c90880b9027e0dcc58640b9801a00144808059138e108c2de88e080db017471f80d7000a019c22c802300e23c2c16d82e11df619e4783921102ae11c403684331bf101c6033805d03e200ec2d583db0d6a1752033c05d000a20441d68e3f1322117a02ec071000a017403380d703e2000c02f89291fb21acc05c8dfd0046198c8a980f9158102e601a8dfd0b0a37fa038c00500ba11a40608abf2362019c06b80350006230402f800d21a21fb47ec86b3066e0ca45d1848105e208e42e085b707f601c401189c709ea412c6a085e880bb019c06b809500ba000c02f800d21a21fb44608fd904c20cd419b83290902258417885b70a8e3f1c40488070e0a1c8c05c88e50489017606e802300ce035c0f88005000600ec22983ab1ea602c41e883db00be038c7ec84bf071e04241ae86770cf6120c32e848900ba3f3a06ec0dd01be0f6c7ec40df80062a0433d83db1e0d037601b83db194e3d4c0588fd917f9036601a800516ee0e8c4d2406788aa116406b81f1006a0014001805f12b246c42348abf125202dc0cc8bf30fbe3d4c06c83fb139623a45018067027a28ec0c1896481b328145238967149e249452440d781ae07c400280d907ba0f647ec892881b3037406f81f1000a0364494810912b246941e887ed1a721d9c54a40d98006017c01a80051fb228dc1ed83fb01b1037e001805f08b200340aa88ed139e19bc34d82f70ace3f644f98481066e0ca452d81bb142d0376001805f01ba116400688ed139e19bc17b854713e60cdc52d40dd8006017c01a800501ba46c47a988b115450376001805f12b20f6c7a9800d1fb20be42a387ae81b346c452240d781ae23b40878155048e000c02f803502123f6438a82e7090225a419b83291bfa077452d8a170b0a161c5e840d788e203644e78155048e000c02f8035000a042406b8fd903aa46c42408a5b148a32a41fd8a17146e0ca422c83c681b311c40aa82470006017c01a8005139e042406b8fd9236211a452283fb146e11640118f53094633b408d81890ccd035e04a89cf11da0554123800300be04247ec86b31dee12044b48cb103ba0cdc1948a5b142e1a5c65e40cd89ea400c82581fa80ef001403b40cb8036424a040c0cd1e3a098c066800706c2020419b832d0b16193446c804908b9020600d808106c20ce43518263019a1934196833700d6000c00b801b0c4e12e45a5856f18d6032a066c33704c62fac02483391a92006c196806b0d4602045a5861508ba162c065c8c119da17da035c3db0d46006c793801b0006005c8498c5b1d56033436180cb010201ac084856f236a31647ec916713f229544b7811f05d611c2066c6a300363c9c5f540cb80360de484991d68173122489640ad87563ef2053c907022e2aa2036c18f1af501a6240800302e62752033c00503de3b1c13084c7066a0cdc19486fe809700d400187f0806b012c1b0806d000a352402580350596310a01acd490212091c03680691b92019c1cf804b005a388401a80ad000625640b18ca707b602a464d8863150101a60028d491a3a00d42fe804b005a035470f8069074a38142f08301014d019e0028d1d01aa0114033406d800a24a4084804b005a352471081e903e2264c1288035015a01446cb860b02c625bc3288bb280cf019c3668aff20e6387a01ac04b006a0d8405c403580960d84056804b005a388403680350a8e033205cc18d009501b61ab804b031a01b41ab804b005a02b47108035017223ca036c357009600b4056818d001a0c2c18680351c420b1414c85470a8a032c420883d056e3a1c1528e231b2e379c4c785b5099e01b2065c04b005a) (ReplayFast.packedGroup 6 0x13612a82d6802b3f640a5400b8016006c79e809505ce0052005c00b009a00b479e817113f1013600d890f09de055407d8653009a0a42005c20b001600520acc01b09bd055e00d807c82ab006c11a4153803615848b08cd4820b006c2e48649020a0442075c0eb153d052e00d809480eb0bbc03a41458b3e242209fc17b01e104f66e682431ab904e63b3807c819b07441298c92800f001c066400380061ba2030c00300c1029600180a48267000c188400980060022098c0030c9502ee00180ba825b000c13a41278006089a092c00303c1047e00381e28233000c3424115800e17a2043c003010d0446001895a821f001c0eb410d800e3062082c00705790406003811881fb000c44a40fb800e2482079c0030de103c6001918881df001c11140ed800e2062075c003115103a6003868281cf001c4a840e5800e2bba071c00310d103860018cd881bf000c58940dd80062b0a06cc0071631035e0018ae081ab000c4dd40cf80064192063c003136503160018870809f001c02740c380063222060c00318f902fe00187fe8173001c5fc40858006021205bc007159502c60018860815f001c3bf40a98006436a053c0030d7d027e003862480f3000c03c409b800e051204ac00304e501f6001826c80e7000c1374071800607d2037c00311310096003802480db000c4494069800621e2033c00709c9010e001887e806f000c43e40358006223a019c0031101008e00188868033000c432401780062232003c003002d00166df8c270211000e002800301860314021400380320d84003800300be0254019801905ca008c479896f0212091c3348a55022e28b464887530e0a056c2408035083a407201ac03311e625bc0118a55022e001c01b8019058200b477e80350d42304c1098d9a806b001c011803312de295408482470cd202a4057809500320c341858dbf0662324c607827b042e0dd41094023806629cc0198639166e00641b080332222008c114800300be001c04a801905ca18e451689d502c63c943d840238046098402140238c72001c04a803300320b948888a2d12de1ec43a987051866061c50d815d02c2299c31a8cac800f006401182b3006a0ad41b08007006600b40018beb0682049c30581a11a563efc2548b1512ba029c6cd4035804600d457e801905660d840038033005a34ac4ea804b9f7e12a458a40358032008c1b082a500662be2011c0191da6001e003802300320d845678035090200cc039896e806b006401683de804700645f5800707020adc15a80c5048e0d844128d4904be008c18582d30ca2055400c802d006a2c540898435138d00d601989d4804700645f580c5000e0d84412825f07020adc15a82471a9200cc350830100de178401184570c1630e4328862902aa27b44574023803200b401a8003004603641e04007800a3a4400c802d0c56001c19681091252322c41a91d701fa0cc42be82510af615dc14384e51a9200cc00c802d006a000c46383710096044c1e040078c5600147488019000e0c9c196807c80872fac00c40339ea600641b080328047000c011403383e200cc02140238046017a021c005125100ce0f8803315d600641a282a506162fac123866901c6001405783ad181e059c6318bdc804728f402180232392290a021c01906c200145fb84a30162030c398852c804728f4021849500ce008c034801906c200b44918b2f0912045c4618dbc80d328f400c80670046010c67c884d23920b9446b919b0e961d3439287e900d204c411483f880d30064172916d145624e2033ca3d0086213400c836105ca26244cc895d133e235c2a385b7138219ac829404380320d840218989133626644ae88d70c3a120c4a4404380320d848e48697147a0b94011806703ba010c22a806916662cbc59c861d02c21a42034c1dd22da2b62033c9231266235c5d3404383ba010c56c8b2e80870774244916d021a2cc42948b328047472400c836105ca151c47f850115190066002801900d201c47858e9113aa20fc0338023017207bc130814b19c235241b98371161a026c2408b3707be033c29c8337008601b4584409b806a0064001805f00e200147858067004602e40f782611a9202dc7488ce11496278c4ea809b013e1bf42c387251f16127a05bc9d50b0a058c24f832d0f15027e00c88f300d225bc03380050172295408b80711e163a440f78ce11496000c02f82610332076405b89e3073e210441e89d501361c0437e87030e0a1e3439283330fba202421d84371ed63b3c50d858909d6165c11684ff065a3e445158a728137006441f800500e202e40f780671e163a446708373161a03bc479806912de295408b8a4b0756352413089e300460e7c0ee883d13aa03548968185013e026c0d7816102be299c50d80bf0e523dac1148b770d9e269205fc6f90f1e054c21b86cf081a36c473b848a81730014038810900ce008c034801912de23cc41f8e91000602e424083df06e2295459b8117090a2804533849b0c520f143468efb17162f6205cc069003225bc4ea800300be28b4794874d0fd21a7c002807111e63c2c5b089f900e629cc3b98a1b059e0b2442785f480e7000c02f8a2d0d3e23cc5b089f914aa045c4aa8a010ba20032033c069003225bc479800500e2000c02f8a3d00ce3b1c0f78a2d02123ca43ec875314ce))) (q (q (ReplayFast.packedGroup 6 0x2fa007c003014d001e001807c800b0254001c0030d4602040144003800e0d8401880070d6202942b6856f04c6032c02483710756019c00181770ab2195c2d68fc5084e1172001c031000e1ac4052856f0ada098c65d837100ce0eac1b98d49001e012403180050006006c4ea89a504b6216c8bd836302560c54194841307be27e425484c30b4203a2007c0031a92003c6af8031000e098c35880a50ade15b41b880670092007c03f828317a9007e01880070092098c6a4800313aa29543588063000a006c097829514e60bcc0898457063a0d8c0a4400f801e036c00380490045001e02a803106e2025c002801f09520f34027841b03920eac003404f800a007c027805d095201ac57e83f880d7025c57c405d800a00c400f804f068a12a41e683730196244c661404f80620dcc73b80051a92013c1528bfd012e007c2408003003617d467680ea809f00141a2401f812e117402e80030062006c1ef837106e6018c00283ab00e201cc186801f15f224746748e5f125a2b3c037401f80620dcc02e83ab000a01c40398fc51a92000c00d83df0196007c57e806b1f7e013a039cfc5028e000c00d83df0196018c17087331f4601ae239893d0219017600282ce809f2c5427340059ef6013c02e80050ae6098c5528a55001a28245168a730b6e01d2002c05d009e00c4031800506e63dec0358d4902120eac22e8081066a07ac45d80b5080901ae02e810901020cd42ed405d800a1604354807f0119013e002803106e2013c0508073084e017432b85f2809f032c002803106e20dcc7bd83ab08ba38fc7e28733093a03647d1841f043a0092002c361000a0adc87c40058196013c0518004809f025c1858f7b0036000c22e814700c6333415a84070212094c57e8195009e044c4e384c51629013e7bd89d4806300c4027846280631aa4027803100d501e661b89a880d7035c007404f8546015200fc08b011e0302002c30d0d52206c1864003997601e40358003000a00ec0558063004a013c0148109042e050c3548c92800b0d8404b801f00760c2c002819b00c603340844079807601e400180f1010a020c035802901e61aa435780c080d70d84001404f812e0c2a001c0030b96081435480a50ade2f2c035804f0b020f6c27a88ad07a202e4043808d825200a2043c12f1f7e0a546cd404f8092025c001c003010e0152001c003009e068c0cf84630756000c6a4806b00760f441b880ab08ba018c065811f0136114479d8a8e809f118c1d5806b010e0cfc882810900060f4479780ab08ba018c065804f08a2066c8c6824f215d021e0018d4900d6012419a81eb033e021c22e846f016a176c0a089fd13fe38042db8ae6810f0cd4024842d08de1172001c06b1a92250c046808700aa000c23e80f107b63e8c7df8dfa800701ac0438341068a0ab40658002810f023406f80cf00d6006c35882630092003c2d7803b010e0f441ed823d01ae0e7c1d58098811b037c0678d4900d60234024800f0076021c1e883db047a035c1d58b371c5a34847038dd9089e384a046c109011a17d2076c80305e903ae55c895d15262aa44aa890681ab16dc73840d1802a006c1ec815a806b275c0fe8a9707fe00d205dc3b100ed02de6a48d1680cb1a542f1835100ca110431e87930b061802057c09515a63dec09a8344805f27e40688337005d01be00d806e80bb006c05b405b80b60172039c0732439029600d85928013006c004409f80364452039c459002901be057826680cb1a540d94039809201f200ac065003602940938015014a01cc0328155007210f401683d907560ec40378fbf1cd234f4727809f1cd501be00d84f10ac243148b083d9079e445423b806f083e0d9408740a5807201cc032801b005a055400484f107b201042b08e1d19de3efc4ab816500dd027e6348e5c8073006c01c8335012901ce06a83370073019401c80d500ca00e42ab855f001602941c8809f072601cc00d86a701da03ba052c00b1f7a055a039c00b0036049a01cc00b0036049c01c406580e603ac03240739a9203ac00d84df029603ac039801b084a116c22e8335017612a40aa83cf014903b62be807c81d703ac22e855f0aae00b408280ec81d7002c00d80d1866e0252039c01b00fa025403987d9066e002a039c3d90036137c1e784f1218a446a037c531163a06aa032c0390016006c1d5811080c309947e24039803620ac00d800b02ae00e46658a908073006c01680390016055c7de8edd02ca025201cc039001613c41ee83d9075214b40a9403980c200b401c820b0d8e42840b84039807227f41a2806507b23f62032c0610b9a006c57885171a7e01bc03289108073002c2a0803900e603ec67c8ada80e700e40398bf315b501ce00d9115001601cc7de80d1067e43bc56d81ed0d2500e6030801b222a002c016803901d601cc7de80d121de054c27981230d8d03ae5f9846280730184005802d01fa1d9c06883d702a600e42798cef01d503f61ec801b00e63f6451e40618016006c0a580611fb20f4c09c40fb81fa27f2030c01b01c1002e030800a802b006c05f400b81f6002c331801513f1056e7ec80948017002c61d802d1e7a014436340fb89e2002c61d8f3d005a03ec85086c681f7002c85083d90036002c0a58365168a158429880fb088e205207dc00b1876052c7ec865b15cd) (ReplayFast.packedGroup 6 0xdec00589c7054242840894013800e0cac1b08335005603441238009001e0e7c1d88f7f093e004c00f801b12fd004e068800101a6269473984230075003e000917e801300141b08077001e004c004801d1a9237f400a801f026a348c02f8013003a17f4068800108be04b471f82f10a8e0352007c00f1a92005409a83650026002400e85fd01a200ac24f825101d9003e6a4836306ca004c004801d01a20004017800f006a010c194807700be00ac24f8d9d1a46093c1288acf029e20b471f876711de110c475400f9a92004c004801d1bf9002651e8021001e034409a802900123882010c0050002019c0188a910ece3ef435981f3159e022422581a0803b17f40374015a01a004e002801306c20034356800300f1004e020836306c200343568015002600bc02c83150cce173a009c015001a1ab43038f5f00261cb200ac00d000600c4068802b12fd0046001800c801719b46764009947a00dc002805f14861a5c01480d100063c740068009005a25945f48cf9147500260018335008613248664001800a000400a81f3001216c409a8021013e05646a4801d000e094c3b3800b066a0094112848d0022104c2ba402580020054010801d026a001c3b3800b066a0ca400485b100b6094c12a81f30d66027c0ac8d4900c2009426682ab1dce009c34082d903b2262c0a8402d81ba011a013c13505be12e40e4852f092a11e2012c02f09e21bb2010cafd1a9200ac03a80090002001400180488013002400acd4900560b940168007049a01d2004cd49000200ac00480d115fa005200fc2bf026a000c2ed4015938e0afc09a83690bb500266a4802b002a007c00489c70b460ab40d48001000a001c0f9825504a61a3c08340099a92000409a81550012388a00fc001026a08ec18a825709ed00566a4802f000204d4002800700061acc01240019a9200042fe8afd002a00ac03a8021000a0cdc1b2849f0bfe271c00f802584aa03b200fc4f508c6350482583ab00e60172000c00506c60d94000800704aa094c1324001800200ac57e8015003e044c03a800506ae008414c8027004a0bfc39f80f7155d009e00f802b004e0032000c02b15fa005401f89c7093e007c08980750042001419a833706ae0a6400e802505fe1cf439f87590daa2abc2188b1509523f9c232897f134a2c6c1d38297000100fe0158afd002a007c0898433155d00960028361003e2bf400a802b19be108a010c0050086007c57e801500560d841b28363004a30b403a811305360a8401089c7026e094c083402586c60d941b0803f1e3a001c433802517b100fe1b183610086007c57e8015005601d4089829b054200844e385a305aa06a403881d8804304f4119401f800a0d8c1b2836100422bf4015801d0096007c01f8e7701ca089426884dd028a3c4a00fc021000a0d8c015801d06c22bf400f803f1cee0c940648844809700440298844803f00141b18021185a007c64a82250022211200fc00500422bf400a85050ba6007a010c00505560aec15a8afd002a00ac00e8365066e0cd40268e95000e0954129821716ae012c010803f01cd013619a82b5057e01346528a86809b00ac15d8afd002a0afc4e380750093065c24f402f85860504021402584a60aa41ea804c803b352401783d1129e25fc00e807505ca02ec2118005000e0f347ec8049015a01aa00ec01d078601c4012812300ae01ea012c01d078600141b18071099a0efc0978329151600fc012407b8da604047db401d929e00741e7807b01ae00141e68fd880f70f444bf402f805e001200fc05106c20d9403a804300f603fc336401d803a253c1e78373079a0f4458a807512fe39dc172866d0086007c002401d929e0f3c1b983cd07a213d4365897f057e006c0a28135003901ee03a82e500860b5c336407586f60012038c253000d014662c83351285011e4b2805f146a290c63b8036808b000c09a80448087011c4fc804317e602ba023c9f9026a010c0578003008b176c08d404386ae0012001c00308b20102001c45908aa000c02880070122010a001c36103e61acc22a8fd907b60f6400380891896011c03b86071ebe004c39680450162000c68e404786c207cc35984551fb2001c0448c4b00ee0f6c1ec80470d8e01c405890d71a6901c603b897f1a3a093c09883290b9d011e0f986b308aa001c0448042808b108c60d88e8807741cc0228c60806b36741508e34805f00541e98fd8805700d40178fe71d0600ac0288c428057251c0178ca7073e00ec67e8fe709ea00d41e88d971c1e3474702836d008e0b8c0b78de701ea003c6fb8831029e00ac03886ba805f00bc01a8e831c4500be741803500a200d41ed8e1d006a365c21a803507a23a2c707863b0a4e00bc70d8bd708ce1e1c3b587a907761244038c07b027d00be01a8e8b0c7610d41e8803b0152296c09a8281231a4474017404380be019c20083fb008500d6002807107b63f6406b83d1006901c61d58070803f0cdc7ec8335003e2952038c3db00e2006c039cfbd000d01c67ec8004805700ac09086eb204d00a6521854700bd007e00f8489005101be07c805e806b1d9c0034003800600d2035c0030265019e001812480bf000c02f40638006046202ec0030229015600189d6809f000c66e40498006038a018c00301c100a600180c6803f000c062401b8006)) (q (ReplayFast.packedGroup 4 0x1401c90d504620244027400f801a0e7c03b82b7016d0036005839f00ee003473f80b6801b0e7c009890080170e7c00980b0801300244e7800908b2114c09a8005160a01544e8800d13b6274c00588dc80130004004400b8b6e0192000c00500be005400580070002008c52f80c30022027453988f302760cb40078a1b0036292c1a4815f0a9500460038023013a240c29b8a670fb2292a005c0070016004400c81dd002e017c2a38045003e02744818537004229143ec8a52804328ac311833a803f1a5401987eb065201a200bc01903ba04d4000800b008a296c5328117027604d400b809d000e0ca40078a21149e0d240af8181017a040a00cc1351fb2125447c805f0032240c4784015802a000c000800b001a25a44b5800b026a25d400385e30d2a16dc02f80450a8e0ca44b1800f0692187c4b3863f0aca129a00ac00b12dd0006005845312de114c479845314aa114c08b8001001603441b08471023a01441b1803d065233b433384ba8003114c22b800105ca024a005c00b00270024003400b866a0cac0058207029a0d940f5810b00860d8403180130a7602cc00583350656199c3698fb680270cac19a800b040e0d940f58361047e20ec08580430002050462b8ed908ae181c49a814880170cd41058013066a010c1b0802b01a2) (ReplayFast.packedGroup 2 0x300022752001c0030012001a001c00300262752001c0050006002c00989ca80030004009400b80160e7c0098077001a01bc02a86e100d9003600e839f00ee00346a68415026a004c00785b713b5003e1cf8013139d003620a800d001e00441cf801311b90046172839f0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26927 : (runProg 6 (evenMask 217) (s26927,get4 s26927 0) p26927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5236 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2049,Z6016,Z2049,Z2049⟩,⟨(R Z3092 u44 44),(R Z7237 u18 18),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1264,(R (R Z5336 u48 48) u86 86),Z1264,Z1264⟩,⟨Z2348,(R Z6226 u18 18),Z2348,Z2348⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,(R Z5610 u106 106),Z1424,Z1424⟩,⟨(R u49 Z2610 49),Z6712,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3454⟩,⟨⟨(R Z692 u30 30),Z5105,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1787,(R Z5785 u48 48),Z1787,Z1787⟩,⟨Z2859,Z7015,Z2859,Z2859⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4174 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z965 u84 84),(R (R Z5257 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2125,(R Z6075 u104 104),Z2125,Z2125⟩,⟨(R u63 Z3138 63),(R (R Z7276 u18 18) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4855 u48 48),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1304,(R Z5381 u86 86),Z1304,Z1304⟩,⟨(R u102 Z2388 102),Z6464,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3291 127)⟩,⟨⟨Z480,(R (R Z4998 u48 48) u76 76),Z480,Z480⟩,⟨Z1490,(R Z5668 u48 48),Z1490,Z1490⟩,⟨(R Z2672 u20 20),(R Z6760 u18 18),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3525⟩,⟨⟨(R u94 Z716 94),Z5156,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1824,(R Z5832 u48 48),Z1824,Z1824⟩,⟨(R u113 Z2946 113),(R Z7052 u18 18),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4239 u20 20) u48 48) u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1075,(R (R Z5275 u20 20) u84 84),Z1075,Z1075⟩,⟨(R Z2212 u44 44),Z6124,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3200 u30 30),Z7430,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4890 u48 48),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1334,Z5494,Z1334,Z1334⟩,⟨(R u49 Z2509 49),(R Z6604 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3323⟩,⟨⟨(R u79 Z551 79),(R (R Z5032 u48 48) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5727,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2753,(R Z6867 u104 104),Z2753,Z2753⟩,Z3589⟩,⟨⟨(R u79 Z743 79),(R Z5189 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1900 102),Z5856,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2986,(R Z7173 u18 18),Z2986,Z2986⟩,Z3794⟩⟩,⟨⟨⟨Z146,(R Z4714 u48 48),Z146,Z146⟩,⟨(R u88 Z1216 88),(R (R Z5300 u20 20) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z6176 u18 18),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u94 Z3222 94),(R Z7784 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1392,Z5560,Z1392,Z1392⟩,⟨(R u113 Z2536 113),(R Z6647 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3392⟩,⟨⟨(R u15 Z622 15),(R (R Z5060 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5762,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2801 u86 86),(R Z6908 u18 18),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3649⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z5955,Z1977,Z1977⟩,⟨(R Z3017 u106 106),(R Z7215 u18 18),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5243 u20 20) u48 48) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6028,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3101,(R (R Z7262 u18 18) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4781 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R (R Z5356 u86 86) u106 106),Z1273,Z1273⟩,⟨Z2367,(R Z6232 u18 18),Z2367,Z2367⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4951 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1443 u76 76),Z5626,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2635 113),(R Z6731 u18 18),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3460⟩,⟨⟨(R Z696 u30 30),Z5138,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1797,(R Z5820 u106 106),Z1797,Z1797⟩,⟨(R Z2881 u24 24),Z7026,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4202 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5262 u20 20) u84 84),Z1023,Z1023⟩,⟨(R (R Z2133 u97 97) u106 106),Z6087,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3153 127),(R Z7281 u18 18),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4866,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u94 Z1319 94),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2397 u106 106),(R Z6484 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3295 127)⟩,⟨⟨Z502,(R (R Z5008 u48 48) u76 76),Z502,Z502⟩,⟨(R u94 Z1527 94),(R Z5698 u48 48),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2707 49),Z6820,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3542⟩,⟨⟨(R u15 Z727 15),Z5170,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1842 u34 34) u44 44),(R Z5838 u106 106),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R u113 Z2955 113),Z7112,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4406 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R Z5287 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2219 108),Z6140,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3208,Z7659,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z340 79),Z4896,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,Z5510,Z1364,Z1364⟩,⟨(R u49 Z2514 49),Z6616,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3327⟩,⟨⟨(R Z562 u76 76),(R (R Z5037 u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5731,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2774 u38 38),Z6880,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3613⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1913,(R Z5863 u48 48),Z1913,Z1913⟩,⟨Z2992,(R (R Z7181 u18 18) u104 104),Z2992,Z2992⟩,Z3800⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4747 u48 48) u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5304 u20 20) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2318,(R Z6200 u18 18),Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R (R Z7827 u104 104) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1397,(R Z5569 u106 106),Z1397,Z1397⟩,⟨(R u49 Z2542 49),(R Z6663 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3412⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1650 88),Z5766,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2820 63),(R Z6913 u18 18),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3663⟩,⟨⟨(R u79 Z786 79),(R (R Z5221 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2001,(R Z5963 u18 18),Z2001,Z2001⟩,⟨(R u127 Z3045 127),(R Z7221 u18 18),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z5247 u20 20) u84 84),Z934,Z934⟩,⟨Z2095,(R Z6036 u18 18),Z2095,Z2095⟩,⟨(R u108 Z3113 108),(R Z7266 u18 18),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4795 u48 48) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,(R Z5367 u86 86),Z1283,Z1283⟩,⟨(R Z2373 u38 38),(R Z6340 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3261 127)⟩,⟨⟨Z463,(R (R Z4975 u48 48) u76 76),Z463,Z463⟩,⟨(R Z1470 u30 30),Z5640,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2655,(R Z6748 u18 18),Z2655,Z2655⟩,Z3465⟩,⟨⟨Z704,Z5143,Z704,Z704⟩,⟨Z1808,(R Z5824 u48 48),Z1808,Z1808⟩,⟨(R u88 Z2900 88),(R Z7041 u18 18),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4222 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1037,(R (R Z5266 u20 20) u84 84),Z1037,Z1037⟩,⟨Z2143,Z6095,Z2143,Z2143⟩,⟨(R u127 Z3164 127),(R Z7289 u18 18),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4879 u48 48),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1324,(R (R Z5404 u48 48) u86 86),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6580,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5015 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1533 94),Z5711,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2732 113),Z6827,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3560⟩,⟨⟨(R u15 Z732 15),(R Z5175 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z5845 u106 106),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨Z2965,Z7143,Z2965,Z2965⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨(R u94 Z3213 94),(R (R Z7670 u104 104) u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4900 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,Z5534,Z1375,Z1375⟩,⟨(R u113 Z2525 113),Z6624,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3353⟩,⟨⟨Z582,(R Z5044 u76 76),Z582,Z582⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5738,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2779 u38 38),Z6889,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3617⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z5869 u48 48),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨Z3004,(R Z7193 u18 18),Z3004,Z3004⟩,Z3814⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4764 u48 48),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5308 u20 20) u48 48) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2338,(R (R Z6207 u18 18) u104 104),Z2338,Z2338⟩,⟨(R u63 Z3241 63),(R Z7852 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z5581 u48 48),Z1404,Z1404⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6672,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3432⟩,⟨⟨(R u79 Z657 79),(R (R Z5070 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 (R u98 Z1750 98) 102),(R (R Z5770 u48 48) u106 106),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨(R u127 Z2840 127),Z6930,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3670⟩,⟨⟨(R u79 Z793 79),(R (R Z5227 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2022,Z5995,Z2022,Z2022⟩,⟨(R u127 Z3056 127),(R Z7226 u18 18),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4034 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R Z5253 u20 20) u84 84),Z961,Z961⟩,⟨Z2108,Z6067,Z2108,Z2108⟩,⟨(R u63 Z3125 63),(R Z7271 u18 18),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z250,(R Z4822 u48 48),Z250,Z250⟩,⟨Z1288,(R (R Z5375 u86 86) u106 106),Z1288,Z1288⟩,⟨Z2378,(R Z6439 u116 116),Z2378,Z2378⟩,(R u63 Z3268 63)⟩,⟨⟨Z473,(R Z4983 u76 76),Z473,Z473⟩,⟨(R u94 Z1480 94),(R Z5648 u48 48),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2668,(R Z6755 u18 18),Z2668,Z2668⟩,Z3505⟩,⟨⟨Z710,(R Z5150 u106 106),Z710,Z710⟩,⟨(R Z1814 u97 97),(R Z5828 u48 48),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2921 49),(R Z7047 u18 18),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4230 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u86 86),(R (R Z5271 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2159 u44 44),(R Z6104 u18 18),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3177,Z7339,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z302 15),(R Z4886 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1328,(R (R Z5413 u48 48) u86 86),Z1328,Z1328⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6592 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3318⟩,⟨⟨(R u15 Z518 15),(R Z5019 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1542 94),Z5715,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2743 113),Z6854,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3577⟩,⟨⟨(R u15 Z737 15),(R Z5183 u48 48),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1894 u38 38),(R Z5850 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2978,(R Z7157 u104 104),Z2978,Z2978⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4699,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1168,Z1168⟩,⟨(R u108 Z2285 108),Z6164,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u94 Z3218 94),(R Z7686 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z364,(R Z4913 u76 76),Z364,Z364⟩,⟨Z1387,Z5546,Z1387,Z1387⟩,⟨(R u113 Z2530 113),(R Z6639 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3372⟩,⟨⟨(R Z590 u44 44),(R (R Z5052 u48 48) u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5747 u48 48),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2790,(R Z6901 u18 18),Z2790,Z2790⟩,Z3642⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R u98 Z1967 98) 102),Z5895,(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨Z3013,(R Z7198 u18 18),Z3013,Z3013⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4772 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1259,(R (R Z5312 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2343,(R Z6219 u18 18),Z2343,Z2343⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1413,Z5603,Z1413,Z1413⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6696,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3437⟩,⟨⟨Z669,(R Z5078 u86 86),Z669,Z669⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨(R u127 Z2849 127),(R Z6979 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3689⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5231 u20 20) u48 48) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),(R Z6004 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3063 127),(R Z7232 u18 18),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5237 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z6020 u116 116),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R Z3094 u44 44),(R Z7257 u18 18),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4778 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1265,(R Z5337 u86 86),Z1265,Z1265⟩,⟨Z2354,(R Z6227 u18 18),Z2354,Z2354⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4946 u76 76) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,Z5611,Z1427,Z1427⟩,⟨(R u113 Z2632 113),(R Z6714 u18 18),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3455⟩,⟨⟨Z693,(R Z5111 u48 48),Z693,Z693⟩,⟨Z1788,(R Z5817 u106 106),Z1788,Z1788⟩,⟨Z2860,(R (R Z7019 u104 104) u116 116),Z2860,Z2860⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4190 u20 20) u84 84) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z5258 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2128,(R Z6076 u104 104),Z2128,Z2128⟩,⟨(R u63 Z3140 63),(R (R Z7277 u18 18) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4861 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1311 u30 30),(R (R Z5390 u86 86) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u102 Z2389 102),(R Z6468 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3292 127)⟩,⟨⟨Z483,(R Z5002 u76 76),Z483,Z483⟩,⟨Z1491,(R (R Z5689 u48 48) u106 106),Z1491,Z1491⟩,⟨(R Z2673 u20 20),(R (R Z6761 u18 18) u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3531⟩,⟨⟨(R u94 Z717 94),(R Z5165 u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1825,(R Z5833 u48 48),Z1825,Z1825⟩,⟨(R u113 Z2947 113),Z7070,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3739⟩⟩,⟨⟨⟨Z88,(R (R Z4242 u20 20) u84 84),Z88,Z88⟩,⟨Z1086,(R (R Z5276 u20 20) u84 84),Z1086,Z1086⟩,⟨(R Z2214 u44 44),Z6135,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3201 u30 30),(R Z7653 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z331 79),Z4891,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1338,(R Z5495 u48 48),Z1338,Z1338⟩,⟨(R u49 Z2510 49),Z6607,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3324⟩,⟨⟨(R u79 Z555 79),(R Z5033 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5728 u48 48),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2755,Z6870,Z2755,Z2755⟩,Z3591⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1901 102),(R Z5858 u48 48),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2987,(R Z7176 u18 18),Z2987,Z2987⟩,Z3795⟩⟩,⟨⟨⟨Z148,(R Z4718 u48 48),Z148,Z148⟩,⟨(R u88 Z1217 88),(R (R Z5301 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),(R Z6184 u18 18),(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨(R u94 Z3223 94),(R Z7794 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,(R Z5562 u48 48),Z1393,Z1393⟩,⟨(R u113 Z2538 113),(R Z6648 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩,⟨⟨(R u15 Z632 15),(R (R Z5061 u20 20) u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5763,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2806,(R Z6909 u18 18),Z2806,Z2806⟩,Z3651⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5218 u20 20) u48 48) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1978,Z5956,Z1978,Z1978⟩,⟨(R u63 Z3024 63),(R Z7218 u18 18),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z914 u84 84),(R (R Z5244 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6031,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u108 Z3107 108),(R Z7263 u18 18),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4782 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,(R (R Z5359 u48 48) u86 86),Z1274,Z1274⟩,⟨(R (R Z2369 u38 38) u48 48),Z6287,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4962 u48 48) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5628 u48 48),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2636 113),Z6733,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3462⟩,⟨⟨(R Z697 u30 30),Z5140,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1798,(R Z5821 u106 106),Z1798,Z1798⟩,⟨(R Z2883 u24 24),Z7033,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4206 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R (R Z5263 u20 20) u84 84),Z1025,Z1025⟩,⟨(R (R Z2134 u97 97) u106 106),Z6088,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3154 127),(R Z7282 u18 18),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4876 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u94 Z1320 94),(R (R Z5400 u86 86) u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2401,Z6488,Z2401,Z2401⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z506 u76 76),(R Z5010 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 Z1529 94),Z5700,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2719 49),(R Z6822 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3553⟩,⟨⟨(R u15 Z728 15),(R Z5172 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R (R Z5839 u48 48) u106 106),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u113 Z2956 113),Z7114,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4574 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5288 u20 20) u48 48) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2223 108),(R Z6143 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3209,Z7663,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z341 79),Z4897,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,Z5516,Z1366,Z1366⟩,⟨(R u49 Z2515 49),(R Z6619 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3328⟩,⟨⟨Z568,(R (R (R Z5038 u48 48) u76 76) u106 106),Z568,Z568⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2776 u38 38),(R Z6881 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3614⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5198 u20 20) u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1923 u97 97),(R Z5864 u48 48),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2995,(R Z7186 u18 18),Z2995,Z2995⟩,Z3810⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4751 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5305 u20 20) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2319,(R Z6203 u18 18),Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z7829 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1398,Z5572,Z1398,Z1398⟩,⟨(R u49 Z2543 49),(R Z6664 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3413⟩,⟨⟨(R u79 Z647 79),(R (R Z5067 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5767,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z6914 u18 18) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3665⟩,⟨⟨(R u79 Z787 79),(R (R Z5222 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2002,(R Z5964 u18 18),Z2002,Z2002⟩,⟨(R u127 Z3049 127),(R Z7223 u18 18),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R Z5248 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2102,Z6039,Z2102,Z2102⟩,⟨(R u108 Z3116 108),(R Z7268 u18 18),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z244,(R Z4797 u86 86),Z244,Z244⟩,⟨Z1285,(R (R Z5369 u48 48) u86 86),Z1285,Z1285⟩,⟨(R (R Z2374 u38 38) u48 48),Z6343,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,(R u127 Z3263 127)⟩,⟨⟨Z466,(R Z4977 u76 76),Z466,Z466⟩,⟨(R Z1471 u30 30),(R Z5643 u48 48),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2658,(R Z6749 u18 18),Z2658,Z2658⟩,Z3498⟩,⟨⟨(R u94 Z705 94),(R Z5144 u48 48),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1809,Z5825,Z1809,Z1809⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7044 u18 18),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5267 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2146,Z6096,Z2146,Z2146⟩,⟨(R u127 Z3165 127),(R (R Z7290 u18 18) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4880,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u94 Z1325 94),(R (R Z5408 u48 48) u86 86),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6587,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z510 u106 106),(R Z5016 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1536 94),Z5712,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2733 113),Z6828,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3561⟩,⟨⟨(R u15 Z733 15),(R Z5177 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1871,(R (R Z5847 u48 48) u106 106),Z1871,Z1871⟩,⟨Z2966,Z7148,Z2966,Z2966⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4658 u48 48) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2273 108),(R Z6159 u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3214,(R Z7672 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z349,(R (R (R Z4904 u20 20) u76 76) u84 84),Z349,Z349⟩,⟨Z1376,(R Z5538 u48 48),Z1376,Z1376⟩,⟨(R u113 Z2526 113),Z6628,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3355⟩,⟨⟨(R Z587 u44 44),(R (R Z5047 u48 48) u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5739 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2781,(R Z6894 u104 104),Z2781,Z2781⟩,Z3618⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1958 102),(R Z5870 u48 48),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z3006,(R Z7194 u18 18),Z3006,Z3006⟩,Z3816⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4767,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5309 u20 20) u48 48) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2339,(R (R Z6208 u18 18) u104 104),Z2339,Z2339⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z4933 u20 20) u48 48) u76 76) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1406,(R Z5583 u48 48),Z1406,Z1406⟩,⟨(R u113 Z2574 113),(R Z6691 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3433⟩,⟨⟨(R u79 Z658 79),(R (R Z5071 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 (R u98 Z1751 98) 102),(R Z5773 u106 106),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨(R u127 Z2841 127),Z6973,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3680⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2024 u104 104),Z5999,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3057 127),(R Z7229 u18 18),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,(R (R (R Z5254 u20 20) u48 48) u84 84),Z962,Z962⟩,⟨Z2109,Z6068,Z2109,Z2109⟩,⟨(R u63 Z3126 63),(R (R Z7272 u18 18) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z255,Z4823,Z255,Z255⟩,⟨Z1291,(R Z5377 u86 86),Z1291,Z1291⟩,⟨(R u102 Z2382 102),(R Z6440 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3269 63)⟩,⟨⟨Z474,(R Z4986 u76 76),Z474,Z474⟩,⟨(R u94 Z1481 94),(R Z5649 u48 48),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2669 u20 20),(R Z6756 u18 18),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3506⟩,⟨⟨(R u94 Z711 94),Z5152,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1815 u97 97),Z5829,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2932 49),(R Z7049 u18 18),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4234 u20 20) u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1071 u86 86),(R (R Z5272 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2162 u34 34) u44 44),Z6108,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z3194,Z7342,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z308 15),(R Z4887 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1331 94),(R (R Z5414 u48 48) u86 86),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u108 Z2492 108),Z6595,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3319⟩,⟨⟨(R u15 Z519 15),(R Z5020 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1545 94),Z5716,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2744 113),(R Z6863 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3578⟩,⟨⟨(R u15 Z738 15),Z5185,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1896 u38 38),(R Z5853 u48 48),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2980,Z7162,Z2980,Z2980⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1171,Z1171⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),Z6168,(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,⟨(R u94 Z3219 94),Z7687,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z366,(R (R Z4917 u48 48) u76 76),Z366,Z366⟩,⟨Z1388,(R Z5547 u48 48),Z1388,Z1388⟩,⟨(R u113 Z2531 113),(R Z6640 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3375⟩,⟨⟨(R Z591 u44 44),(R (R Z5053 u48 48) u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5748 u48 48),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u102 Z2791 102),(R Z6902 u18 18),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3644⟩,⟨⟨Z758,(R (R (R Z5207 u20 20) u84 84) u86 86),Z758,Z758⟩,⟨(R u102 (R u98 Z1968 98) 102),Z5903,(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R Z3014 u106 106),(R (R Z7199 u18 18) u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3828⟩⟩,⟨⟨⟨Z194,(R (R Z4773 u20 20) u84 84),Z194,Z194⟩,⟨Z1260,(R Z5330 u86 86),Z1260,Z1260⟩,⟨Z2344,(R Z6220 u18 18),Z2344,Z2344⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4938 u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1416 u20 20),(R Z5604 u48 48),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2594,(R Z6703 u116 116),Z2594,Z2594⟩,Z3439⟩,⟨⟨Z671,(R (R Z5081 u86 86) u106 106),Z671,Z671⟩,⟨Z1770,Z5782,Z1770,Z1770⟩,⟨(R u127 Z2850 127),Z6981,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3690⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5232 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2036,Z6007,Z2036,Z2036⟩,⟨Z3068,(R Z7234 u18 18),Z3068,Z3068⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5239 u20 20) u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6023,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z3096 u44 44),(R (R Z7258 u18 18) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4779 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1267,(R Z5341 u86 86),Z1267,Z1267⟩,⟨Z2355,(R Z6228 u18 18),Z2355,Z2355⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4947 u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1433,Z5612,Z1433,Z1433⟩,⟨(R u113 Z2633 113),(R Z6724 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3456⟩,⟨⟨(R Z694 u30 30),Z5112,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1789,(R Z5818 u106 106),Z1789,Z1789⟩,⟨Z2871,(R Z7021 u104 104),Z2871,Z2871⟩,Z3699⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4194 u20 20) u84 84),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z967 u84 84),(R (R Z5260 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6079,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3151 127),(R Z7279 u18 18),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4863,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 Z1315 94),(R (R Z5393 u48 48) u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2390,Z6472,Z2390,Z2390⟩,(R u127 Z3293 127)⟩,⟨⟨Z484,(R Z5004 u76 76),Z484,Z484⟩,⟨Z1492,(R Z5692 u106 106),Z1492,Z1492⟩,⟨Z2700,(R Z6762 u18 18),Z2700,Z2700⟩,Z3536⟩,⟨⟨Z719,Z5166,Z719,Z719⟩,⟨Z1828,(R Z5834 u48 48),Z1828,Z1828⟩,⟨(R u113 Z2952 113),Z7110,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4246 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5285 u20 20) u84 84) u106 106),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u108 Z2217 108),Z6136,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3202 u30 30),Z7656,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4894 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨(R u49 Z2512 49),Z6608,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3325⟩,⟨⟨(R u79 Z556 79),(R Z5034 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5729,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2757,(R Z6871 u116 116),Z2757,Z2757⟩,Z3594⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1905 102),(R Z5859 u48 48),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2989,(R Z7179 u18 18),Z2989,Z2989⟩,Z3797⟩⟩,⟨⟨⟨Z159,(R (R (R Z4734 u20 20) u76 76) u84 84),Z159,Z159⟩,⟨(R u88 Z1218 88),(R (R Z5302 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2295,(R Z6188 u18 18),Z2295,Z2295⟩,⟨Z3224,(R Z7819 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,(R Z5567 u106 106),Z1394,Z1394⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6652 u104 104),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3397⟩,⟨⟨(R u15 Z634 15),(R (R Z5063 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5764 u48 48),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u63 Z2814 63),(R (R Z6910 u18 18) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3656⟩,⟨⟨(R u15 Z764 15),(R (R Z5219 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1980,Z5959,Z1980,Z1980⟩,⟨(R u63 Z3025 63),(R Z7219 u18 18),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),(R (R Z5245 u20 20) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨(R u108 Z3109 108),(R Z7264 u18 18),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4783 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,(R Z5363 u86 86),Z1280,Z1280⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6323 u104 104),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,(R u127 Z3259 127)⟩,⟨⟨Z455,(R Z4966 u76 76),Z455,Z455⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5634 u48 48) u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2645 u116 116),Z6742,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3463⟩,⟨⟨Z702,(R Z5141 u106 106),Z702,Z702⟩,⟨Z1799,(R Z5822 u106 106),Z1799,Z1799⟩,⟨(R Z2884 u24 24),(R Z7038 u18 18),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4210 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R (R (R Z5264 u20 20) u48 48) u84 84),Z1027,Z1027⟩,⟨(R Z2135 u97 97),(R Z6091 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3162 127),(R (R Z7287 u18 18) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z284,Z4877,Z284,Z284⟩,⟨(R u94 Z1321 94),(R (R Z5402 u86 86) u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6571,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5013 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1530 94),(R Z5702 u48 48),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2727 113),Z6825,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3557⟩,⟨⟨(R u15 Z730 15),(R Z5173 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u98 Z1848 98),(R Z5842 u106 106),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2958 113),Z7137,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4621 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R (R Z5290 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2224 108),(R Z6144 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u94 Z3210 94),Z7666,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4898 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R Z5517 u48 48),Z1369,Z1369⟩,⟨(R u49 Z2518 49),(R Z6620 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3351⟩,⟨⟨Z573,(R Z5042 u76 76),Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5734 u48 48) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2777 u38 38),(R Z6882 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3615⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R Z5865 u48 48),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨Z2998,(R Z7189 u18 18),Z2998,Z2998⟩,Z3811⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4761 u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5306 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2328,(R Z6204 u18 18),Z2328,Z2328⟩,⟨(R u63 Z3238 63),(R (R Z7830 u104 104) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1400,(R Z5573 u48 48),Z1400,Z1400⟩,⟨(R u49 Z2546 49),Z6667,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3417⟩,⟨⟨(R u79 Z648 79),(R (R Z5068 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5768 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6915 u18 18),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3666⟩,⟨⟨(R u79 Z788 79),(R (R Z5224 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z5980,Z2015,Z2015⟩,⟨(R u127 Z3050 127),(R (R Z7224 u18 18) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R (R Z5250 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2104,Z6043,Z2104,Z2104⟩,⟨(R Z3119 u116 116),(R (R Z7269 u18 18) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z247,Z4816,Z247,Z247⟩,⟨Z1286,(R Z5370 u86 86),Z1286,Z1286⟩,⟨(R u102 Z2376 102),(R Z6423 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3265 63)⟩,⟨⟨Z471,(R Z4980 u76 76),Z471,Z471⟩,⟨(R u94 Z1478 94),Z5645,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2661,(R Z6751 u18 18),Z2661,Z2661⟩,Z3500⟩,⟨⟨(R u94 Z707 94),Z5145,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1812 u97 97),Z5826,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2912,(R Z7045 u18 18),Z2912,Z2912⟩,Z3718⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1048,(R (R Z5269 u20 20) u84 84),Z1048,Z1048⟩,⟨Z2155,Z6100,Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R (R Z7291 u18 18) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4884 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 Z1326 94),(R Z5410 u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6588,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3316⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5017 u48 48) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1538 94),(R Z5713 u48 48),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2738 113),(R Z6849 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3566⟩,⟨⟨(R u15 Z734 15),Z5178,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1892 u38 38),(R (R Z5848 u48 48) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2968,(R Z7152 u104 104),Z2968,Z2968⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4694 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R (R (R Z5294 u20 20) u48 48) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2274 108),(R Z6160 u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3215,(R Z7682 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z353,(R (R Z4905 u76 76) u86 86),Z353,Z353⟩,⟨Z1381,Z5540,Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R Z6631 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨(R Z588 u44 44),(R Z5049 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5740,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2782 102),Z6895,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3619⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5204 u20 20) u48 48) u84 84) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1959 102),(R Z5871 u48 48),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3009,(R (R Z7195 u18 18) u104 104),Z3009,Z3009⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4768 u20 20) u84 84) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5310 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2340,(R Z6211 u18 18),Z2340,Z2340⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5587,Z1407,Z1407⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6692 u116 116),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3434⟩,⟨⟨(R u79 Z659 79),(R (R Z5072 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 (R u98 Z1757 98) 102),Z5774,(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨(R u127 Z2846 127),Z6974,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3684⟩,⟨⟨(R Z810 u76 76),(R (R Z5229 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2025 u104 104),Z6000,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3061 127),(R Z7230 u18 18),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4106 u48 48) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z963,(R (R Z5255 u20 20) u84 84),Z963,Z963⟩,⟨Z2121,Z6071,Z2121,Z2121⟩,⟨(R u63 Z3127 63),(R (R Z7274 u18 18) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z261,(R Z4845 u48 48),Z261,Z261⟩,⟨Z1292,(R (R Z5378 u48 48) u86 86),Z1292,Z1292⟩,⟨(R u102 Z2383 102),Z6448,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3271 63)⟩,⟨⟨Z475,(R (R Z4987 u48 48) u76 76),Z475,Z475⟩,⟨(R u94 Z1482 94),(R Z5659 u48 48),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2670 u20 20),(R (R Z6757 u18 18) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3517⟩,⟨⟨(R u94 Z713 94),(R Z5153 u48 48),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1817 u97 97),Z5830,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2940 113),(R (R Z7050 u18 18) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4237 u20 20) u48 48) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5273 u20 20) u48 48) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨Z3198,(R Z7363 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z309 15),(R Z4888 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1332 94),(R Z5460 u48 48),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u108 Z2493 108),Z6600,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3320⟩,⟨⟨(R u15 Z531 15),(R (R Z5029 u76 76) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5725 u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2745 113),(R Z6865 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3581⟩,⟨⟨(R u15 Z741 15),(R Z5187 u48 48),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,Z5854,Z1897,Z1897⟩,⟨Z2981,Z7168,Z2981,Z2981⟩,Z3774⟩⟩,⟨⟨⟨Z139,Z4703,Z139,Z139⟩,⟨Z1174,(R (R Z5298 u20 20) u84 84),Z1174,Z1174⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z6170 u18 18),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3220,(R Z7778 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1389,Z5550,Z1389,Z1389⟩,⟨(R u113 Z2533 113),(R (R Z6643 u104 104) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378⟩,⟨⟨Z618,(R (R (R Z5057 u20 20) u84 84) u86 86),Z618,Z618⟩,⟨(R Z1629 u30 30),(R Z5749 u48 48),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u102 Z2793 102),(R Z6904 u18 18),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3645⟩,⟨⟨(R u15 Z759 15),(R (R Z5212 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 (R u98 Z1969 98) 102),Z5907,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R Z3015 u106 106),(R Z7200 u18 18),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4774 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1261,(R Z5332 u86 86),Z1261,Z1261⟩,⟨Z2345,(R (R Z6223 u18 18) u116 116),Z2345,Z2345⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4939 u76 76) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1418 u20 20),Z5605,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2597 49),(R Z6704 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3451⟩,⟨⟨Z676,(R (R Z5084 u48 48) u86 86),Z676,Z676⟩,⟨Z1775,(R Z5783 u48 48),Z1775,Z1775⟩,⟨(R u127 Z2852 127),(R Z7002 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5233 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2037,Z6008,Z2037,Z2037⟩,⟨Z3071,(R (R Z7235 u18 18) u116 116),Z3071,Z3071⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z5240 u20 20) u84 84) u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z2053 u38 38),Z6024,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u108 Z3100 108),(R Z7261 u18 18),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4780 u20 20) u48 48) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1268,(R Z5346 u86 86),Z1268,Z1268⟩,⟨Z2358,(R Z6231 u18 18),Z2358,Z2358⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4948 u48 48) u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5613 u48 48),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2634 113),Z6727,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3458⟩,⟨⟨(R Z695 u30 30),Z5122,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1796,(R (R Z5819 u48 48) u106 106),Z1796,Z1796⟩,⟨Z2876,Z7023,Z2876,Z2876⟩,Z3701⟩⟩,⟨⟨⟨Z35,(R (R Z4198 u20 20) u84 84),Z35,Z35⟩,⟨Z969,(R (R (R Z5261 u20 20) u84 84) u106 106),Z969,Z969⟩,⟨(R (R Z2131 u97 97) u106 106),Z6080,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z7280 u18 18) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z275,(R Z4864 u48 48),Z275,Z275⟩,⟨Z1317,(R (R Z5397 u86 86) u106 106),Z1317,Z1317⟩,⟨(R u102 Z2394 102),(R Z6483 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3294 127)⟩,⟨⟨Z491,(R Z5007 u76 76),Z491,Z491⟩,⟨Z1499,Z5693,Z1499,Z1499⟩,⟨(R u49 Z2706 49),(R Z6763 u18 18),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3540⟩,⟨⟨(R u15 Z726 15),(R Z5168 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1837,Z5837,Z1837,Z1837⟩,⟨(R u113 Z2953 113),(R Z7111 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4250 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5286 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u108 Z2218 108),Z6139,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3203 u30 30),(R Z7657 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z335 79),Z4895,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z5502,Z1343,Z1343⟩,⟨(R u49 Z2513 49),Z6615,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3326⟩,⟨⟨(R u79 Z557 79),(R Z5035 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5730,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2768,Z6873,Z2768,Z2768⟩,Z3595⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1906 102),Z5860,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2990,(R Z7180 u18 18),Z2990,Z2990⟩,Z3799⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4737 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1228 88),(R (R (R Z5303 u20 20) u48 48) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2300,(R Z6199 u18 18),Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7822 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1395,(R (R Z5568 u48 48) u106 106),Z1395,Z1395⟩,⟨Z2541,Z6660,Z2541,Z2541⟩,Z3399⟩,⟨⟨(R u79 Z645 79),(R (R Z5065 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1649 88),Z5765,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2815 63),(R Z6911 u18 18),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3661⟩,⟨⟨(R u15 Z766 15),(R (R Z5220 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1983,Z5960,Z1983,Z1983⟩,⟨(R u63 Z3037 63),(R (R Z7220 u18 18) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5246 u20 20) u84 84),Z917,Z917⟩,⟨Z2084,(R Z6035 u18 18),Z2084,Z2084⟩,⟨Z3110,(R (R Z7265 u18 18) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z238 65),(R Z4789 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1282,(R Z5365 u86 86),Z1282,Z1282⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6339 u116 116),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,(R u127 Z3260 127)⟩,⟨⟨Z459,(R Z4968 u76 76),Z459,Z459⟩,⟨Z1447,(R Z5639 u48 48),Z1447,Z1447⟩,⟨Z2652,Z6744,Z2652,Z2652⟩,Z3464⟩,⟨⟨(R u94 Z703 94),Z5142,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1800,Z5823,Z1800,Z1800⟩,⟨(R u88 Z2889 88),(R Z7040 u18 18),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4214 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5265 u20 20) u84 84),Z1032,Z1032⟩,⟨Z2142,(R Z6092 u116 116),Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R Z7288 u18 18),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4878,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1323,(R Z5403 u86 86),Z1323,Z1323⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6575 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5014 u76 76) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1532 94),(R Z5710 u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2731 113),(R Z6826 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3559⟩,⟨⟨(R u15 Z731 15),(R (R Z5174 u48 48) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 Z1853 108),(R (R Z5843 u48 48) u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2961,Z7141,Z2961,Z2961⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4626,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R (R Z5291 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2235,Z6148,Z2235,Z2235⟩,⟨(R u94 Z3212 94),(R Z7669 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4899 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,Z5519,Z1370,Z1370⟩,⟨(R u49 Z2524 49),Z6623,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨Z579,(R (R Z5043 u48 48) u76 76),Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5737 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2778 u38 38),(R Z6884 u18 18),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3616⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z5866,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨Z3002,(R Z7190 u18 18),Z3002,Z3002⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4763,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5307 u20 20) u48 48) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2329,(R (R Z6205 u18 18) u104 104),Z2329,Z2329⟩,⟨(R u63 Z3239 63),Z7839,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z406,(R (R (R Z4931 u20 20) u76 76) u84 84),Z406,Z406⟩,⟨Z1401,(R Z5577 u48 48),Z1401,Z1401⟩,⟨(R u113 Z2572 113),Z6668,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3418⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5069 u20 20) u48 48) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5769 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2837 127),(R Z6916 u18 18),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3668⟩,⟨⟨(R u79 Z792 79),(R (R Z5225 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2016,Z5984,Z2016,Z2016⟩,⟨(R u127 Z3051 127),(R Z7225 u18 18),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3982 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R (R (R Z5251 u20 20) u84 84) u106 106),Z960,Z960⟩,⟨Z2107,Z6056,Z2107,Z2107⟩,⟨Z3124,(R Z7270 u18 18),Z3124,Z3124⟩⟩,⟨⟨Z249,(R Z4819 u106 106),Z249,Z249⟩,⟨Z1287,(R Z5374 u86 86),Z1287,Z1287⟩,⟨Z2377,Z6428,Z2377,Z2377⟩,(R u63 Z3266 63)⟩,⟨⟨Z472,(R Z4981 u76 76),Z472,Z472⟩,⟨(R u94 Z1479 94),(R Z5647 u48 48),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2664,(R Z6752 u18 18),Z2664,Z2664⟩,Z3503⟩,⟨⟨(R u94 Z709 94),Z5149,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1813 u97 97),Z5827,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2920 49),(R (R Z7046 u18 18) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4227 u20 20) u84 84) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1063,Z1063⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z6103 u18 18),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3175,(R Z7292 u18 18),Z3175,Z3175⟩⟩,⟨⟨Z300,(R (R Z4885 u48 48) u106 106),Z300,Z300⟩,⟨(R u94 Z1327 94),(R (R Z5412 u48 48) u86 86),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6591 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3317⟩,⟨⟨Z512,(R Z5018 u76 76),Z512,Z512⟩,⟨(R u94 Z1539 94),Z5714,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2739 113),Z6850,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3575⟩,⟨⟨(R u15 Z735 15),(R Z5179 u48 48),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1893 u38 38),(R (R Z5849 u48 48) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2977,(R Z7154 u104 104),Z2977,Z2977⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4697,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1167,Z1167⟩,⟨(R u108 Z2276 108),Z6163,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u94 Z3216 94),Z7683,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z354,(R Z4911 u76 76),Z354,Z354⟩,⟨Z1382,(R Z5544 u106 106),Z1382,Z1382⟩,⟨(R u113 Z2529 113),(R Z6632 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3359⟩,⟨⟨(R Z589 u44 44),(R (R Z5051 u48 48) u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1606,(R Z5743 u48 48),Z1606,Z1606⟩,⟨(R u102 Z2787 102),Z6897,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3620⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1960 102),Z5883,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z3012 u106 106),(R Z7196 u18 18),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4770 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1257,(R (R Z5311 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2342,(R Z6212 u18 18),Z2342,Z2342⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,Z5600,Z1410,Z1410⟩,⟨(R u113 Z2576 113),Z6695,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3436⟩,⟨⟨(R u79 Z660 79),(R Z5074 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z5779 u48 48),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u127 Z2847 127),(R Z6975 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5230 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6003 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3062 127),(R (R Z7231 u18 18) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4122 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R (R Z5256 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2122,Z6072,Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R (R (R Z7275 u18 18) u104 104) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z264,Z4854,Z264,Z264⟩,⟨Z1298,(R Z5380 u86 86),Z1298,Z1298⟩,⟨Z2384,Z6459,Z2384,Z2384⟩,(R u63 Z3273 63)⟩,⟨⟨Z478,(R Z4989 u76 76),Z478,Z478⟩,⟨(R u94 Z1483 94),(R Z5665 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2671 u20 20),(R Z6758 u18 18),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3524⟩,⟨⟨(R u94 Z714 94),Z5155,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1818,Z5831,Z1818,Z1818⟩,⟨(R u113 Z2943 113),(R Z7051 u18 18),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4238 u20 20) u48 48) u84 84),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1074 u86 86),(R (R Z5274 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2204,Z6120,Z2204,Z2204⟩,⟨(R Z3199 u30 30),Z7368,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z320 15),Z4889,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1333 94),(R (R Z5490 u48 48) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2504 u104 104),(R Z6603 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3321⟩,⟨⟨(R u79 Z550 79),(R Z5030 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5726,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2750,(R (R Z6866 u104 104) u116 116),Z2750,Z2750⟩,Z3586⟩,⟨⟨(R u79 Z742 79),(R Z5188 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),Z5855,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2984,Z7169,Z2984,Z2984⟩,Z3793⟩⟩,⟨⟨⟨Z141,(R Z4710 u48 48),Z141,Z141⟩,⟨Z1181,(R (R (R Z5299 u20 20) u48 48) u84 84),Z1181,Z1181⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),(R Z6172 u18 18),(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨(R u94 Z3221 94),(R Z7780 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1390,(R Z5559 u106 106),Z1390,Z1390⟩,⟨(R u113 Z2534 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨(R u15 Z621 15),(R (R Z5059 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5761 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u102 Z2796 102),(R Z6905 u18 18),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3647⟩,⟨⟨(R u15 Z760 15),(R (R Z5214 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5931,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z3016 u106 106),(R Z7201 u18 18),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4776 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1262,(R (R Z5333 u86 86) u106 106),Z1262,Z1262⟩,⟨Z2347,(R (R Z6224 u18 18) u116 116),Z2347,Z2347⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4942 u76 76) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1420 u20 20),Z5606,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2598 49),(R Z6708 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3452⟩,⟨⟨Z689,(R Z5098 u48 48),Z689,Z689⟩,⟨Z1786,(R Z5784 u48 48),Z1786,Z1786⟩,⟨Z2855,Z7008,Z2855,Z2855⟩,Z3692⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5234 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2040,Z6015,Z2040,Z2040⟩,⟨Z3086,(R Z7236 u18 18),Z3086,Z3086⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26927 ok26927)
