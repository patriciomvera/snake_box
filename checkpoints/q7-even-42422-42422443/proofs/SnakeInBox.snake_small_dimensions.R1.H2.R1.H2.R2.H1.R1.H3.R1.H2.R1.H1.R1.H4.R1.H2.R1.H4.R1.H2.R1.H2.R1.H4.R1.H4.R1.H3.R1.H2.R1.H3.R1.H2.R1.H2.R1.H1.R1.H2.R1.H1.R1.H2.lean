import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1062970465587003404) (lf 57349)) (node (lf 125355399856260) (lf 1117015865977405536) (lf 127558113624156) (lf 125355399856260)) (node (lf 102158438020456222141603906) (lf 123151745450036) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 13556768842) (lf 16175194287) (lf 16175194287))) (node (node (lf 1188972292462395396) (lf 3285391) (lf 6789167521225479897124) (lf 1188972292462395396)) (node (lf 11142328850567594852390) (lf 85767544438812) (lf 9003074085033454960744) (lf 11142328850567594852390)) (node (lf 51133398212635) (lf 8265105228598277226574) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104933028069) (lf 1004423677276291154) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 1008895937198424092) (lf 8560118003799113007142) (lf 14161240211)) (node (lf 1515577) (lf 1080958476085461032) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 101161445556236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 7453232278088559411208) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164982626875818004) (lf 100066497396790) (lf 8560280139982768406578) (lf 10478164982626875818004)) (node (lf 8486466157489704943750) (lf 963864884029063212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1004413778584485924) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 11006148620) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3293511) (lf 7305712375291212873748) (lf 1204359)) (node (lf 1035923583015338118) (lf 79169132494864) (lf 1062957271447437380) (lf 1035923583015338118)) (node (lf 64327403610195) (lf 8043618185729653817398) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107241) (lf 891820484734795844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944059559947) (lf 3506553) (lf 828752497295687716) (lf 15944059559947)) (node (lf 16174653585) (lf 8855211860285916020764) (lf 16174653585) (lf 16174653585)) (node (lf 9224371956933029675162) (lf 9150666047623862812768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880279) (lf 1062970465587028060) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 117658683621416) (lf 8707773021182350671910) (lf 3691175955)) (node (lf 11584834533905444192282) (lf 136347495333928) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990885) (lf 6376062988) (lf 1990885) (lf 1990885)) (node (lf 1153060609606910172) (lf 101164197019656) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 221199) (lf 1080966176089964602) (lf 882806687940509752) (lf 221199)) (node (lf 1053962173398212802) (lf 1008900880974118956) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145189) (lf 1099000915631702052) (lf 16175145189) (lf 16175145189)) (node (lf 3457297) (lf 11408850956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 134150351650836) (lf 2483200005)) (node (lf 32438747504683) (lf 1080943082922737680) (lf 990900775847395398) (lf 32438747504683)) (node (lf 64327672045589) (lf 1008908577555513402) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 1099000917779185732) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 783715955024183312) (lf 8560172045895129923620) (lf 9731956871)) (node (lf 1089971177395601554) (lf 927827290380304412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555767837) (lf 12818907144) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554793) (lf 9126903816) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805747849) (lf 981879287706239020) (lf 8707773023381373927466) (lf 10805747849)) (node (lf 1564859) (lf 123151745286184) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 801722101760671764) (lf 7047258181) (lf 7047258181)) (node (lf 2056415) (lf 882780299661443080) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 136350381572160) (lf 8560280143281303289912) (lf 1318945)) (node (lf 1495245658788495372) (lf 1135002771931004974) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 15772246187) (lf 1098971775352168490) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 13153894412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79187223900077411688054791) (lf 3408225) (lf 8560235087493820203028) (lf 79187223900077411688054791)) (node (lf 8633913991695816810658) (lf 8265069165716397735952) (lf 8707908148962381332554) (lf 8633913991695816810658)) (node (lf 999917328870719638) (lf 1117010363385823296) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9224480056519836713138) (lf 111057050468426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187983) (lf 89620666974236) (lf 9002956954059747770404) (lf 1187983)) (node (lf 1499191) (lf 1134992876326518812) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 1044940126038065160) (lf 138553297944732) (lf 138553297944732)) (node (lf 8389615675) (lf 9002677715489687502856) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 1008901984982138926) (lf 8560181060790966075442) (lf 10537361555)) (node (lf 11953940565910645915652) (lf 1008923970718318632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 1062972117538930708) (lf 16443547813) (lf 16443547813)) (node (lf 8658034753) (lf 1044909887320686600) (lf 8658034753) (lf 8658034753))) (node (node (lf 352291) (lf 123158389325908) (lf 134153707094086) (lf 352291)) (node (lf 16175079631) (lf 5637668916) (lf 16175079631) (lf 16175079631)) (node (lf 139104127590573) (lf 14966784056) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326251) (lf 909835981346619404) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 90119) (lf 3473729) (lf 6567779561946705330196) (lf 90119)) (node (lf 25841275035655) (lf 702640709391581200) (lf 134155988795496) (lf 25841275035655)) (node (lf 102158438020456222074355730) (lf 1008923970718318644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911023) (lf 1564760) (lf 16040911023) (lf 16040911023))) (node (node (lf 1122437) (lf 3457393) (lf 8560054952304818077732) (lf 1122437)) (node (lf 11745452175) (lf 1080949679992406044) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357895706) (lf 1117010363385823316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136355885498596) (lf 1062972121699680338) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 29139004465171) (lf 1116982328255512604) (lf 11140792358) (lf 29139004465171)) (node (lf 35737953558569) (lf 927837185984806952) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 1826828) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14020088513050675347548) (lf 93467615510536) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506572230805) (lf 963877534855512118) (lf 9003056040948131495986) (lf 121506572230805)) (node (lf 1908933) (lf 819749694476828716) (lf 1908933) (lf 1908933)) (node (lf 62129454243881) (lf 105014367027236) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408135) (lf 945846087204503564) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1597579) (lf 3342667) (lf 8117369114535909539860) (lf 1597579)) (node (lf 22542605918217) (lf 1080943082922639376) (lf 9003002007648207601732) (lf 22542605918217)) (node (lf 51132995624981) (lf 1116992771199598646) (lf 51132995624981) (lf 51132995624981)) (node (lf 1974511) (lf 945863680263340100) (lf 1974511) (lf 1974511))) (node (node (lf 1946296333) (lf 3391869) (lf 108862657576996) (lf 1946296333)) (node (lf 131953073684624) (lf 783712102706954268) (lf 131953073684624) (lf 131953073684624)) (node (lf 53332555817045) (lf 105012487356424) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577650871) (lf 1062977068226936936) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237139) (lf 123158389325864) (lf 8707908129171172032550) (lf 1237139)) (node (lf 138001260109995) (lf 1008906378532012072) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 127550328922124) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 8707691939896383438856) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 10939433024) (lf 9002893914660080746552) (lf 1319063)) (node (lf 8634058124478159274122) (lf 9150548925446248644652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 1004410480183771174) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 11945787404) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 8117450179329202356244) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 819734302656217104) (lf 9003056051943247773766) (lf 90068884478223274941366282)) (node (lf 102762974726246480931749908) (lf 1008919572671742016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8255332435) (lf 108864469663814) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 927831143100301328) (lf 8117459195324550135844) (lf 11745222791)) (node (lf 31339638579221) (lf 1008892084880932892) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389369941) (lf 1004410478170505224) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283577) (lf 945830694041518088) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 828750302433935496) (lf 1135001675037114412) (lf 101167015591986) (lf 828750302433935496)) (node (lf 1441222253865320504) (lf 113255335444520) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315693605) (lf 882786897200971796) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 7453376393276635529224) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 138551552344128) (lf 108864805060676) (lf 4362346513)) (node (lf 12322920488879339945998) (lf 1008901980485746734) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584194667) (lf 882810542271004722) (lf 7584194667) (lf 7584194667)) (node (lf 3227941) (lf 720908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 9003056024455457079316) (lf 13355786375)) (node (lf 1417261) (lf 1116971880478834704) (lf 1062964968028831826) (lf 1417261)) (node (lf 53332287348821) (lf 1117012562409111616) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 1004423676739420234) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 1098968476817227812) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 9298140883638609985564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1062972116733624328) (lf 778331) (lf 778331)) (node (lf 16980599027) (lf 6789140484234552836104) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 100066497314868) (lf 8560199075189475590194) (lf 12550627475)) (node (lf 56630687883271) (lf 1080983764853276712) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274567) (lf 860285396368900132) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 8707854069482969071624) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 138551552344148) (lf 127556905664586) (lf 1400995)) (node (lf 1843345) (lf 131948912050228) (lf 1843345) (lf 1843345)) (node (lf 1135039063399415980) (lf 1044936275599810616) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3522863) (lf 945866977925742604) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 7748371182666264117268) (lf 286739)) (node (lf 88859811120685952419553314) (lf 702640712344371216) (lf 8560199085085080240196) (lf 88859811120685952419553314)) (node (lf 133605361344659) (lf 1080987063388209204) (lf 133605361344659) (lf 133605361344659)) (node (lf 62129856946281) (lf 14967079004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885902347) (lf 3178869) (lf 7453286336677250744356) (lf 2885902347)) (node (lf 16040452239) (lf 6715389547731715719196) (lf 16040452239) (lf 16040452239)) (node (lf 138003542139083) (lf 1117012562409111636) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147479) (lf 122610311200856) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645553156114) (lf 95668450738216) (lf 134151559610406) (lf 10182981059645553156114)) (node (lf 66524816023605) (lf 100059182432296) (lf 66524816023605) (lf 66524816023605)) (node (lf 827427) (lf 108864469516300) (lf 827427) (lf 827427)) (node (lf 139105067180253) (lf 97865662087176) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084564) (lf 1080963977066709046) (lf 12348751928) (lf 990879889489084564)) (node (lf 127556637982856) (lf 1008900880973955116) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282160193960349040680) (lf 990882084351082532) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260681) (lf 1062939679260966924) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3359055) (lf 107762072190996) (lf 1089541)) (node (lf 57727112241161) (lf 7895981161854204739600) (lf 909835982286176326) (lf 57727112241161)) (node (lf 51133264076869) (lf 1116992771199762486) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248952557) (lf 990899676537126980) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 3359103) (lf 120957285662756) (lf 1171471)) (node (lf 32439284441139) (lf 85767544537116) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241869909) (lf 1004384089891045384) (lf 6241869909) (lf 6241869909)) (node (lf 66528306077753) (lf 1099005860212703327) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 783720904101576748) (lf 8707691958588081111082) (lf 12282159251)) (node (lf 1126004372998078634) (lf 102258876825640) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925315) (lf 129757338238988) (lf 1925315) (lf 1925315)) (node (lf 115457138689183988937637950) (lf 115457848393736) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 119857706909760) (lf 8707773031077955321912) (lf 1269911)) (node (lf 7315628107) (lf 1008901980485484590) (lf 7315628107) (lf 7315628107)) (node (lf 16040960235) (lf 1099000915765919782) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 12348489740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3293529) (lf 891794095985967124) (lf 13221798021)) (node (lf 96218878664843) (lf 79170474868752) (lf 8707809069770579001418) (lf 96218878664843)) (node (lf 103367511432038939215151174) (lf 117653516222528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846332147) (lf 1044943972181205062) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 963877532305375248) (lf 7748542328248197529636) (lf 1187857)) (node (lf 64324987412501) (lf 927827290783072284) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218715) (lf 909801897895477256) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302812360888) (lf 1062924286097981448) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165808402568) (lf 95668450885678) (lf 120958225186866) (lf 101165808402568)) (node (lf 581699) (lf 1135020364117164072) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 909808494965243924) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 8117477194329896861704) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813393) (lf 1080977171206242382) (lf 120959433146436) (lf 10805813393)) (node (lf 13893197967) (lf 100061195714612) (lf 13893197967) (lf 13893197967)) (node (lf 68727060930605) (lf 1004418177570586674) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162407) (lf 16375513100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 6789149506826970382372) (lf 13355901063)) (node (lf 59926403915789) (lf 8265123208911926280208) (lf 9003074072938827055186) (lf 59926403915789)) (node (lf 12691900407449987498068) (lf 1135030259721961536) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528305913909) (lf 1062960575552520266) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82814444134824463330082835) (lf 107212853215260) (lf 9003074047650059616292) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 819749693805658152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 81370235961356) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 7453223270889304653832) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 13086916660) (lf 8117513246216660074546) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 1135030259721961512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 14966620196) (lf 16040927463) (lf 16040927463)) (node (lf 17249018081) (lf 9932275724) (lf 17249018081) (lf 17249018081))) (node (node (lf 55528894308389) (lf 1117010368419266646) (lf 120960372670546) (lf 55528894308389)) (node (lf 1728595) (lf 963883575726948404) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 1098979471933562936) (lf 7584211051) (lf 7584211051)) (node (lf 3424565) (lf 1062960569982205964) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 91269397528596) (lf 1204357)) (node (lf 127005875364007) (lf 9297861653864642740240) (lf 8117513256112264724548) (lf 127005875364007)) (node (lf 1089990970752647314) (lf 1135039055815114804) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657386792662171752) (lf 15838576735) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476885643) (lf 3342709) (lf 8560090981101837107236) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 774704903452196892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855771) (lf 1135039055815114836) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130803) (lf 134155384815704) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312403) (lf 10939269160) (lf 8560172046994641551398) (lf 10537312403)) (node (lf 16711622839) (lf 5637570600) (lf 16711622839) (lf 16711622839)) (node (lf 942115) (lf 111057050353676) (lf 942115) (lf 942115)) (node (lf 139104664527069) (lf 801715506368626696) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270363) (lf 107214866645050) (lf 134152767569976) (lf 270363)) (node (lf 7181393995) (lf 7896134299634698403884) (lf 7181393995) (lf 7181393995)) (node (lf 136905372803303) (lf 1062939679261450276) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 11140382732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 9932832788) (lf 4630585349)) (node (lf 57728185999369) (lf 79169132593168) (lf 9002920943954426413126) (lf 57728185999369)) (node (lf 48933972254741) (lf 102260219052090) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974505) (lf 1044957722250641476) (lf 1974505) (lf 1974505))) (node (node (lf 5301739535) (lf 3539327) (lf 7453367401470543560740) (lf 5301739535)) (node (lf 133602945163411) (lf 1134992876326256668) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241869853) (lf 1004393985495842824) (lf 6241869853) (lf 6241869853)) (node (lf 113643749955258445950943320) (lf 738665108095467528) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429905047) (lf 107213926957100) (lf 127554758180906) (lf 14429905047)) (node (lf 532543) (lf 113254932676648) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 738671709124853780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105567) (lf 129751499767816) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 123158389325888) (lf 990893079266000952) (lf 1237135)) (node (lf 6241689613) (lf 981880382318706734) (lf 6241689613) (lf 6241689613)) (node (lf 16040943819) (lf 14966669354) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 990893079265738764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 8560199058696801173524) (lf 2617319431)) (node (lf 129204227498123) (lf 1080943082922835984) (lf 1098989367538155594) (lf 129204227498123)) (node (lf 103367511432038389123694614) (lf 136347495596096) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880243) (lf 1098987173548294214) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 1080953530431176720) (lf 8707773020082839044132) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 981870486714220572) (lf 64324987297813) (lf 64324987297813)) (node (lf 138553499295962) (lf 74773166751752) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153058410180968632) (lf 81372987424776) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3959660571) (lf 107214061338670) (lf 7453376416366379712562) (lf 3959660571)) (node (lf 1630403) (lf 131948912214056) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 122605479329812) (lf 16443613413) (lf 16443613413)) (node (lf 8658067553) (lf 945830694444744712) (lf 8658067553) (lf 8658067553))) (node (node (lf 15100813457) (lf 119857706909780) (lf 111063962566726) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 102258876825652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 1062947375842844722) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424553) (lf 990899676335603724) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541129293831) (lf 3178857) (lf 747687704002871332) (lf 22541129293831)) (node (lf 129753983303844) (lf 85765396955164) (lf 1062977062656868440) (lf 129753983303844)) (node (lf 1549304248956297300) (lf 1008919572671791182) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 112434528969722038816768052) (lf 1098989367538212938) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 107212853379100) (lf 8707664934791293583398) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 94563637493800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555800609) (lf 122606686879756) (lf 53332555800609) (lf 53332555800609)) (node (lf 16846119099) (lf 8707601867903835865096) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888187405) (lf 123158389325876) (lf 990889780731117618) (lf 18143888187405)) (node (lf 15503909063) (lf 783720898799976492) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 891802892548751396) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 1062930883167813644) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044026257412) (lf 1080983770423492698) (lf 14764703832) (lf 88255274414894044026257412)) (node (lf 50033483997203) (lf 1117005965339246644) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449731119) (lf 14966882372) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 120952453791756) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 1062977062656868364) (lf 90117)) (node (lf 1026915284114751620) (lf 1135030264486920288) (lf 129757136912476) (lf 1026915284114751620)) (node (lf 102157552558725185994768402) (lf 131948912214068) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 14966931530) (lf 16040943823) (lf 16040943823))) (node (node (lf 1188972292932182020) (lf 3375473) (lf 93469494558756) (lf 1188972292932182020)) (node (lf 11142328850567594852366) (lf 963856087935942684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961290) (lf 8265123242996786741326) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1135043461982863588) (lf 1044950569250971730) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 8707691956389057855526) (lf 14161436819)) (node (lf 35737953558581) (lf 1116987273641295912) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450662432) (lf 122607894986764) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025499227619436) (lf 747672310840082440) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164982626875817996) (lf 107214598045750) (lf 8707854092572713254962) (lf 10478164982626875817996)) (node (lf 1630405) (lf 1008900880973856812) (lf 1630405) (lf 1630405)) (node (lf 9076870068535266164902) (lf 945860936114782244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 882795691481792524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3342663) (lf 7453286327881157722132) (lf 1597575)) (node (lf 1035927981061849222) (lf 927820693310341136) (lf 1098986069003272260) (lf 1035927981061849222)) (node (lf 48933972369429) (lf 100061195796534) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194349) (lf 1004411581708681284) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957195) (lf 3539321) (lf 8560118002699601379364) (lf 1140957195)) (node (lf 11678351504) (lf 9150359765465805717532) (lf 11678351504) (lf 11678351504)) (node (lf 9224371956933029609626) (lf 9298276037806919712880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880247) (lf 1062972122370768988) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659603) (lf 117660831105064) (lf 8117513239619590307878) (lf 5838659603)) (node (lf 11585104751532957909018) (lf 138546787024936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 14965997580) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 7231952413996934955016) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 188431) (lf 113260637044800) (lf 8117450199120411656248) (lf 188431)) (node (lf 981897982089117834) (lf 1116987273641623596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712016101) (lf 1004400584578973734) (lf 16712016101) (lf 16712016101)) (node (lf 3490065) (lf 882798990016725004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 7453367392674450538516) (lf 4630683653)) (node (lf 32438747488267) (lf 1116971880478572560) (lf 1062958370959065158) (lf 32438747488267)) (node (lf 64327135043605) (lf 1135009369000935482) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 909835982755938374) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 837759150552727568) (lf 8707745998485074772004) (lf 11745239183)) (node (lf 1089973376418857106) (lf 85767544635420) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389402717) (lf 9127583752) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554745) (lf 882780298318807048) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416458901) (lf 1008900885470511148) (lf 1062942977796276266) (lf 12416458901)) (node (lf 1564855) (lf 131948912050216) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 801722103908155412) (lf 7047258149) (lf 7047258149)) (node (lf 2056383) (lf 8117450172732132589576) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 136347495456832) (lf 8707854095871248138296) (lf 2214830097)) (node (lf 1495254456089526284) (lf 927837186387722286) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 9224444023324234301610) (lf 860288695843356722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 13288128524) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 990873288056700948) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 963849490866536464) (lf 9003056054142271029322) (lf 8633859947400709554314)) (node (lf 1108007568553951382) (lf 1135024762163740736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 122609103208522) (lf 2007157) (lf 2007157))) (node (node (lf 1187977) (lf 774708756574732316) (lf 990882084149723172) (lf 1187977)) (node (lf 31339772796967) (lf 8265105201110486532124) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295900) (lf 1044909887320743944) (lf 138553499295900) (lf 138553499295900)) (node (lf 8255332443) (lf 6125057697579801018376) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361547) (lf 1080959579020197934) (lf 9002902918560800620594) (lf 10537361547)) (node (lf 15369543813) (lf 1080981565829988392) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 1099000914557960212) (lf 15369543845) (lf 15369543845)) (node (lf 8657969249) (lf 1062924286098604040) (lf 8657969249) (lf 8657969249))) (node (node (lf 417827) (lf 131952334995540) (lf 115462277578826) (lf 417827)) (node (lf 15101190289) (lf 117653516058676) (lf 15101190289) (lf 15101190289)) (node (lf 1135039063399416036) (lf 1004410481391730744) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359023) (lf 108857557303308) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 90169885884436) (lf 155655)) (node (lf 30239724199943) (lf 6346382602065745772560) (lf 134156257230956) (lf 30239724199943)) (node (lf 133605361377491) (lf 1080981565829988404) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 778328) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187977) (lf 3482023) (lf 9002776810074652622884) (lf 1187977)) (node (lf 16040452267) (lf 1116978477548240924) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439179) (lf 1135024762163740756) (lf 121510733439179) (lf 121510733439179)) (node (lf 138554908754148) (lf 1098993765584724050) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 46732801122323) (lf 1134996726765027356) (lf 120957419880486) (lf 46732801122323)) (node (lf 66524816023607) (lf 95663149137960) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 107764957872140) (lf 843877) (lf 843877)) (node (lf 14020102025498824900700) (lf 7453250292487068925960) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 121506840682645) (lf 981884785264377910) (lf 107764488110136) (lf 121506840682645)) (node (lf 1613961) (lf 94563637657644) (lf 1613961) (lf 1613961)) (node (lf 62129454227497) (lf 90166329540644) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178761) (lf 90165859352588) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3375437) (lf 8560090972305744085012) (lf 1335443)) (node (lf 57727112241189) (lf 1116971880478474256) (lf 8707908145663846449220) (lf 57727112241189)) (node (lf 64327135158341) (lf 1135007169977516086) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347177) (lf 1004418178778546244) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3020038157) (lf 3416479) (lf 111061680865316) (lf 3020038157)) (node (lf 16107552912) (lf 9150368772665060474908) (lf 16107552912) (lf 16107552912)) (node (lf 6510321755) (lf 74773166129160) (lf 6510321755) (lf 6510321755)) (node (lf 9150697582724241866934) (lf 1062977062656868447) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237127) (lf 131952334995496) (lf 97867943788586) (lf 1237127)) (node (lf 138001260109979) (lf 1080963973643681832) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 127558314950668) (lf 1892547) (lf 1892547)) (node (lf 1007735) (lf 107761266884616) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 13086916672) (lf 8560181064089500958776) (lf 1319055)) (node (lf 6241738821) (lf 9150593961442522431532) (lf 6241738821) (lf 6241738821)) (node (lf 7315742763) (lf 1004413778718703654) (lf 7315742763) (lf 7315742763)) (node (lf 3277077) (lf 945853783786012684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 8707745989688981749780) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 9150404794865009737744) (lf 9003074066341757288518) (lf 90068884532266470469812234)) (node (lf 1761367) (lf 1080977167783411776) (lf 1761367) (lf 1761367)) (node (lf 8255332403) (lf 108858027212870) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 927848735286345744) (lf 8560181053094384680996) (lf 13892706439)) (node (lf 64325255864371) (lf 1080949679992602652) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241820701) (lf 891817738707189768) (lf 6241820701) (lf 6241820701)) (node (lf 136905641238713) (lf 74772696367112) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87970997764232) (lf 95668450787374) (lf 107764085456946) (lf 87970997764232)) (node (lf 11806492703664705568800) (lf 1008919572671741992) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 1004410478975811604) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 9002902895471056437256) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 113262784577614) (lf 111063828348996) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 1116988373153251374) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930661) (lf 1004410480989077554) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260709) (lf 14764703756) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 9003074038853966594068) (lf 11208351879)) (node (lf 24741897609229) (lf 1134986279256752144) (lf 1098993765584666706) (lf 24741897609229)) (node (lf 66526426882133) (lf 1135026961187029056) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867109) (lf 1044946177043005514) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 8707854084876131860516) (lf 3422724115)) (node (lf 101717107957927) (lf 9150593952646429409308) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 1098983321566609416) (lf 778327) (lf 778327)) (node (lf 16980599019) (lf 90169080578056) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 10939269172) (lf 8707773027779420438578) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 1117012562409111592) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 1004400584444756004) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 8707908112678497615880) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 981902379597906006) (lf 129755928952906) (lf 1466531)) (node (lf 1974417) (lf 136347495432244) (lf 1974417) (lf 1974417)) (node (lf 1135037413930598572) (lf 1062954527768805432) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162419) (lf 111056580591628) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 738671708655091732) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 8264843985735028801552) (lf 8707773037675025088580) (lf 88859811084653856798556166)) (node (lf 1089990970954113218) (lf 1117015860944044084) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926084186217) (lf 15570821224) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033517067) (lf 3195253) (lf 7748434241857140441124) (lf 5033517067)) (node (lf 96218744414351) (lf 6862963500321660567580) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733373595) (lf 1080987063388209236) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147447) (lf 127550328922200) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645083369476) (lf 10939170856) (lf 7453367402570055188518) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 102258474123304) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 108858027065356) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 7305712368694143107080) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120957017759898) (lf 1135007172595253302) (lf 120958627840056) (lf 120957017759898)) (node (lf 1663051) (lf 1080958476085624876) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 1044940127917113380) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293449) (lf 1098968476816801804) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3408207) (lf 108861583835156) (lf 872488965)) (node (lf 31338833158153) (lf 8264916043329066860560) (lf 8117477228414757322822) (lf 31338833158153)) (node (lf 64327672078421) (lf 1135007169977679926) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248952557) (lf 1004423676336767044) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140973579) (lf 3383707) (lf 127554355527716) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 1008892084880834588) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605909) (lf 860277697908342792) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528305946681) (lf 1099008059235991647) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 819749701120606252) (lf 107763548586026) (lf 14429642899)) (node (lf 1126004372998078618) (lf 1008908577555300392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925283) (lf 134153237331980) (lf 1925283) (lf 1925283)) (node (lf 2105595) (lf 9127526408) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 119859854393408) (lf 945857082723811384) (lf 1269903)) (node (lf 6241738765) (lf 1116988373152989230) (lf 6241738765) (lf 6241738765)) (node (lf 16846266603) (lf 860285396771553322) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 882806686598234124) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882795696851320965) (lf 3342681) (lf 8117459186528457113620) (lf 882795696851320965)) (node (lf 129204361732267) (lf 963849490866372624) (lf 9002956974950468698186) (lf 129204361732267)) (node (lf 103366625961301253300994070) (lf 119852807913536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 1062958376529264710) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 981874338628845584) (lf 909817290588504100) (lf 9346855575561)) (node (lf 31339638464533) (lf 7896134290838605381660) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890977949) (lf 945860934235734024) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284664) (lf 1098953083653816328) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165808386184) (lf 107214061174830) (lf 127555295051826) (lf 101165808386184)) (node (lf 614467) (lf 117653516222504) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 945837291984273428) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 8560199052099731406856) (lf 2105473) (lf 2105473))) (node (node (lf 15100813469) (lf 1080977173353726030) (lf 127556503011396) (lf 15100813469)) (node (lf 16040714439) (lf 1008906378532012084) (lf 16040714439) (lf 16040714439)) (node (lf 7584194605) (lf 122607492595762) (lf 7584194605) (lf 7584194605)) (node (lf 3227943) (lf 909834881834975244) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 91270471270436) (lf 13356032135)) (node (lf 11611234469) (lf 9150593946049359642640) (lf 1044956066809086040) (lf 11611234469)) (node (lf 1549291054346977364) (lf 1117024657037197376) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727329169461) (lf 1062960569982378058) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 927831143905607708) (lf 93469628776486) (lf 10134659219)) (node (lf 135802102669479) (lf 837764092583575592) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 122605478772748) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 7748371176069194350600) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 117660831105076) (lf 8560235103986494619698) (lf 8043618171440365453450)) (node (lf 14430101703) (lf 1117024657037197352) (lf 14430101703) (lf 14430101703)) (node (lf 16577798375) (lf 882810541331480612) (lf 16577798375) (lf 16577798375)) (node (lf 1157563659344281824) (lf 882786895388639244) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 29140078338053) (lf 1135024766928781398) (lf 127557442535506) (lf 29140078338053)) (node (lf 50033618231379) (lf 981897974504865844) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 1099000916973879352) (lf 7584211047) (lf 7584211047)) (node (lf 3424567) (lf 1098989367538040844) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 8707610881700160389140) (lf 1335429)) (node (lf 127005338427527) (lf 774698303698042896) (lf 8707809066472044118084) (lf 127005338427527)) (node (lf 8929206034056095482002) (lf 1135043453861691444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200723052) (lf 15839518828) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624369291) (lf 3252619) (lf 9002812838871671652388) (lf 13624369291)) (node (lf 11745468561) (lf 7895981168451274506268) (lf 11745468561) (lf 11745468561)) (node (lf 138003407790235) (lf 1135043453861691476) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130791) (lf 1044956066809110620) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 13086752808) (lf 8707745999584586399782) (lf 10537312389)) (node (lf 16644513974) (lf 119852807651368) (lf 16644513974) (lf 16644513974)) (node (lf 106994141370981130044981282) (lf 122609103093772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 8117369107938839773192) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270359) (lf 963877535123947578) (lf 7305793459875714990136) (lf 270359)) (node (lf 58829174300683) (lf 8043708252224643252268) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175145191) (lf 1062972118612672548) (lf 16175145191) (lf 16175145191)) (node (lf 3260685) (lf 882796790993436684) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 120956211920916) (lf 1409392645)) (node (lf 10920940896786378440740) (lf 79170474770448) (lf 945864779305205830) (lf 10920940896786378440740)) (node (lf 64327403610133) (lf 1080966172667019322) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105585) (lf 1062957271447494724) (lf 2105585) (lf 2105585))) (node (node (lf 3154239495) (lf 734172510832263184) (lf 7748515306650433257508) (lf 3154239495)) (node (lf 133603213598867) (lf 819740898383806492) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 860280996443275272) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943288) (lf 747672307484426248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659209) (lf 927836092177694764) (lf 129753781469226) (lf 10134659209)) (node (lf 516155) (lf 5637668904) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1004392886789505044) (lf 1876069) (lf 1876069)) (node (lf 2105535) (lf 134149546344456) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 131952334995520) (lf 1044936275599753272) (lf 1564823)) (node (lf 7315431437) (lf 1008901980485582894) (lf 7315431437) (lf 7315431437)) (node (lf 16040943787) (lf 882798991828877354) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 1044936275599491084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 8707773011286746021908) (lf 4764803079)) (node (lf 102816082649227) (lf 1116971880478670864) (lf 8560280153176907939914) (lf 102816082649227)) (node (lf 135804116164807) (lf 138546787287104) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315731) (lf 1098987168514957382) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 1080971122617221136) (lf 9002920925262728740900) (lf 1224996691971784712)) (node (lf 11363446580124630417428) (lf 1008892084881096732) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123160135155868) (lf 122604674023432) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056315) (lf 7231790284410349322248) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 963865988708352046) (lf 7748524321546269409330) (lf 6107144219)) (node (lf 1663171) (lf 136347495596072) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1004423673115541524) (lf 15906676933) (lf 15906676933)) (node (lf 8658067521) (lf 8117513223126915891208) (lf 8658067521) (lf 8658067521))) (node (node (lf 1335331) (lf 119859854393428) (lf 120959567364166) (lf 1335331)) (node (lf 1843407) (lf 1008908577555300404) (lf 1843407) (lf 1843407)) (node (lf 139104127639725) (lf 1062972119552196658) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162411) (lf 1044942872669356044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541129293829) (lf 3211625) (lf 8560036937906308562980) (lf 22541129293829)) (node (lf 1433647) (lf 819740897712603164) (lf 1099008059235991640) (lf 1433647)) (node (lf 1794139) (lf 1117005965339295822) (lf 1794139) (lf 1794139)) (node (lf 112434676543674628493180980) (lf 1099000918181838922) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 101166210285606) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 963864884028997672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695256) (lf 93464864047116) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9298289549712696230074) (lf 9002749773083725561864) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 136350381572148) (lf 1044932977064869938) (lf 51129237020685)) (node (lf 14430036103) (lf 819749693805723692) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 1004411579561197604) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 747687700647411724) (lf 3219847) (lf 3219847))) (node (node (lf 94569074278532) (lf 1117012567442522202) (lf 15570108504) (lf 94569074278532)) (node (lf 63227623530515) (lf 1135020364117164084) (lf 63227623530515) (lf 63227623530515)) (node (lf 16175194347) (lf 13289119814) (lf 16175194347) (lf 16175194347)) (node (lf 3391803) (lf 129749620555788) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 1099008059235991564) (lf 155653)) (node (lf 1368103) (lf 1135039058432458864) (lf 134155183489116) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 136347495596084) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 14094426194) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731907719) (lf 3408241) (lf 7231889378995314442276) (lf 9731907719)) (node (lf 11142328850567594819598) (lf 981870486713860124) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104575551798932480008470554) (lf 981902372551442516) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1135043461982863588) (lf 1062964973599031378) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 107763280150566) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 1135001672419213352) (lf 31339772813353) (lf 31339772813353)) (node (lf 17248821469) (lf 1564684) (lf 17248821469) (lf 17248821469)) (node (lf 14020102025499227619420) (lf 8560036922513145774088) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10478164980977407000588) (lf 927841589735833654) (lf 9003001997752602951730) (lf 10478164980977407000588)) (node (lf 1908935) (lf 1116987273641361452) (lf 1908935) (lf 1908935)) (node (lf 1908841) (lf 945846088077295652) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 891802890870751244) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3162443) (lf 7748434233061047418900) (lf 1204363)) (node (lf 8486322024707295297670) (lf 79170474672144) (lf 8560280149878373056580) (lf 8486322024707295297670)) (node (lf 51132995625029) (lf 1008906378532094006) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194349) (lf 909834883244310596) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957189) (lf 3187075) (lf 8707691955289546227748) (lf 1140957189)) (node (lf 16107552940) (lf 9297933718055750565916) (lf 16107552940) (lf 16107552940)) (node (lf 9224371956382669815962) (lf 122605479125012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 1098999263142862940) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659591) (lf 119857706909736) (lf 1044926379995103270) (lf 5838659591)) (node (lf 11585104751532957843482) (lf 100059853537320) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 120952655151116) (lf 1876131) (lf 1876131)) (node (lf 1153060609204256988) (lf 828737104132898824) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 86441664369572614215221262) (lf 113262784528448) (lf 8560172056890246201400) (lf 86441664369572614215221262)) (node (lf 1053955576127045770) (lf 1135001672419541036) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712081641) (lf 12819152934) (lf 16712081641) (lf 16712081641)) (node (lf 3522833) (lf 93464394285068) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 7748515297854340235284) (lf 4630814725)) (node (lf 58827831894059) (lf 1134986279256490000) (lf 1098987168514900038) (lf 58827831894059)) (node (lf 102762974726248130400632900) (lf 113255335444544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986896979) (lf 1004413780866187334) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 89619861864464) (lf 9002893903664964468772) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 963856087936139292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321693) (lf 14966390792) (lf 6510321693) (lf 6510321693)) (node (lf 136905775456441) (lf 891787497707765768) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416360585) (lf 1080958479508570156) (lf 8707908131370195288106) (lf 12416360585)) (node (lf 1564847) (lf 136347495432232) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 1004400583371014164) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 8707745983091911983112) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 136352529055808) (lf 9003002001051137835064) (lf 4362346525)) (node (lf 1495254456089477132) (lf 963865983540953134) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1941613) (lf 12819251250) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 13556596748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 1062930883168370708) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 1008885487811330064) (lf 9003074068540780544074) (lf 8633913990596238000266)) (node (lf 1108007568553853078) (lf 1008926169741606976) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306159701) (lf 990902981514461258) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1319057) (lf 783715955829489692) (lf 1044925280483475492) (lf 1319057)) (node (lf 65424633258023) (lf 9150548916650155622428) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 1062954524547579912) (lf 1826911) (lf 1826911)) (node (lf 8255266875) (lf 6272631650169745866760) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550643867) (lf 1116988376039227438) (lf 7748542335944778924082) (lf 12550643867)) (node (lf 125357547602052) (lf 1117010363385823272) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074085041038983332) (lf 747687704472633380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8657969217) (lf 1098953083654438920) (lf 8657969217) (lf 8657969217))) (node (node (lf 1351843) (lf 131954482479188) (lf 13556711498) (lf 1351843)) (node (lf 16174932113) (lf 119852807749684) (lf 16174932113) (lf 16174932113)) (node (lf 9298240007368016167084) (lf 1004413779926663224) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3457327) (lf 990900775847247884) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 7231862348601457147924) (lf 548871)) (node (lf 56628540203047) (lf 702640710196887568) (lf 909834882774548548) (lf 56628540203047)) (node (lf 120410953375891) (lf 1008926169741606964) (lf 120410953375891) (lf 120410953375891)) (node (lf 8855513644349823500462) (lf 1826904) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885787659) (lf 3506545) (lf 97867541135396) (lf 2885787659)) (node (lf 11745419407) (lf 1134992876326158364) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139091) (lf 1008926169741606996) (lf 138003542139091) (lf 138003542139091)) (node (lf 138555110105316) (lf 1099000918718709842) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 46732801187861) (lf 1135014318951071772) (lf 127554489745446) (lf 46732801187861)) (node (lf 66524279136297) (lf 1008901980485435432) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 107758515421196) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 8117333079141820743688) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87971467575444) (lf 1008906383028650038) (lf 108863999754296) (lf 87971467575444)) (node (lf 15637979273) (lf 963864884029161516) (lf 15637979273) (lf 15637979273)) (node (lf 66528037642281) (lf 122606553071652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211529) (lf 990882084149297164) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3391821) (lf 9002812830075578630164) (lf 1597587)) (node (lf 31338833174537) (lf 1134986279256391696) (lf 9003056050843736145988) (lf 31338833174537)) (node (lf 46734814781461) (lf 981884780365381686) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177961) (lf 107758515585092) (lf 16175177961) (lf 16175177961))) (node (node (lf 3020136461) (lf 3506557) (lf 115459727441956) (lf 3020136461)) (node (lf 16107536528) (lf 85766202359836) (lf 16107536528) (lf 16107536528)) (node (lf 68725987057755) (lf 122604673400840) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 1062977070374420584) (lf 2039929) (lf 2039929))) (node (node (lf 1499287) (lf 136350381572136) (lf 801734198066298922) (lf 1499287)) (node (lf 138001260044443) (lf 1116992771199516712) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 129755190755340) (lf 1892515) (lf 1892515)) (node (lf 1007727) (lf 108860778528776) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 117658683621440) (lf 8117477220718175928376) (lf 1564833)) (node (lf 7315480645) (lf 9298167914032467279916) (lf 7315480645) (lf 7315480645)) (node (lf 8255266891) (lf 1044926379995160614) (lf 8255266891) (lf 8255266891)) (node (lf 3293461) (lf 97862440861708) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3211609) (lf 9002893894868871446548) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 837748699823554576) (lf 945866978328461386) (lf 90068884532267569981440010)) (node (lf 48934106587207) (lf 1117005965339246656) (lf 48934106587207) (lf 48934106587207)) (node (lf 7718199347) (lf 990900776048754758) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 89619862028304) (lf 8707755005684329529380) (lf 13892968591)) (node (lf 29140480991253) (lf 1116978477548437532) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718556701) (lf 1004411577682149384) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956185273) (lf 990866690986311688) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165808402580) (lf 819750800632234030) (lf 111062620389426) (lf 101165808402580)) (node (lf 1441222253865320480) (lf 1080977167783411752) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564517) (lf 891794096455729172) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 7748542312855034740744) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 963883583041880142) (lf 115461874925636) (lf 6510092321)) (node (lf 13893198023) (lf 1135002771931168814) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 891817741525762098) (lf 7584194661) (lf 7584194661)) (node (lf 3309861) (lf 15570108428) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 6272640672762163413028) (lf 13355835527)) (node (lf 59926403964965) (lf 8265105194513416765456) (lf 9003002015344788996178) (lf 59926403964965)) (node (lf 66526963769431) (lf 1080987063388209216) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867093) (lf 1044946171204460618) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570207763) (lf 85766202220572) (lf 8707908128071660404772) (lf 5570207763)) (node (lf 101717107957911) (lf 9298167905236374257692) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 1098953083654496264) (lf 778319) (lf 778319)) (node (lf 16980599003) (lf 7231862342004387381256) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 13086752820) (lf 9002920932959310135346) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 1080987063388209192) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986798631) (lf 860288694903832612) (lf 7986798631) (lf 7986798631)) (node (lf 17249050849) (lf 9003056017858387312648) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351717) (lf 1008923977362178134) (lf 134153975529546) (lf 1351717)) (node (lf 16175079569) (lf 138546787123252) (lf 16175079569) (lf 16175079569)) (node (lf 1135039063399366828) (lf 1062972119954849848) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3277107) (lf 990902974870536204) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 8560027921910960783380) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 8855139796094808195088) (lf 9002920942854914785348) (lf 88859811120682653817520134)) (node (lf 981902380672499858) (lf 1135030259721961524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577380161132323242088) (lf 15838576703) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476787339) (lf 3277173) (lf 801730899531415588) (lf 11476787339)) (node (lf 131403384971431) (lf 774704902110019612) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 1117015860944044116) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986896951) (lf 129749620613208) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840616371454885892) (lf 100066497314856) (lf 7748515307749944885286) (lf 83418980840616371454885892)) (node (lf 66524816023593) (lf 4295393320) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 122608834625548) (lf 942183) (lf 942183)) (node (lf 141304224719069) (lf 7453286321284087955464) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 120956816408724) (lf 102265520652346) (lf 127555697705016) (lf 120956816408724)) (node (lf 6107553867) (lf 1116987273641459756) (lf 6107553867) (lf 6107553867)) (node (lf 13282196226605860044840) (lf 1044925280483532836) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326217) (lf 765703198936973324) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 111060607123476) (lf 1409359877)) (node (lf 57728185999397) (lf 9150359758868735950864) (lf 8560199086184591867974) (lf 57728185999397)) (node (lf 51133264076821) (lf 9150593966940080570422) (lf 51133264076821) (lf 51133264076821)) (node (lf 1974509) (lf 1044942878508122180) (lf 1974509) (lf 1974509))) (node (node (lf 1140973575) (lf 3473791) (lf 129753378816036) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 1080949679992504348) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398294557) (lf 738665112055087112) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926621024345) (lf 1099008066416705644) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12282159239) (lf 837764099630121004) (lf 11409227818) (lf 12282159239)) (node (lf 1126004372998013082) (lf 1080966172666970152) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 134148203995148) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 120955406614536) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 123151745286179) (lf 8117513249515194957880) (lf 1564827)) (node (lf 7315480589) (lf 819750795330633774) (lf 7315480589) (lf 7315480589)) (node (lf 15906726091) (lf 12819185706) (lf 15906726091) (lf 15906726091)) (node (lf 3473693) (lf 909828284765110284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8560181044298291658772) (lf 1105927)) (node (lf 102815948431499) (lf 981863889644290064) (lf 1044946171204403274) (lf 102815948431499)) (node (lf 103367511432038939215151126) (lf 123151745450048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 1062958370959122502) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143082815497) (lf 981891930814890000) (lf 8117477209723059650596) (lf 18143082815497)) (node (lf 64325255864357) (lf 8265069172313467502620) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103053766813) (lf 945830694914506760) (lf 139103053766813) (lf 139103053766813)) (node (lf 1121531563521933496) (lf 6051198663690790535176) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 927848737299611694) (lf 129754318340146) (lf 1269787)) (node (lf 680003) (lf 119852807913512) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1004418175557320724) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 8707773004689676255240) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319057) (lf 1135020368882270286) (lf 129755526299716) (lf 1319057)) (node (lf 13893165199) (lf 1116992771199516724) (lf 13893165199) (lf 13893165199)) (node (lf 8389500973) (lf 1044940128856637490) (lf 8389500973) (lf 8389500973)) (node (lf 3309863) (lf 945863679390810124) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7231871364596804927524) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 9298167898639304491024) (lf 1062970465587003480) (lf 15906218155)) (node (lf 1549304248486510676) (lf 1135039055815114816) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 112434676557187077582389332) (lf 1062972121162809418) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10403094675) (lf 927848736091652124) (lf 8560054953404329705510) (lf 10403094675)) (node (lf 135801968418983) (lf 94562295316520) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 105014366601228) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 738665111585325064) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 123151745187875) (lf 8707809056576439468082) (lf 1286173)) (node (lf 15503843527) (lf 1135039055815114792) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 1004410480049553444) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 909808493555515404) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 1008926176385433690) (lf 129756465823826) (lf 88255274378863047984037892)) (node (lf 63227757764691) (lf 1008919572671742004) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584211023) (lf 13154902084) (lf 7584211023) (lf 7584211023)) (node (lf 3506487) (lf 115454627168268) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 6567806583544469602324) (lf 1597573)) (node (lf 819750800901554310) (lf 79168327188496) (lf 9002956971651933814852) (lf 819750800901554310)) (node (lf 51133264076883) (lf 837769590544482358) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657395039200723048) (lf 16376389748) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624500363) (lf 3424633) (lf 101166076067876) (lf 13624500363)) (node (lf 16174669997) (lf 8043555121041219354652) (lf 16174669997) (lf 16174669997)) (node (lf 9224371956933029675210) (lf 8265123247394833252438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130775) (lf 1044957723861254236) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 5637693480) (lf 9002893904764476096550) (lf 85771907383428)) (node (lf 1531963) (lf 123151745187880) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 115455096930316) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975724) (lf 8560090965708674318344) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270351) (lf 981886984287633466) (lf 7453367412465659838520) (lf 270351)) (node (lf 99740291233317385788735498) (lf 8265069181109560524844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016103) (lf 1098983323445657636) (lf 16712016103) (lf 16712016103)) (node (lf 3375377) (lf 1044926379994693644) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 127553281785876) (lf 2483134469)) (node (lf 10920940896786378440712) (lf 963849490866274320) (lf 8560235114981610897478) (lf 10920940896786378440712)) (node (lf 64327672045637) (lf 1116994970222854202) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 1062972120760156228) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 89619861667856) (lf 882795692824231972) (lf 5301985295)) (node (lf 837769598262853778) (lf 819740899725983772) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321749) (lf 860285394489851912) (lf 6510321749) (lf 6510321749)) (node (lf 113643749955258445950812216) (lf 765686706262343688) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416376981) (lf 107213927120940) (lf 134151828045866) (lf 12416376981)) (node (lf 516151) (lf 117653516058664) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1004393986301149204) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 7453367386077380771848) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 131954482479168) (lf 1062950674377670712) (lf 1826967)) (node (lf 7315628045) (lf 1080959575597252654) (lf 7315628045) (lf 7315628045)) (node (lf 16846250187) (lf 1004410480452206634) (lf 16846250187) (lf 16846250187)) (node (lf 3408159) (lf 1062950674377408524) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 945837291514511380) (lf 4764852231)) (node (lf 129205167055019) (lf 1134986279256588304) (lf 8707854105766852788298) (lf 129205167055019)) (node (lf 135804116164759) (lf 1008923970718318656) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315699) (lf 1099000917913403462) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 1134996725959720976) (lf 945846087607533604) (lf 1224996691971768328)) (node (lf 11363716797751741530148) (lf 1080949679992766492) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1135030266232520860) (lf 990896930509520904) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615723) (lf 8117233999950018412552) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959644179) (lf 981880387217866798) (lf 891810588660383794) (lf 3959644179)) (node (lf 1728707) (lf 138546787287080) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1044916484390510612) (lf 15906676901) (lf 15906676901)) (node (lf 8658034801) (lf 9002956938666584981512) (lf 8658034801) (lf 8658034801))) (node (node (lf 303139) (lf 123151745450019) (lf 127556637229126) (lf 303139)) (node (lf 1974479) (lf 1116994970222805044) (lf 1974479) (lf 1974479)) (node (lf 139104396091621) (lf 1099000916571226162) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244331) (lf 1062957271447273484) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188959098322862084) (lf 3309929) (lf 8707610890496253411364) (lf 1188959098322862084)) (node (lf 25841409253391) (lf 85766202261532) (lf 8707908158857985982556) (lf 25841409253391)) (node (lf 51133398278219) (lf 1135020364117213262) (lf 51133398278219) (lf 51133398278219)) (node (lf 112434676557187076642734132) (lf 115455096979538) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 7231952430489609371686) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 981879282806915112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600517664) (lf 122607492284428) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2072701) (lf 6789149491433807593480) (lf 2072701) (lf 2072701))) (node (node (lf 10477894764999764770828) (lf 136352529055796) (lf 1062947375842787378) (lf 10477894764999764770828)) (node (lf 127008023109831) (lf 94562295382060) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 909832139095752740) (lf 16577781959) (lf 16577781959)) (node (lf 3260675) (lf 801730896981164044) (lf 3260675) (lf 3260675))) (node (node (lf 125355869642914) (lf 1135026965952036954) (lf 15838576728) (lf 125355869642914)) (node (lf 63228026216531) (lf 117653516222516) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194343) (lf 13288333382) (lf 16175194343) (lf 16175194343)) (node (lf 3440955) (lf 134148203937804) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 6125057704176870785044) (lf 548869)) (node (lf 30239724216359) (lf 1135043458626453624) (lf 129757942218856) (lf 30239724216359)) (node (lf 102158438020455122562727954) (lf 138546787287092) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 14966997074) (lf 16040911055) (lf 16040911055))) (node (node (lf 1122439) (lf 3441009) (lf 765702102512386084) (lf 1122439)) (node (lf 11745452199) (lf 1008892084880736284) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 1008923970718318676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 138555110105330) (lf 1062964968028889170) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 115459861659686) (lf 1220629)) (node (lf 66524279136309) (lf 95661001654312) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304993) (lf 778252) (lf 15101304993) (lf 15101304993)) (node (lf 14020102025499227553884) (lf 8707610875103090622472) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10478164982626875768844) (lf 107214598209590) (lf 8707908135768241799218) (lf 10478164982626875768844)) (node (lf 1630345) (lf 1135001672419278892) (lf 1630345) (lf 1630345)) (node (lf 66528037642343) (lf 1004418176631062564) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 909817289648668684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3293515) (lf 801722103438393364) (lf 1335435)) (node (lf 31338833174565) (lf 1008885487810969616) (lf 8707854102468317904964) (lf 31338833174565)) (node (lf 64327672045651) (lf 1080963973643763766) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194345) (lf 1004413780731969604) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957921293) (lf 3219847) (lf 107763145932836) (lf 24740957921293)) (node (lf 131953073684624) (lf 783712101364776988) (lf 131953073684624) (lf 131953073684624)) (node (lf 1810525) (lf 122609640030271) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 1099000919389798492) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 123156241842216) (lf 1098969576328855590) (lf 5838921751)) (node (lf 102816351084699) (lf 100061195714600) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 127556167467020) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 8560117987306438590472) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 5637668899) (lf 8707746009480191049784) (lf 1319067)) (node (lf 1053962173196812426) (lf 8265105209906579554348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117024664621465828) (lf 14966636582) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391763) (lf 1098971775351734284) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 882786896731209748) (lf 10000343173)) (node (lf 90068884532267570048622626) (lf 819734301314039824) (lf 8707908146763358076998) (lf 90068884532267570048622626)) (node (lf 102762974726248130400632852) (lf 981897974504865856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896947) (lf 945864779774967878) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 107212047908880) (lf 7453376408669798318116) (lf 13892706443)) (node (lf 31339638579237) (lf 981870486714056732) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057693) (lf 882810539452432392) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283625) (lf 909801896485683208) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416458889) (lf 1116987276527599660) (lf 9003074050948594499626) (lf 12416458889)) (node (lf 1441187619047669792) (lf 138546787123240) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693637) (lf 14966489108) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 9002893888271801679880) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 138546787123235) (lf 8707908139066776682552) (lf 6509830173)) (node (lf 1695823) (lf 981880382318870574) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 14966734898) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195173) (lf 14093533196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 9003001981259928535060) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 1080943082922999824) (lf 990907372917162066) (lf 8633913991695749628042)) (node (lf 9076798001593970114710) (lf 1080983764853276736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415253) (lf 990902975072010314) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 89620667072540) (lf 1062939679261392932) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8265123215508996046876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 1062924286098661384) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 6567779555349635563528) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 1135002774548742190) (lf 909824987169898546) (lf 14698127515)) (node (lf 1630279) (lf 1008926169741606952) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 860280998322323492) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 8560280116893024223240) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368227) (lf 136352529055828) (lf 120959835799626) (lf 1368227)) (node (lf 1974497) (lf 123151745286196) (lf 1974497) (lf 1974497)) (node (lf 1080994218402152620) (lf 1044940129259290680) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3506479) (lf 1098987168514752524) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7305649324896429572116) (lf 155659)) (node (lf 56628003266567) (lf 702640711002193936) (lf 8117477227315245695044) (lf 56628003266567)) (node (lf 133605092909203) (lf 1117012562409111604) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 14765514844) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 3539313) (lf 7305712384087305895972) (lf 5033271307)) (node (lf 16040452263) (lf 774704901304713244) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439131) (lf 1080983764853276756) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023543) (lf 120952655151192) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 94568939094056) (lf 129753513033766) (lf 10182981046450943836164)) (node (lf 35737953542185) (lf 1116988373152940072) (lf 35737953542185) (lf 35737953542185)) (node (lf 942181) (lf 122608700391436) (lf 942181) (lf 942181)) (node (lf 139105067245789) (lf 8707628889501600137224) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990879889489084564) (lf 1008913531129298998) (lf 115461069619256) (lf 990879889489084564)) (node (lf 1908873) (lf 981879282807078956) (lf 1908873) (lf 1908873)) (node (lf 13282196226605860044900) (lf 990896932388569124) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227913) (lf 1044925280483049484) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 101165002326036) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 774698305040252944) (lf 9003074065242245660740) (lf 57728185999399)) (node (lf 64327135158293) (lf 1008906378532257846) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175177961) (lf 122608700555332) (lf 16175177961) (lf 16175177961))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 11006574628) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 927827290380206108) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 666607518017028104) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528306077785) (lf 1099005865245966440) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1761431) (lf 138549404860456) (lf 101166478721066) (lf 1761431)) (node (lf 855786745484361882) (lf 1135007169977434152) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 129749620613132) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 111059801817096) (lf 974959) (lf 974959))) (node (node (lf 1826977) (lf 117660831105088) (lf 8560199078488010473528) (lf 1826977)) (node (lf 5033730061) (lf 95661807009838) (lf 5033730061) (lf 5033730061)) (node (lf 7181262891) (lf 1062972118746890278) (lf 7181262891) (lf 7181262891)) (node (lf 3326229) (lf 1062947375842476044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 7748524305053594992660) (lf 13221666949)) (node (lf 102816082665643) (lf 927820693310537744) (lf 8560235117180634153034) (lf 102816082665643)) (node (lf 65426915254343) (lf 1135020364117164096) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 1044943978019749958) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 107212048072720) (lf 9002902910864219226148) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 1134992876326354972) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369885) (lf 909832137216704520) (lf 8389369885) (lf 8389369885)) (node (lf 1153058410315284712) (lf 1044909887320064008) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101165137297544) (lf 837765199141748782) (lf 11946098738) (lf 101165137297544)) (node (lf 565315) (lf 1117005965339246632) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1004411578487455764) (lf 6778560549) (lf 6778560549)) (node (lf 1827007) (lf 909801897425715208) (lf 1827007) (lf 1827007))) (node (node (lf 1319069) (lf 1008919577168183374) (lf 13154058308) (lf 1319069)) (node (lf 16040714443) (lf 100059853537332) (lf 16040714443) (lf 16040714443)) (node (lf 8389533805) (lf 1004413779524010034) (lf 8389533805) (lf 8389533805)) (node (lf 3326245) (lf 15838576652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 6567788577942053109796) (lf 11208417415)) (node (lf 59926403964941) (lf 9150548910053085855760) (lf 9003056058540317540434) (lf 59926403964941)) (node (lf 66526963769429) (lf 1117015860944044096) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867061) (lf 1044957722653294666) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 89620667170844) (lf 9003056033251550101540) (lf 5570453523)) (node (lf 135802102669491) (lf 94561490010152) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843423) (lf 1099000913752653832) (lf 1843423) (lf 1843423)) (node (lf 16980598971) (lf 7305649318299359805448) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 10939433012) (lf 945853784188928050) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 1117015860944044072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 12819136548) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 738671705165299724) (lf 17249018097) (lf 17249018097))) (node (node (lf 29140078370853) (lf 1080981571400237142) (lf 14093582418) (lf 29140078370853)) (node (lf 131956429406352) (lf 113255335444532) (lf 131956429406352) (lf 131956429406352)) (node (lf 1957999) (lf 1098983324787834936) (lf 1957999) (lf 1957999)) (node (lf 3391797) (lf 1044946171204288524) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 9002749779680795328532) (lf 1138821)) (node (lf 100617059360903) (lf 9150287701274697891856) (lf 945863679793578052) (lf 100617059360903)) (node (lf 1089988771729391762) (lf 1117024657037197364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323242088) (lf 15839256684) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 3309941) (lf 8117369123332002562084) (lf 13624270987)) (node (lf 131403384971407) (lf 7600833263271384809500) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410684874907) (lf 1135030259721961556) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986667575) (lf 134148203995224) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645553156100) (lf 102265520603176) (lf 882796792335859750) (lf 10182981059645553156100)) (node (lf 11511308765289750364200) (lf 113254932578344) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942187) (lf 111063492804620) (lf 942187) (lf 942187)) (node (lf 141304224653533) (lf 7748434226463977652232) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 120957017759892) (lf 107214866481210) (lf 129754720993336) (lf 120957017759892)) (node (lf 7181295691) (lf 1135001672419377196) (lf 7181295691) (lf 7181295691)) (node (lf 13282196226605860028456) (lf 1062954526426628132) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178765) (lf 828753594659684364) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 115458653700116) (lf 2483101701)) (node (lf 57727112224777) (lf 783705505637187600) (lf 8707773038774536716358) (lf 57727112224777)) (node (lf 64327403610181) (lf 927843783054721082) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248952553) (lf 1044942872669577284) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154255887) (lf 3506559) (lf 134151425392676) (lf 3154255887)) (node (lf 133603213631667) (lf 1116978477548339228) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369947) (lf 1004392885984198664) (lf 8389369947) (lf 8389369947)) (node (lf 66527500640313) (lf 666607512983797768) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 94568939257900) (lf 120957688315946) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 1116994970222805032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 134155384815628) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 127552476479496) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 123156241842240) (lf 9002956965054864048184) (lf 1826971)) (node (lf 7315628101) (lf 95663149285422) (lf 7315628101) (lf 7315628101)) (node (lf 15906726059) (lf 11409285162) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 101160975794188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 9002902902068126203924) (lf 1006706695)) (node (lf 129205167038635) (lf 1008885487811166224) (lf 1062960569982320714) (lf 129205167038635)) (node (lf 103367511432038939215052822) (lf 131948912214080) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880275) (lf 1062972120894373958) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 1008895936393117712) (lf 8560199067492894195748) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 963856087936303132) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218653) (lf 1004418174752014344) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315186360) (lf 6567707497755597504520) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946378259) (lf 95668451049518) (lf 134152364916786) (lf 1946378259)) (node (lf 1614019) (lf 123151745450024) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 81370236518420) (lf 15638241445) (lf 15638241445)) (node (lf 8658067569) (lf 9002920909869565952008) (lf 8658067569) (lf 8658067569))) (node (node (lf 1843361) (lf 117660831105108) (lf 134153572876356) (lf 1843361)) (node (lf 16040714383) (lf 1135007169977434164) (lf 16040714383) (lf 16040714383)) (node (lf 139104396091627) (lf 1062954527366152242) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326247) (lf 107758045659148) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3342691) (lf 7453232293481722200100) (lf 1122313)) (node (lf 15906218149) (lf 774704900767809564) (lf 1098999263142838360) (lf 15906218149)) (node (lf 1549304248956297302) (lf 1135043453861691456) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 112434676557187077582389300) (lf 1098989372571549770) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 89620667334684) (lf 97867675353126) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 927836086473162792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 90166329114636) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 8560027915313891016712) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944730714125) (lf 123151745310772) (lf 9002956961756329164850) (lf 15944730714125)) (node (lf 13893165191) (lf 1135043453861691432) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 891817740586237988) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 81369766199308) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414891845003001860) (lf 1080983768276009050) (lf 134154512400466) (lf 88255274414891845003001860)) (node (lf 63228026200147) (lf 1080977167783411764) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584210991) (lf 13154115652) (lf 7584210991) (lf 7584210991)) (node (lf 3277113) (lf 1098993765584617484) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 97866467393556) (lf 1138823)) (node (lf 1035927981531652258) (lf 819734300642836496) (lf 990899676335767620) (lf 1035927981531652258)) (node (lf 48933972369477) (lf 837769591886659638) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200706664) (lf 891820491177246788) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 909820593553129611) (lf 3449251) (lf 7231952429390097743908) (lf 909820593553129611)) (node (lf 16174669969) (lf 8264916049926136627228) (lf 16174669969) (lf 16174669969)) (node (lf 8191345281055680184474) (lf 9298167939321234718810) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130743) (lf 1062970471157170268) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 13086916648) (lf 8560199068592405823526) (lf 1237015)) (node (lf 67623924949035) (lf 131948911951912) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 122609640030220) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975708) (lf 9002812823478508863496) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 221207) (lf 1008908582051905594) (lf 7748515317645549535288) (lf 221207)) (node (lf 129207314800843) (lf 963864884029325356) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 1098968476817285156) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408145) (lf 828755793682972684) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 129752305074196) (lf 4630618117)) (node (lf 1400875) (lf 1008885487811067920) (lf 9002956972751445442630) (lf 1400875)) (node (lf 51132995510293) (lf 1135009369000771642) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255348851) (lf 1098986069003329604) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956875) (lf 774708755769425936) (lf 8117450188125295378468) (lf 9731956875)) (node (lf 1089973376620322978) (lf 9150404801462079504412) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057749) (lf 860288693024784392) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445145505848) (lf 828737101985054728) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376969) (lf 963864889196724268) (lf 8560199070791429079082) (lf 12416376969)) (node (lf 516143) (lf 119852807749672) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1004396185324437524) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 7748515291257270468616) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 136347495432227) (lf 1098979471933505592) (lf 8191210140627507527822)) (node (lf 1495254456089526340) (lf 1116988373153087534) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16846250155) (lf 1062972119015325738) (lf 16846250155) (lf 16846250155)) (node (lf 3473695) (lf 1098979471933243404) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 8117513229723985657876) (lf 4765048839)) (node (lf 129204361715851) (lf 7896134284241535614992) (lf 9003002010946742485066) (lf 129204361715851)) (node (lf 1108007568553951430) (lf 1080981565829988416) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16309182643) (lf 1004418179181199434) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 1135014318145765392) (lf 8117513238520078680100) (lf 9731956873)) (node (lf 11363716797751741530132) (lf 1116978477548601372) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1135030266232520860) (lf 990866691188293640) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615707) (lf 8559955857719852957704) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 981891932828155950) (lf 8117459203021131530290) (lf 6107389979)) (node (lf 1613893) (lf 981902372551442472) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1062930883168428052) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 990866690986934280) (lf 8658034785) (lf 8658034785))) (node (node (lf 319523) (lf 123151745450051) (lf 129755660517446) (lf 319523)) (node (lf 1695889) (lf 113254932676660) (lf 1695889) (lf 1695889)) (node (lf 139104396091565) (lf 12819300408) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309867) (lf 1098986069003108364) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 9002758795676143108132) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 927827290380107804) (lf 9003056064037875679324) (lf 61026049810471)) (node (lf 67626206978123) (lf 8043744299713359953998) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104933028083) (lf 122609640079442) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 1008892084880695324) (lf 828753596807315494) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1008900880973791272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537184) (lf 105015708942348) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68727329366109) (lf 91268592222216) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 138551552344116) (lf 1098976173398622258) (lf 85837127537679366701088780)) (node (lf 127007486173319) (lf 94563637559340) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 909817291058266148) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 828752495148040204) (lf 3285391) (lf 3285391))) (node (node (lf 1026915284114751620) (lf 1080987066810892384) (lf 16375513176) (lf 1026915284114751620)) (node (lf 63228026183699) (lf 119852807913524) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194319) (lf 14966898758) (lf 16175194319) (lf 16175194319)) (node (lf 3506491) (lf 1044956066809085964) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p32846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109420e90bca177437421890baa727019c111539189e213cc209538f8afe15ec3a842b383c60aca9c6c1cf02914e2e1ae80f9082d4e263778332a70f4e1c7ad84231ebd4e1e21a84291eb14c063b59300a70b0d7420b53838ad2016c2c9938181024dfe43e879390ba1e4a9bec12d05f94b560f38577043d1f8e96a87e28f0f02dc142456d8ada191c172851b042a1e1c43b433586820cd29bdc3410dde0cd29bcc16503254dde2e0809d04c94dd63aa866f0e09080e0f2856104054dce2a08592a6e318243028538a6db113423a4fed83c202341254fdd87220f4c1c04fd99fda3f747ec83ad20013f767f6936d07563f729b7c54106c14db61d88fed9fe23fb41db8fd2a6d71cf439986d6a6d31d5c3825367825e118a913c3b3075e489a9b2c1a70362052a40bc85d102d4d8e0d381b102a14d862b1805104014d7e2b08684a6bb03b402082d9085e4b4c9add2c502251eb642e87aca6b318dc3138750a6af07ac09580fb044614a4160535590321ebe40087aea6a7014495a52a5876e0ee476848718b024a923eec10d03011f4e2a88577263d1e863a1873f04360a6234ac46f09fd04860e5876309ce17dc19f80b7063a217c43288b311161eec3f188b10f4222249a8828501b2036c30d861d047e15ac02c808d006616ac29e824b0fbe1f7442e889b0f0221c43e980130a3608540908695034a1cc40aa86db06694d462fb833f016e0a0a9a7c7570dbe173c25b87070c3622a44558884a69b1d6c1a5534b89ce1d8c28053498a9216ac0f0808d25c609249a3c7db0f894d1698f87690ea14d0e1ac84f509e60e029a0c6c50d9a1d4299fc299012e03341d2533d812609223f5c8a50fd54cee0f2804d04014ce699c8233045a41d299cd0fd0452427a0a9c1530a9a15249174153a1861514862414f829e06a40a953378206106a173c33d05cd4cd63c68812a5070ce4941533386b201b406683808443079c039828f04414cc617592a4a65f059c0b183a2a65b200c995c8b30fc54ca6273850102fe4c9e430932591561eca991c12f02a14c8696a8830a63f1bac3748538a63b079c11052a583ce4a9298dc5bd074a0e8401386f10a714c662a986cb0b4d4c5e0d080d8a62b1bb426a8720a627056c24453118bee1872987c5f7040e0a12986c4d50e454c2e2a885b50bcd4c2627381cd25061404983c80b10cf21a44335305867a0c2494153038dce057c19153018bf61d4297fc4f106821be43a852fd8cbe040c16041978c9e14e434d8688832b06540d38196822b0b4422180eb022915be2a181f680bf15bc02f8370a5f707540a852f9845207d497bc07f25eb1f1c3c6c8a70f194b7696e90a0a5e7016c04052f182ea11ec977c6fd09c14bb60ee87c5102221e40fb83610ce2164a975c0d1054d1b6637787508dab1b6439a86d4a5d308dc0fa52e78eee2042972c6ff088219ea971c1dd007a09c40fc52e1a3420eec7db52df8d5204e417d52dd84e23eda96dc141027606fa96cc65d0df20b0a96bc42f01da0452969c54d05b207e2965c6a90272118a962c7cb0f5722043d552c38d821b1c3a852bb8dda128294fc55703f91f461ad87d09037050c09e81be8fa3170404e83a48f0714e430686510ea103ce07a80f3037d001e05c807b1036001a0ffc59325a61f42003c039006e00cc01881ff258a3e0c95e83831f263e2c7c2853f0d5e15a43c1800683ff00c41b281e5007200cc0188fdd258615740ff472589ea182c1ec47238e461ccc39247d783d64a7a3c3c7870fad208642e8820903701ec05c8039006e00cc018881b1f060d5c96592bb1f254b2e962853d006e00cc01c92cb1f054b564598882904b2294412481b80620d9496a47778eee206a96ac03900663f021b2c3570ac60d92969c8a510f11f6e45287daa5a3009408e52cf8ab60d923c1c8210b261e0c43e52cba59e1ddc96592d0a59f00dc01980391f06206c00392cea5a321e42c98569259f0e0c7c2483f825e06fa3bfc77f107d001e003800110f715a41b7477b8ef621ea966c5930a2a19d23f6c77f0fd920763bd881ca5971abc7c552c98aae4ad2963c35706c94b1601c803700663e0c1c48f8ea58709dc7ee52c183ca080295fc7570c394af61ab92bb8abe0d920fdc1e503f54ae607b811c904f1e0c41352b7914a1f4295ac1e504054ace07c811ca5630374957c8650bdb222c3d04137826604dc01745e98bda147c2f452ad826a04c401752ab825604a401752a98dda059c25052a7816e036a952c07304450d3619c834ca547025414482668d1b03dc16046878d1a14843434b2da5460c44181830f16594a8e9518c29060a2d12951c30706262c92531ca6914ca11b453152a1a5421074218919ea543468421291b2a53f03dc32a82c0a53b06a40d88192a33b46748d183af235946761d983b923394a6e0e7812d02a14a660b18167074d4a5e94b91b10776467294bc3b5075e469a94ac3bb23954a4e39d87390312062c0df5291835606cc0c9528da51a3f3c1dc9202a51b0eec1db8fca83eb07740fa528ba51a4a2a947cfa91f020b3c7e8528da51a42dc1639156a51b0b2c16a908ca51742748a482cf23314a26035806f037d4a1e20f843120bd3ade9428eb7006600dc7b74eb7a50a3b5401e8eb6a50b00d401d80411d713fe67fc8ffb077249d27fcc3bb076e3fe2941c1cd0695) (ReplayFast.packedGroup 6 0x2e406d5357809207ea9a6c8810c354d26081865f05854cfe00a933d80420472090c34102414ca60f393a6a5db152c976531b86b64e92989c1e127354b3629f92cca613079ca01530586864df22b6c1df0ad94c060f39394a5f3071c99452e586b64cfa969c08b25f54a9e01b92f8a44f079c9f5448589d2121234ac75f0d2922e62a292e4916f0ce498448b586824fe2459c4e9279922c61da9226915700e49b748a98dd64c02453c1e727711e1e19f8786914b04b49ab47d383ce1f4a44fc3392699226e0ee935c912b09c49a4488b8b5e4cf2444c4e9262521ee1a8887a90d30104969456f83ba15ba42ec7672609216e1ad931a822b010c08a4283867e0a0a123c1e1048d092e0f0824a849b0784126424983c209221cec3530739203e0e492a68a03139c280436b86a20daa1b8c35106e10ba619e82e8842b077c10a421183be0842109c1df04250a1619f828485030cfc14041f783ba07da0fcc1dd03f10ad60f182b486970ce41a5434986720d221a3c339068d10161aa840486db0d441b6436f86a20dba200c355080110261aa840888070d54201448989d212221e4c4ed0791120e27484828f13203c3c4480d901e20323f4c80f0fd11e9640787a4834b21a40d2484590d221123dbc8690f6d20be434882e906f21a441b480190d2216a3d1c8690f45004e40080128f9f20043e7479590021e523c0c85d0f01214642e88509103222c4444835911620d23f2c88b0fc9210e44f88428fe3227c3f84847913e211a078c8ab01e121de45588a890af22ac42b482d915620b23fdc8ab0ff51fbe45587ee90db22cc436478591661e1242ac8b310a920c645988308ff322cc3fc487591022252427c881109d1fde44087f68f33226c3cc484d914e21323e0c8a50f811dd645287749077229441d4731916a1cc2439c8b90e6121be45b873090db22c4398451b90e6146a3e1c86f0a351f06436851a8f7f21dc28d47bb90ea146a0d2c7c103491e9e3df81a48f131f0c0d247858f760692078c7a701e101863c4806080271e1400947818f02004a3bec77d00251de63bc80128eeb1dd400947b3838e139c280886111561ecc0ac818111521b84382885f11661fe41688322a81f0f341d4540d809e4b1a190c33b06410c8e19d8322864b0cec192448789d2121a228c4eb08a11156275845488b313ac22c445389d6114a22bc4eb08ad0f2e27683ca880f0d5420344ff89ce13fa27dc4e709f513f627384fca50f10e494353ed83d24fb2967c357259d4f9e27893e6a7b307349ec53c986824f2295dc4f125754e76277939ca727079c9c9536789e64d9a9c4c34127114e5e1ae9396a6631604998540b83964d2a941c76725051e8606487a0a65f0d6c99753378cbe4cda971c54925c54b660f592d8a6070cec981529f83ca4a7a02fc35100bd4aa626a92a8a81301340fd4299868a0a620fec1e503f90f6627a83d884c707a4131426183d2098224ec4f109390ea61ad83a887470d6c1d143a186b60e82346c1eb0d190be61a182f885fb0d0c17e42ff86860bfa209c35d08250cde1a0833686630d04198432f86820cba111c1e70445087e0f3821e844b079c112426583d20992951c1e925450af60f582bc858307ac160441b86ba106a20ac35d082908760f3821c88cf13cc233446589e61192231c4f308c50bde1a182f685f70d0c17d42c583d60b1215fc1eb057d0b0e0f582c284cf07a4133438186b20e021d2c35b07490e9e1ad83a688330d7420c445f89e6117a230c4f308c114262778508894b13c425244a189e2128224fc4f1093d128e27884a2a5330d6c94c53e386b24f8a9edc31927b54e461ae9390a6ef07a49bb54078ac24cea9b0c1e526c14b2e27992caa5fb07ac97e52df86864b7aa02c04f2579500e43882230aee0e42110c58104411ef63de81a4a803010c1b053ffa6aa0d829fec5530b4e4fee29486848fb3227c3ec484990d221223f9c89f0fe54fe6127832ea7ef05940c64201843a087c00a851d04014fd633c93f386c24fc640b8896a7df03ac9da53ed8512025413153eb80d64f8498e53e983ae05429f3c16f25754f96033807307214f8e039858107014f8606480c5005d0d861a78360a7bf007429192b4a7bb14ac011931ca7b70d0c34f812d05f54f66273876709fd4f5e0e7938d2766021c01753d5a7aa108421d843720894f569ea842f0856411a9ead05d0886485a9e9c6ed09aa1c7a20bc35d082d4ebe09793aea7a307140ac8180a79f071c43581810f73203c3dc53a3839a4e8a9e6c15f0dce0fcc24353cb811607540a453c98dde0cc29e3c46f08d63172281c4e70a052d86237846b16c14f162fe85fb0a714f0e1a1812d05ed4f06431889d913e22729dfc4e7038e130427f53bd8aee169a9ddced91d8205ec79a53b9850e09829dbc55d04ee4ad27f9c3ad07763fca9a9c56326a54ed61a7804302264d541b044178cbe105a9d9c16303194ec63b585df0e394ebe27986a506f211929d6cd631d1a10b472053aba08247dc21691d6a753075c0a644178206105a9d3c76b26024e3c29c53a587220f341c053a389ce1d9c27f9307069912160ad83f309094e8627781d70eda1422199c34106654e7e0d381b102914e760eb8508a73716ac046851b049221dc3f0c8010fc14e660e781b103214e5e07c8418a72b4e3c9c950bba176)) (q (ReplayFast.packedGroup 6 0x548626184c5097a2b829b4c6df09664da2a8fc34102ca06faa8ec16506694fc69f88674a9db049ca76551ba9ea4a2aa25c1cd04821b9c0af944b2a330c94a8bc7fb100954562db8262aa270734a25546f8dce51baa88c1652711543e32a8688a94b07249a887652656200c1a5534d899e173c3ab81c7294a4d34a32497b83861d5c054897a97ab21b45ea531783861e8c3db9316aa1b02a4a8654d183861d8c26094d0aa1b070ca85d4a52a134abc06c550782ca2e12a82c24f06691e9e3d380d8a9ff53fc0b582bcaa071564342421580b20852a7fd2fd29fe0afaa80c1c729490486a518120a5b30b0c96c865f094153fe32e84a0a9fb1cf496c82faa9f720d443254f985624c0aa7bc2b1064553d607b82bca9e704e423254f1825e1192a32c75928c953be1ae835b093d53b634b82e6a9d71e2441c54e9a852036aa73c7b9030522be0ac86e1115e060a9a6c8650e5a4d323d9c4c70f655396097937ca9c7092c02c94e18f021f7aa6fc72d0e0d53763bd8812a9b71bdc12b8334a9b3011c032802ea9ab47fc81c8443239d0a069958280a99704b40a654c982ce134c0c954b18a3e14bc34454af8ac207f2a55c1fb03fa005c28f8262a93f211c431546ba95e0f229fac23f0669306e2a98688982f073c0c94c1390ae21825fcc34d17d7060c3db880a964302e406c4ab78c1e0aaa521d49306c125ee2e794b08f6b1ed452183ed18262fac0e687b514860fb46098b21156e1ed40e88a4307da304c4bd941094871ed41f48a4297bb223c4069450970b093c9bd4a439826290c0e68bea9487305c60987630f6a2faca558ab703a225ec28088b710be2194995888114862e142e9861b0bea0f7c5fc4a4394861ed25d9c16102c600ba590c4c52821290e14d8bb3164217dc988822f050a0f7c05e8bf892f7129c25593f48f6b25ec1f38a430f6a07245f547b592f62f743a987b503a6305c3ab8c1b09ae1422607c65327152f765ee8beb182e1ed44bd84a709a6135c6078c1b0b9e504e36f949e8f4f17b43d34bdd92f61ed40e98c1717d64de45ee94cb18361db42844c0590ae20ca5eac8830c3525ee3da8a431826072c4bd863b0c6a2f545c280ab180a2fac3b3850110ca17b406c83dd28254f5e0b2937a980b130c2558c1b262a303a5eac97b1486304c0e587b5053a2fac5908bb30ece02dca648501116e217c432932b0bda036c116878707ba51aa4bec55f0d1125ee6098c170ec61ed4a6a834516422fac1f784f5019a4f5c4bd8c05116d25ee94e8195019a25f44bd830917aa073c08d81190326058c017808706ee085c03a53d792fa25ec25388b706020c245ea81cf025a06fc0b08189273e02249eb54d78e6a1cf439054d59766304c60b87631486072c59094a3180a502aa69c26704f15346a51940aa99f1db43778720a99b20c41e454cb8eca173c370949f094e12dc9fa54c9898612ac60d8c0f0ed6177c98a54c78d421d42a62c395298717e41e454c18cb21d42a5fc5f9050552f602692b4a977164ca5cc77b0f8d52de94c83d8a95b202c4338502a86b1bdc19a53f5a7ea064a3dad4ad07ce1ed2a0ac6ed09a21c823dacab7286a50543da8c1aa96b171439047b5a95a290c55b80a90f6a3f2aa59c7750f8a07e2a0acc1714862adc0e187570b9e2faca0a9460a96302dc2fb93a6a95f50a406c54ad94862adc0e18c1329571314a088beaa88f131405481c3288d52a605b80d8a94f1d1414c54a5898e1d6428054a390ca22042f6885f265602dc2fb93110f0e08c406d42618b6e098241fc4f3107d52863ad949f869a1c1ca4ec8771009526e0e480ab28f1526608d8119005d525e0e69410a8eb1d94a3a5495834251e2a49c7cf103152469578502829306e40a4548f8dce0e54244548d84a6170aa45c0bd079552262639482a90f07142639410a90b1be42525483838e029ca23d40b288e21940d085ed01b1520627184a2a8ff056426381c710c24c940548182a8fb04b417d543f8bea50faa3dc0b728f30d34a2680d8a8ef17dca3a5415a8ea20143969414a8eb514ca39d4370c3551c642a87b0915f1c1c3dcc7b9115d3e967d2827122855086a1080d8a8df057c244546d835606e40a5546b8bf22fe2a34c57728cf019c98e5465a8361402a31c577263951863ad834ca8bf059c251545d8bea0f22a2dc15b0976516636f8488a8af02e42fa80db046e1872a23c1c7288d51560b886f90945187e3a284648c33187c3948618a8a70714a28c7650699513e06d944d8f46202a602c4bd1809512e3b3834ca89301249605447a81651169938182a8231d9ca085443829e5106096831aa87f02e41e4543d91021872a1dc159030550e60c193270a011ed60e184d1181e02a40ad81830f6a17b41ed941301b150de406888ea86b132c602543380924fe2a18c3f3090d50be2fa861ca85b1404a15c867111950a6418879ca84f17e414254258aee4e4aa11c0db274a1872a10c5ed0f69507e3bf8814a83b06e40a8541b8e0e21dc4305419a816505e95780daa82b21dc383541381722fe2a08c34d0fc3202c43385008f7f1f843df5403809a4fe62ab92c0a7eb059c607406580c601940df53eb8f021eea9e6c5510b4d4c5e98b8182a5634ac4a0553b9834a21ba9d3c0d90c364e963d2888ea737152c9fa53958aa24ef29bec37308c94dbe36f8888a6bb) (ReplayFast.packedGroup 6 0xcc685420183ce0d0c1a2820083c756940f18ce199c2150c2a08d7299c338d42a78d9299bb18d415241e39b4a56940f14ccf8a4e178a65dc5590d0630c629785e2956f0c2461845c98ab21c6434141e383c6172465d8ccf1ae606ec0d69563156e052a667cd931b3a55ac3da86af1b1132ee0f185c92b461cec3a48cbb199e393c72c86cf2b461ed43578e48999f0d0c1a28cdd199e3abcab5821d2ac60c6c02a8ce12a96379a672c44327dd333e39d8749199e1b3c1a1831a999f011439d87490da21ed4ab18ce500b6333a672cceb0d6232fa65dc1e30b92568c65d80770721333e11b95489977568c6678cbb1ca5333eab18ce09977339465d95cb008a0d3c2ac81dd0e8606d41a1834503ee1f143e387770ef6561c35686870d121c64294863d0a5e194c11287c10942015400f806706de0e9c1cb8cce99cb568c70f8cdd9c6a339411b803700b65522669c52f0d0917266fa85c91add332e3ba8797015d2ade2ac95a31aee558c659805b0072364c2b481bb0e9211946c48cf50e32363c218836110221ddc1b8844d181e360a2e4c5c9156e0b1c65d8ccb0ab2334c66e4cf586860d14ae7868a99bb0114ad18e131bf63824ab18cc12b8e0d8420f868b0ca63812669c0452b461c647098dfb1c1e382421883612b8e558c6604ccb859637ba65dd5631c2608dc6604ab7ab9a37122e4d5cd0cc60b3c16a8dc305970d0cabe41e399a6078cae685c90596364c1678dd4859757343318343156e35a4165957d1ad92adeae695a306860d141678db31b9917266b982cf1b91078ead1834503c6387c71a8d730ad2558c663805b046e00dc0fb87cd0f8e1e4c3bd807f156e16420f1ccd32b46375c6888d170b92365c66e80450ad2190c0f1834f00b608dc69695c70eee1f041b0836f087a10ac1e383971d3e3a14738848b2b39172668b85690c86078c1a7834106860d142e495631966016c10e821f003e149c1338d670b560eb43dd8d7d104233d41d245c98c860d041a183450b9208dc10e821f2ac6332c00f85270b56099c65d4dd79bae57346ea4dd7ab9a375a693ca4303ed172602281dd0ad20d3c0fb92ed0f9a1f1c40b877b06c2561c2c886650b921f02669c34106860d146698d271bae572401082c52b9f14a410f55c986860d1410e4dd7ab460d0c1a28dc91b9a35a46d9cdd7043a573c293804506820d1400f806704ce32f46d982372b9209b40fa55cf86860d1410f55cd86820d0c1a282bf057a14a4754c0210449349e1a083431d5e56446ea4cd399a638d468bcea90776349a67ac3c706dd334e67a8cd319cb558c6634cd399a63376ab18ce499a70eb466e95c319a616ac68b4cd3875a3374665864d19a53376ab18cce99a70d0c1a2821d043e558c00f852719a60e9c24583b719b9332e1d6834f2b96078c3e1881d2b460d0c1a2821d043e558c02a801f0a4e332c66783a5078e21eaae5d5a306860d142b38569044a019c6654e53aac6332a68bd563197533d668b823719e9345ead18d171c3e344672995a30776344268bcd1719eb35cc6cb83bb19e956f602d95bcab9300e4ae24d179a2e37d2ae3c0370ad2016c1a2881910261e543e7877b00fe07d42c880d104d2183c1544d17806e345c70b95c503ea09b46da55c580b656b2696c03700b61e2c0404d179a2e570c73883af1a59570e1a083452b83170404e82669a2f0eec1d695c1013a345aae0c341068a099c2e08d16ab7f56b40fa55bd8f260202ad2cda506860d14ad2851d043d56eea5c8590ab7316ac3e055b780324b1aad2d5a51b49569e29f82d12b4d56d61b88515080956ce20295b18efe207aad7c543297615baad6d2f5010156ae97a81f4ab5314fc3579382ab4f190caca55a586860d1496380150439568e1a183450b0201cc11255a186860d1496a559f8b4a1b3aacec343068a0e841d18527003e0892acdc3cd0fa156662268c88ab2f15a41b555958d5e10ec33c46778f9621d433b55938206197c16248738b6a178a130c27504c11fa63f4887284c30d041a28260ab23195415f558f84e64ad23e4c7990f91563635787b4ab1715a4ac4c05b06e14b160208113258a07daac3c56926e5561632680ef0809560e0fc867910ea1f2aac0c5212aff0064960557daad60c6aabdc55f2af3012c96355778c8619e2abac55528192ade0688ab6aae72c641848be0aae318e4155556f8ca64e5aab6c1bb035a052aab5c73b0e921b3aab4c561258201240a55567809255962b092c0aac70d0c1a2956180ce0872aafc5f70c35557619d86e110d9556e3b29479839251e2a49d49303e955662078466a9831974a6047078dc21c1aaabc0a90386060aaaac1d7025e142439a8464aaa716dc2f15551817a530aaa7c12f029555360d080daaa9700dc119854d05aa552604092f503ed551e0b886f9094155163b886d2817f02fc060802eaa871dc4a9b5541a89a0d2aa9fc1592a7b1b84191553b8d4e0bfaa9cc759095a1402a9bc1d30a1154d60e58b20aa67072c28142e98d2e049c17448af899e22baa98c4c716b954be2a78360aa5b17d430d5445a88a13faa95d37703d2129404c816b04ca14c4017542f8b1a50baa94c13908cd549e36f9464aa4b1a4435e525d82c20632907cfd91162483c1dd925c81fb040407e81bea4af495c7fd83af2441548e0c9937902c609927fccff9243d))) (q (q (ReplayFast.packedGroup 6 0x3bc32682cf2c2a1f143f587c1056a16a42d7831d1b7a09d44538da90456391266ed6131a561d040db95ff01ee566466e827704ea0cd46c081dd0a8600f46f287c50f9a205c72f8e271c8238acb0e8dbd06a619042d787c09cbf0d841d78e5f085639ea6f2c03d0a8607d411a822b057a37841758da699bb584c66e95951b0335d41d78d809ae7190416a8d7299bb34acb098cdd1bca4f641158237028a32e29ecd5992c264f62accc6551b654f6639c87471c8b1b3c7224e63839a1d9c1a5930727b139162798afb09de2bfc581846d1c5e0ebc7314de59a5606f439c874705fa1f5c3688de5046a2bc4581830b15e93376aff961319ba391411a95991bcb378c1d78de4ab331d040db82eb066a53d2722c03d0a8613cc27881f515fa2bec3e688171c8a397c71383f306c139162788afd09ea0e5457b4cdd850e33721ffc77507fe1f026add5d508f912060c684dc88fb06bc0db961908fa356c0c784809c6713cc27a856b0ad234f49f18d4e8903358c695873909de1d1c6ac86cf0d5e10cc2408c95095e2b7a23ece332c3211f41d98d2b1cf6566472286af1cc5566639c87470d9d391673d95db1cbe109c73195db1cbe13cc1c195991c8953aea7583c8ac3f02e40e59491a922036ab0ec4f309ea15ac2b4961b9b524f8c7114ea380ce0bac143821c88fb38ccb0c8d2b0e721d1c3678ea31c4e390471786af0866120423e93b9abb638aa240c4f1192111fe240847f27713a8e1dc8e329cd30b3c6e34e339cd23a8cb098e329d470ed475156199a8e5014b0c961b1c670ebc719561b8766586673483b91c4d585ea038d86ac2b150c01e81f8abe71954af7c0f7058538162a78e048f131e2443584fc8efb1dfc3be4e6fa7821afa695d5ef1cde57cc695406980d24d0ab07c7410e7213bc27896058e3a136271cc38b029534ae71c8d2a9d5b1c6426c4e9d8e32581271ccead2c1e3a74aea96131c7257bc1d78e6eac27156ca06561188da3242aeac4ef035e06dc27895d4ac1f57bc1d98e6eac1b13cc27884f507460e84012852f083557beaa595eeac1713c427a9609813a17041d456078caa0b0ab02c4ef09e21362af7cead2bde38e4b0195f31cdd580e27884f507460e8400b96018a3e4b1aaf7d5ef075a39baaffc4f309e2573aa5fc0bd297d57f60268202abf7071caf38500abf33144a4b8c86abef4d5408755f5909a204aaf9c3b51a5557c60de81af029557beaa58d2b07763ab2af6c7650bea0724af5d5e3069557a63b1940b2bcf50ac30e55e58eca0d22af1d43d101157860e687670dbe12b444f95aba93a1c12041d5ab0105577eaed8d1eabbb03e420d55db89e613c4ae955d98aba09dca5e55d78ca64e42aeac18d09b5574e07c8414aba3157413b81fcab9f0d7499b55cd80924edaae5c2d903ed345668a93e319f156562ae94bcaa9713c427a95158b6a0e82a4ac76d09ae54da5fcc4cf17f1504e04582ac97f302a40e18757292a2fe2570cae1095a2b629ddc6f902e20cd2978c50b06c14b5e3ad94129e1f139c25f866d0d2a4f0435e47fb8ede1b5a36cc76b0db10da62a0820f8d6e08bc2c941258a7e565205dc5771ce1018604681e10fb63fb4124835510761dd42038405024a02ec107836926061fec0304ee784d63c3a45cc8b9059e0b4476a48b99dae0b64773479b8f561e6a1b1c36311713c3600583709173012c0278ed886c7012c02888b92a960d8c7754f0b8dda12721b1c42f0c8203b41b1804b0062077416c854d25e24eec96b87a90f561eb441d87cb112e101c434867b04d209ac37e85eb0b6e16d4786847d1e154eee978804b009e4eea978c1dd06c6012c018801725e221a4134826b2a2a3cdc784862f2b9316dc2f3551583ba4bc4434826b05b215340fb822b04d25452ae3c3e709c5545677f8f09050e5452978c54d05b210bc32080ed25e156962948222ab4718d42f34f678b6a0e9245cc38901da012c0288031002e0054aa58641085e22e477b8ef90a7e3d9c41e883b0ef622441c18eef1dea15a4357959d8cea173c2c752ef8d5e163a7b3c641080a012c02883831dde113477a48b9885e190407682d90a9a56747b592e30f8a1f343e5883b0f5a21d420392d7117219ec23d817525de3d9aacec54d05b210bc32080ed2b3a568c7b495a525e31f143e687cb10761eb443a840725ae4bc433d55a585b20774434856f04d209ac1158f0f1e0e0a1c13185272639568e16c81dd085e1904076817b25ae1ea43d5883b0f96101c434847b08fa09ac7aa8f0f2b4317041d3559d85b210bc0768e48aafb52e40fa554b80963ceaaa4c4d902ce138aa94c4d909c64fbe0b384a4a6b7073c0c652ed8ad23abe02d836e9d3f16ac1378fec9d0b0ed48694e7185d6088a72cc56b0429394e2b485929c9f0bac1604e49a6b64b8a71ac12f08c1387e35495289c0b01140fc4dfb807a00dc7614dd784aa05b41974dd58ca6373624593969b931d841a588a30d79370e0e28bf89b671c646d2c5590d15365e1718316914720344514cd38a3e334a6c4d2b70425360e1a1834129e935de2e793a69ae710ac358867899eb0d141554cc784e207d2654cca9007233d2654ccc7007e32a26b4c5690b21359e329938483c73694ad081e29a5b011401c8cb29a2f194c29c4d118a5e099a100d33506c1078e6d2820103c5342e41087ba99eb) (ReplayFast.packedGroup 6 0x11d616c82d11ad5017602e839b8abe50140de81af2af2052a085c44d2b0901762c2856f1c1a146c6a780771bf2042c65c854100860d8440a884f10321ebc4088777020e038c02e844d08ea559c1cd95d71b0e374435ac0eb059a4ed223ac1bd035e053202ec10b197201a41b8847508e6002c02e86b50d6e043c0e384c509e622dc28088650bda036c5294b5396a611b45ab4ccdabae38aa342c6550d092b865708ada97a30b4c0fb48699b8e0b346b8439b8e8206dc32a82eb05820afc010839a8fdb0b4c6f0478baae62f4228dccf90f1636a428d83af1b551e2e67c81bd035e161415a81071c71146eb01954b1b5e33e41dd8da8888b0774434934711150e6e10e8397850e0cd2085c78b088a01042a181dd021632e41a8806909e613c427a83971b52390416c842f1c560d7499b84152722372c0738025004214a431e852f0752389c1cd8cc927260b8498e82b30fda146c14385af1b790e5e222854303ba042c0838cb906a201a427984f109ea110c9d68db106ba4cdc20a93911bba039c01280210a5218f429782cd075239ec1cb82b305c2088a1cdc54303ba0d4402d8d5b0f8a1ddc3ba87c107364bb21cbc7ed072e146a222c10b088a1e2c6668d7508863682666c10709e613c466d8443199a4eb266dc4f309e238ac666c4152b024e42422c0212b491e2e222810b2bae38acaeb84391cfd1116085842d084638ba085c10b0a424e442af8e230ab6583a085d579197213cc2789361199a042cadb84148217042c66b842319b5042e0838eb72c060d7c0858d8708463632085c05b094e0d4403481dd0a8608dc97993830f161e543c6877710fe1f1c97683710b22356c23586910eba0b64169810b0d7a1dd44508845088a0fd43e0839b1c05388e7118ea7085e3a02711c44108523a32666cccd2bae388c753843b1d21388e22084351d3133366668435085239fa666ce8108463a4265cc585197233326f6c4f309ea586a6b9c2eb063532e665c8d4f820e57c265cc3871bfd01a62b3856b0ad2353c65c80691ae5353e03b81bd035e353c6f1c107029536fe17582c1004239c26a7c5851a9d35ce2b48dfe9ab708dc0fb4d158042088a666c2b51a2932e627984f5199a4f8c65c4d4f856a34ac2b585691a2b13cc27a8d149a7f00dcad64d3da56e1e2a693c22b046e32e266ec0451a4d32963bb8f0c97e737841638dc697331e54411439985d60afa1cbc4f109ea0e641cb8bf2906b072c95845a983c214f4adc456f856a342223ec0f70586148496043fd99e60ad615a954b056a0ff423e96030776352a23ecd2b07fa14f415a960b09e213d4b0195db08fa15bc2d48dbd2c3a38ac0f0826f0b560d543e19313103a09ec1d183a1003e149c9a18e23089a017c98e8da88fcb171c2c745a987760ff22b7d60b0776576c3a081b71c5619043268e411b960cd4af9447d877638ba1fec3fd1a5635846cd847d0a7e1f9223ecd2b056a35841fe8d9b2bb63a24b058dbf0ade13c427a83a10b52147cb018e3d007e11f4408836108561f96a038eb488fb07843f2826929790ff615a8d2b08fa34fc1fe8d610ade20d4aed8e888adf13cc27a856b0ad215ba41ac8352c1633742a181dd09e213d43f285a9074120d6b058cdd007a150c3e281f51be608d467481451bd91f961aa87db0f823fb43268641063a376caf98eb487fb34fc15a960b08fa33746958d5b1ae6378c27a84f3072632947198d5507fa34f49f18d4f011a00f427287e5046e32c41dd838b1a951f961aa85ab0a8607740fa87c50f8e1f6c3bb87c10ef6092432486450b22184430987310fca20d4142955100ba0dba1fec3550b56023401e854303ba13cc27284f109ea08ac0fa87c50f8e1f6c3e0877b04921924322859104fa09fc3098731106a530c5cd83fd1731378eb0581ed04f1360602c92a69ae7583415a4d5b9a7e0ad4b05847d19ba34ac27884f52c1a0e8c1d0801f0a4e147c9a183bb281a00f42a181dd1c46587471583511ab61f146638df3046a35ca6adc5ab0fb61f0474f864d0c820c746e595f31c8134fe15a960b08fa34fc6df960b09e213d41d0851f281a0eec6de4cdd84e209ac6df447daa960ad66ad82b508fa33741da8e029ae733240a28de2842715ac02c823104250d96026836499bb337401f803d1c7a4d846cd4cdd9b0233a473a8d2b19ba20643e78df31b364d846b94df38a864ba266ecd8119d2576c6958df31b3608dc66e4df3809a501c96093610a76397c71e4de5ab1e0cd266ec54303ea1f343c98cdd0101360673a838b1ae70ebc71e4cdd89e613d402d80590adf395c9f18dae88fb0ad470d827104d20ad46ad847d1ae21d0439c84ef09e201341019604856b356c23e9613056a15bc01e8cdc8adf57646b88e9d1bca34acb0982691b02576c72f8e1d102a21d469582691ae6204c3bd84f309ea15bc0f78df32b0e37fc9f18da70ad64dca6f9c6af1c1915be40c87cf0ade08dc0a28cc49ae734acb098d812bb6381c6b98de09bcb584c6fc4d818a86150429f8d752bfa390266ec031007e4edc6ba42b588fa356c15a95d92c263602453c5b704c90ad6aed84ef09e23ab401e8d2b0a86584c15a8e411cbe20643e781f5046a08dc6f9814519dd0ad601e8d2b0a86337415a8e5f10321f3c7349614856b34ac2a181dd19ba584c39c87471c4e38acb0e8dcb06a6)) (q (ReplayFast.packedGroup 6 0x8c483950f5845208dc88650899e4a428411490fea0db4224118823720d94226844822921e93af675e826d1d713e561368f94a28b09ac8a24ee79da23b9c77c4fa584da3e92938c03725ee07da934d2ab02a1486e9349221245e108490d5269a4d2107c21b9270a4d349ec2159268ad77010c221939aad0f197cb434edb80823b6ab5cc54702a55ade39f87370e415ad63b195e6abc71d94af19452ad6705646e156b19f9a09c485956af9f9e44ec13590b4ad5b1d343a596ab81fa1052acac6912b295aa63b2834a9843056c0ac8c20ad4f1d9430d5015a02a50aea158618ad4b0734983c7670a064c1ca8946178eca185ab51c35906ae0e42b50c24f2a395a7e36f815b0976121ab4ec82d10c15a063a296809c8b1fc4722451b8ebe11b4ab1851aad370b0429a92aaad331cdc28484d12cf15a5e0d881b9013e4aaab3cc5b9079e0e82a1cc74d0e9616ec1339679012a06fa909c19f0645483e0e594389fb33ff41da925891633f6490788b1077a0ee4909543981521314a1c545f87920e4ca2f56958b9e1c1aa2fc4d328bd5a4e2d885e2ad2312b4563568fa05e4524166909cad1b0734281568b8bc214e2b44c8770e011f863b387e09cdf1d7c348846d1cdd5a1e0818418ad0b134438d56838eb23ad2b40c3d329e159fe2e78bc0acfb0ddc03a54eb89da53aab13c74d0e9603ecb13567ba38e3eec1dd91a4acf30264b3551e59f9247941d791ceacef15e41c05675875e412ab39c5cf291d59c62e79464acdf1954160566d8ebe1d8463655958ec25652060c0c100e959ae2dd826683b307642845669959e12bc63547ef85b61fbc4025649aca259227eecfdd0af20e425f5c1c517d6596ab33c5b9074959962dd8262acc70ac4a765661a8564052b27c1392c9e0bfab2fc6b124ed047e08f82feacbb20dc405565b838a0d2ab2cc5290a5e1832205c40b25514ca63a6873f0e961d149e2932903d207acb2c413585f60be409a931cacb3596417f47dd82b21f72b2cc1b1066d595e0f381eb05f1595639f87370e39594e2b885a6a9f716c42f34e338c0e38ca8f5d1eb29f64752970d2e1237959461ae835908bd593e0f5835d0cbe14e2b26c12d06324beab25c6e702be121ab24c13708c9591e0e38a0e8fc307343f056458ce219bc5ae54eb872a53aab21c3bd1fad58ce232963308bd590604a8262a7b34f6460294108f731b7c0ad87050f720602b1fc6730f6958f6337866d163158ee3f982e6ac731354a2f56378ebe140ab1ac0250042033aad2c13905fd4f3e0938454a01f1cdc3a286ce9d234f3c2804b999d22403cb1a90ee80ff016cac58b9900fd061e0c395a4ac6b0b4416c9098ac6704cc20c478d83620bfa3bcc78d0ef158c6251849d02d64e123f0c4c50fc24a0ab17c7630a0531962588c64a02b1d8c27d500f9d22405274ece9d201d58b626884a2ac5715a4ad756298e9a1d2c3a282ff064e06fa5d2c4c31749020e01b8082ac4f03fc0df5297a52e3ef47d983ad1f6958967b58f53076a3b3ab11c17102d21062b10c0371be6016c97b561d82720bf2b0dc7db25d136266c487c4ac33498480183af24553b860e2889e9173215c402419981fa10620c3c1ed11723b841668f1e830b06140cc8186ac2b01040fa47b38eb21ecab07c30d184d58365a1830b1655433e0378222a01f433c80782d1211d58169a482feabab430c7c883af21b156e60b88336ab6f01cc98e558f80de563aad6c3b71f05569645c8efaab2b0d2c45186bea00f401c168906eab1f0bc41115587876a0f22a56c1cd2959561601a8eecab03173c5cb54ad8ece52b49415573804a0e92737ce6f0a05558e9e08502aab3227444355279f8a0eb47e05525aa4a42e41da8f82aa4b0eec1d68f86a9f70ebc7e75265a45e49941d79004a9e703ec16054c9807201641098d3d00fd53160e8818ca9872c042ea8b7484230b8410854a9803e098a724c03d1c914c4e1379312a3131a848c44ea783923a9a6a7c4a91a9d3c3e3aa8f0ea91f12b4a9354778eca51daa3dc1c928f54c06ab19300a5cb0d149725421886e4ac2756c5711d59397e07f8e5e9c47072c7114d5b8a86356a663c03d198d2f460208bd0a8031504a0046d986821b621b4c56b06d1504605e94c4a7b3057ca4753b7839252a29d6c1cb2821121625a84848d2b139c34a530f867e4c3a974c26f25d137ce01b8df29cb308c472c4dfb808a37ea9c8c6a12ab14dce0e29460a687074ca64533783ae4c8a455c34f1155222e0f0888aa65b041c2b752a989e24aa2974c08d0b560922958c54b06c14a9e24583a6a31314dc29a8137005e0dec232505781e604727f6c6a929e5365e2b885730ea10b1e11382c71b2d3c3e2378f0e9e1b093c9dd4eb58a0253ec1e54ead8b62154429c406d80da06fa753c347265a1e1a74ece9d059e0b3482b4e9da0420b648b14e919d22462416c902a9d230b3c16690689d13078c11582271bcd3a06a03933b0aae0b2a73dd38f2512088a72fc1b7036a395ea6082c28a3711b428d4e4585620b7a71cc5c1013a13541d34e338c0614e2711c0b72a12502a45bc767116d37462e887570c3536f605c85f5079536c604d8493074d36be3b486ce9b5712aca054da98bea57a2666c423087610e46668e409a9f11a44598c1309f933e60e5953899b7071405380b9284250ea28dc75f2a49) (q (ReplayFast.packedGroup 6 0x1f24057579b8aa2178cbccc5270a3e169abcbc52b0a46169abcac52d0a4a169abc9c5310a46178ab89c1e92e255e469658870af1f1a7c17d578d97660632bc5cfa323a95e262b58590af0f011c82b818925b54b2602692c8af0b07840468774af071134ac557818ab621caa5cc543046e37cca5c8e529b1336240fa4e459c8a1ff2bbfc3450c121d42bbec1d1032551160e39444aef7194c9b3577989a24aeabb4c16f2ed15dde0979775839e052aa73d4e70e095dce3b7876b0d055dc62ac85e2aedf05c437c8332aedb3a1c2168e3aa6fb1a749be48a391461aeabadc35b0ab25d6abb5ce9308763572bb4c16b005d3a3e747843708661084718848b1c513a3e716842b087a39f42458e8eae435c8429c57678b9e5282bb2c1b309495d8e37684a4a90b05c4a4257618de21bd429c575fab620db22b9c5730d4214e2baed74d2ea55d6e2da8538aeb318943a8409389da13a404985af07395d5e29385e6801f003c05757558ede1a74367575389d213ac3208400aea308dcba3574f89d6139c21184732e925d3641d884aab2f13b42759596ae97213c2394bd1846a2f42ba4c4e909d603b4201415d80b60db2048c7db0122092c0ae8774856719341594415891e106420a86a129e1021604292faae8b1f14ba2574790461ddc3e7974590f237cc2e98d68a93f58bca4f8456ae871dc49ce47bf83c21efaba0c67f0d0238caad0c3430d3e1d422cfc09d2b4116662cf85990a714a2634e86d0844b4a241125347a68e07e2b9fc6a508c95cf6a6082bea8e351c4aab55838a9a560a4bfd73d13d2281c338897eae7b58fc4f3866f12e158fe336963eae77056caab57398cb6195c3a844678d421d4432d8466ae6f15dc11146518ca2193c3a857358386029c0c157338ac21a2aa13c0bd284d5cc634d86990a715a2e2ed968aae5f134c9ce554183925502b96d1b3237e10ac8d0572b86324c12b94c5a50ff55506aa080daae4b1674b9257278dda1ba439e8daf0d0258cc1bc931eaa671d8ca9957258b464c7a987c7690e351f8e2c6875d016e4c443f1930eae471cbc30e4f7d9ede0b447be5721804e0e9ab8fc67f1b5d5c7634e84648823104425257158afa1d42b22d6452e295c6e9b2818eae331dc42845717823604641a293e1037e058ca4c57158f6a2d6c3398b76ae27079c14c571183925b6aa53d4a705fd5c3e0e4834cae1b17dc30d87e305095c2e25983f324d91fa6276833f0bf21fa41425709aa820362b83c5f52db55c162fa8116ad3707ac094812d2d3558160d98190a42716f41d042e7900e200c3f987f924260b9a09cc1391fda4b2cadb9604a8e7167c2cc931e8fcf52fcaa888370fcd017602e8d2a822f1d94a3983488223045c0028110ae07154429385b32682169ab80c2752b9157ee3b195fa8c2b0e542fa87570b9e12dc36f8615111a200441b84892dff06841e456f786b25bdab7ec7630eb231d2b7dc4c109522b1ab63cb6716e212ec5434a8589822a12521c44314855566aac86b8ad8b188cb6356b98a9e5b12b51c5c52d7159b63ae966cac5b1bb4b16548b8bf2522aa10c0392841356e01b8d5a998f152466356398dda58e2b0ec6a92c3956de2c095b6a72304cc9c840618a2a018223fc4e908fd0ffe1aa83fe9fbb5a8c7ee56b5ad6a58bab7cd6f9046a08bc83c56f9a1ca089c89256f78af214e2840c27121015abe84396ae9f473e8c138826f21093e8e7d1826d1f05451687691452005421e8438f8104da3e82843c271210d5bd688790b50456481ab27d64f2595183609f81be8ae315c430656f386e63fb2b78d0b31f9a09ac89c56efa3f6442411590aeaddb315456184af18a55bae2c68c94a59f012c967457b80ce15eab74c4b9098a3232b66d6cd1f015b9e9049111045642dab72d105214e08ac8e94fa59f363e0c1158fda8cfb152c021844327e619f27b5cfa51ed55b661858b26adab07149384c35adb20c2418a8c34a98b44247998229215d1efe2d787bf111550b63b1942d0c3549c6b6a96a89f2b4d94a624ee59d7a3e54772906c9d9f150c02d92709d773b3c1178ebaadc7129c39056e18aae594ab6fd6e1214a5b7c77c56e1adc25b7c1138f06adc33ca41149102adbf08cc116907ca26342947de826b22613e561388f94a2873d84781822b1de9421e13790829dcb09bc7024ebd9dca3af27cac2291f293e967d2908704de3e2a772c26f04e23b927b5d1431ff609ac8734f279e4e44a487682291ed53c9e7938ef904563c1a793c2371e4d5b762bc83d30c195b6eb6a9450adb331bc1868c2496532d04594830b16dd5b5e0e681c714f95b56a1b96a6ada7108c21a926cada310ec219842120bd5b3e7e490af04d644d2b66d0a7075e42aab65d3e71ecd5b267c782291f392a162548a84ad8f156ca7d52f59d7608ac7674e059f1e08c47bd4a439c0a153c0228a42a203152c877507ba1ae08c483b4f27a0fa08c48764f0581da10b49da4efd806e01f497a81f89dd3150c9404ee3a0f63bf477b8ee3045e3ba277ecefd046a089c7824efd9dfa3c9a83dd101047208b4119907aa203440483882312145440611b822922015b162a3854121d95b0e2a185490a9e48aa2bdc57b26393bf61158efcad8308acad756bf80724e6aa64c23129915af632086431e2d4bde320867aa1eb43d479b8eeb04563bfa87ad0f52166) (ReplayFast.packedGroup 6 0x45ee81f90b505b2482a542ca852d8d45e63a88495080d45de38b87110ea145ce1e68f66a2df179c458516d82b213140569444a2cf4b6c0c75165838e12bc74851638956131425e8ad8a2c3131c0e394649ccb0ee41d78e64a2bb130c25e8b5c9a2f0d641bc8d171e25456e2d885b30ea1456605e85f91d69409e2a79026a25b0de4354964ea187194c345509b85aa47fa84cc7690dad425e3f2909582064b2a849c2d308723372848c7690d15423e0998f12a0d7194c20c5065812a025c2e1504d8e8a1cdc36b502dad865ae4861853d218140ae33f86810a7140a625284172f1d409e022949306c140960d5814ca04753548119031086e4102811c4390876475a062c345018a026c0df4b6588de11a45b25021a33e10848d4501da09a10cc8245009a012419421b906aa01310e4221927a9feb3fdc7fa842b1ff93c6e2be869d070119ee9f9867a881f0d641bc813308c6103c29c4f198ca65d6a50fca210616287a66ec54f19b93c5e38c97709e2b04bc789c69d08c53b5e12782989a87071c25785009a831314a164bcf861a2f3a448c1cb2c6d210609690ce82234ffc08847e58d525692107c56b041d1eb602c87ac8f875e449f14519884614623dec01725811eb611680808b234e042c8420384e6080a048c0910776452a2d4c5bd09220e9a2aac3332b81101eb9c841882475d2c40f40f1812e0f441d140d58922484a048c7ad080e0ed41c4838b0122408c8b48f1522ce5034a02856322da42443578271297102461c583890f5a101c2aa902b1dae409c29e8091204a0044bc1902d257a0144ba8900881231eb402d80330a7a101c1de90291a8635041a883f109164d842cf9009203a07741388237011a16acb1097452e8e1dd406a80d30122562c09180f10f7915561c583890f5a0d9c1da83bd280a013c2aa91851e3646048bc8545002245c407c9361258e14848b94555a80a0e24a06853b0a3e14842b18dcd22a60e2c1c487ad06a20ed42b488410aaa45fc84a8f192132190411b809d2e8a16a489645558022426c78f82372e8e5e0a008c44d0ad20d4435784210c821554008800b06e2207c3bb881d10ea21e43e187e50ce921068498f1704e252e48bb86af22dd1eb620383b5077a1eb429e838b07063c4c810915f22b24574a0694050a42158c8b1908f0d5e09c411b8df30f961f1c43a877b0b2e173c96684211b9a456a3d6c389070645822aac6410ad2151422686af080a20f441d877b1122567228cc0ed06aa00ec02d844d0aaa146428a837110461ebc3ca8013021e028403e455581da00ec02d844d080a5f344204407876a0ef49b097cb080e00640738025258e147c2af85550f5a426484b916508760b647245165a2da4a9c8c25097a12e4a9c84847ad880e006496385550a3e0094be59361076a1eb484cd75f22f51eb6203801926c25f2c96385550706157c073803b0f5a108c8b247ad820e1eb484c8b991c91101ead884072f964d841c483830f5a454abe7c55f0d151eb601d87ad212a45bcbeb915c8f5b00ec3d6908f2126016c226958b01da208cbe6c7af0f2a043c054807c880f5f3420397cb26c20ed49c297c708965f42be6c4072f960ef48bc97cd22e24e1422597ceaf9b5f3c226838322bd56c620383b5077a5f4cbe697cb26c200ec84a916f03ba09c41aa80ed2b620e0c6f997d522b95f5e0ee82711be60d5407697d580b658843e280a30ee95f368b397c722f145ce29e9385089645ccbe397cd212d45ce29e917321215f4e20397cb26c200ec1da83bd084645949c2844b2f9e5f1cbe8d0910a920e241c1916922e745cc8ac57cfa6c2425c2a4838907064604be6d15f22e708dcba3958aa2cb4d84849827107120e0c8b9915b1be608dcae24407af964d841da83bd0a5e148496380172f9a101c21d8423070645941c483a72f9e46042459172a2cb4594329916caf9f14bc1d283a7078e5f3c329848b23095f3e29e909322b608dcba392ecaf9b0ed4ad8975f8a7a0e0c8ae909522ce08dc1d29747078e4bb2ad8c38922f5101e29092c7002e14bc31e97cb076a0ef4ad88389070646048b49161254e0e941d3805b22e60f1c23d80ed089a5d7c20355b1af96148496380170a5e18f49b083b5077a1eb484b9091074e0e0c23d908f2b624a9c84955b181da101cad897828f5b14f401d82711be608dc3e680830f5a1e4c05480810016043abe5c38b1e215f2632997c78916106280fc2cf05b2407a8abd041059a455ab95c69f2e555f1623586beaf87130445b544da89a035abe0c66f0e155efe28f852f0d15588611b9620af7b034415557bb85624522a63c4f3298d5ee63ab8d76af6f132c3ee57b58a42178a190c15906410376146931c81af035c0ce80dcae471d744038809113a2204b9186be8cd719ac2e58700af671d6c0ad84bb1b855ec605c955a982712ac1ca8c12a9d302e4a748dbc982714046098488aa33514c0ac9518ad2b1d5cb4a57af8a3a14a434554a9843e087429394a8a85750aca0557ad83620632bd5c6350bd1066606697390331066e0cd80d8af531bb439057a7862a4a0a3a5c73f0e961cdc6cb9318af4b1a7c36b57a38ec6579ca99563dac7a2c8a11ec58d04790ace07782b28bd714cc29285eaaf4307a40f28278af3f174496b579d8a9e150c8d251018a8244027fbc41f086e3fda3e4c03d03f2))))) (q (q (q (ReplayFast.packedGroup 6 0x223c40695e49067434c1d78f8a8fcf04b418c93e88fbb1d8ca9985f52bcd1e7e39e871c8e6312ac9ec44df8e620f7c3ee89b909be27241ad835d0fce26cca4292a91e16265c47884a71356071c3cf84fd10c24c94bdb896c8f3f137c4e4879f036226ac3ee89b906b20d7423494bc8fcf1f744d289b909be27242e8895309560e54a0893d9106620c44cb885710be231c47893d7047e1f9a463c8890e4e350a3eec3e90e631744155873107ba26923cfc35b06ba5d8a398c8c707ce26e40e59525094e137c4e485d112a614d40168731136650441ca93d9106620c44cb885710be140427e87270ebe22244e288f12a2226ac160869f135d1cc626f89c90396129c1ad835d290a4aa447889ab015254d44cb879f264a1f744b645318396036226fc4df11e21cc473a85d51272173c4de835b06ba059ca4285309ceb448473a86fd09b144863988c138b8a304a4d7c4692ca226ba86cc1cb1307542428047319cea26e4261873113065192298c4df11e217449ad80290a62099c2918635267609e24c1ce751372260c4de81cb07d6231a7f8d41b09f5260e37e860f2f26260a73ac3e70dfa26f4bc985cf130726ac37e85350a460d5c1ae868b24351cc61ad835d0dc2524a26fc6fd09be18d4bc944df8e62137c4c18e7507ca26f24c1c9b9038e1d6426785d112a60d6c1ae89a50a02217c4308831264a21dca089551136652144cb943b076a1c1a26fc7311372071c3ac84cf02ea1bf41ab835b06ba231c458850109be2184a4293251306265a73ac5d112a625ec1ef88c68e631cc41f389bc8e6317444a9897b07d2231a2e8c73107d2174248dc4d11e1517462e888f1288a269439889b9038e246c49c84c507d626f42fa85d32859246e14d87308ba31cc414d8731053e1cc449c8ff1139226f4a2289a50a4614c42f281d106b60d7448d93df224252140b289b32b621744295835b072a185473a90d9046a0a1c8b69130a24324e44e489bd0eae17d44cb8dd1269e22144d988771396129ca6a4ff18e620d6cb1c89b3127251144d2829f137a246c9ef95d522420a1c2e9839521b245041358ff0abab148c29885e6a2430d6cb1c89b301c6174c1ca912121b208a47aa55b1a7be246c4de89390a4614c41ab852b06ba27242f285d101c63c9cb6f9319243626aaad2c5cf2435407e80f9156ab3b17b44328500a84702e42fa858d2845563e1798222ab1717d4bdc4e059c0a08dcb6454d58ba21c1aa3fd5e709f545b61a2828d2b1e06fa785c35b06ba3c2a7e2d47f2a011e263c484cd098e27823c4c8f9097e240a398c7890c021cc2602d45d180a22223c4c78913720f9c3984983815250ea3c4d58b094e231c0e5878913921d64280886110ee0d741ad8fc5136652144cb87310e0e1754a6a478986ba0d6c7e289b3290a265c19d84f12b16129c46381cb288a269439880b909da0d143b592a90dda23c43a889ab02b21e244e2875f08de45b4a6a4789ab421a744c189af08d2049c3c44fc5a88a26941ca8731118e0d6c14e893901563f12ac5c7312a4b0d5c1ad86351161535614e8938a97b11844d747318e62246aa25c4d313953f4e05c83af07765174990952c8e6326f47e989c90eae1cc4a2289a50bea0d5c1ac835b06ba512c1c885852f2e173c30a861d2e8626cc44284a7290a21dc3838996a89751141f74fd3a88a0d6c1ae8fd313661bb424e84d107dd3f4e39889bd118e51144d2835706b23f4c4dc83910b0a52f46d44fd3918e0d5c1ad835d274226ac26b88f1072a02a47f48feb083e3f4a398c9bd118e51144d280b900ee1cc44e4944b136653544dc949511e2070c1ca80db28525172a6ad44b1366072c06d85ed10ca502ca5ec4a91355512e1ad835d2c721bb4478849d094e13444dc8cf9815220d2398c9bd288a26942fa84ed06b20d6c1ae8757289626cca42899706761b84a5e8cf90e622714347869129e226baa5ec7572979512e4de9445134a1d5c2fa86df289633e4a5ec8810b9e186aa25c9bd138a163430a4cf98eae01dca2289a50bea13b41ae944b1e2a33e44d7831913060cf434b8730a88b182ca224cf98eae0d7478a89af09d601dc1ad85f519f226e4277838f209a4dac36b85cf2b421a3ca9689831106220419e955d0e62524e4cb86df290a26ca67cc0b90396036c2f68865281633e4a8084a71366272c478544b86b60d7439987370ee21da4a2289b9139226940e580b901b617b4432940b19f2129c24e89b2a88b0d641ad80cd07b14ffe0d58298a3cf499c90f842b24ed45be1ac835d1c69272e0b394ee92b323e449ecc130c6a24f44f08c1327425e4a49ec9ab182e06cc4ac88cf182606540b389db02ca2664373815523ce24f44e589e898270d5c1ad88b0927b1d9c4cc86e70a4600a4298835906ba24f4132970f10061fe419182af297a25c4a7c89871c3e4f6c4eb89e708da5b3a4e5c5c50ece072c1ac835b0bbe279425589ca92b3305c0b389db02ca266437381b302aa0d5c1ac835b12b224f425588b10b8a26ac0e6876723ce27a42ef89e51397304c4e583d90bde50b24accc1702ce276c0b28999135609a4a258959053e148c298835706b645ba392c0cd0e49479e1ab835b095a3f2c8e883af23cd4fce32d8412a7031694baa52cd8632532a8d4c5cf2859467e0e7951ea30b5494aea51818ab2179a8bfc6ed0831) (ReplayFast.packedGroup 6 0x253c37089510eca201443b87030ce6255a488c91113d927be406937293db14dc292868a939312ec4e4489f92a207ac0f3889f06020c0c9e1894c93d707ac0f488289223244447289e992a20aac4f383e912c1279e262949692230aac0f281e70a5a07a413c89110e325df407190f526324d8a4f2c1eb0a4a14b48a991550c5e169a4f0c6390b4d275e0a290f493ab07ac0f29157216d274e88890b704523cea47ac17111e9273626689569397514c47449ab8c0a0a624ccc7612a811c2e2c689988e131c2c39387089337182cb334999839a265e2fa88ca931f08c411b907893130a1c15246238c4618c4328498796c22d4a4bfc56b0a8608ac2c94971808625c24bcc69b0b0525ce02180ed12e357dc1b0496da7aa4eaa4acc1ab2c0924f63ad95ab069124a626d88b09247007437986f70b31247eb5e8f1f0c9a3d72481c2cf2b0523f621b8421243110762198431083a487247dc4b5099a130464f48f9838e07140e18a5691eb07ac0f486f9066d235631a8278919f129424f86ed09c5232e3b295ea8ffb15442f147b9897a22da3c4c76f2b3d0d5e34b83568ef302e4a4846839d7a3b9a29ac75f09f5148e37793b089bf46747dc435d8e7a1c7a1add2651fe648541da8fde86b31de4040435787e64f3a048c3b501b100b60e59416805320dc40083952dfe516200ec01d12d9008eb448860803b45bc04883592e8600a400e835b14050076014809106b25d0c4f08023120600b400e8f0b13ea12d41ab435b81220d64ba1802913c2008c26f835d0f123f1c20f91f086b3137c011809106b60d741ac81d70a124e841f483e707b61cccbc9849d11950d6601488d509bd00a626f846908da279c26f8469004623e43dc84af0052071c26f846909ee27a447e967313c900a626f8469123e1da40488e11004614d401685230052007408e897125821a0c37783590ffa0b04b4d83190d3e56849e597290dae17bc46789e50b0a57a21acc09106b20d7447a844d20be0b3486f48f5a0a60b3486447fd81220d641ae9171089a457a341c9710a6a00b4161899927b6261c093869729f20ac434147b989be11a427b8091135645b2341c3052c761ff226fc9d7004623ec04885350a460d6c1ae88f513da075c28484df2e321d4c399876d038a27c424e89f30d0627ac266866d2da61ee247ac02311f600b400e84c106af0474048835706ba1746943904908464862011c8f50122550c01189ed139627ac4eb84a90ba226244918973060a22dc26f45d192465cac9ee85d112e614ae18788b680470244aa189cb02ea24f44ac80910a460d5c00e835d08d227d44bc83f312524b0401183192e564f742e8830f254246d2011c9290122008c295835d131e088c182897f236a437c891814504523d6a4bfc35706ba10c485d92a1222a05141148f3e927b0244aa189cb06ae0d7449e8469250e27d41f99045086a486249ec091127923f604883eb119e072c609948e91eb23d447e8091139614d4291835d0d1224f42358a0113f64e84503897f2e1523d604885350a460d5c1ae88f513ae27b49d083e713e61a0c7ea497b883a41124afd021086e107c8db4955839e0634486c1b10299241e9b6844d01de1934ba6840491fb11a423689e691eb275c23789f091bf073c9fb48db871e1b5246ad037140123463b2861c90df1d8c2fa886e812339d404848cb91a223d44e988cb13a9234646888d511b6237c1ca85cf224123464688395224223f405489070b9e243247ec35906b60d747f0844d1fd1234647e89fd11a227e248dc3951fd102468b7809090df21bc4338d4291a325ec5fc85d112bd232e465897b17f217444aa409193ae02444f688d111f60f9ca4a89f306ae0d744f79793132d234604889ed07ce27bc1f488d112360f6c4e6491b838602a42fa80b92f7203644f9879d123620c44f5839528b902464eb84a701223a4447d409193ae11bc4f88091055e4f6c4c4835b06ba4594a42899b056225ca8b2c4f722ca13627fbc3af23d902468b78ff71cea024447d4fd593de5e4cad243e3a3ee107c8eb409189be275c7ea916513e6129c048944b13d61b7c1ca89cd07c60f8446889ef03925d9a7eac35706b60d748ec409193ae45944f984a70a6a00b4291835b06ba27b426c81cd290a4fbc36d94650d160b0c0488fd4a2cb129ca4a916513d947668f1841f239527a6501846913d1265e2e78997243544861ac835b06ba49442269236a06f11ac4f04ff7a2de39d44eb8175005a0d5c00e9121206e04748184fd586ae0d747e1cff71faa10847ef4e759f863f1c1d78e74a06f00b400e835d2242107c08e9036a2db27848b2d49709bd3a4626f876722423a444f5914182b64592748c1c706b60d74a42899b02b23a42890c35706ba434e211843923993f1e1ab835906ba473422691c89f870d641ae8fc3089a3f1a7ebc0a91c4539d61ac835b06ba476422691e293b70e549b749c98dbe1d6c38249c5aa2e54fa4dec1b70ea126e613890ae93673fd47eb49af8c6a0ab217cc69f05f120a60b2832e881313ac27484088027004c414839c93570d6c1ae89db1e1653bc4e5849d13d2069c39985090f11269631a85e292db0d5c1ad91e492a7495c4a9896d2419265e29a85230d15254e1d6895292db0ed47eb495387763faa49cc54f03e923c69738360918f1cf439986d290af)) (q (ReplayFast.packedGroup 6 0xbe40f789b70fba0be40f781e703021de414f88d7039224c44e780b9124e18e432381e503d23b9403b838b26ba3e8c3ce83ad10621754a4d47dd85f207bc0f381810ef20a7c46b81c9124e18e431a86471262273c0f280270a6607a4793807707164d742f683a5101246148a28235068d1de632382f9030224c40f789cf03d6079c4ff85f5124e1de408b83010f7f0c249e1898c8ef307bc17c85d313fd191e19c82f9030224c40f789cf09da250c14d88d70172072414e89ff0eca5144405880310121e8c41b88810c8e249a23fc29d07dd07be3bc818108fe030cb8985ef01c60a6c14f81ef128a24dc3b181cd2a26525cb6d8809110218742c283bd12b907be0f7818108fe0a6c14f81e50a4a14cc0f485e71ed507be3bc847f0302079c0f480e305360a7c49881eb03ca149401385330a5a1efc4dd83a50bce174c4698f272dbe169c1c493190d5a5e2c8c2835b007208a40f784372736190c87c47bf830211fc061971301c60a6c14f85250f7e53ec46947bf830211fca8988091102525c3b3877901865c4c2f780e305360a7c49887bf0c3a009c29983a50956131426189f7120a58e450247bf83ca14940f381e90b0a08c411b8ee529f641f23bcc18108fe030cb8985ef05360a7c495890f123207342e996da88ff1de445e81cb08fe4c1c48c477988fe1de42c286392d4a11fc0c08931118a268c3ee89ba8ef311fc0f281e70f7e3b8c18094ad118a072c0c089311346255c4dd87632a6617d43bc8865131e50f23dfc47f030224c40f281e700ee5be4a5688c51346072c3bc89570ec626ea3c2c22d20f1192e2c6861c8947244c184896888ff139c0c0893103ce192c3df81cb1346246405c896113761d8c2fa896712c601dc1c3942326ba27043ce85ed2e5625944188865130226b4a2e940b067a049c34b8393094e1e14436847f02aa1b6c25189b092cf5e541c28965135a11a44d44965825e5c724b1c64b123207940f390f492c3192c4abc1e903020a7449b894f8c6a0794b5747bf918a192e17c81811262253c1f7464781b607ac0f281e703d217d46de952d28ba515c30e83510b0a14f42c4823120da41bc3df86470c9621b24a7d51310161e8ca4b8767039a06040f381e90c020a7431a8639053202c44b080db129e255a4b0c181094e24c40138533117a22fc4a788d307160e944584957a936243a4a7c07703ca079c70283bd1e4d24260ac920e91ef02e4aa04857a206471c11590a48c2f215c30b48d9839a50b2469c1e503d21a0a464c1c92d51223e18a858d11950be60c083e705f1175639483c885f30fa449881eb0a4a14cc0f385d50b8a178ca4a888f1192234c45d890511de23840e485f524e20c0418a830912120be447448d38152236446285f528e9232646480a911e5223e2e28931111e23244e888d31345223e2e281e90a4a14cc2f1894f0eda079c296888f0602255c47b895d26321c7c284873f27fd25760f281e712b7381497a8eb891ef149429985e30b8a14dc015801b0e321344963841911ee3fd40f281e71f363b0c1148f8292af0c0429285330bc6171429b802b003605149d0871909a24b1c20c896d11ef278c47b89a90bea5b52447c5250a66178c0f585c50a6e00ac0f281e70036223c9d0871909a24b1c9458419071e25bc7fa8fa4911f07ac0f2852503ce14b477185850b4e0be44ab888f13760c244c8488f8c32223444787a3101a256c46288ef0172070c06c495b8612272a4abc1e503ce25467cb8f7f04523afa4a7c92b117a234c48c45d5af421752466c1c92e0d17561f485331262009c1d285250bce1754466894f292a25444ab891b11c5255e49880a90386246c49d89410bea02e41ca946a92a3246c45f48d38392234caad494f8a4a006c26892c71161246e0f281e92d5d233629985250bce009c1d288d913a2251405585370056079429281e900364b1c4f1895311625e2c20f84d113ee106448d45d5919a23644a28a05015617547e748cd929e23344a848d381625b6c2f79712919b24c40f581e912ae232446e85f50eae37444468885100221dc46988bb1052233446184c929a9234e3ab84cf13b6535446988f51185255e0558fce92a3253c49888bf127625243ab952d111e2034b878936929f174c2e789489297171413c4931819a182cb894911872a301244fc1e7113e3e64472c22b1f99227e0f381e904d643cc11591388303227c0c085250a66568a44fc1e503d20604b5789308303227c4b083e70301227e0c081e503d2227c4b388c18bbe09e244fc951118223940e281eb03d2131c44f894f06621b6ca5085c52f4123060c088c107ce2582460c8c1094e060426184ab12ce25743b585df2f5123064f5894f113f06044a882a1118207240c089512f4217142ef89670dc252820c0c911030227a4472889f129627c44a8895709ae22dc4b0495783d607944a6d20521620b3c8a8489f922206044f488e512ae12f4258896112ba1db49e94181922225444b3896311ca07144a5889f1016200c3db87f90302257447a894f2a7e273408382d113a906064a881c5113e201443b880b10021edc40387f313da079c0ad84bb0dbe27249ba8181090e259416883f12e563c544a694ed12b527364a889cd27a1258e4b189f1929627b64a881e706220c0c4b2972b1299258e4b3896312962544af285cf13d6) (q (ReplayFast.packedGroup 6 0xa7c0ba81810a6e07ac01581e503ce07a40ed90f321ee41cc7cc8243007a02bc3cb87eb033a1f9413e841b2f2a441c87a910d056608d416690fb028a40620cec2a10c8e076c0f281e904f2171408b8181130226443b2970d033a09020edc1ef023e0a841409639022e07940ed90ab0412262c1ca83df130908260f282a103ce09f4bca85d483b706041048647023e0a840f281e904f217140f782812c72045c1f280d1053e05d429b81eb0056076c0f3822704560b8c3f2827d08365e544f291f322723f341aa80ef048600f466542e3830226044c885f70c2d09f60f3972a822f060413d82a5053e0604171824307ca0a84068811f02ea07ac0f2852503ce006c08b820721ee41cc7cc82b10f92153c13e411783ca07a413c85c505c2060448c892b0bee045c18184a285c70a8414f811f03de060419f81eb03ce07a4879912b1b6e081c17282e3123224acaf282810bee1d94401963910da1b9c49243e58bd6060217cc69117a90a7e1f282f9053d0f960f581e903de4f2417c88c30302079413c85c50bbe26842fb971113290be60f581e903de4f2417c83e9133d0be60c081eb03d207bc9e482f9134226542fb811f03a214cc0e694972db6129c2e2827e85f307ac0f481ef2792047c013853307da0f944cf83a5132a58e44ce84ab292d09fe0ca8193253222c4a0287228483047c0f782812c7207940f482790b8a06042fb824104fe0fa417c4241830217dc2e281eb03ce49c4180830f04810be693889b7136212aca164281803a07bc08f85370a4a14cc29692992e421354bbe427f83d6079c18093c313020c144b54241a786128a08fc11f07d20a043df827f117607ac0f481ef279223ac0c088e3048223d2140c27f117607ac0f481ef279223ac0c089050bee23bc0e4945110064cac9a8824111ca238a13fc18105f20a043df827e85f30fa408f427f823e09fc1f6864684ff09fc0f581e903de4f240c088bf05f2230a13fc27f07ce047a18fc76d28290be612088f285430604140c27b055509fe0c0827b2f7909f69639104823f047c0f4818103ca09f44db890104fe235c15089ff0bee09e42e2947484ff09f408f89b7120207a40f78281030207940f380a91f3209e413f85df13fe2394a29427d823e07bc0c0827b03ca07a413e88c1055509f608f8181054209f42e282f9039a525c26289050bee5b6a17cc18111de26ec0e388bc84fb5e8408fc2f91286238c0e381eb03d207bc9e4893502b20a043bc81eb03d207bc9e4893503ca423418f818103ce41cc13e827f0ada24cc49b84e703020cfc0f581e70ece544c4058803034a047c436456d8ada06023bcc2f91286238c0e3829f0ef2060449b951310064caca13893b07ca191a3bcc1810f1a07ac0f387e5127e24dc487822704561de44a3846d2b291e36499856d840e243a14fc29f03010c9636d872085f30a040c0824105f207ac0f481ef2792191c48b891b0c5e227a17cc181048207ac0f281e903de4f2447580ad1f010a060c081e503d21e3414088ef136e071c3df89bb0bee13142b642818f1a0a04474818103ca079c0f490f321060be4480892702b20714113822b068e200c40487f911021efc19289ff0e4e4c4217cc1e903ca420c0f5912b03ce43cc292852d0f7e238417c822704563c248979139071a169c98c8fa122661ab489e803d226a0b3c32184372b0523864f388e08f1b23a40c0827b126e250c15182a50ece1e34401932b11cd22f62fb8d40850323a40f581e903de4f2449a899f03d607a40f793c911d622f40f581e903de4f244ca81810542268448b85f7038e13149a595fb116e217c117828091d323cc4858901030223a42f5c2690bd523a60c088ef2a26200c99594bf11d1242e47988bb11eb07a40558fa091e707a40568fa0853f09ec15141ef83de09a40f281e9053d23a61f288f291cb202444081e503d2252cb5342458646091419248dd86065eea45ec1e503d222f413c48d391ca3e022eac0e321e907be0c0827b0baa07bc15587bf83ca07a446a41ef854207ba2eac5d5030209ec15183ed054917562ea818104f61efc49b8949121e24d44a1875b2a26200c99586470546234ca1388dc91a74cac0c088d311cf52fc46ec3e51275234e0f581e70302081c499894309ce09fcaae868f118b04b417f411f8d1e047a3dfc1e50a4a14cc0f482790f7e22f60c0827b0fbb18d415547bf8542178a3c6c1eb03ce0d24a8983010f7e249a3bcc18103ce081cb9589328c8f06042f5c27b054917562f581e91292079413c85eb125e17544c981eb03d20cbc0b2890b0302081c0f38f991292149429985e3054202a446e45eb8302191c2f582070f1a243a323c1eb03d20cbc0b283310db6175447a81e5130224cc4c5877911d117ae0f381e520e607ac87b81e921e60cbc0b283310db6175447a831d0bd61e343238305059e0b3487d911120320c6c36589d68f1b07ac0f4832f02ca0cc436d88f503ca246449288e10ef3071425d894b2941191e0f581e9065e059447388f50c8e133425d89d88c8f079c88588f503d607a4197816509c117ae49b890f1282238c18484bb038a5ecc49e92d7007a0b3c2a693471d3d17560f581e703d20cc4197873d0f1915b64a5942c85f307940f381e921e608a48414245848a15b214fc5eb2d5d07be0f285250a6607a42f182788303) (ReplayFast.packedGroup 6 0xb646a3825d028a11d410a83891bf108560478d7105b2351c23a8cc5284220643ca808f1ae221a46e3825d0e8206dc2ca82151b4d165601b80590452020223ac08f1ae20b642b74397807e0d8210ac2eb25aa0e5ca7a41e187e2575caed8474811f21a40f0808f2bae57fc6ee408f811e21a49b08dcb19fa13c427a83bb1bb654541d78dce840715842ca408f83c209744e78e071a8e38741aa80ed0caa25042d78d092c16380c04789cf1a8e078470e9567198a00d432a8d2b00ba01a44ca823103be1e043ea821505c20b0400c82028b5f078470e85610e8206dc19a859483c3342427884f313aa573c4e8856f1c0e03b432083551a5614fc034803b13b236e40f0808d0b5e1eec3c08995198a4d84ae68df90776386a2d7c4f109ea16ac2d78e1b2a2a380a4ecc9d926c237e24ecd60b075e380a4eac8691b8d27462ab92c1002a275494f9433139e4d844ec89d11c0e33146fc8d091bfe0d54076842f0a96016c1b088112f0a09cc6dc49d1939e4d846a58cf3077657446b0425d84ba3782434c2af037a06bc4e8810705a221a4ab48e1c93a30abc6a389e113a235c4a01856e93c315bc4dec25d1bc2249e3658553183614a44f047ed89de13cc4de89870e9f2d945b7425d84ba1fb4a03874f0592351a3a7c25d0e9e155c96080190fda1d040db81fd04e60cd4b038dc68fdb09743a78e1d05ae500c6a3474f8ade0b5c3a7805d1c391d3e2b782d71c3a09742b782c9040a0c046e385610e8e06f417e8741036e195416082bf0032379212ec9e5060206f40d7874704ba081417e89e884bb2794180805d0aa61fb44f283010e9e1d040de8739036e1d1c4f1965705f60bf432a950f2be6249c29c898b04ba0cd24f4c9e3029927966b882d51c39278e18087d717e635c24edc2d119c927664ec8043007232c24eccd4b006a33223f6cd710fda351a4eac4f309ea27524ebc2272c2d27562ba838093a339a470e49cfa8064cb24cfc06925dd017e226805e88eb13c427984752b9e267c6aa49cd8c82190c6c395ff1ad5272e70e95771b8d272618a8ab6938318e49de49bd89de13cc4c38b5a93772b6c4dbcad708da2b7a4d8c2051a4e08c465b49ad856a347a4d4c0412d81268e2368c9a93430c3c5ab499f9d1a0b646c3447588ea358c69d82cf1a8911d623a8ddd059a36824cec52f0a42179a4c8c9a11322267c1c48991133a26861d98d089323552c4c8499d933a267e71383b91a3526760de81af0716346c6f182b4932b016402d8cb892cf016c4b349938c82190c71595ff1b952646b0189911c7a0ef46874991876e0ee4698498d88de4efa4c5c3190d3e5cac36b857728ce4c740a7929b267d261616182fe9057056c1ca83c1105620c442a83c90e5a12220ccc60b09ea0d140cc49818ce61334382496f846a08ccb1244119d1210424b5c6332eb1183604c81470c1925a626188b692cf1134076847310961ddc41d95b48cf7153c022842b0cf5244e9dd82c48267244c09984608d0b154c365868492c74bf4a424961898612dc606495d814e542a4abc7570b9e557a4a7c69d0da5252e13790f0929334fc6f949478ec618724a2c077029d250e05b891692831b2c60d493f898a3f5a49ed3252e6924ee2f5814a9273154c345406d80e201b249bc5a30b3a14e2381c0a9262d19be3ab866f06221c0ca4e95e4926b029ca3c4933813a1704131493181720724055949b072a1ca606c8729299a1e72497c1cf125b4e7c0c6492b85864a2a493c205271e15dc02e49259c8a53e2490d0b705a24232065c0cb005d246e10b94a69233073cbd649178396506248ac5530ca61b2c344491388be3fb435082c0800300040058112921f4ddc14e95c09217342c1b749058a5a15dc2ba890380ea00ba480c8eb065a05ca47ec6ed0e3900a625b85f50051165e26191a88b2b55fcb03450b8b2e142c2ca48f5806a0202479c5792e29007600e902a91df0074b4548eb803a5d822b9c01d0ae523a600e976891cf0074bc648e5803a2eca470c01d2e49235e00e972691a30074a3948c3803a5cc2460c01d2e2d22fe00e97408b3300742cc48bd803a49a245dc01d2d2d227e00e8e328fa7007499447c9803a3ab205fc01d017d1efe00e94988f2f00749b8478d803a53623c1c01d244d1de600e93c48e9700743e9470b803a4d120cbc01d032d1c2600e931e8c8f00743c14617803a4ab22f5c01d255504de00e8136805f00740174539803a14e22eacee1293a1c222b6cf7d1f2514ce02085138c86240a26bc3b50776444a251c58d2e45106e33984bf0e0910460f18d93045e35b21f6c5a50d3a1fea1f2cf9704563eea19fc1b513790be63ad970e85cb0c5438542e3886623f2150c4b713b50a7e2fb88d085031d343a5427f808a24e213ec7672d19090e2a791008483150c5e8408582560212104c16b082107be34c971e83b71d9cb7e41d3803a09ec0c093e080c3144c030419d89965ba208fc2371d9d045e21d96d28057032cb3e402783d2009c4a7802a804f00ac1ee802b03de07940f488c103de047c2998027074a58e4015829f030224ec4a087311286074c26b863504fd00ae150829f023e07bc0c0833f03d607940f381e9022e191c14082792c72171401589191256245449285f70eca1f9413e84e90dce248417c892c805707bc08f82a1050258e408b83e501a2)))) (q (q (ReplayFast.packedGroup 6 0x3f42500d6590f9127fe16b90b688a71fec36a85591185114647281b6833f218c42f884710aa1144229872b033e121a4fec55f218527ee4fd8f910a7a3e3a4fdc5430a92400a4fcc1b30372041238dc7690e121c6a4fbc09f005d27d62a680412b9504de09b846093e7213c23849f18e921cec36949ed8136025c33e49eb85b247fa4f4c56f0581279624d83a98b7a0ea224cc499067d0cb6196826693c70d0449181bc80bf113407686412b66017a0b6c16d02d200ba4f0c6d30d320b02285c77b0a15276e04d83a693b315444394149835605224ebc343025a06da4c5c3190d3e1da484c86d30b3a168c00e839b0c0a262a4ead3bb2d0d27460ea80c3036d248680f89212015272e1cf86f52eca0f624e0c43108e526c63b684d10a1126b6b0683152c1d26a60e9829892670a1c499406f80de01ac0db499f8206197c72746b58a9e1ad24c9d61d082d0456221811526aa4ac24c8c099036d25ae16c8a4289430e941d185bd09410a5614a966a922f0e1c232406d965a2c443da830b1629017602e806c91e70174479460d80ba1832460c05d12d5188e02e862291530174b9e40c580ba031244cc05d22cd21fe02e915a90df01748bc440780ba101a434c05d233d206e02e91768fdb0174bbf478d80ba5e1a3a8c05d2d55119e02e84668e9f017472b474780ba23023a0c05d2e71194602e8650844b0174112473980ba5c0a385c05d2b411b6602e90568cfb017496d467b80ba39ea33cc05d1b2d191e02e93588c7f017436c456f80ba530227ac05d2a3d03f602e80fc89e701743c6406580ba0192278c05d115113be02e938e89cb017498043fd80ba4d021cdc05d0e150ad602e92c2842b017440d41bf80ba191a079c05d01e506f602e8750836f01740df41af8e9e2d6a089c16709aa305a088c1590dc2539a047c31508de398a034c8c30da5017602e81af037a023c1c78d2b0a8201a473f8f050e8101a602e95db1ab206bcaeb95ff1d3226546e9405d836e0854034844d00ba0ff415a95de80bb06bc10a8069089a044c33c805d1a56500440a887509e60444aff8e1d035e500440a88750a82023c35789ca822306bc69582152802205442788190f9e010c034844d022601742a0808f1d1a361c35796bb0cfa18fc971847922c2044202ecd2b2bae01741cd8d86822734ac10a8069089e11340d7835f037a15bc66694011032205440987af10ea1decab381af06be15bc66680431a56023c39c87470d9e139474695ff1bba03ac08944e5835e0d7c66680430a82023c27784e509e213d435796bb133e18fc33d8ca718f63254648886f022119ee0d7835f199a023caff89ca89e7347caeb95ff1a6e569c67e4215836e06f41c38d2b197219e41cd82151af50e6e0d7808f0456337210acd2b037a023c39c87472ace1b3cac68e5c80d306f4034838f09de13cc33c8c8680d308540db81af06be06f42798d2b00d20ff415a95db028a340c35b839b13a2107c5b289d700b90e6e2798c8880d306bc2a0806906be023c6669401276a329440842158cf606f4047899109e61d1c0458a3d042a302c1cd97288cf7023c27984f517e119e60d7835f13a2107c66695d7135906be33c81ae802314fc0084679871606f20d7c1af1c5d0e6e18088b717c508560de8077132208520d7c1af13a239044c981bd00ee023c4c8873909de13cc3a384f5036e34ac367853f0d5e19e464a8c7b1126022c3bd8a63133e085605c8916835f0e6c68781af056a06de1c781bc835f0e6c4c88e11020e13bc0d781b709e219ec10a8e3c8cf70e6c7178ccd2bae38ac07681bd011e3924ab38d748903190433d42158e3212020dec1bd1c1907de3e3877b1ad106f643481f7037a33bc4ea87ed196e023c35686cb1a5601744d8806912fe56bc4d4887f008a32c43e789d9199106f60de81af02961fb465b854d0cc6023caed8cd70c8210844e0867911321f3c10a89d98fda32dc0479613195a4b8c67442158fda32dc664804504292706aed8cd7084227024d8c7ed1a5626c402e41f790d207dc4eac08f0f6a270404784ef09e62736237846b1811270604784ef09e6225e600846d17f9190e14382788b5f14842d341f78d5a023c2d786cb0b4a273401b838913a238742a686431326560c33c889711321e4c3e781f7045209a46f6805b1381190e35686cb1c3a00dc047939b0c86190470395ff1b8d274666689d11c82358c20f95db1d192746666843708424ee46a549cd8fda023c6d089cd13a234ecaed8d8708425afcaba8d7493a31fb44e6808f2d760e246ba49cf806e56ba4e0c07d01a20ab24dec46d0f6926562a589da9283152c9da4869837a06bc0a847ed939e57c23c0d463053a4ef212ec5290d1108560478cc9273633ba0f0c0372a5e4cd42ca408f842a1e0402e8d2b04ba08ac2a1808f03c213bc2798e0713c238340208423073637e41b088130ef6261c4bf425d811e085412e88691ad619543c0856f03c201744c88e111b660e6c6c38d8d08460e1c6c38d7b1b3635d402f8547008623c23c0c9bd0429097612e8cc48e830ad4691425d84ba16be99695f084bb0854047825d10d21b2c2a985af2a1e35aa2d7c2150b5e08a42a9825d0d9621a4a8789c11b4516be10a855304ba1b2c43485af2a1e374a2d7c21504ba1b2c3f64215842a387223ac41f204d0856706808f1ae2) (ReplayFast.packedGroup 6 0x599c2d481bc9a2316c46aa42c5864e34441624fb78d4e519a6edc03f1bb53dce01e80411ee53e8e39e87330d9d3e7e7cf95c09f43167cbb795c09f3f5dbcb0445af8a5216ba212c42524d53e1e39283ee9c5f1da471745e78ab21c4c43f85e69efb1474bab4f798a5e5ed27bad1ff207211048fc4f6fa2a60b3481e4e33a1ae45a41669058996f32dc71990bf07663e0a719c3ab075e3e3265bcf8721720ee486a49e38ede278a4c5c3431315273e11b89ce930b04b44c24973885a25ca20dc75908351ba6374917e91cf009c4734747839e1d1a500c7351c65272e21d8cb68c43188450041158086045246bc8e111ad11f6026847c8c07180c4e54f5f808a54ba6f2c65d1bc9082637882089eb7122c28f83a7004a148420c45dd8bba175c013853889df0814277401386a6004a68bcd172e3923662fa88d89e7f1d74a174f29a25a3fb2335c75d0cd510563aa97c08203040420a41398d5204e239cc1cf2e3516c62d887389d33548474c8ada84af00bc0b4c16904ad350e2188d4299633ca4658901c9e53487c9118441208d27264e48c23061a3162306c0950c19350e21b8d429e4731c42648c549e3f009c3df935a877f0efcb4e85009e1720441b04ee79ae22ab41898acc9dcb007c98e4ecf8cbe588c9a44ec79fb249ea75ed38b09493ab65ad96d9167527c656b801d13e1095e01382570669276e4ed81b69bd703fc0db4cff9bd637d41dd8cfe95772b341868aba9d533c8c1dd8f289d3f0ed48d64e998996133c64b4e91a07242bc166914e9d0b3a147c542bb8e4623f426d425784ae0aec1994e759cea3cd2746d27321c64904b108f5e9c93130c7244e899d123b1c1d68ed09d130eec1d78f549cff02641334e7b8d225f1273ad201216252e48ed4e6981fa101a72ec76722b1395e26184c5159d39263ac8ff080471d6401185009c8b130c25e8c5a99fb33f40de4e41ac4e0af24e8c84103aa01bc4e8931c9c7b1dac3904e3383ce1cf465684e49c5f230c69f870d037938ae1898d711729389e04d83a29c3b01bc98e45a18b4214e270dcba5174134de0b38d36931b0c2c3b392831016219c4c64e0783aa03844eb4e038ca2306a6b8c30f062a1ed26b7c6ef1ae1263e8a1898f224a08a48724d37836a0cfc0b28d36931b263457c4bab975608cc116907297573bac1138efe97532ea45d590b304663cda5d5c23504723baa5d4d195213a08dc7904ba7974e4274839822f21652e9e7018235044e44321a4c76106912e8e7f68b9e8ae71cf42b94b9f973e2e8c5d5846b174d2e8e703846917512e7e5d18b9f174133060f18cc1045235ba708d3391e45383685091bb046e3c925c0c233044e3c0a277c1e309dd26f65c189bd1701381e2378b9f88da2e7a5d2c4bd1749381687e82311e45380e87d822b232937fe8588f35046e48026fcd6fb2dd937b6a988a8092db105c4b64de5865603fc1624de39f624274135912e9bc30cd40b489e9066137761a18617005e06dc07f82fe9b6b35bc682826b1b69276e47489da8fd300947b340bd817a1fa2103c207284d2c6e26084bf15192c4e26284bd15012c1e5a08b6f16662a1c3b096b28e632c4c58b8b1d160e1cc458d446788ce5cfc29c4ddb80863dba352c6a50b05374e87e909f045646926e7c22f046a41d21f2c3e51efd2cb61a081b680db2cb40364a7b951629ec1858a7c9b9712a4574407180e204bc1c04dc7835e3daa6dcd07b1de1234e4698f989b6f14749fd4135868614e4656856f0269365e6cb95269b4f07a409e80f3009e06dc03a8099005d368e84391449b4308e411990b29b37364c90549959b26365c7d48fc1132a32e26cbc3b52529364e8ea903f132a45526c6d19704de44ba6c3d1971f620eec8c54bcfa1ca08e477a406d80da1ed418a8bce9af744c46bd826f210135ee7bf826d1f3d35d696e91bc9ae31dac38e4d6b995a51f26b1c1b92049358622d81bc9ab30264132440fa312103c9c846f78dee1bcc49b4d558aa2179a6a5c6792631351e3ae86be9a8b152c2a796a321e1350e65890669a831d1439b86d28b87425496f44658e9206ec23245738b8615ca69fc8c30d9d34f626396909a771be4adc4d3790fe1bea311c5590c461a2a698c6512a0534ae02e83809a4f1d049c24d238ca24d7a68fc6510d12147435541af930e06ba68dc06f043907460e8818e894312844584d0f9d520b02685ccad03793426277822282674bf40994d0398a612ac62a482b897220aa67ed4c70d4a14e2679c52f04c933be69e808099d32f846038969180133961ee93e299af12a425f8c6a87633ef47da83b11f7133363a08ccb81fa4e12664cfb70d5e3eea662d67520b532e67b98f79075a3dd265bc4430882487a658c439087610d49144cad8d4e1a8c29c47ed8fda0072653c5bd03793296804922099131b0c36481bc9133073c44c4c13a17a404c21f90e2981715bc3464c05812a033a5f9cbf3180a482435991fa980b1ac435b91fe97fb0f349974bf3a3324654357919097e315fcac74bd1840a078c2b782f510fe14e25d9c8cf09b52d963b4871c8da31cf439986d08c571544366862b27792d8616992c496a7073c41f4b11a3320b64817450ba8421abc285881285770aec29c4ad791860e6a55bc3d907dd290e2ad85e6947b35a4ade887c940f194429c4a05828e04fc0db4a0385b2)) (q (ReplayFast.packedGroup 6 0x30c0a782ad25f604b409785c3179e26322e1d353009a4ad41c8851d00e112861888aee860f0f7418384a1061641345d1814f0b860a6415144a1860e0c2c3fd869d0d36053c36a84a1039e0544095898289430c1c0a7830b0daa1fec34e8c0f0d364dac9b189830fa2007c25286d5280a1fec34e8c0f09b612824c1d40522450c1e1f587c91746030c0a7936313064a6c5a981af28122a0c7b58aff1606286c57c8af115f62bbc0e583070ce2146a541c14f2812030c5d187c926c62d4c0d7929b0616422c151806d04f635d479291bb214243fc8de853d006e15ac02c8d889307053ca048a8301860facb578aff1606286c57b8a772dae260a541c14f28120a8c14383eb1746030c9b18a8313ae58740e08bcf15fe2c0c50d8af714ee260e3af80b9098a02a44c14a8381862a0c4c6caff16062bd453b898d15e12a0e03690f291b32ecc458430b91b218e41858551055a593404297371746445415148d98c722364494c3df0559236687c92fb025e18e42c280c311b22bfc57d8b0115ee2be43b185f5097a11a4a3f48d9829e236496496ae8acb2d8c541856516bd236687c81d5010a1f240a7830b2c9a07a431c92c901864d8c2ce85a307be0a8c1458d7b12521efc12d94f52516064c5778b1d162e2c7c58a85d3094e2362494c30b0f9216742d19363029e030c31c8d5521f20f7c1c482a3051635ec46387d103d224a46e58ad71b8e2bfa6e5d6d70fa207a44948ad71b8e2c0457b8b050bea165a6e3cdcb23d524a62978ebd125135ee0f484609aab18e409792fb05591f260d681bb02a10c2e0a792c90b0a2e8c06186390b5e5e5415182ad010a4bec096812f2e6e355414c87c91b8e2bfc5818af515e22bec0e6830b1cdd355631c82ad25f604bc06183df071235543e881af12a52f3e0d789b8974706aca0e4a1f943e28aa26fd3632536073c0a8867b09be433a2b2c7632281030e0a780c30aca1b54afe8ee30b860ab4b268085280a4c222e1c6d507da501467245659c2244340a793630aca021497d89d1025a1474a0693088acb053c156863528120a8c7088e2b0432030c5e782ad051e0a1c8868d7b0c7615941c18ba28acb04b40f3814f19ca170c35492cb037a417c2b294fd2add38ae70880c3029e21c41c8804f1c56073c0a892c70a3a433a715c0c31c2221c41c8814f1c561474a064e2b818638440a788710722013c99e82229c23053c06194091dc525466b88e2b16f9030e061857726c644344e890f881870e240a792c91c22169415682a30186168c88a96df17562542708c639029e4b246aa8bab1c21440e12f82989d77138c4584897912e1ed2754caff295a2bd2702d67b1d76381475483bb0462440a892cff32235422633c85388f0b1e148445115ab9253ec14c4f03815a02ac5044e0d81565322116c22d1c1a3c0a75fc60b1d7d08b6117822d1ec1383611c822d22492f3e7068bcf046a445275fc0cd05313aee75f8da19d7608e41168f9c99cb33941c84d7b9b4235ea891c39107ba0e02845c2872951252e7c9894b2115448601c807c9f7716ec2df82b49f2f264cac94ebf9f763afc1188f969b1b36347d8511b855a0a8c070829893e7205435789f29f7f54b49908dbc999333247df4e11adbe0e244a8ce110776254288ac2331ec1444eaf7928a9aab5e646aa4b81851659923c2cb810f0936866d08682927301bca3144618d8e1b0449c445fa59621c422f84610afe433a87dc22921f524e61cd8651127144361a282a28f0b1e1477a40ff81fe0cd2880c76f0559426e84d90ae96232c4484e50fd81f60b0a87cc639055943ce7d8909d04e2465a6e5c5d3298532861f483e7055923eeb54834b2cda3282152c8fb097e372a151c2a307d60a92872c2cd229525ee14582788ba34a1c2e8843512f5424636486512121350e6a18cb094d723dc53550e38bb617847f850dfad62481a834cc75095a319a489c9132d0d26e68fe89b91f91406e115901b059a43e2808c42108764042830d06124de108c8345061884210ec83050dd90fe1ff2864c19d15b5430e4748e26a1774374809842f21d142e628e939297431b3c3a0893697172e2c45b8ba0a13f149c9c989aaa12b42c4885822b2401424637d8c889faf3f5c2bc8e2e9fab176c7ea5087a3ae420621b8421239934de69b818ca0f7402c21c90a6888b475c8189133088a472a83ccf7303f141d6389870d1a1541be64584ad190941b647484a49bd72ceca568b5681f703ec6f5505f880e416e47581bc8e771d2439d86d6a0871dc43b686869f6b1dc4bd24f9b8d3e1b3a26fc51d0a5242421d5d19d09be3e6c1d58fb4998b069cb164cb9997233141da83bb2085415e2a194bb03e9414e65383a0a09314bc1d05047a54e14bcbe34e69891e136a24cc4991cd14116b378655165b03fc07d8b2d057d0e9e65383a68b7316e42de83fd2f3140de02493f92892158436a502bacb21942653c5b9194d3c4e8358f1290b7599c42d50219ede42ca80ec97f0a8655f280cd7bf2ee13fce3858d089fe307bc3cb8e2e9fd316fc2dd8c889fc30d0c34f887e999f1474667461f8bd21da42f386ce88cf187c2334f9ba33a3eca7b9c0451ee5135e88d84d71f353f7e39694a09fb31da438f446588ca33f2685c3431a153f5e0f788ee90b7216c0de4fd58bc238ba37ad667074a0e8c37a8c889f8f) (q (ReplayFast.packedGroup 6 0x37b66f68b5690df458c864409f86864b2c3548fed0fca01cc110802f11ca21bc04f4db39b6610c421991d69b6747fc21e91ce8c57111413b82690602425c84d894d1e6a42c490291d11c1e0b64813903b03c237fc07b8143221602ec1758e4f0c5636cc99f94f50cba5a82871c1cf1e85410e78a92cb0635118e09784630e6a410a867cc5908da314284dcbe1116e3002198d3bb2d0e0cc2171d1e705c648a420f926ca12f47e4902843723a1196e25e84cb15650cc6198832f0cb6588a84ac58d0c3141fe2c6931095db12c42658ae689672bb42598ae68cdf31543378c96a0bf3afc1f7505ba18a3d1c114911c9e833d0488b82292179410e39e874519f9303625e84b1181940d60c981630f7d3f0634682c10252052a77dcefb2d0d3d0e0ca93792bdd25864b084bd18293bee9dd93489bcb072ca514db3843e346c6f284ee98634eeca7f49db9df643bc118907e888b11144ed81470ab2410c2848db30e3230c2794c0a901ad32dea1b861894d72f845588c0717fe071496b4445828a051c044808711ce022c03b8301088a408c5354c7dad0e3c349a44a6b97c228ec6018ab1119202a4a26444581160aac1a28145028e022404388e7027e276c13a82770b8a0c044908fc106320bac1778ead088a17842ed93a110363ca42f796531dce29ac5408b3b2daa2d62535d6cd2dce5b9416c8cb6888b09d41558ead04ee248413d82692f3629ac63e90971dce5b342229027196e0b64b734cb79ee20ebc81a4a6b9d7e01dc28487530e6e245c14c8ee7016229ac7a184cf196e474484a90269f83022c1558345028a051c044808711ce009c13a831b2e863f041c790e294db104cb2c8a6c9f833de427093bb057d0e5e12183969f7b1abc7c74c7d9ef231f42704fb9875e436a3fec5b10ff93ece8ff914f059e42ba7b5c73d0e8a1d2467e4b2d965a0b024edc027070e038c4ed4c7da7760b0a4edc2ab027e02240a38087068a0fbc4ed872494d7316c5358c7c9e872b0caa08a109e4b109c90b49d593aa564a4edc5b507a2276a773c96d12413ab62da92e5018a266a72ec8f30a71322e858900b02f63e024d1cc8b1346325a717d00f13d22482715c09d0652099a708c3af07764982539ca7301522baa4a8c2171c2112864a884a09c2304b43a3938c9c0b42c4169903a9b97147429385292bde35aa6e3d2a51e8a0ef47614da1ac8a58f43da4abba53a054253dcabb14f527264e48eac8b2301642b585909b1329f40548a20957f13345434abb95760c541848abe9aeb28cc0548a9e9aab3fbc1d68fda92bb072c4ae41c18c6a0702693c2a30c520a6268fc75f2ac61d7c35c44a195ea12845814b5f80ba06dc04a802e969732b49824b298982398a4c8c09513212c3607b874e96132b0c62984bb18b52c161e881b688bb0ca422e49e38ede009c4f1874e8e770eec7a146a796be1a9c1dc83bb23851a9e7de83b71f7113f6a8e93bb242508b69468fc123aa0ef48e841c1838218e40618391053a56da0e0c1c10ede18e436b869d0d361cec9b1814f0722448c02e81cf267d07061f38b0d0c722d2c11680c3160a1f245d1814f26c60a741f583dd038213f498286a7267e448a27ecb2914f6287c58996d7015213f49578b08838320fcb0e81c1165229ec58984fd10ca17b450f80a916112d2e0618b050f922e8c9b1829d07220f741b38b4b035e20fcb0e81c116522c4c756846f168a2c3c72e8b4e96972c141f58da11696298c0548ee6969758740364b098a6254d405b8b08961b030c14e863907d64b849b18ba30f9238140d7839107ba2d4c1b38bcf1a3e2a1c5a58b41144e2c34054948b28524eda68fc7b908de2d125e7ca8116761f845ab4b5fa34e468c1de8fb294df1a74b8e96330376416a4afc95f2e5929b63a0841294c7298c5378a6d08d629ca593d1ff239e10ac8f74b1796de2d041888b1c960b4a6c0364a6f88de11a453749cd89b6349c46748978f6a273444b4903813e22ec48140c39942030a37dc0ad0156284226fc48d037911762df86fa86171174665430781f60b02061c4df010a0fac183830b01861b542ac936b209a1f240138b051c5e1da42db91248187030c26f92fb025e06bc096806d2321119e0978cfd08ce1d14bbd96f6960b0c1c26f83eb0bd1137e26f82ac960332b410c930495ef2fcc3da4565809e1b6226fc635060f15940e781510256053c08d8ba30f924d8c5a9929b060e0c2c01388bd15ee1b54826936b09be1f5c60783330546446c881952b0326136484c86810d3627c246ecaf515e22bbc46e8af295ef053c2b2940917461f249b18b532536030c0d7806d13723aa2541d09b2321170e5938b3b06062c622b2c30b0b864134541814f0daa0214afe936b060e1f24061856522363fcc3b496af15fe29dc57a9487160915969b1814f0616170c36a8a832c9a1f5c9b5833325f604bc6079377094a15943b484db0e411596541830b0b864d8c9b5814f0daa4bec0978c0f2c9a1f5c1999377094a0c1c06181070aca2bfc53b8afd03b645022b2ca8301864d8c0a7830b0b861b54b2687d726d60ccc97d812f181e4ddc25283072bfa26e42b28b6d150e2d045ab8b7116ce0714266979e8acb4bec097814f020e15942348b3b13ce2a02541c3070559263668f81bc925301c41c845c3860e24a42e14983809e22f22e1c3070616) (ReplayFast.packedGroup 6 0x40d439c49a3a0720b448a7496b85a245424adc75d0c351d0654580a91455085e10b831a87c742041f144bb8e8212ea462d06312d649da449c7711a7d21be0c993791cfd2136282887f0bc520ce01c80431da91ff68b18aed10dd14266eb8508835706cc0d5818c8fd32d745ab8b3b290e2a02352c0a9151919d617682ef06560cfc0db466186ce36f231ec4652165137e23286af09bd119685786af216d111645b8b1486f35b349478ae9075e3194167914c81970f64063c0c701950d7639a835c85ff0aac1478139918a0c6a04fc09f05fe1b2c22290190722156401385db0e321c3433f801d1fae0de41ba8df51a0a04e473283d5ad96545217fc09f0d0e176c01385590d121a1ca87864f0ab20c6c83a812d05fe0a3c15583df2cb10df638c93a085cb0df4352413988264e143f4963081cb36c4582409f81ca111413a82e5068a0c6c04f813910e20f543b88385199e1b3c807869d26660a621eac27510e20a6c4fb41398ffa0e4204fc2e501ca0c6c14d834504f6027c222802704ea09dc18085e10bb61c447f8893711860ff414782910c1604e4a4a83ee848f0bc40a541398c7a161437e86ad04d20fbc27b81d709a25a641c289650ea21984720831d26f64d9436c803107aa04e423284791096213c42687db102a224c419905b0cea14342a68247210920ce6998f5f186111967a08d3310663d940f091268413082415e42e59346256c04f80271692154436683850d8a167461982e50ffa276426c8f792d2606b43a193ef14de4e2c69b42e59866256c5a4859d0d8a0e143668551013e009c2ed871109aa23bc17281b5035a1d340c684651b06574c33042e5804e256c5a4809f0e220b941fe4c659fee3f42619c95b16921674362809f0d5a111401384e309b61bf438888ef0c7a30cc1fe81ad037637d47048ca90296360c330848b18ca10dc699d2b10a964fc2632ce77075e34ca619c02705cb0b943104b49813e256c22280270722403cab58fd509c6333caa482ab07be4d6c070807105e1256e072831a8b6302a44ad44df846e3cea178c18b031206da072c343013e009c07285510b621ff4656881b0632594a09ccb3b16922894af68b5881cb027c13a80e5053604e428383db0a0a0d0c2228027072204b40a582f127c6137c6678f7926660e04a5389d7267e059487e44df868617842ed8711292a32b40de933f2ced0bc61a190431b6603e414784df080d04e61a183ef13ee033430582f305e2206c2719549039e06da072c343013e1114013827518661a7c155813907d20f7c0728c650aa216c42ce87fd0c422b5a632c3911b5e333caa48d2a9867027c61989a318c936ce3f28d619df64b2a09cc13906624b2a632d5491c0e0aaa619c343088a009c2f085db0e221c5c65681bd2dba594c1c844bba72e12346b084ba89bf137c9f146778a9a19dc0fc49f7a0be0aaa1eac3d5210e47921eacff507aa10dc20f83af24a50f567fa83af249a10ac92c437787de0ddc1ea83cd13ed137e43882f308be088426f4c319f723e4a33cc67927992c26792909a95d3429c8a582cf23ad241632e951c8e9712f4632432b836e0cac87e461795ba2b0c50888cd15a1142630b82fe88972ac425c8bfe872f1bb49f941d9848615342a1922c813f027c13a839708961db438f874b0a12076439f890488975e6c3b886c50a1206b486e4397813e0b9c222827504ee09a42e2830103ae5d0c284831b0e661cdc096814b072e35cc225833503660a644d1c3e90555112e0eb85090eda3de4af74397825a075c284873505fe13dc1ed839127c6112c4d18fb3251e11cc429884f0f9e20541cb8f2b23a637cc85349a397c2300cb828bee920b06ac864462b9d7e0aaa27cc9a9055512ee3a0938a893b37fc858902723a1109626584c91519107620e82e285cf36cc84b419d8992132c2588ae8813f11143158425013e06741738f7921c50b9e0ca8d8301ee09d477d827706024f5c9548e0f29ea57bc6818d73259616bc17394ad069343d40d742e7a1ea2d5a0cec275013e3bec15784250c56111413b85c506023c940ce8ded0976410c1738c31161241bc94188070fe653b461684ad18650b9e18c82eb136e53120cec275013e3bec212862b0b8a0c040ce916327761bb4a7f92bb27ce127417682eb034e3ab47b382e587be0aaa04fc4250c56009c13a82770b8a0c041728195252220a40e781190236064c0b38905069219bc7d984f9013e0c6426182e6813f0c6c3b9809f134641bc25696108cdf301c2568bfe86930c0462a8c931802325c6208c8d2bca1b84401866f0ff23254a7c8348920b009c17281950236073c0c988e502c60464948929d088a17842ed90ef11863f646d789050e1143be18d8cad05fe4e549f24c4389562ffa172c4250c560b9474c42e798b632646218c33250649c4158872f0e5a0b9a25dc30118aa324c64b8adb2bca12ec4018c8d0ff24eec62086e12a7e19bc1588c9506930c6461742e584ee18ac2128f251f661714180819d1626458c3768fd90e3e1cd4172419d95b60d247ec86ed03393c9660084c5156110966d9862a883b1074212843d1e49109620e84252445432614c82aa9c1f1da47ec93d70e7e1d3a4dbc9a3098e26da172c4c505c932de65b96a885cb2b0c56e8adf136e0b94a78837315a10d2662a8c9316ae32541a4858d196d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156413a88a519760df43f6868888a717643178452914b01a42ac8027114a176c38988c308c5229680c80688fdb1c4c15583450ca20a3c4fb4463804e406415585db0e1a1fb2034c63500d10ade452919280d30adc01384630bb617843b4806888c7118c15582b72e861b542d18873070a3e1a231c2ab056e1b544ec80271ef224dc13a84631916053c6b1909e88c71b544ec85a31ef2333c013961311de1dc4231894f09c20e3c9b188ea91df138c26c954911de23aa645c8c70d3e3584aa284e309b2552448c902892c32584645817b1a0534ae4b0903a9a2b11bc2358ae29a070b347d44961a1620b348a8466f92c219ba67cd1131035259e21189668e9707a43a54b1baa36206a303c4c5163513f63e884fc858b026416242e58c0e0b92570c5c11c550a5e2dd829693cb026c4f24949894e22c2395c23112910916395824482431d8c090490b828a369a475c8eb1d79103e290840e92030d4448545738e8a15ca3a5c099120112ce3a58d02854b2b8415284b2995b17c42f987c098870b548c5466f8cde3002606c81b0d1a4a2a08fc11f1e692f46472819296ff3f2c79a91d12216383490040ff858203fc15f490581ee1a3448282bc962355b45804b0987de1c941534b01a6ca0e44aa78d2a94032dfc5be8b832f862a3a14bc2972c8127fe6068c431801239e08c811b2bde12049eb81d30b6e5902240d5ef0d1a04b443442b78b660ada1bbc08711cd0ade2408ccf056e0ddc4aa961308c7009c4aa811b04ea118c09d80870e8e0aaa231d3e908c6276445d4377856e12044aa811b039e009c1bb89e7832623944a8c08726c50dde13a96130232046c0e782ab068a074cbcd878d06ed229685882d52409206e58886fd9fb227fc80544818b6609dc15b9495039e0aaca8383450bc2176c37e8027022622944aa811b0232584c0e988ef0902206c03648ef839e04bc99180870e8d120644b8751090123160448087005d229601389552a36206e5a5812d12a2019c3a347118e6a3daa32dc1cb14710dde9b18376860f0e141ec42b784ee0ada17ecadf18b2279c64a42b7860e2c2415b871107de4a2c17e8773199e009c13a82ab1d7e0d14305865b103634544f4481ba5161dcc6678bd10ab63b9c2718ff11d323812388c30705fa1ed4bcd8b0917e5196eb7992fd08bd0bf615582b7060e2c240a780870bc2176c1a2827505fa4a2c1f7860b1d7e2294500814d1036069c9bd934925761ff475642fd84ea2c240a780770bc2176c17e92cf04d2196c3888d4311891c465588c01180633e451d42fd868a009c38b871105fa34244fb42e3898a33e215bd61305560c1c58482b71fe20adc47783071612009c2ed85e1195a0d0c5808b4b1ad614a42d7865f27ca0a3c07b92cb10360474044931b07550ade47783071612009c13a82b71ef25e6c2718d61271610743f48e99240208d485842b7868609a42ed85e1160232b45a58d6b0b5e0adc14780f70cbe206c08e808926c64b643fe82e295ef093caf748ef860e23bc5848f792f361a3457b48ef8dfa0c1c584806d04ea009c99f8ff50d1a23bc94593af112e4e2c2404ff58a52088c4fb4ff189c60b9c74c91929603176c2f08b0111dd3f8630583ee893b072cb2342e385c612727ecc2d305aa41021bbc02706ee0e42240d0a1237e468424091b282d30b040b482be9faf0e441ed83809f733f947ff8f8d29723b32685d1c523721abc8e0446383ae0f6c49443078b66118cbcd81d71ef2333c1ed8d0b011257347dc814d037206ec096830715ed3ee608e80f715ef4a2c57b4d0b829e584c4944cc983a60aaa494c92902a119e618a830d148d118e66485db0eda0f6c9d084d107421c442d985e1004e09d413b8fb92516584c99f8fd701ee0aac08e834505fa022433c89e908c63f72664cd0b0bb61db41ed93a109a20e8438887b50b66009c13a82ab068a19e46648fb92c263f5c4af8a3b01522ac27ebc0f92ba6047404493369f734ea40a7808911753dd602686d89a174e8438885b30bc2176c3b6802700da0aac17ec12d195a342c14782fc9ac3358496f4f5981f60af269fc7f329d92c6e2678b1a86c73d641b18eca8cf7070c05493a68b672c2413a809f0ab634fcb4985e30b66075c7ba87711fc20aac9679613068a4d94a36867b05313dd6584809f0ab65034963804b1e8351047034d3f9612027c2ad940d258e012c0eb946d26ca34fc4eb831a9c1f4ccc9f18298896f383c25b8ace9e4b40448708423202d3ab681d90b105b24812584c09f16125e041c18e7787de1c941554b0996120aaa732c703101527ae81c89eb215d2c261a285db04ea09dc013809f0ab60fbc1c4838313ee182c7f88e6506ba35cca78809f2c2624840ca83011612225c7ba4e6590360bcc18d4d3f8ab6009c2ed8769071234fa720c423087647da707c4b9099e31aa25bc4b7158d381e0eb814a9a6f075caa74ca987063fb20cec19d022e5b448334c9fa0c649dc21792668197009c1c180cb07dd3196537929100e92ade1c18ab698670064121ce4f0a5239c20ecc1d90486431429f90c0986340c416c91d698270d0415e48c5996223146094a85950a37b25a4c32916192c6e25c8c9e92c7258c15f4509856e1422582c2bd0cba0cd212bc0272b82027412b4aed8e5a50b2546cb1b1bd9268e4d191fe8cb7196c7924a6f804e) (ReplayFast.packedGroup 6 0x97e70b8d0483cf075400d81bb02a255b474081e3040a43d43a494f12ada38241f48391035e5014ab5401b81c6006a0cec6ef00a71db438e401b80a6006c061411f8daa4264345401b80a60fa41ef811f033a0e240ea8151025a2e8c9919363029e0fac36c801700360a6c0f3859d0b46097c2e286210c5e21cc7bc846109c6332c4758c0d083a1ff4535425f84f21f4412f8fbb0d8e40ac49b425f918e39fa0f3c5af2f3201b466583a5119e136c1d5419d87be0fa40298ba303aa0544096932326c6053c2b286d912520e4400b85270a5215f41d28ccb119e136c1d5806d0daa4264bd7411f80a62e8c0ea8f75029d014e029838901c60384029838307be0fa408f9361060207541f585652a9e052c9b2812d054606744c489d10a3a149c2948f7d258e332cb5780171b960e9446787fd09b637fa0cec27b03020c6c2b2830104be1f44145897903ce0b9c2ad8e2b137206745e742e78abe1b247f48a06833b3e8c5b2948109c61d440ce41e78602079a12fd11b2d8a5abc0f3d0f51b95047e02981d5023e06cc2b29364823f0754029936101c2275c18d86ad036e04a441f856504d20fa41ef8383023e3f0497e8f5903de3e9c27182a51ce9047e9b080d103ce157c6b392c7002e1bd446787fd09b6047a0f3c027201e3e8c49081e71faa2d920f3c4e30f1507860c38b99046e08c480389da80a7038c4ca81e7070a0f7c1f480e1253e0fac68881d500a604f436c80f3036e005c12f8989170207842d1859d0e960ff20f0c31b0b5e5e647f68c1b199609940b884db0ffa10740f0425f87d6344412f86c50d9a168c2ce885b1b2d097e94f83eb06365e647f683a52d5e2e7c4a94053854609ec0c0929f0602553c0a5936500a604a4096893b06361b2c36286cd05ce097c04e825b05160af45d089cd15f10b9eb57814b025a04a49b2830114022c1449041e787be0fa44ca852d01c2075436c8017027a06dc079933f1d120e4418083eb03ce17a47be899d1ece0e048218ecf08b6588c20c861f0bce229c24783792d9e0b9cb788bcf09be0bf20f3c1d5027a06dc0f38f871b2d15e63f2953b0701079e0ea86d9002e04f40db80f3267e0fac0f3964d2612446c8078fdd2cce3c4c78a848f1161079e15181b71d120e44180831b11b2529c1108bf10f86333c24c87730af2079c4584579ad5e15e450048d99d9e0bac8218fdd223515e6a538ce91cd21f0a296c1d5132a0f7c744839107d20facaa7814b28da4d9458093e3025204ac294852d1efa15e46658053005e446c04e88d89d1350240fe851d160139fe5b28eba81834b541c280c0932b0f7c1f5809f132a09e43e88d96932b022c0ea83df07d20fac04f80e104e63dd4aa7814b26ca04a40968b05063639fc588855727f24c6436286cd002e216c4ca4e7f8a3a149c29492c11996005c1d288d89c37005c95e4d45973e3a32674c723129a0b9c70d437986f2280257cc41d15f1080602c8200991746146c08afd9d12322a3c5c2ff023f34ac08f433fa782351a196c4db09c61da447e43058f160c3c1828c228133026419f85bf06592bee73f827895f324843918ce895e72bd457c8aff15f62bcc57e81cd1a9d079e38a870f067d054e6a2815280e7079c039802e823f476c900811f21613fc658a93a316393f6e75e93829fb3026c1d24fbd95ae386a5c4c30f060a2e2212ec51d04b93eb637696309f4f138caa34f87a6ee05c42cf4cf381320c9c67990fc9c2f37d41dd8e168f371e6c0874f6b85a248227a2c3271eb134fe69f886283c342c488591d103c23cd2754d0e5214d16ce2d98ea88403448401c82009e7b053ca01933b0a3a24a265ec227223132ce2498e268a2732f467585131965365e6cb91ea9e473c8c7ed9003076e3ffa791cf2324560ee493e4f23877a0eec9124d55ac323554708c3b51c213b9e1dd91d29c2338449084ec38d6e597a75ec5430a7e14f48784ea99572131460a4e9997d222dc6084e5d9ffe49f41da925a960b2c147e04e2bad5e422c87a4e0596062bec7028ea88ab7156cb804e0da0ee41f41da8f7a9c0b11b457f4dcb95ea29dc3f08afe858b1d0c38e40fb836e03ec162489ba49248f482a889b2195369e5b685cf16e135ae31489e884db09b47d34d61a5fe0bbcbb74d3da3ae452c1689030932b26541ad4d318c6e329a681ca5514ae12b452e4cd79a7a59a2667c4970745322e7a28f3d076a3b0a099cfed026532067de8f92982712b466b8c52974b3914791465b8986196a4f4cc1313d12b5e5d284c917592afe3bc82a6951b21fc72e4a1987ce17a24fcc069135d27de03485e893e33ff47d682cf1f15279e27384eb09da32024ecd4671b9655824b5ca8d157e2dc24a7c087127523be50984c3143116062cd85810721196e2558c6a8c0f196c5f342a58c0e0a92452d36526b51fb681d896b240916ce26184cf1565118e0e583be85ff0bfc60084c918290bfe25e84c3180d0a4e1498c04832f3b6481e8237201501a603485b308c618d42ac8cbb0bb61c3438982ab068a543c013819705fe06f2231c5b300d218d436186c908c518ce8ff91ef085e40e22d9c0690c6a16ca317c5db15ad18962da89f110e517663b886d688a70a644fc89a886fb0e3c0a74135839e046c4f3406980d21564013837d0c660a742ef85d90c4a114c6db8d31026a01b46ef437d80d2)) (q (ReplayFast.packedGroup 6 0x15d601385e88aa3006c2ba85570aa2170c1c288e286ef073c04483768b87168c2bac63911b2238400d85c30b4e15d4471c63904f25254112930d0b3e39da2e1c5c311c3006c03445c3803618e446c8cf504f2009c15582530516230c2ce839a860b0c142e148d9a866500c45244f984e613e2453c7150e1e1944844485b80b208a423047c384ba1584503478b87d201a23a6cfc313651d2e8889073059e43da3a4c01b135d1c1626784c517591ae609d87468ceb19d459646ab8a4214746df42f7832a0bdc00e4625a5fa551ca7f462182b650c200eca99003a2a7c31083e715411886307821780360ab2048c395287d007600d8a0b039613dc10b846f08d22a8c54d8965025e4df41b38a97017200745528ad70eb25a0c280872d0bea218455088772702198c382401d9e2a1a7400e88e30ed2235c38581bd151e4bf4548834115260ac46e2408f8eae173ca96401d8e6e1d144718091154217ec2fe83e7153e023c55197290f122a64180801d0d5622dc54a408f81222a841f3808f153d024654c801b0e6e1d2454f81d7273a183c048875d0c4a2a5c50587450c421ae4268969929e204bc9b38a9d06ce0e141c183951f7e1d2c48b954f0b8a3f4cab78e1112a61abc90a474b8036282c3a581c91529188630780910eba189454b801b14161d1455286210b9e53c41b38fbe8e971d2454f8625152e006c505860f017217bc3a297b901b22a943ce86b910621984a7847498c1e023c04846b981222a6c2358625152e1d3439b939d03ae1344b4c8a9d072a0fcc9268a6d05225ab2310c60f012217bc552866d0c42221c2e7895a8d57129c9ce8ad68c43183c0488a9b08d61d74348889d0c421ae2317d27110161e8c41b958701b1024655080910c5e2a62048caa115461cfc39b85ef0e8a006c50586d706022a5454c87650392232440588090f4620dc4408091153e22dc93884a7296a2b5a048c01b141617bc1ed8a9701720f24048952c8c5f161400d8a0b0c5e0f6c54b838f01860c04af68a948c5f006c50585850bde1d1454f81cb2d6a11a454d838529e118962ff860b25d6006c505408f953212f454a808f14ed18862c68a768c3f16d48c04343868606f22f4c8e116c9179e6a096528afb3dcc6ed455b96e22ccc54389c526e514b65ee829e876f3fe41db9643244114964b58dec8a27053c0eb8982876f0ee41db8ffa89bf03f4be4448f837a0bbc4544461806e56fa131c1e90bd6099413181d310d1117e4c989d488bb0a1ca55406380c6033a10fc2f3043d107631a809e82ff070c054817e87572d0c7318b6c86f32bf411b9184868716fc13142fd9ee2280c7c042f7a0723f240bd91f884af30c48534217ad4a2a520eacb8316fa25a45c341bf85da33cc0db40c18ade11740de408b87763ce2039c45b0afa195c355401b81c601cc3e480c1003601cc886826907d607540dd848f280e078c068940505f9006e045807303764b4c03981e3040a006c060874906820d0ca7a81390d5a06fc704811b27f20fac0689575221a37d404f826902a60de20dfc07306860b2cab5806d1bce37bc29f807303c632fc06080d1221a09a46c08d6d26c2576467f40c180e606d49ad801a80e701cc00d81d507d6022c1ef83890182154c24781b10256009c10b8f1f01863cf414d82250b3a1b043638461037e188412c8278844b16bc60d40c180e60e241ef808b003607541f580c1018634440708217036e091c20e4217803604d609e8918818301cc1c2838907d2022c00d81d507d60a6c01380e1042e1ce409a8a6f03264a749bc9403013e030426f964d2f31085e045801b004e0a6c03981d507d6129c12381b1025204ac097812d123224e408d9403027a085c2ce85a31a82089413a862512050896463827904ae365a10bc5af00da4e14606895f213501ce0718072817f085c1514085a81e22c2039c07303aa0f7c1d580850daa501449483910a3a14a42be811e810b006c1d58119023601cc1f481d5027a02149b08383281a5014b0989650a3e14947d180bf10d206dc178816709be356498796af15e63ef46ff4085875604f4039801b03aa0fac1c880e1036e0bc45fe80851162187c2f486c306b902161f5809f116101ce00d845f07d207540399323010a4d84a06929b26c6030c28e829b044a01b477181af2321021600d845f07be0fa40ea807326464a6c04289291e7a4c24294825d1dc64e2c036895f05ed117e039801b03aa24b2039c01b0756046408d813d07d20754068807326c20e0cb09940d280a147c2908525017e21a40db82f10902059c632841908be137c6ac96af173e35147d989fe89bf0a6c57d407380360eac08c811b027a0f7c0ea839109be03840db82f102c64cbc039801b027a21a41f5831b054622c445385e9133a239ca5344df803604f40ea83eb013e03840db82f1083b4cbc45843ab9f2a006a17bc1af1bd5079e17b8fb728f9006e0f3910d0035079e07181e686f30de421b83aa86f337d4696841d03c5079e1f581d5003606ec0f3956d02a255d4247809f04d21d241f4838529e20de2247c1510d96097498c4379aada500c6fa8d2d1b0638240f180d102a60de435683ab086e107610085128757078c6758d811b390de6a018cc1035d079e07181e703aa006c0dd81512ada3a0413481e307d603441c182fd813e338413c95c31915) (q (ReplayFast.packedGroup 6 0x3e9fc801528c6500ca19956d02f2034c94f82690062005c9b0855701d6003c1db89530b52266c1fe8780801f10e4007807d0012002c3cd80ae801f1e443c787ab0f32003c08740eba866155ca01929f27f2005401880d302f20ee41d78bf1017615dcab6834f04d2005c05181a5087203ac4b8810f0a1a14442a587a90eea1f6c49d93f9002a4a7c2ab82730f021b2c8a340eb81d603b48c1916b22ea077e2dc92a6834b02ec8be81150f021b2c93d4179a80640fa069d403207e4d84a0180d3055e364c9058a43280650ccab6855703ca1b2c0bc93fd05025e6445341798d96500ca19956d02ef189c31b8e0281a7034c8aa9403286655b49fc80190aae290c90580e981ba1954342966f2c0e1c5438781bd0fa6352a069d1fd27f200c400c801526c250cc21d85850602455479c8e191c2a47547e7871704860d3ca10817902ee443c40881df00b2080405080d30eea18e40748109034a202c44683470c322fa2214c01b0851290e7e7817b2405286e155842905311c5e2a2854b23a910a613982ac822f1c5c08b8441085249aa4e5ccb11396350c21f927694330eec9054a0b8aba09dc503c5b52b450e9e2459679074d280e00d89f893ff4d8481849af87763dc2142c5f70509192e3ae864a92b709a415149458ed60aea43fc5390e1221fc39049339eb64b1c00b8019208d13f607b92b92bde13f40638480922709a44998da2811b02341da8fcc8e87157c3298d6720d632a42468d090a0a1c54bb986c90ee50b560838944811b17147f78e11011a4d8486b408d811a3fbc2e28e110a9209c48d782d52af63d4c1c1860500b648d216acfef007a46bc93182d503f21f343c991af1fde00f41c58f5312de4bcc1c19234882f108497b408d9fde1714708838b1fde0ef492d85c51c2239ac7a9808d281a050c09e93610a3a14ec86b827110b6447c03582470ac902367f785c51c223d4c9b090d704e2152492a905926c2435c019838310b648d488f835100b61464927808d227e0a1c10f94f1082e38cc3a180a31df9023611f808d0e86040c175865f12251d0e86b81dd20b245a471980eb29651266282871509c506d60da8498881f14bc20746219b06302a2ddc02712b512d62dd89ae865712d4310430b8e860caa0d4c1a9061524b63b689fe81bb1d14496406b80d603722bec35f0af90a4e0358292893b073400d849c936f073c632412183960482485c4f7136d23ee94188fa8a6f050c4854509804e14220f4c1e916bd0d061a08de08933069c24c440f8a6e103a32ec02717a10cae32e832a861706e41854a018aa635ea4a0c6df095a120a16bc2d712811e2e3c58a1893ff1bb4b4249e98342483a444c0b902b60e540bf87b1106221541e4872d1111278601381cf17a1276e9bf88f493a3013c95949639e0600740548a1a924709d43a44873997a43022f2c55900d2179238bc117193d1176139845c8b7334c42dc460584661182104d2fd12c6521410444078b6a122c9539679004a106420385210e2e18c4439432f92460cba070c60501c127363b786d28497535cb5b839a800721e443e87db0f26092c0018080938b349c15641ff846207fc72c49238682069c0d981651ee904ce0998416920b006c15548bd839e22669d988288cb3006c32c4829839e009c9ad925d118a4d9232cc0cd0555027604e88de85cf2994a4b8a50813b226404e813d0682046c01381cf023205944148b5f063221a40e98d1b018e1964a8883331f3e1cf439f86f31f46160c6d282e71b2d196618c8145039e006c7e087d70cb21b3c3b782aa9133027409e8869023604640e983410036009c36282ab1246191a414c09d06320aa204ec1650682027441492910cf920a6414929b055120a60e7834102ca046408d825b013a025412a88990185096e01384f31179027612d809c8583006c5d1809500c50aa60b28905065d096e08d811902ca0d040e7801b004e5cac94d89d700de074c0638c0528d24daca8e409d823604640b281cf0036009c4e889cd018e13d42f5809d1052375c12d82a8813b0d043eb82c1120a350429485210cb202744e249cd804e0d0427e89cd0fae0b044828d410a52148432c89c5873627124e8c76f13a20ccc4eac7d713c12746491936a939b059401383330dee4daa4e2d2fd0fae0b0419486592a8a54a24dccdcf1ba526ce15793da935f0a2c2b8467599023e2a2b7c56f0ce9265688782711f31264e4748418930716d45214979807a25ae115901c92bf206c3da495b82da4dea49dc00900aa092413d931c92730c044b4421f8e7a1cd4277821e925b1cd417789e89253190c15549198dd6534a481d36b209a3fca473c54910b50ace16682b283ef150c0fb961491c7150c46cc2370fcb016c230479fa6c20702398c48b0b3d158e2b195788bd30c6c70f8523a6921f921d3c3a7004a101a23fd44d11910a6e1e6839081c31baca4640cb83820aaa025c8e1019603842af92c700962292070d40501971544a4a96550e464c349b082791c7217a4a06804f0a3a147c290838b0706032c16283d901c2148c133829b08fd148e00f8251263a04f40968c0d1dc61cc2070c02704aa17aa065c04f292a4a8c07085232a2203dc06542c58e460bc494982c48bd306ac391936104f238e42e19655292a006c9ad8ab70ed60a7404c447f8e4a11fa2e1c7350f3d) (ReplayFast.packedGroup 6 0x1e54979454f80fe39e413b8d9f06163acc1c78389070a18b49858ced1c7e396c134809f0a9e016c3028df080ff34d413b8d9f06163acc275803d075e38fc9678383071233b472d8eb1046e565c03f88230f9e02ac6f9455d89da139c1f583e707ba01a45ce427786163acc2ae8277140e39e469a83af107d0c2e69a830b1b3e0eec41fd3611c7d0c2e1858e3f077634d23fdc4ed09d60572185cd3506160e24758430b84e20c2c2768df30f8a1ddc97683831cb50c2e6768d3507160eec71f42fb8e7a0c2c17d448787be01a21e5c83110aa0f2c3968486851f35cc14783428fc30eec8524633832e390431946b9975a22dc5cb465da8865dd229bc015003e253a1bbc8c92cba36f2123c537039e0ddc9b082470e6a1dc41ed85051e7a065418d811902364ceca0189e126f214849f28984848f14dc9b083db06ee073c79e81352a6e0ddc00d83e7039e381c1238119023633221bbc377010e009c35c865c8fa70724b844537839e226400d83e7292a27dc65081cf04f2046408d853703120e9c155465d87ce24121d3c02703a609441d3453782364d0c650801b07ce52544fb82790b3e073c32e92910326021c9b188b1258e0e0c29b851f050e21ba3e4c13d0276030a0ffd7bf03fd0e9e2f581b6845f0e9c117469f825e245c99145dd87b60e141c38b108817006c155840b0b4a0f9c5e485dd179a006c51b81cb0eb2130c280886b101a102c3b78bb712721b5c34f8b0b10ba2ed22eec3e71792102c3b7801b146e06041ee8bc301722edc3b385dd16f201a44c58305116e1f842558aa9262a2f1a2eec01b293628da205cbb7120a102c1f38bc888171f244828bcb12d222dca568bcd098a12ac236876b15522f1c5e2840b275e177498a47c9976e2f2c18a8b0a8f8706f437686208f571d5c45747a980de15c2112c2250c4e1e6e112876b03c5160e2088688884f535c2c18798822f109c08b96d12081109e08b8c9f2082109c82e43e59ab600dcae2422f9ba626e44394227845e089c11a9128874f0f941d3879b077608be876822f20f91e6e7c7822f1ef50f9642b83bb07c90e9e11382351f3a0eec89440e981d20e9a3a1c0e90e851e66074887e8f2303a4502440781d2101a12dc0e904b5092e074824a8f1f03a44f6478d81d226423c0c0e90f851dd60748902891f03a4247456f81d215ba26fc0e909bd1d46074898c8e9f03a47a2456581d21592123c0e9048d1c5e0748f588deb03a454646d981d23872366c0e9109912ee07484ba85e303a417846cb81d238ba072c0e901c91a160748fd48cfb03a458641e981d207a20d4c0e90351119e07484668ca303a487e464781d2280231fc0e9199518be0748ca68c4703a47e3462181d2414a306c0e90de916e60748ff28b5303a4311453781d214da2bdc0e919f915de0748d228ae303a4684454b81d23222288c0e91a3514360748b5280df03a4037405d81d20172279c0e911e513c6074860c896b03a4460445181d222a221fc0e90f1910f60748750883b03a43a7441181d219421fec0e90db10f5e074883e873703a433e40fd81d203f21b4c0e909e501960748064868b03a4278434381d20ff2194c0e907350ad607482b481e703a407941bd81d206f20dbc0e9036d0c9e147857a859703a466641b581d23c5434e81b516a50a5e26381c72a024c9ca1d41df887e077a133c0e91322099a130c01725a106fe0df83190d3e03ec84c41bfa7b606fc32a82610d150a0602392b884c3154c18c869f00361fec15641bf8d3e0c6400d89cd055904560e485f5017218bc46440fb803643e2060c115018203ec14582a281f7050c0748115018203dc06e8281096a1b3413083d7037e04f407d40c181d21b341fe8b0d0dde03020dfc2ed05d658a4a1c40c181d203dc06e8621161a3584060411581d203dc06e814306360bb408a81bf04c20a5c2d797992bde0ca419381bd036e0f5c2b8429781d2189c5a48646837f03dc06e81430636045400d86370b5e2bdc155411581d20bb40df899127da0a2408a86372f310a06074862713c50986074824f05162c3212fc0e9039e1142121c437087241020ecc53b2892076210ac0e90429080635592c083ff03a484886868377438c95c419783fe40c40cb83892079065e100900b140640fc2c28243032e3dc466387cd0f26080480582431db200dc2c2819703fe06ec818424383fe0e2c818420193fe07fe50189af207d078e0748e0283bf10f482041bba5e60e0c81941ad98b6173c62b41a5a39e0eec8fe4179897224420bbc56b03fd045607482970685043e3008fe081d303a41c4838b037606b43e4814b280a0b2a074c25f04c203a4886841d1bbd03a60748e13021e03a4180841119c2097c6fa8d051b6a078c2b5803f1c120da435b83af077221f482b88171b1e35f41b086350b6a10dc78b8d9c821f097c13b910c81d7006c50d40e9868a006cab840d38e1e1c5427740bb8eca596a057c6552f9d003e007936123a9003ea198f39280650ccab6800f0d9608943658176801f003c9b094031b35003e0079403286655b405d80af241502ee9fc801901ba05e4a0194332ada034c9fc801726c2152c4b991f51b2e077c94640afa7f2006406e8557253e09cc07496070d0a006cb5b937b0c7e06cc50d400f82f2034c9fc8015253e155c05d800f1f5e045480286cb0f01)))) (q (q (ReplayFast.packedGroup 6 0xd7c00284ed09d2139c64183d50776074424584d518f206ecbb68d5e837700140dd807e83a313b427384e91906059c040800504d607442ae83ee87ab139c2768081008e00141d78d5118f20eb621c8e608103011c00280810ef909de1ef83dd13ed09be1dd8e728467011c00283af0772399a077c047000a01fc1d783bb077239cc0498e6681030204135807f0b6a08cc2ac80ef0ca64e2cab78495004e1c4437a94f081df01fc04080ef07ba121c30f42338ab21c4c31885e28267009c2bd40ef8b6a15641ea89a4810302041ed808100fe3754023800509d213ac27380ef193a321c1dd839f07ba3c5c11940ef81020f3403f8dd51c690206099807f1baa03bc71a808081df01fc0238005070a0eec0778719037716d42ae977081df0014023803f1d0e376474a8eab01de107ca0f84708103001427684e909d631fc4f384d3010104ce023800500fe13ac27381eb0fae1954af981331baa566427e801703760f341ed8e1f190e0eec119ce87083e3a520ddccb3074a1f44a1a413380fe1f5caf981bb002e08cc099917304d7011c00283bb07723a82119c4e909d6139caa38233079a0f6c13541bb8caa06ea135ce1f193908ce27684e909d64b2c63f415d815229c2049c71913ed020627684eb07d20f6c56980a914bd011e6fb8047010201fc95e8017008e20a2040c389070601fc2af957926c23adc0408caf1a9a357413b8d38810301fc95e8019002a4d841c483830abe55e404980811bfa382c3fd88230f2a016c03f974f024623d42ca843504d608dc6d68e9b1bd21d0c741408180fe4af400c801526c20e241c184e71b2a35e46c5812312ce1fec02d84351b0a208c6c8906b1ace1e5424c848d1952020411885711ac9024e03f855f2af2330a023cdf7280a01fa002c07f04de33c400294051a19001669080051a4a10c427584e71382213c40a8f5f19ee09bc678940700fd00160238d13004e348427484eb046634a42a0815d1096213c412883b102a024c68e841f06c20014201409384de33c403f8c0f0ca655bc22d8dcd091a34641d680931a5e33ec2ac87190dea18c4aa9415d80fe09bc6788d2109d6139c2398477083e1ab468e86531b9a17240ae8d188467011c1c28d12808f08cc655804710961ddcacb838f1a51011e1378cf1046632ac0a28d010282011c690836700fe009c27584e708e611dc20f86ad0d6e34746948c0f0ca603e4080855329e20f5c6e685c904b602542b942339a4209bc678807f09d6139c01c87fb1046207c3ca884f25e611cc20f94071a3a33dc11982371a02245469440ef8c9a03bc20444718a820d82137c07f04de3434abd838926c20e0c65592851a5233dc6898277846e1812137c26f08723482137c2771a1a09bc65583871a260e3c694830b86165002219c0d50a0a06f2137c2771a1a13ac273826f1a263484239884f102a22ac1c28d2884ef01fcabd83831956344c137c1231a4101fe03f8d0682bb0eb4697412389da13ac273805b02460db203fca0304de09a40ae84331c7600fc13b8e551d2a280c03f84370c5a4ac47558811071e1ddc42e4433940601fc1c18389071639547558e9519ce1abca5c93611b310576137826900fe13ac273883f07060e241c5843302ba153c42686af08e2212c3bb9597076a0ef443f484d89da13ac7288ce300b60db441187cf076a0ef4439454f89da13ac426881f1132153c728489989d6139c357959708e25d74723484d89d6139c3bf884f2ea611c43578e8282bb10840ae8e4719aa3a0c9b086af29723612219ce4b1d263364acb88230f9e21349b08d8a82bb10cc0ae8cdf12660ed4668415d88660ed427684eb10e61f143bb815d10ff390c4998e4c90e721cc74d884d26c23642439c93326c239b44268d7e907f0eec6fb426f907e280c03f826f1d2a38ec1c18389071639547558ce72b2e14fc357877710f2394c11b93531b3109be41f807f09da13ac13788731bee0e241c58e511d26338c02d836d103e1dfc42783b51cda21fc44c8421086650347418f5b1d3522661c497531d0624cc1de8e9a90ff3a4c27584e72ed611ca439c383070a38da137c83f00fe21cc43f838304de10ec21084331a9238a47188899076a389244cc3cd1d1e41246e6426f90fe0e0c03f883f10e61abc27684e909d6139c238884b10760ed4ba98e251c520f34acd8dbb077a09bc718848b173521fe03f883f10e61abc27584e710fe388444c8471109620ec1da97531c86391c49983bd1c99226603f84210866391c7268933076a390a43fc8730d5e13ac2739597103e213c23b48739c5a0e0c1c58e4b19b2565c41187cf26a6362c426c2711be520fe501807f007e2134316883e909b01fc501884d04ee00fc501807f256220443bb83bb1d5639541c7885d8ff6339a13bca03070a217413b83bb1d552176501807f109b10dc41f427780fe00fc5018277107f0eec74a455d89da139c1f5855d07ba0f9c0558a608efb0ebc700462d886e09da2a7c36d00b6338a203c3e913f109de27584e704ed0c2e973959684ef27cc958426b84d632d411c8d9484d708d41198ce281c75d24076877c80ff0c2c759807f19da038c4fc407f8a9e3ac403f8e7904ee367c1858eb3046e18b472d959b0706370469a8e971c7e09ac23a83b91d16101c752462d8a9e3ac413b8d9f046e00dc302d5971046) (ReplayFast.packedGroup 6 0xfac0ba8741168a1d6c515947b161d177e5a2842d160617f45a783eb145605d43a085df0b422dbc14e8b0f276e1e744189411063e2daa2fec5a107c22dba216cb4516b6132c1f585fd16ee28ac2d08b6f085a0f845a7442d814e16845b78931085a336c5b58393166e1344a2a45fd87d628ac0e494611016029c26793168bc72574a8081a1127a21822e4d4292a6916a60b6936284cb0a2c13286eb0379130e26196708b432d14a4b84bd16b5166e5bb8a8b00362dcc5a28bf9145516561c780c28afb1d7483f4095aa220fac04a8d6e8af71a749c0876f11ae07bc3408779037915ce1c4838b0ae31b542b7d405029d15767608eeb04e23ce22a7c5cf0f5514568139191087240ba107c541041d10061a694510801143e0e281c9141914162cd85a089fb093c13c44f3994a4024825843b245d002e313800a807f00fc6fd8eed00663e0a01dceb70afa0e2c7b98f8300764032276c6010bfa17fc772966689d706f49b586470da5101e31a840707dd13a6274892321e513a66f182691b1a573406144e797260fac51744df8dc253da26ac15929ed12d63e885c101c9027e1c595cd174e18d404f87488943480c85882711f9512665f986d512bd110637f8441180d0e3636a838d029d123e31a822e8593065cb4782d305924232039c74500e60f62246c049009a053a243c6ab2779034e0698db686db1c341b6448183da2eac87d8f208217042ca0f8f5e841f083ca6e847088ef04b4a79416d810e02240b64443815202ac00e4435893a23e4564441d8e6a1cf43a2951d083905ee8a8817b1f5110ce42093e887ab18d41ea443187b610ca216c1c901721ca4a3c4409808a20ca201c04300825612200c7610eb6328a02fc43b00bd011e023881a87bf45745b884c916ad0f5647083831306101c00d8b0886ff287c33c837e86770cf419c833b18390eb6156825305550dfe5158a5b0612292a1b6c71303790d7614382a2869f1b04317800a807f00fc01c80451d7103bea6b80ef06b90d16387871503790ca618c87e7071e3ed2185c46d2a650bb612782ac85872c547318b1c84ef069c486426f80d209e2092c6af00820b644fa95af0f96145443a812484d759844a342678b8636ba131c6290379092e809844321d108ce74290e683d700dc76d419191de13142678a7480c70f44031416183ae275a098c8eb2bb9033e3b4807527a5032e1d983bd1ea9025632a8095057e0b0c098816100420094af981cf13ae064438a870f039e05342478291055617fc067409582ca4f5c119855f0caa07ac46f80f70496073c240809505120da4065424b91be1f5c37793d70caa050c17682ef09ea0a247a18715037a18a4155423380ea543a10dd2af2a6503be32785590d1201d634080750e1a009c07785d7118612d2077c01b0ed201d4386821b01de009c34282ac843701d433f8681026a006c03482a683c7009c3bc418ba57a00646b3418180ba3c6a09ac27b03021e5a03ac09d00ea2554a0380270cfe1a043b481350316006c08d81e30e1e06f43cb8abe83c7073c01387690e42092c4f081930dd635643d082a2831704d403a80270d021cf43a288c329ae062c0c481190236096c83287c905e104d603a80270d0209e40e78119023604d446194d704b2062412d413580ea154433f8681023d01d60f181cf00361b0c013867f0d021da409a807505561de41a281bd04ce1c3c13c933b032901d609a81e300361b0c3b480270cfe1a04a4a8797053a06f4194870f032a4a440a281df043601d41bf83ee83c7073c36180270cfe1a043b4821705461de41a281bd06521c3c0ca95230f42077e09e8746800b00145ea41d1800a55720ddc0050f4d0576002886c8247073c3c6826281df0ad40f14081894202040df8b8915ea0c0c578409380de088a040caef16fa128418481bf16f501fe6a18cb11396077c83140478ade2482005c553082214e2002c047010208cc0ae807f000a355c2169749061620f4749881d0ff60e3c66c400580fe08cc0ae8005008e00fc27684e909d6107c04984030802002c28788f106d9024e023823302ba01fc20f8005007e13b4275883d0efe207440a92f106d501fe119815d00fe03bc0dd80930a0e074404080471aa639f421c8123061633541c78e82846703bc0dd80930a0e1414040804706be0f3406a84f30bb9074624580f109bd057602380ef0126001403f83e707d205741dd8e54837703bc049807f07ce0fa4135815d80d2187a077c233008e00141d78047000a09bc04980ef09a21e2a077c093008e001403f84e909d603bc1d783bb1ce6156438c8c8507aa32ec34e86cc81df001402383af0102011c1d68d50812713a427381bb01262b9c2768c83000a0f7c0ae40e386e638d2049c1bb000a09dc00280e30152011c1dd81d101020d7c03f84e70036024c0778d5f09165db453240e3837613b42738ad501c60f7c50940e3800a011c27381bb077613b456a88ff09d62b8c0e88081007e0d7c1a7807f01a2028c20480ef01260dcc2458d5f1d0e3954bb680e30616016c755838f19cd10260dd84e709da0f7456a41d1837600140e8827787d60f7427684e715aa02a453041d183a209a403f82330c3e09aa0e8c01b037600142738d7500d209aa0ddc081032a06ec03f81d10e3209da1eac7190b5107460238005077638620ddc081008e)) (q (ReplayFast.packedGroup 6 0xcde68a8aeb08d22b92197c3e3164d0bee2ca80c3037e440404382fb004e4dac82686d70daa104414c94af0366358c3468337065e5efc36a94af26d6030ca0983e70bae38f45d396af03d10cbe0df88c30ab25abc5d388dc85f750943ba426d929609c413640fd836e03f44c942f18daa0fa2168c5491dd10b1607b802b02390806100801518650b0e0eb89b08583133c38142a9ab3a3ca214ac0270b510a4e2e194e484cb070c12dc0a90a9d096618a858d111e0d2c39788a284ab095412c9495094e09945ab84ab04b62d52132c25504b2525425384bd09622d9c12dc167182d096612a824707bd095612a84251502133c5ae425596260964265825516ad09665898a8704ab129c9d04161a6c62e8c0b041ffa6e622e4a2d41e995fe129c57a8081116d077e3c394e30505074e3ac89e92a1906d6015892e8313091c0c48be6833700ac45e41939b62365a0c4c24718aa00ac9ad8167039e49749fb819726ca0e2c811906b2c0e559c8698e9082cb21243d184550346066a0a8cdc702a1058e14695b682a33b3439d8f688277474c882861f1e5504c686d82371ead046e01385368233068c3e940fb80564d6a077c8b7094e031e0158194817f0b440cb409989ea1c5a04ac02b12a901a60cb8f6b22a5012e452802b812a073c013804b005602640348287018d01a600d80bf00d203bc13c40c78bfe2aea04cc0bf003601a404c80bf005603bc00d8928813305140158119023602643c1851d281a160204cc01b017e01a409e80ef012a073c0db827902c60a54143821f0c760262015c0ef017e00ac037c01b04dd00ae05f81190236091c0e7801b004e01bc1d381b111ca0a74043802b07dd01be0e7804b00de0254ae080c7028a17f41c188b0818f073c0258193023625444f0406f8b6e21ba025c01b017e01a40c4811901de02fc08d81cf004e09e41d3804b00de14443df812d0f19012e00d80ef017e04640e78189023609e41d382ab012a091c013804b0bf609642df87bf06d2017406380fb0a9652c207dc52f2bde09e42df801b0556147c29395c1094e4ec407d81312ae243d2098c1310bd206ba098c02712ca04c4a9440fb8602006c7d982c32ae2263a063c0270232046c0c481cf01de02fc13c804b04b217ac0db80c7074e0b02025c01b01de02fc08c81cf0312046c13c83a70556129c04a8247254610fc10a89d70a1a0704025813b163603ec3c28ff082771a1cbe786992e5103ee58d88970b4a1b52077c11b280e500c9b08119039e006c01380ef0daa051407d81b303a6031c155876f0d9e06041c840fba806501c07786d5027a051408d92c10a3e57649b0821505e2058c0b38085072103be08d80950232073c01380ef027603ec043825e81f7051423e81d303ce01b40a295d926c206cc12d8097252d03be05f8273012a11f408c811b004e03bc0e980fb027a0c6c48d81de81f702fc139811b25821474a019361039e009c0a8932302564c6c45d40efa6c2006c15581c102364b0428f851d2bb2025423e940326c204640e7831b072203bc0b18167281e365a077c13d004e1b6410a80c700ba15e204ac0bf048e006c0b280fb01de08540da95d925220aac1398095277613620dac01b004e046408d816501de085406380fb017e0aac31a81b5052609e20dac09d003603ec15580bf0c6a0254077831b0232046c0b2813d028a536c1348247039e14240f480270a0a0d24343898f1b4206d20f4cfed03d236ca0dad0e91eca49ec473912681df03ec077412380360fba07dc0bf02ca046408d81cf03a65a8445a89d70de62cb2077c0bf02ca046408d81cf01de4b04139832f0a3a0aa420e86d9260903be05f801b055618d413c80bf02ca046408d81cf04aa096a05fc11902361f2405f80ef10d102fe3e481cf0232046c05f81b701df074c15140bf831203bc05f824701f602047de919281f7059c0c480ef017e1d243e494090232046c12396af024614bcbdf892b0cde1282077c0bf0e921f24a0481190236073c00d802705460ab40e987470c0202543b581b705e2007c72f87231c7a03bc03a879b05f609944e296af00ce2ea446e40bf8e921f2408c811b039e006c01382a3055a074c0ef84f501f602fc4e28123121e147ca068d9681f7046408d82a303a61d243e480fb00ea0b1207dc7c9039e046408d82a303a613d40df94f5042a059c178801b055a180413d87492812091c0ff80fb21165abc7de92031f9625348588895226d03ee3e481cf0232046c15181d309ea006c1568601220206d410a816705e209ec0a29409048e271409180fb0a3e43d4579940d07be2dfa1aec3912c020e9213ac1cd0396296a015c1190236009c063802b04bd06960d28fc88217107c08540df84ea0d72031c0df00c518b611a9092881f1a8420741eb808a07aa2abc557277903862ed80e08b3706cc2cd41a98cae06a2313cf9b0d95187e02c872a8c0b041c4b045ff828a27622fed29d136d07960f287808b4312e44444227844e215a0f3c12d03cd142635185088b37069c3a74443899e39921f5c2352b760902056c443146a02b450b43e987d6166c5a285a116de525454581c507d62dcc3b2834d10160fa4515870309962d6a1f4c5a107d22dba2cdc5a116de091c2cd45df8b9e1324216cfdf2db50fae2d08b6f07d6091c54543eb885a2c0c14e85df16ee) (q (ReplayFast.packedGroup 6 0xc04287875b0696202c07a8ab50e06290207ac50f063902ee123801b157230645228bed1cca02ea029c01b01d210b450e8b15048e29e45fc805316450396501801b004e013c0158145028604f4a06841b023a4cfc1c1851f004a03d407283db06ba41b402984e081cb0fbc0728bb2886719641fe442d888a2c72210c389201e157c2b986290e7e0e249b0940d2af64af40cd9365002e10844fe84e309c212941ed860c8843006c0f78217271204d4b35826e84a3009400b89a904a20ab220fc41f0842413c21d923e8843108c2109040883f4144922842f2475092e79290ba8487090c12590bc880719b49b4402395da008a1cac3a10746147c3de43798d620fa21b4c5cf18ed0d3e8758f8d077642fa19bc26913121a0a192cf91046e400a191c0e90b9e369c45b8b4686430de46aa431d8b9e10b2183c39506d10bee02782c480031134211936d1096214c3bb87af00020dc217cc54903f10b7e17595608487090c806843b21890a2e86a90eb076a3e32126ca030d4d092618e824c844b093c69d420d8b8226aa105d3871db9002e0058927280e50cc0a741f1a212441420f9106801707c4112800b03e3006c01389270b3a1694363838f174607c41a78647060e082c14c843307dd082e00d85a5055507c6493859d0b4a1b1c36081f1003606fa0f8c01b054e0bec14584ea837f0aac145826e831f0cdc4dd41838ebe1aec9e085008017009c2a98db719a6002c2d341778392071450a415f8806403206bc02711a20ad2067d3490271000e60080031882033c646815f0dce03bc62a8a650392514440187f9064653e40bb40cf8306033c06b418398aa29940018c41192e0be4402887710061fe440587a301ae07240778c01039e00ac0c18c2f09be05540c784a72d29060e9ed812d06320abc23e953d00ee553206bc0ef14ca000c6208adb0152300462a945310061fe440587b702b229940e48183094e07c464b80d7185e1354105872d0b8a5b6a06bd45310061fe4600880b0f6e05640e4817d02121e8c4ee89df037e4f6c13482af06460c8437280d684171da419284d483e30564a9f84df02ef0abc0bb40d78eca556ca3d80d7016602d4124800729c105de9ed8c2e800703bc532809d15b631540e4945110161e8c7948a65004e03bc001840b03e202e463c8489190e31540e4809d15b63004a2888070fe61fc40bb8c2f06060ba410282ec83e33154077809d15b61d94054947882ef01dc60089dd13be1ab44c593db0632325c157814f16ae041c18782db23220b7c0f8823708f219a4af18cad1095000e04e8adb063a31543b28a6503921ab42fb80b7126a3004a3b94510a5a202c401853d0f464cac001880f02ee1e1a001c1c90a5a14f405b85f70eca0c0ca5295411d4e16ac118820d0416000c2c944a189c25d0a077c01b14ce03bc56e81c318ae300c074830f068e202c3db84ab193212ec0eb84a0897703bc56e8c93098a315c64980e90a56300a255c01b01d2315c2558a6701de2b740e18c03061e12c67328346895703bc2678adc894303bc56e801b14ce4e844d884a72e76323a077c247192603bc62b4489825e4df2077c44901dd11f6015938c88930c0404a40d181a20f2600d8a5081a318e41e486390b0a31542248c5701a20ab42a8944715850f2662b858507b631142fa80b908fa525456180a9038603643ce8831079202441c98c53198a26c223ec0b918ae17d462d81ad0eae185495f867b18a62234561972f106e1ccca2f444998aa315c0d68ba528551096393872d0c39107613c82a6883700ac4e8400b8c6e002a176c2ed1d7d0f8e015873887bf00acbbb43ab916e2a1a049c28d13ae024a0c6c1b3296d04160948104830b512418c90b881d306345ba8b43030a2da40748a89048e2db45ac809506022c7c33995e0831b2d0c0c28b69003628a40748a89048e2db40e58b59055a0aac2a89507166a06341f4876900ea1ee46a7830125122d8a0c6c0e9151200ac5ac824716da06145b484a908de0eac1808954830b03a45448167839e00ac0b3818c81d303a45b1818507d21a445ac846b003628a40e18b1f0ce22d0c1888dc8830b2d640748b63030a2db4234841c830b06145a1832916560c0c58f4185ae862c7c5a18b59021a129c00d8a2907b62d342d080a916d20614268932516ea201477040e996b20f8c0eb8b4301d22dd426683df1e2a1a741f8869f06023b8458f88071016043433988430f6e175422483bb03090f7e5a183e907be0c4458f43df8836006c5148b4301d22dd45ac84cd1dc2202c3db83de88372d640868b1e81d30f8c0eb8b59003628a44d88b69015203a41ed8b4d0172168421c882a81d3006c51483e303ae02a44d88b6927421db45ac841b1e2a1a744b280e91fd62c7c1ca810d169a3ddcb4084ba88370f8c0eb89b116d2056c00d8a2901524e842538b4307d22c7c3b0831117d50f8e00d8a2903862d645b684c107c62dd420d8b59083b13049d18b4288372db40978b59003628a4013846f07d24df446b87690d3a25945a68b43037a0d9c05c87670bde3ad21f1cb1f16da1d645ac84c1025e006c51481c307c60fa44b2836726fa2d3405c8eb52a021cb4430887708350f8e5ac810d0982006c51481c30d2a218499283df815206121d3c4c70bc50da60ad80a92aae370c3d8872710aa12221a4c02b2ee9) (ReplayFast.packedGroup 6 0x104501822523aa42d402283611022204c3ed87770fd620ec3bd812500c2477c2b4810b089a45541b884050caa0b7c75180090a2e0e6413d8249227504960b6838b1406475485a8225221e5bd4bc484750c1e09a410b406194064cc4438818722a901060cb8053071605b404580ed21a6010435b8061214e15040218361102a213c9b68387215101862a1823516c101060459197213a065c029838b21a6462c7af88190f9e20443bb80412f3a03b400d84e912463ec483c912f059a01841c3918d089a0dac1e384068117280c8fa405381163cac02983d51e71014e7608053077a3cd2029c08b1e564d847608eeb007a17142ae808b1e560b440b68125280a157c95e81970032014c16982cd1e423c4432a8e4f2a1e43d477f86ad2039014e0458f2b024a4af400b83831e5a014c1ed8ec11dd600f42e282d102da087cb1586ad05660e941d1831f19a5014e775808b1e5607dc3078f331d820b440b6801b07de0e0c1e38f2d0ad2049402992e3076a1f14797877712660dac2268f3080a7022c7959405032e157c01382d3059a3c8478880532a1d04960458f2b07063cb47758f331d820b440b6801b1e7607e409282cf04b507de2e2826f0aba3bac0458f2b05a205b429e8ec11e660ed4797838312663cb4798856900223ceca0292bd032e005400b83eb03ee108c79090f501de2fc431d83dd0c4509be045826e858b0134162408b81163b02092ceeb05a205b416c821f02490b4676083891e56022e501808a85670ed479742ab84e618aa137d3611e55087e5018eeb21ea006c13782ab21ea3bac5d48a0304de087c15186290c7606f45018f391d8209e41da8f2f15c23e82137cf3904f60a1c78488951d8107e6138803d0a9207e43e3877b0ad23ccc79d86af12fe163c77f860f04de0a1c155426f83da1714784841d04f6225212dc19705f63c42125c30f06220fa2112c5430a7a42d20ffc44326e507be0e297b303fe0ed496b41e5864a3b420aec6450c9205720eac5d32b01061e17082b281a7034c1ea90b481a70e2c775838902da3e0400d81870faa1f7c069860f055609ec974821321060a1c8394187830e0e2c1c4838321523e040b690af1dd62084bc190ad12660ed485540d387160e240b68f81070642a40c385690a7a1f7c43e8d690b1e43d43568465257a0054069931d04f60a1c9749082830f3e041de90b082db280c9038fcd1dce0e2c7e68a03240e075404683bd240250349b0851d0a3e36c40c39195140605b487a806b042907565019207011a07540cb838b1e6e3f341c191dd126647cc28c91fa83ab3f345019207077a48020c3c1ef23a607540f791d303ca0c0490386351f9a061c1d791e90b6a3c5c5058498830f48040c381ef87160794180814e83cb079418081ef044a2ea40b642259f9a07bc90383651dcd07be0f2830111c2030a0f2ca03240e0e2c8e981d587763f320dfc289049e19420c3d1d307723f320b9cbf305e105b67e690b3240e437c2a483bb23a60e2c1c18f370fca4772094c2790545045ea5881e481eb02a459040f38d22072c05484c51e52036411c80b10342068c68f83d902fe11541c980ed085e0b5c1e040e5886e11e2057c0012e8602bc0278123005610ca06ec21501e605ca057c21726c2280c05780012e861ab41c18389071603747d1930f07c609a449085b31ce903762b986c90abe0e241c1821726c2000400d890501ba1a2c0df841081bb1b24501802703de04d4213828704dd02be17d82af00025d0c00d802701ea4b34057838d0602280c59687170c4a4bf42948521013a3c5408b871b01de000c1529497093a4d2cafc8d3f184502be96690448003000417d80f501ca15cc00083890632009c0578b2d208a14bc29081ef1126138a057c12901ca02ec0d381d701ba138a029c053117e02ba094c0bb0ae6000417d838926c20c645018301094e0af415f95910e2e008429481ef028e075c73890f5085a0c8c8bd40e58ae6000417d8319039e027407a871681bb006c4828b85055902ee06e812907160d2406e8019017503763b780010ae60c646b540bb87161dbc2b9800105f60c6497e8389257a4b1c367936507ba0f9c28f80dd2ae62eca000c0bb004e15cc21080530002280c2e18788817710842b9802700a6000405d802b2b8d02ee2108573004e014c000838b26ca0f9c9ad84e280a71b0c364855f068a1044bdf97af0a7100061c58a030002073c0eb832c800315cc1c48fa301ca4d845018301094e248402990f50ae60c641c48fa301ca052c42085670a3a04ac21085b90ed21d4c10e801b0d5a280c9b0816d070602ec1f783c71242129c1808e9900a624cc01d818704963af412d833703aa3b5477a8eef00023bca0eac22503a9096e8208f651eba00047a5422583f21f143bb81dd123e19dcac1841f09b24b1c1a8836b044a0d8c3e08cad089e0cec2e386dd0009092e7b08edf1dee244c7b68f1d20c214ca0c3c3c71266061c11b89131136016c1b788230f9e07e40f0c54d05a1061e253824b213502ee2b9831907123e8c072936507064d8450186ad0ee202ec3d48b991d3a061c01d81e11fb505b62b983891f460394210936102da248405d416d80362adc07ac38b28d902ee253857314060e247d180e516ca091c180801b004e02ec07a8aad17d228e40e1825b17b20ccc0b6936481eb))))) (q (q (q (ReplayFast.packedGroup 6 0xf741f38017281a4d8431a811f00ba027c03a87690d5a1c84a6b845f03d61bbc376936b075212ec2b38399041639741458d2b139d05a602e81358c6a08b208fca0300ba5adcabd800b0176152c0a2811e81c31ba4070411f9406017404f8363072e03862e883b68177280c02e867f0d02535c08f405d8cfe1a043b487190e1e01740f180d70e1606f42a5869b01760e2c1f383dd2726559c5d38d970fa25abc03781e880bb19fc340805d026a241202ec1690ed21c3c070854b037a1a7434d82b50246141c00080f700b905a6070870f0a961a043b481bd06ba1a7433f807507b6136c1cf816901ee233a0b4d38b029d0386340870f0ed206f41ae869d0a961c2c33f8075070e038409184db0c060e7c9c581a9204a0f62070c4d1194224141d680e101e2427a0a6c4f9021503de0d381b10366053421f9362813f0c1c1568681013e1da415881bd14061a6c15a854b0e1605ec33f8075060a03dc25382c7059243cc0b48b8a81ef1a741829197232205b425386ad020e03dc9c5933f000245248c7918b120e463478d83dd01de000c30988b705ce2b0c1dd84ea860f027c50184aa858f123496042ad813e280c3b487210ed201d404f817b05620b1c26884a71406152c38580011b2e0e4c2cf83411b0e0c0c60f82ad185a2af4610947128dd0b1e04f8769056206f434e870b00ea0f245618c2318a2070c19e81272e861344629815b07b60f9c62280ef017217d4a7542b19406027c3b496e30cfe1a0409a81e301de102c15882c7000624fc17342c794065d0c00084d12cf2365a158c67f0d02078c077833700ea0b1c5618ad1085e07243b2834d2f62202c41b83b5287d0486090850082f72f84196809f0ed205ec5018c012dc64eb20bdc17b17fe1344ba1417b97c20cb403a8ab108f605ec1f0844b060e2fba0bdc0751562056c23d8be1065a03bca29880b0f6e555c03a844a813f1c3c04f817b2e8630020bdc09f17c201d455886ed17fe0cb425793ac813f01d404f817b0ffe1bb415883c918aa37e43818ac2856301d404f87f9100605ec0fc951313420d1a0bdc70f2e85027e37686ef0db601d4158817b013d0ac661c8c5305624c0c4d98c2285631354a7c8ad882f71bbc18c959106021c3cba186ed00ea198c25c8c2f180232346208adb056205ec49244b986021bb403a9163116d027e39e8769013d034e06996cc83df12e40f740f5838603d223ac5a508e91426501857480c7025c03145058c6a38f2007ca03001d139e31a8f7c893b18d44ce44838e1a246222ac455042d03de07b89d48577280c15d43e5846e0f9221ac38f00950bc6015865c84c718ec13141918c1e0bc40c884e686e30e4c241421b843614c20fcc371093a07e421a44f987e607da016c02d2a6513d66858ec324fe1acc93944eba5f2068486c44e981f2423a05dc0bb0381137e06990a689b3081475f433b8d3a0cea25dc3dd03c61f0c7d687fc89571da43904499ac4a0e2c6aa42bf857a211415f442784f2085a0c8c191116d01767eb805d072107e60e481f888130fa412a8b07093a52b428d8b3c83d75adc213415f881207ac0af42ab811a49e200dc01b0555009e01388c484a3006c1284177803605da001c01b00050bb600d82ec883b006c20e4275803609d207ec02701f911f600d850e88eb009c2bd40ad803602b221ac01b0869119e00d9634875b006c1d64427804e109a232c01b12c5097e013825e821f006c087445f804e1e62173c01b05cd115600d84f8888b009c28944438036340a0c8c01b032110ee00d86068867006c55b442f8036185a211c01b14e5108600d8f02883f006c6ba4407803636221bfc01b06fd10160138b4a8803009c23343ef80361bea1f5c027218504de013813687ab009c6ee43af804e1bda1c6c027126d0dc600d88f886db009c68b436b804e23a21b2c0272eb50d8e01388d686bb009c4614351804e22fa1a5c0270b310cee0139648866f009c44f4333804e1c22196c01b14750c9e00d8a44864b006c51c4323803628fa017c027005d0c5e00d8a088623006c51042f1803628ca170c01b145d0b7e00d8a4c85af006c51142d18036293a163c01b14210ace00d8a24855b006c52442a7803629a213fc01b14c509be00d8a5884b7006c52042498036289a120c01b146108d600d8a0c843f006c51642118036291a107c01b141d07e600d8a1283ef006c52941c58036295a0c3c01b14b5049600d8a5c8217006c52a40ed80a605b411b80d281bf0714200409f80161b5a045d67f177901861d883bd1d3d01060548a7a801305b4029838b032e00240208061213a42d483d90a70086083c83981970716429c021854106c220443ed86350036009c06f810b210609ec04582191e3242ac44582690559022e085828d064e019c31a801b0446427c2bf836d0bc901860cb804102da0e2c2a18061013e462c35b823505a609043e587c70fee1dec18b8e5305c247244389105058e022c8a5409f832e05b43168439013e03b435a91488217006c3ee40ed81be3bea04fc09f19ba0b24045c92308bd01868ea862d232d01060b6838b0036280c11291d5216a011421c83611022206440992b70f9e1dec020910f2dea15acbc4827f19ba183c13482cd054e455413d821125f9010650190b5071647544cf86b522a900260cb816d00a60e2c869808b01da) (ReplayFast.packedGroup 6 0x2ec9b0848b208618e498d401783de02ec1ca9361002e007c9fc92c10a3a4c6c1c89043092a116c13140bba892147c1d28fd9017507be0fe83a124260e8c3cf85630f1e02541f3838f04160f9c1c7809509b61ff42828cd309ea01fc6488c9b18b207bc56f41fda6c2070431d85632ace02541f3863511fa07f2105c10503fb138c09a41fb841618d4b57826903fa07ec28f801707ba0e92105c3dd0fa107ae18888b70491078e26282a883531ed418a8b1c832318d46cb40db816a036a0c7c523259505f6029823702d905ee75c83b51de1047e253806107620ecc8d8410183122b2207cc01d07ce07e435c819103a612c45c84099835e063c2d8827e8087248440d804305de02649a496870df2098c06340999242206c0218a03259603e404c802707ce13c421340f99036010c15c92cb028e280c04c83e7042e2414073c1bf04f1010e40d89eb14064bf418d90430d5a065c1c586330132054c12b84f700860d84afa8478818f085c78689048133248440d80c70132031c319881b06323ab402e8a0309c6065c490800102a6095c0ba809d12e2039c15e409980ba129c07c939912b20c640e7809881f3129c15283190c49031e31989eb0dfa280c07c80c7116e433a063c4a70e46031c48540f98c66321c64a89eb032e03e416c91f7089a47841c3838500a605b411b898681f342b431e8385089a42a2065d18b0716014a01ec17d007a032c0198247023e0f9c0eb9405015e03e41de83b50202497c1c1838924660234ad4823726c24352080c3b5280a047caba940d26c2023428e853b020206a4357817b03bf0e0c86341a9870648e2080c08d076a00cc08095a921b609c446c410186ce02340a28131046e36e4008806b21a2040410a40f9809e032c01e8247023e051450181d72aea50349b0851d0a7606a40ef90ed0706491c02d80f9084211820efc1d707ce02bc02781451406091c35783e901f303e479341a9a6c2501494090f1046e0e0c925842111b1032e123811f019605f4aba8a03280a40140eb83e7015e05147e686af26c207941f440e58d5e5084afa80e482fb280c6cb40cb9406365caba8383011a00f4123811f03ae0f9c0579405140650349b0851f01963f9c7c286af02f708dc1f440cba6c214f40eb824701963e4c46c826904da4fb42b240cba6c21abc008841b05f61ed47d582cf1f1100f6123811f028a280c57e9405007a3b4c768838307123b14b12801108363b2201ec1d707ce280c0a28afd015e013ca028247023e032c9059575281a4d84b12851d1df21abc01e80ad04d225ac78380f980d60ff2065c1451406032c57e804f280a0ed47a88f572aea50341c193612c4a14742908f491de21abc008827112f23d3478080f9271604043c183d6823f0514501895307120e0c08f81699e9e3b2c1da8f62823f0aac4a99405023e3f8c7fd93611d0a0f9417d89f0823f0aac4a994051d8e14fc019811f24864d84873823707ca238c9c1867107dd047e1da923126c23a1413888e2821302347e68e5d07664982082c0510da903ce084817c81bb02dc0ac815703bd035e2c6816c8177025c3c840a792ca0e1c69b409f81ae2f9c192819b155a070c04f80bb17d2037405480a681af035c5f0832503362ab40e180bb17d2027c2fa80b90ec611bc2608eb508d21ed41b3896517c5035e06b809f078e02ec09140d797c2280c05d8be901ae03745f686872c7e173c93d40dd813e0f1c50180bb063e041206bc09f078e280c05d80d717da0144496810481af0c940cd8aad0386027c05d8be901520372053c0dd17d9027e5ef80d707b602ec5f48be70876029c5d785f70b2e027a053c0a703362ab2053c05d17ce02ec5f4832517da54042638861105a173c05483c30726029c39240d7823e2f7c06b8be32de601b206bc19b155a1ed40b483db0c1602ec58a821701762fa41928be7061621942f68861105a4c94431884708da02a406b80f282d302ec482411f97be1ed408f83db17ce11bc5f0411f864a066c55681c30f6a02ec5f48169023e05e6bd1962f0e5e0cfa0b4c0bb17d2163458a40bb87ce2f9c05d819b155a0c941ee8bdf0152131405c90d8823f0f6c5f34105864a2fa45f28bdf012220c44418105011e2fb2082c32517ca2fa45ef80911062217c6d58be710721e94a4a80f51559038605c817881bb02e4ac540a7864a2fa405380a901ad029e0ba8be7064a2df4053948917d9035e1b38be717d21d8c192843b01ba2f7c1b98be301ae1ed402e8bed098e0a5c41a8e2309d62f6403b8baf020e093c75f814f063221c2053c367155a10ec5f38a03064a2df405380dd17be0dcc5f180d70f6a014439184a7290503762e48dbc81af11b4348949f0346086a05dc75f0eb21ed404fc05d17d901d675f890480bb0144501850904cd0146005805d2e86014406b812280a3280c02e87690e42280c02880d700ba19fc340876900ea386c19986ef06ea07ac10b8643090501d6501805101ae085c482864306a21da4377936b0632114408f807526ca1a0419982e5072e041404f407580a2035c02e80750ed2280c05d81430632085cb5b872101c21bbc376890504a205a406680dc82d3035c02e97430245038699f86430439014634092c1009a014400c809f80ba027c3b48a0301c21c8206bc68102d211d495e80191ace19fc0f180d70706)) (q (ReplayFast.packedGroup 6 0x1b494b422f84d201f210fc2531355085e0e4944f068d001e0548f290fa602cc05a800706b1025602e8095043e149410b8b47043e525c117421f842e03a419483db00ba2d1c10f8b51165e04541818b22845f01745b84217812a085c1178a7c842f085ca4381d30621085e10b8b41045f025410b81f9043b03a412a831c842f025407483db042e29fc16b8bf91671085e04a80e90bea085c10cc0e90bea1d5c1888a7d0172070c0548d76842f173c074971128ea0c5a106c1d70d3a1a7a063d6eb01dd004600880c684170044213408b8022022a06fc01101bd006e008801a815f00440574177802205da077c01101dd000e008800283fb004417640e9802203a20fdc0110ee507ce00883ac835b00440d641ef8022155a0f5c011085103ae00880ea83d300442f341e5802211520efc0110865076e00888fa8383004483441b3802216ba0d2c01103b5064600896e083170044b36417b802226b20b4c011156904d60088bbc826300445fb41298022312a091c01104dd047e008825a822f004456541098022309a07cc01118e503b60088c1081ab004463640d3802230ea05dc01118cd02b60088c188133004462f4081802231d203ac0110e32019c040807509a2167c0788299015a107203ac07d015a034c03a87191c7209e203ac01100ea0c0405680bb02460f441e6800b010201443318791072224cc71a8099131e03e42044075802202b409183cd0016020403a873101aa15bc1c840d58e320144abd81a51c6a08bc0d74075802201d2069c07d01762e1405ec011120902b60338715015902ee00881a7036212d438c80670e2a048c6d8808107a208341518279015b014408b40818e2a01440338117296236c438784ef08220d1438c807d00de190c2aa82f51a1d01f6008821680cf00441e7967909a2048a031c011090d01862b5805913b6164a02dc2eb057d01060088c150b9e304201fc0110245005e1e8846680230044031801700a21dac2af86290b05005e031838b00c6020431c80ed07ce0104025801100c650149b289fd002e138c24f82a5060203e47e540118102019c31c80170c6a02ec01f801106423554030835a802302ec01f82f107ce004402d80810c7203b202dc639002e18d4b12806700820c041f480f90d5e3b4a008c38301a6010401f831b07ce02ec04080670c72005c31a8fed0022023494090ed1e4e0bac8c382cf112d004606980410176019c01f82f106360f9c0408639002e18d475e8231046e383417982eb04c61b6c008807d00b61abc06a83b521e1016e033860f015a108c14e805a80fb18d40ef83b52199016e019805b0ad2163c43c887d0eee1e4c757958900fa113c0548acd15561d9c05e40118102019c31c863503ca19d47c98f850f6a00442b6841b1f11034e02080bb00ce00fc17883e7010218e418086350c1e0fa407c8fcd13f619d43578037070628f47f3403f8176020401f8053070618d404080bb07ce00fc00b86390002042475e83e30d5a010418080d304aa10b407c811f051607cc7dc40d38102005c11b80d2823f01041808255270603e47f2403f80ce18e4baa80170c6a183c190803f205a35541ad8afd0a16164467284d681ab04c493140bb808205141f3838b0102010418080170c6a408c4a4835b1972461416c909a8137104408b805d2e6502069b0806280cf18d4033801712a5019e31c80410602005c31a93610556019c1c58081046e0f9c02580f91f91019e31a823280c31abc1f4404187ce005c0208061012a138c04a8067002e18d40209297029e50144a240618c6a047c03091c28083019c0e080410b0a019c2b8809b008208e42c28067002e0fa435b856f0175010600b863501aa0e24084804107120f9c00b83ed0daa04149b5818b2a51010600b80d507123f34033812919520dfc1ef8040825318d400b80d50712023415583e700ce06bc4b7936121d9035631a86391aa902ee31a8ec70daa0de204dc0170c6a019c57e83892c4a020435b9361013625bc2b883e8813718d40bd8ef8810318d40b440678716018e0c8801787ba005a010c089010e0fac0318790803b137c8568f05032d005e00b87d10c6a09e4010801d010246441c3838b07ce18e400b81fb0136019c12680d5196618ec151877504c6139414682f51fda0e6c16489bc8137123c04d408183f602ec04040f984aa07ac20380a90755008600e8020813707a412640218176030a00ec3e7013618043e8802125ca16f40fd829d04c60a640d980b10602005c31c80fb003a0c6c3548e0511a643d420f80ad00ee5bbc236875f171a5504120401d8fa2026c14e860100420a640d981fb01f60c0402e801d0e0a03e204dc0170fa218d40944021817613b400b81fb0c6a04d418d88710d5a1dbc010809b1c4e124c24d932f0c1a5d0c987834309ca00743828e74804304d418d876f10e202ec151828d002e07ec3c8821503de1b143618bf100420e4431380ed15dd07be05d82a3051a08543c8813506361dbc356887109da005c0fd82630c4218bc3e192ff01aa1bc41a5819707320654ba18e75003a18142d9413581760a8c146801703f60bcc1758219063204d400e826301aa484c4f28495012608540cb81d705ee410c30289bc826b4cbc0e780928177005c3e888d4802f005c9b08134802f07bc00b83a50a3e4b0400a83950a4e) (q (ReplayFast.packedGroup 6 0x12f402040ed80ba0bfa06fc041038e01b4260934b10d6203406f9283013d037e180804100da13043b180df01520b8c16a84ea81bf037c3da80ed00ba0c9a076c09f0082071c03684c1269627bc43540db80f2036a06fc04108de027c594804108de1ab4260809f1ae23fc206ec693061a16346a3406d813e01b43da804101ba21ac40697a701d103763da827d08de03ba036c041292e01b402e80ac81970fcc0cf401386a602c41ce8013104a209c40887bb07f60d82058c3ff10220d841fc83f727d501b625f80ee8083010404f8323039203b460a85df1801010604f804100ba06a2020c22f01da0c8c58e8041013e072465b858d0f6a017460a8bf901bd01065c1806d01da0c8c139809f017a232440388090fb2220405887b500ba0102058c06d03da03b458e858d1e7e08ec26c8bf480db08bc0768323163a0374501809f1192202c41b806d06ce0e141c18dbd17ea0f34190406d864603b458e809f1192202c3d188032656202444080f71762201c3f987d90eca2e0c03688f72a822fd405887251e522acc0788205019608f43da40f18056087c07d8db1032901b619180ed163a027c464880b0f46200c9958809110203dc5d888070fe607245c180dd00f601e407e88cb132e17bc5fa80cd00da0814078821f031a03ea036c0ed013e0c8c0e48b1d196e17342e788cb0be61cbc4cb88c9100e1fcc3ec88470eca0374036897512ee08ec17c87c50f9a1f2c3bb8cad10a221d41b780cb0f6a0c6c12c84a3025a105c332834908e62acc22c80a90231032e065806c81fb01b4076858d04621ed4065c31912ca032c5e940f78bee203c14f82310f0d03c6559809f01da2c7475f81fd047e2f6ca8c90f50b0a109206fc19b15650376036807701da0c8c04f876508fe550409f8089010e02c412f80a9156501b6035806d029d032e1748c0880db0c8c076809f11922024440880b106e032c3da875d00562acc0e1806b00a62c74447858d00f209642518f3f212a17cc2f885450f6a25d46008897086e1994036890123560e248cd40cb8196017460a40cb864600ac55980ed17f2027a036c0ed06460d9c1b98dbd17e9019e123847c808f4e84033804709a20f6c01e80f119660852033c0dd00da019c14a938880db011ca4a87d705020582033c0dd00ba011c9d080f704ba032c50180670a0e57cc94b806d02c24f0c04981e681bb032c501804700ce1db402e819d0b86595433e947d0465032e02394950716098422240598426016467740bf87a659da023d3a11406141c3b6805d017a032c1c5936128da553c0a5812d07b6011c387875112f601f2023d3a10a0e134421e936114061db4a4a871d2caa011c36d8633017e03ba067c4391f49032e5018d9700cf4e8403a80670b8610c205fcab1065a2ffc0708bee816f240422b40a1869e0ef4ad64085815631bc05f8c7702ce2b340428c3d0f661ed2042c0a1017e31dc0c380ab18de059c56683a70109028605f8c77030e03e40558c6f02ce2b341d384c70ec609d44e189bf177e048407c8bbf0bee02fc63b8187015631bc0b38acd2a02217c99584c7128626fc4e183a71c4600cc050886511021d8caaf80b7050616ac06e85cb050a016462c94d10ff230f412281d0817f02ac637818701f2044c566893f098a2efc05f8171170a520c5ca40bf81f21d8c0c38909187902ae1238acd015630f407c818704ca0b0c63b40ab81f202fc63b81710df2061c0558bbf0bee02dc4ab888326564fd414140bf82e21be4bbc876d09a258b405f94cf27124dec2ed85e10cbe040c3e8871f066e04cc6b340bf82e258b4268876d0df202fc24e84e706ca1c7a05fc0f9030e525456680a9172a174c268900109963162055c18701f231dc1b48f0d172a5eac05580bf172a03e463b8757030e2b3426782c1111a22b4a6f8dd0817f134c80084c918b102167868b9480d701dc024c0cb06be280c6c34025802e3dfc00b80770196280c3f04017aace4d5c00b811d004a236c0cd8077071e2fcc56f82a701de02a41718c95009211fc62c4049a75204b44e44025a892148402493f904e6005c0a3802500d602f40c28fa3201e4b3407f845280d700942b1804927f2076408e827300d6066c0778a03017a09ec0b680850b1a0a9c62c8c9b17f22b7a042c0ef123a0fa459d8a811b421d742c3833901be482c8fb8fd1227a200c308815d262501ae0a380872892148402493f906020474077827300ee16ec0358651016205b4042858d167626641594085854e085c62c406b817a09cc0248a032caa1c8c01281472892147c28e80170ac6114c0c98092804b051c09f80872892148428e82730092280c77d80fd00d602fc01285c30271009605f8025289214740248147010e04fc29080fd00d609cc77d83310ac60c0408e80171406033c0cb8d9b0e6a05049ce80848283280c0a040bf804a09cc77d85630602047400b8a03032e366c05f81418916365a05fc05d2e86021604291d71fa20ee49024085810a02fc69e87ed07723ea2042c441213500960248147010e04fca24852101fa066c28f80170ac6280c2098419004a050402e833b014e13740424141a892147403582731b660c6a08ec0170ac6408a00bc273028200ac024826128920ff428e851f00d608e400b8ebf0749005e1fe8017023908e61628145278640dc2b18a030467) (ReplayFast.packedGroup 6 0x843b180fd005202140c3827518b231a4254940b10be528c4188855177e0194096807318c222cc1f98469187a067c1b3808b189a0334392886907261214566408b8952502c42f8831012101ce0c396f31fda1984626406581fa00840148c5904ea1d8c0c3808518d212a4a0594a3177e217c42a883110c6211c614808b18c201940488c4c80cb021463480cd29ca038c032873500e6066436f86e70b3e069c63b937b1879022e234835680cb5394071807307e20dc2014c02101fa163401483c908de019429a8863113a09ac237858d0ec61cbc01e86be80cb12fc26084a9024a083c089810a8053001401484bd174a12cc2628113158500a607e80210b1a50ac6d481cb140601947378179005211bc33181ad188a0a4c6284065807a03f2027c60b14061c940ef838715f900be30c85cf024a0b8c56740298b1a57a43978182804f072c0f14021804e008408b802b07be04bc04480870356097a013c021022e001406a8123039601f401380bd2a0e044c07b402781f202643488021022e03bc00280d50246072c0408f0f0056073c18094cb02f5008607e800501aa03e40c580ef00821304091846f1122218c44e884303960c4c08686710a36111c35e809907e21a3c9b3401180fa3b5c05e4005848e0044002804701fa12dc1ed8021003e009c63b8c69030e038462640278206173c84a888d110a1edc3d18801105e21dc20a80270152019c0e180d9078a311c0d086df2d3e05fc3358f04804f0b44150810a8043048c08b8081025202ec15088590bda03d200fc117159e2b040148ac68023011c00282470941001600281d7025e004400a801f010e046c1bd840f022a55546e68136802303f40028011010a0194013812f03ae280c0108d37022a410c245840d005e5554026804f070a0284791823702a100be1b583d7012e00ba010c0fd000a00440428065008e009c0d6812f048e280c00b838f028a0084046858d0246045c054891707162fc44a980cf197101960eb932300d600f61898040804f00149d781d7140603f40139323002e0e3c0448087044e0dac04980bc804f0014008808503ae0f6c0238a0301fa009c01081452086122c24b840d2aaa0f5c1c2838306f6025c1db8f2302a20e9401786af046e334c02690f0804304bc9d781d707b634dc08d8021011203141d2802f0a3e103496385dd1c69009e0028011010a04bc0238a0301fa045403b838f0932163404080ef0cda1a1c90540119e2a5d0c10680a7091600f2002c04700220424055832907b6009c09281f705a208443ab85cf0bea0cf434b80050dc201f407f80bc804f042405583db06520044123804701fa009c0ea85cf159e318c6278c2b038602a405c80f5067a049c0dd879d02b24cac61f82071e1a022a013c10901560ca40eb80af0ee2280c07e80bd0222009c0688119002e0e3c032811d007a1e4402082091aaa4614146901a823b1dd41134119804e02f403e832903ae02bc3b88a03022a06e409582cb26121294075821f0de20e341904027836205ac0b78027022b381c01e93e881a3280c08480bd05221cfc3a280ab03ae02bc25281b70c7e04ac08a85210ca63f740f480d1007a13ca088ca03021202f403e80ab0ee20f6cba1832903ae02bc249848b09221f443d481110e8a0a444cd81b7003e04547ee800b2436034208ac38f027e1762088c0af037a0a640c08111002e01ba088c3910d8a2e8a084c011048e011c1ed875d01fa163403e80bd0212040c2e784cf0c32221443b87071e1a0b7c0338c3682131d742c68acf158a2b0456186911e7e11ac3369558820704940338c4e8023011c0408247022e133c09180a9038602640778103010a1d5433681110022034a081c123048e045c05481c301fa0ca41ed810902520cf409380b901ea06ec3ce81592656034c10381351e1a01f207fcf0d05bd03f607e80fe81c31b7c07040fd81d20c440818b3100222cfc08a940b10c24c9407e973b14f903f60748311022a502c430887700fa040c5988011167e02f407e9507168e100c59d411580fa040c5988011167e02f425784ad14fa541c5a3410381d203f43ae83110336242453e40298052023a07ec0ff01fa2cf41f4831101d202541808319164a01040818a7d013a2cc4b3187f510ce54cc2348b3a82070fa418880ff00ba074c5a340ff83122d040238b4707b603fa07ec3e912ca03f40c48b41008e2d1c1b980ff84322ce207ec3e912ca0d9c097831101d213dc3b181cb06e62ce405c85f529d23ad403b834900ba149207dc643017903de05d80ef0132353c06940eda516010206fc0ef18b20a9c1bb8c7a815b0b4c0cb409f85920102036c81b008100a6014888c80cf03d49d28f3e8083027c0338041008e03b43da806d015a0ca41ed8bd717f604541848b22815b037c036c04100da019c02380ad03fe05a2076c06d00ce010402380ed015a05a41ed93730262202c3d180f481db019c0e48041008e037c1ed8bfb0bea223c59140df80da019c02085cf17f2037c1ed8aae81bf2334033c041013e047c023832700ce177c196406d848e010606f832d008203b407b4041813e03dc02081cb0f6a03ec0368041094e037c3b18a030e46198c12c8b1881f70bfc07bc041275a027a078d36b0016231a06fc04101be027c0788449116d037e06f809f008203c49d6823481e3)))) (q (q (ReplayFast.packedGroup 6 0x65c869810d239e25cc8f74043801248b47a3861f223900b6004813a80270104016804503da280c0a98013001207d43e688170f26014ca1091110f5a4662017c85b220900b662191d6804f002402080ad231607b45d4851480130e2c020802f028a07b40168049004e3a440058077032e00241668042804f07b401340498caa02f40a3807d037e01ba016c02f028a00b2021c3bb1f5100be03b8049008200f40178094807b092c000402d805a0102017c38f00fa02f401781ed1406190c5d3402f817a051c0f6802f0112021c01e831b1ae60bbc021828909e20f52021c1ed007f01bc03e403d80fa02f418c806f0512166c3c8402f808200bc005807d017a051450181ed0c8607b4810822b004500be0a2802d83da010a011c023032d00a605e864300f9009e754819680470b3487b4021868e57940bb401f84f60162003c8c910161e8c3b2800702ae232440587a30f6e1d9405480f3000d004e5418040800b02f41c7800b06fa168c0618a0300824cec321827903e6093c2028b1a800709cc1438ee28003000c0028021000200a400f801308f6072c0d281c101de11a404c8f1512ca12241f883670252140405c885f10ca0f2c2f6815b26ba045c03b83de803f000c00281cb005206940008021002601f404080bb01de12fc234809912ca12241b381290a0202e4b4188650bf217b409a935d00ee0f7c08b8fc5005d004e0018005039600a400080211c8a4d2c43285ed003e004c5678c5b01ea11a4627848918c5007e00180290002008400f8c5b08d2318c1ef869d025e245a00fc003000a072c009c5970e5a130a002c001000600140fb8469079100160108005091200fa000c0290046000c0d28005002607e40008cd709fe217c42a8831004203f400f8081138e2b3c0168c6b18b6009c6318f1512ca0fc4b4383672c964f6c6de8c3f10e207f4627402790ca17b406d888110be215419584850196109437185ad0b1616240458900803f004c000800509ba000c66b8a03003e02ec2e79274803f008c00181a5000a004c0fc800119ae13fc42f8855004203f40138ac300960e4c01e801e809725041f883f31e2a2b1201ec1f909fe045ca518aa70e4a0d9c06583731589009e36f8003034a001400981f90002335c27f886110ee009c4c08040804f001400980030002335c26e8a03035a49d2011c003034a001400981f90002335c27f885f10aa0084092810b041e5a7c1f883c91e2a0532009c003034a00140008013088613ec432888110c221dc42f8855024a042c36f822f05c2009c0108a030b9e186c80a8701017a17d42c2866305a2012c1c9859f28de516475f82df02aa190cb5088b504021b42009c0270002000c0108a0301fa54cc42f883110aa004c0168c6b0cb6024462780230726012a011d46f013a30fa009c0010006304c07e8027000600041178013171e072c0d2953329462ee44328881011e173c62390150b0a0694501804b0726167c231827906be005c14d401381fa009c001953310ca220400981cb0bda036c0d280051406165c2e785f10be6008c05e803f0b9e54cc42f8855007a028c052804b072625042318355016210ac4d3404b8e4a0e0c4a9403d8b9e3fea013c0010006020405d81c1004e0e4c0028a03007e02f408780cd03be254a013c0030246072ca9c885f10aa0084a37809d01a5004e2c585cb0c31000601e80010336083a000c02701fa01e403d80030396012c01e80010042066c08b88ed2a66086c4318861034602cc05c8847105a2b042448e57158a173c2cb901500460f0c1e2872f0be217cc2c5806500261162025c03d004e01dc0258ace807b000400181a5007a020409289e9043500f600181d3007900b60d28081024a2f046f295328003009c03b8003034a00840028a03033607e4016850310ca220472b80a9022e2b3c04785cf1582405493a858500020a6c4a9402f9e1a034a016c03d041d009e001805d01fa001401380bd03360694b0f81cb1406045c5608acf11da54cc01680cd10ca02d472b8881005e173c2cb88350046162c2c485f1014a013c1c983cd077e490c032c87b12021ddc3338f0a80bb049405e8003045e0b8478682df0dc2048c2e78e48804f009c01ec12502464d34001402780060694013402980ba0082001c005004200a402e8c71000613340ba80d5038a280c27180a90b9e4002014c005020100860028029038a00840e18100804300140148101000a00a4637818b004203f42c68c55038a280c01e93c700ca312479f8887111a227441b8dbd06ce3fb4a788c350d1e1cd439e86bb0cc619b438e8c7080cb00140148c5518de00f49e381750316008407e858d038a53941b996f30d1e1cd46128c350fc62eec392839300ca223445090950d76173c33182bb18e1019605484cb0f6e1e8c41780d90782068421c817e807b00a4002802101fa31bc62a89b5038a019462e869100ce0f1c039864b212a17c42f9803d114221243d180db0b9a02a40b280d907ea068c05b403d800a00a407e802118de31540328c5d0316163401e407383161634443889d007b00f473d4067838a019c62440658052001463781c5004203f40328887111a227441b80dd184a5bcc7f6866118910196014800502ea31bc07e802114063cfc84a857d18922eeca7283730e4a1cd439e85cf18e20aec03a87208053) (ReplayFast.packedGroup 5 0x14c03090728047198c0208f410d0e001c180800103f2076c40387f129ae04e415782dc803f51b405e827b003a1c8c00f900f01d600ec87a8008803f01f41808f41003e4d8400d839100fe0d9c07787e901ae037a00fc00721ea18f41f4401d80524d8400e839102c6007a00ec02926c20e44adb827b27ca2fc4110820108ba010400e84a70602000445b802700461b2404d402380d2008c0294027a6c201047a0816d00a6008c1a281fb0aed008e0cb80352046366c69e89a308e203944088fd12c3644f200ec01d0051007e026814307f900769b0822c8027001c0b682250039003600f80bc8017001c26f90b507763e02004c00702da014c02c9072800f280c0208023002607b4003800b2515001e0118009006e053c00981ed01da00bca02902d000209540118009018609a40da80e9008207742308083004e00349d681c9008e04145438b17000d009e074876508c2020c02b81c9043a1a94a3c402380fa01040118013001207b401b892700a608a407d874a804701040138927004600ac00981ed0086009c493838903da054c0048dfb002609a40fa87cd102e2ba40298fb3251e508450c402780fa009c0f68009017a190c0168052804f010401194050056004c0f6802700871194947402780465014009800903da09a402980fb004e1d2a011c023124e010c020402380fa02f40f680228087004c80f403fa94e03242bc40238c86008a016c16d001237ec501802d007e2652016ca030c3e00b47cc83bb221d00fe00f895a804701040098f6f005e008c117861e8047004c011402f8012014a013c1e110b5004e013865500265f3c028897c804f004c1c481ed140602f403e864305f6280c020800903da065c17e805302da45ec16c82710c3e4442009c22f0026009c03e80bd140607b43214027804e280c020800b03da00bc01f80c1041500fe00481ed032e0b644e9402f80121202009c041004e002c05e800903da00bc0d9847700260a1c031806d26c600ac67c93e901862e149dd8a8509c20ada009c027001601040f680130086030401f40439862408c813402f804e02f404a802f00b60ebc147402f804e025418c92fd00160cbc004805303da280c0a9802e804f08bc03e8027006f00240be402783da009c501902d0012010c18d92fd0d5a014c0b6803710b6118482b80550ace088c0f88048808702f40f68027140640b4175831907d2010c32a80450286039a022c041017a012463e8044808701040f68a03205a02f4024867118fa010c90d83bb0e99009e00480c3017a07b40138a03009613f4af9404b801207b45d48172809300240f6805321ea00be813802e808b)) (q (ReplayFast.packedGroup 4 0x23840014013801a238400480f1029e09dc00b806b0036027c017801301f63e5a009c017002500ce9b09308801b23840064007800e090a017d505017900b614c80bc8057001c11d4029800e0b6a013c0072159009600382dc8047001c8544021800e42da00fc0072169007600384de801b003401e8040801b00246c393610007001c00490a3017a0094029806f0c863dfc00190710066003200dc001061e0252004c009002e002a004c19b003a02f403e800926c2006c0f58391003e501c99d804d0a3a00848078027135100860038009003e041c9b0839103d601f400e801b017a00040208301063604f4010401f8002007c253830100124d8445b8391003a008c03e801b017a51b4075821f0c12403c03895650ac200541b68380804707ac9b080bd00020c6c7a0946d26ca04b407594a700221cdc39f82af031e080c38e855b12da031c0b6401f803e01f405e801d008204f400493610036501c99d804d03d60e4428e8023201e0794013c4e91c1d008e0038107017a0004180831b004300fc01082af0fdd002605e827b003a001c87a84df00a600e4004401f80fa02f400e804128da4d9410f801f00461ab418c86c900225644013936101d655942b083910e7e005420080be802301f405e824f066a1cfc0084027800e40840cb90f5044a) (q (ReplayFast.packedGroup 3 0x1c0f7940304e606440a4802c8003000c1c780030002500c003c8e10015000600184350006010400393f90062006400a800d001e249c356800106020e242c2831928da4d9401980eb002217bc15e9023134634f42a38361102a213c23c81cd0011001e0018927001a01041c488e11242001c0af86ad06324bf40778027003e008400e86410b9e34ca006c04100060c6c0968e0728da4d9400681ef032203aa006c927124227ac03182af03f20c6c00083010b0a00440ed9349031e201c0d787d90fe200ac0128029004e017c1c280228013232c0774003801a238400486d50026501c00688e10012000c00d80408007) (ReplayFast.packedGroup 0 0x7d00060e3c0018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32846 : (runProg 6 (evenMask 217) (s32846,get4 s32846 0) p32846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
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
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h70 h76 h84 h88 h90 h94 h96 h100 h102 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7032 u70 70),(R u1 Z3 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4716,(R (R Z7727 u30 30) u94 94),(R (R Z914 u84 84) u90 90)⟩,⟨Z2104,(R (R Z5568 u90 90) u106 106),Z2104,Z2104⟩,⟨(R u127 Z2841 127),(R (R Z6503 u30 30) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3823,Z7190,(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1151 u24 24),(R (R Z5066 u84 84) u106 106),Z7852,(R Z1151 u24 24)⟩,⟨Z2304,Z5824,Z2304,Z2304⟩,⟨Z3002,Z6660,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z4174,Z7340,(R u65 Z450 65)⟩,⟨Z1394,(R Z5205 u84 84),Z1394,Z1394⟩,⟨(R Z2478 u40 40),(R Z6055 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3198,Z6771,Z3198,Z3198⟩⟩,⟨⟨(R Z694 u30 30),(R Z4426 u96 96),Z7627,(R Z694 u30 30)⟩,⟨Z1817,(R Z5334 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6204,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3325,(R (R (R Z6906 u30 30) u70 70) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7098,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z4773 u84 84) u96 96),(R Z7761 u108 108),(R Z966 u84 84)⟩,⟨Z2139,Z5593,Z2139,Z2139⟩,⟨Z2886,Z6535,Z2886,Z2886⟩⟩,⟨⟨Z249,Z3863,(R Z7233 u108 108),Z249⟩,⟨(R u88 Z1224 88),Z5085,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2344,Z5869,Z2344,Z2344⟩,⟨(R u127 Z3056 127),Z6695,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4230 u84 84),Z7375,(R u15 Z524 15)⟩,⟨(R Z1468 u30 30),(R (R Z5233 u84 84) u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2527 113),(R (R Z6083 u70 70) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3227 u94 94),(R (R Z6818 u30 30) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4502,(R Z7647 u108 108),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),(R Z5399 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2685 100),Z6232,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3395,(R (R (R Z6935 u30 30) u70 70) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R (R Z7127 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z1025,(R Z4823 u90 90),(R Z7787 u108 108),Z1025⟩,⟨Z2155,(R Z5689 u106 106),Z2155,Z2155⟩,⟨(R u49 Z2920 49),Z6568,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3990,Z7254,(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z5140 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2361,(R (R Z5986 u30 30) u94 94),Z2361,Z2361⟩,⟨Z3099,(R (R (R Z6720 u30 30) u70 70) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z602 76),Z4294,Z7466,(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5264 u84 84) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z6117,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3255 127),(R Z6843 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,(R Z4546 u96 96),Z7682,Z758⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5463 u96 96),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u113 Z2745 113),Z6347,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,(R (R (R Z6982 u30 30) u70 70) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z113,Z3759,Z7160,Z113⟩,⟨Z1071,Z4879,Z7815,Z1071⟩,⟨(R Z2237 u108 108),(R Z5741 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2961,(R Z6611 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4122 u84 84),Z7282,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1341,(R Z5177 u106 106),Z1341,Z1341⟩,⟨(R (R Z2399 u102 102) u106 106),Z6018,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3128 63),Z6747,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4354,Z7602,(R u79 Z645 79)⟩,⟨(R Z1736 u36 36),(R Z5299 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2576 113),Z6164,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3271 63),(R Z6875 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4660 u106 106),(R (R Z7704 u30 30) u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2064 104),(R (R (R Z5535 u90 90) u96 96) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2797,(R (R Z6452 u30 30) u94 94),Z2797,Z2797⟩,⟨Z3525,(R Z7001 u70 70),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3617,Z7040,(R u1 Z8 1)⟩,⟨Z923,(R Z4751 u84 84),(R (R Z7731 u30 30) u94 94),Z923⟩,⟨Z2109,(R Z5573 u90 90),Z2109,Z2109⟩,⟨(R u127 Z2850 127),(R (R (R Z6514 u30 30) u94 94) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3829,Z7199,(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1158 88),(R Z5070 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2319,(R Z5841 u106 106),Z2319,Z2319⟩,⟨(R (R Z3015 u90 90) u106 106),Z6668,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z465,Z4182,(R (R (R Z7348 u30 30) u94 94) u108 108),Z465⟩,⟨Z1399,(R Z5214 u84 84),Z1399,Z1399⟩,⟨(R Z2503 u108 108),(R (R (R Z6060 u30 30) u70 70) u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3202 u30 30),(R (R Z6782 u30 30) u94 94),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z704,Z4448,Z7631,Z704⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5341 u96 96),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2654,(R Z6214 u108 108),Z2654,Z2654⟩,⟨Z3342,(R Z6911 u70 70),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,Z7103,(R u65 Z30 65)⟩,⟨Z973,(R Z4781 u84 84),Z7765,Z973⟩,⟨Z2143,(R Z5606 u96 96),Z2143,Z2143⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6547,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u38 Z262 38),Z3874,(R (R Z7239 u30 30) u94 94),(R u38 Z262 38)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z5095 u106 106),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2349,(R Z5954 u70 70),Z2349,Z2349⟩,⟨(R u127 Z3063 127),Z6702,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4240 u84 84),Z7395,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1491,(R Z5243 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R Z6091 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),Z6827,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4526 u96 96) u106 106),Z7651,(R u79 Z743 79)⟩,⟨Z1923,Z5406,Z1923,Z1923⟩,⟨Z2700,Z6256,Z2700,Z2700⟩,⟨Z3412,(R (R (R Z6960 u30 30) u70 70) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,Z7133,(R u65 Z64 65)⟩,⟨Z1046,(R Z4831 u106 106),Z7795,Z1046⟩,⟨Z2161,(R Z5728 u96 96),Z2161,Z2161⟩,⟨(R u49 Z2929 49),(R Z6582 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4018,Z7261,(R u79 Z343 79)⟩,⟨Z1291,(R Z5144 u96 96),Z1291,Z1291⟩,⟨(R u38 Z2365 38),Z5992,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3110,(R Z6725 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z612 76),Z4310,(R (R Z7567 u30 30) u94 94),(R u76 Z612 76)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5285 u84 84) u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),Z6131,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),Z6848,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4552 u96 96),(R (R Z7688 u30 30) u94 94),(R u15 Z766 15)⟩,⟨(R Z2001 u40 40),(R Z5490 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u38 Z2756 38),Z6410,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3491,(R (R (R (R Z6987 u30 30) u70 70) u94 94) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7171,(R u65 Z118 65)⟩,⟨Z1076,(R Z4887 u106 106),(R Z7835 u108 108),Z1076⟩,⟨Z2243,(R Z5745 u96 96),Z2243,Z2243⟩,⟨Z2972,Z6616,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z408 1),Z4138,(R Z7286 u108 108),(R u1 Z408 1)⟩,⟨Z1366,Z5186,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6024,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3151 127),Z6752,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4370 u90 90),Z7609,(R u79 Z656 79)⟩,⟨Z1785,(R Z5304 u84 84),Z1785,Z1785⟩,⟨(R u49 Z2597 49),Z6182,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),Z6879,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4672 u106 106),(R (R Z7709 u30 30) u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5539 u90 90) u96 96),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2803 u102 102),Z6483,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3543,(R Z7010 u70 70),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z7047,(R u1 Z15 1)⟩,⟨Z939,(R Z4761 u106 106),Z7745,Z939⟩,⟨Z2128,(R Z5581 u90 90),Z2128,Z2128⟩,⟨Z2860,(R (R Z6520 u30 30) u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z211 1),Z3842,Z7219,(R u1 Z211 1)⟩,⟨(R u88 Z1165 88),Z5075,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2329,(R Z5845 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3024 63),(R Z6676 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4194 u84 84),(R (R Z7352 u30 30) u94 94),(R Z482 u12 12)⟩,⟨Z1407,(R (R Z5222 u84 84) u90 90),Z1407,Z1407⟩,⟨(R u49 Z2513 49),(R Z6066 u70 70),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3211,(R (R Z6807 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z720 u94 94),Z4458,(R (R (R Z7638 u30 30) u94 94) u108 108),(R Z720 u94 94)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5369 u96 96),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2670 u36 36),Z6219,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3355,(R Z6915 u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R (R Z7118 u30 30) u94 94),Z35⟩,⟨Z980,Z4793,(R Z7771 u108 108),Z980⟩,⟨Z2147,(R Z5636 u106 106),Z2147,Z2147⟩,⟨(R u104 Z2899 104),Z6555,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z300,Z3880,(R (R Z7244 u30 30) u94 94),Z300⟩,⟨Z1236,(R (R Z5108 u90 90) u106 106),Z1236,Z1236⟩,⟨(R u38 Z2353 38),Z5960,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3086,Z6707,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4254,Z7432,(R u79 Z550 79)⟩,⟨(R Z1495 u94 94),(R (R Z5247 u84 84) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6096 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3247 63),(R (R Z6833 u30 30) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4534 u96 96),Z7665,(R u79 Z747 79)⟩,⟨(R u38 Z1932 38),(R Z5427 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2727 113),Z6292,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3451,(R (R (R Z6971 u30 30) u70 70) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3730,(R Z7140 u108 108),(R u65 Z71 65)⟩,⟨Z1052,(R (R Z4852 u96 96) u106 106),Z7806,Z1052⟩,⟨Z2210,(R (R Z5732 u96 96) u106 106),Z2210,Z2210⟩,⟨(R u113 Z2943 113),Z6591,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,Z4028,Z7266,Z353⟩,⟨Z1298,(R Z5165 u106 106),Z1298,Z1298⟩,⟨Z2377,Z5999,Z2377,Z2377⟩,⟨Z3119,(R Z6729 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4326 u96 96),(R (R Z7584 u30 30) u94 94),(R (R u76 Z616 76) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5291 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),Z6139,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),Z6859,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4638,(R (R Z7693 u30 30) u94 94),(R u79 Z786 79)⟩,⟨(R u104 Z2007 104),(R (R Z5514 u90 90) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2768,Z6428,Z2768,Z2768⟩,⟨Z3498,(R (R (R Z6991 u30 30) u70 70) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,Z7176,(R u65 Z129 65)⟩,⟨Z1095,Z4894,Z7842,Z1095⟩,⟨(R Z2263 u36 36),(R Z5749 u96 96),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z2981,Z6622,Z2981,Z2981⟩⟩,⟨⟨Z429,(R Z4148 u96 96),Z7292,Z429⟩,⟨Z1375,(R Z5195 u84 84),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6031 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),Z6756,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4396 u90 90) u106 106),Z7619,(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),(R Z5309 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z6192 u30 30) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z6890 u30 30) u70 70) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z879,Z4688,(R (R Z7719 u30 30) u94 94),Z879⟩,⟨Z2083,(R Z5560 u90 90),Z2083,Z2083⟩,⟨(R u63 Z2808 63),Z6491,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3566,(R Z7014 u70 70),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7057 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z961,Z4767,Z7755,Z961⟩,⟨(R Z2134 u106 106),(R Z5585 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6527 u30 30) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,Z7224,(R u65 Z237 65)⟩,⟨Z1181,(R Z5081 u106 106),Z1181,Z1181⟩,⟨Z2340,(R Z5851 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3045 127),(R Z6688 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4210 u84 84) u96 96),Z7359,(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2522 49),(R Z6071 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3220,(R Z6813 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z726 15),(R Z4488 u106 106),(R (R Z7642 u30 30) u94 94),(R u15 Z726 15)⟩,⟨(R u38 Z1879 38),Z5391,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2678,Z6227,Z2678,Z2678⟩,⟨Z3375,(R (R (R Z6921 u30 30) u70 70) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R (R (R Z7123 u30 30) u94 94) u108 108),(R u1 Z39 1)⟩,⟨Z990,(R (R Z4815 u90 90) u96 96),Z7775,Z990⟩,⟨Z2151,(R (R Z5656 u96 96) u106 106),Z2151,Z2151⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6560,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,Z7249,(R u15 Z309 15)⟩,⟨Z1277,(R Z5114 u90 90),Z1277,Z1277⟩,⟨(R u38 Z2357 38),Z5968,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3092,(R Z6714 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z557 79),(R Z4272 u96 96),(R (R Z7441 u30 30) u94 94),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5260 u84 84) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z6103,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3251 127),(R (R Z6837 u30 30) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4540 u96 96),(R Z7678 u108 108),(R u79 Z751 79)⟩,⟨(R u38 Z1942 38),(R Z5459 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2738 113),(R (R Z6308 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,(R Z6978 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,Z7149,(R u1 Z91 1)⟩,⟨Z1059,(R Z4856 u96 96),(R Z7811 u108 108),Z1059⟩,⟨Z2215,(R (R Z5736 u96 96) u106 106),Z2215,Z2215⟩,⟨(R u113 Z2953 113),Z6598,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4038,Z7270,(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,(R Z5173 u106 106),Z1308,Z1308⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6011 u108 108),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3123 u108 108),(R (R Z6737 u30 30) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4344 u106 106),Z7597,(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5295 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6152 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3267 63),(R Z6869 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4654 u106 106),(R (R Z7697 u30 30) u94 94),(R u79 Z793 79)⟩,⟨Z2029,(R (R Z5521 u90 90) u96 96),Z2029,Z2029⟩,⟨Z2783,Z6443,Z2783,Z2783⟩,⟨Z3510,(R Z6997 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z147,Z3793,(R Z7183 u108 108),Z147⟩,⟨(R (R Z1127 u70 70) u94 94),(R (R Z5059 u84 84) u90 90),(R Z7846 u108 108),(R (R Z1127 u70 70) u94 94)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5819 u106 106),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z2989,Z6627,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),(R Z4164 u106 106),Z7330,(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5201 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2467,(R Z6040 u70 70),Z2467,Z2467⟩,⟨(R u127 Z3166 127),Z6762,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z682,(R Z4408 u90 90),(R Z7623 u108 108),Z682⟩,⟨(R u100 Z1799 100),(R Z5320 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2632 113),Z6199,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3319,(R Z6899 u70 70),Z3319,Z3319⟩⟩,⟨⟨Z889,Z4700,(R (R (R Z7723 u30 30) u94 94) u108 108),Z889⟩,⟨Z2090,(R Z5564 u90 90),Z2090,Z2090⟩,⟨(R u63 Z2826 63),(R (R Z6496 u30 30) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,(R (R Z7027 u70 70) u108 108),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z7034 u70 70),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),Z4720,(R (R Z7728 u30 30) u94 94),(R Z915 u90 90)⟩,⟨Z2105,(R (R Z5569 u90 90) u106 106),Z2105,Z2105⟩,⟨(R u127 Z2846 127),(R (R Z6504 u30 30) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3826,(R (R Z7191 u30 30) u94 94),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),(R Z5067 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2316,Z5828,Z2316,Z2316⟩,⟨(R Z3012 u106 106),Z6663,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4176,Z7341,(R u65 Z452 65)⟩,⟨Z1395,(R Z5206 u84 84),Z1395,Z1395⟩,⟨(R Z2479 u40 40),(R Z6056 u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3199 u30 30),(R Z6774 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4428 u96 96),Z7628,(R Z695 u30 30)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5336 u90 90),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2645,Z6210,Z2645,Z2645⟩,⟨Z3326,(R Z6907 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7099,(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z4776 u84 84),(R Z7762 u108 108),(R Z967 u84 84)⟩,⟨Z2140,(R (R Z5601 u96 96) u106 106),Z2140,Z2140⟩,⟨(R u104 Z2888 104),Z6536,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u38 Z251 38),Z3864,Z7235,(R u38 Z251 38)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z5086,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2345,Z5872,Z2345,Z2345⟩,⟨(R u127 Z3057 127),Z6696,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4232 u84 84),Z7384,(R u15 Z525 15)⟩,⟨(R Z1470 u30 30),(R (R Z5234 u84 84) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),(R (R Z6084 u70 70) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3228 u94 94),Z6819,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4522 u96 96),Z7648,(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),(R Z5401 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2687 100),Z6244,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3397,(R Z6936 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,Z7129,(R u1 Z44 1)⟩,⟨Z1037,(R Z4824 u90 90),(R Z7789 u108 108),Z1037⟩,⟨Z2156,(R Z5692 u106 106),Z2156,Z2156⟩,⟨(R u49 Z2921 49),Z6571,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4002,Z7255,(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R (R Z5141 u96 96) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2362 38),(R (R Z5987 u30 30) u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3101,(R Z6721 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z603 76),Z4298,(R Z7481 u108 108),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5265 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z6119,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3256 127),Z6844,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4547 u96 96),Z7683,(R u15 Z760 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5481 u106 106),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2750,Z6402,Z2750,Z2750⟩,⟨Z3467,(R (R (R Z6983 u30 30) u70 70) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7163 u108 108),(R u65 Z115 65)⟩,⟨Z1072,(R Z4883 u106 106),Z7816,Z1072⟩,⟨(R Z2238 u108 108),(R Z5742 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2965,(R Z6612 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4126,(R Z7283 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1343,Z5179,Z1343,Z1343⟩,⟨(R (R Z2400 u102 102) u106 106),Z6019,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3136 63),Z6748,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4358,Z7604,(R u79 Z646 79)⟩,⟨(R u100 Z1754 100),(R Z5300 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2577 113),Z6168,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3272 63),(R Z6876 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4662 u106 106),(R (R Z7706 u30 30) u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2065 104),(R (R Z5536 u90 90) u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2800 u102 102),Z6456,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3536,(R (R Z7004 u70 70) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R (R Z7042 u30 30) u94 94),(R u1 Z9 1)⟩,⟨Z934,Z4752,(R (R Z7732 u30 30) u94 94),Z934⟩,⟨Z2121,(R Z5574 u90 90),Z2121,Z2121⟩,⟨(R u127 Z2852 127),(R (R (R Z6515 u30 30) u94 94) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3830,Z7201,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1159 88),(R Z5071 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2326,(R Z5842 u106 106),Z2326,Z2326⟩,⟨(R (R Z3016 u90 90) u106 106),Z6671,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z469,Z4186,(R (R Z7349 u30 30) u94 94),Z469⟩,⟨Z1401,(R (R Z5215 u84 84) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2509 49),(R Z6062 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3203 u30 30),Z6785,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z710,Z4450,(R (R Z7633 u30 30) u94 94),Z710⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5366 u96 96) u106 106),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2660,(R Z6215 u108 108),Z2660,Z2660⟩,⟨Z3351,(R (R Z6912 u70 70) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,Z7104,(R u65 Z31 65)⟩,⟨Z974,(R Z4782 u84 84),Z7766,Z974⟩,⟨Z2144,(R Z5607 u96 96),Z2144,Z2144⟩,⟨Z2896,Z6548,Z2896,Z2896⟩⟩,⟨⟨(R u38 Z263 38),Z3875,(R (R Z7240 u30 30) u94 94),(R u38 Z263 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5100,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u38 Z2350 38),(R Z5955 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3068,Z6703,Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4242 u84 84),(R (R Z7412 u30 30) u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,(R Z5244 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R Z6092 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3237 63),(R (R Z6829 u30 30) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4528 u96 96) u106 106),Z7657,(R u79 Z744 79)⟩,⟨(R u38 Z1929 38),Z5413,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2707 49),Z6264,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3417,(R Z6965 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,Z7135,(R u65 Z65 65)⟩,⟨Z1048,Z4836,Z7796,Z1048⟩,⟨Z2189,(R Z5729 u96 96),Z2189,Z2189⟩,⟨(R u49 Z2930 49),(R Z6583 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4020,Z7262,(R u79 Z344 79)⟩,⟨Z1292,(R Z5145 u96 96),Z1292,Z1292⟩,⟨(R u38 Z2366 38),Z5994,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3112,(R (R Z6726 u70 70) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4314 u90 90),(R (R Z7578 u30 30) u94 94),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1629 u30 30),(R Z5288 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2549 49),Z6132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),Z6855,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4624 u106 106),(R (R Z7689 u30 30) u94 94),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),(R Z5492 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2764,Z6412,Z2764,Z2764⟩,⟨Z3493,(R (R (R Z6988 u30 30) u70 70) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7172,(R u65 Z126 65)⟩,⟨Z1082,(R Z4888 u106 106),(R Z7836 u108 108),Z1082⟩,⟨Z2245,(R Z5746 u96 96),Z2245,Z2245⟩,⟨Z2976,Z6618,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),Z4142,Z7288,(R u1 Z414 1)⟩,⟨Z1369,Z5188,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6026,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3152 127),(R (R Z6753 u30 30) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4378 u90 90) u96 96),Z7610,(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),(R Z5305 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),Z6184,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),Z6881,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4676,(R (R Z7710 u30 30) u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5540 u90 90) u96 96),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2804 u102 102),Z6486,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3553,(R (R Z7011 u70 70) u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7048 u108 108),(R u1 Z18 1)⟩,⟨Z940,Z4764,Z7746,Z940⟩,⟨(R Z2130 u106 106),(R Z5582 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2870,(R (R Z6522 u30 30) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z213 1),Z3843,Z7221,(R u1 Z213 1)⟩,⟨Z1167,Z5076,Z1167,Z1167⟩,⟨Z2330,(R Z5847 u106 106),Z2330,Z2330⟩,⟨(R u63 Z3025 63),(R Z6679 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4198 u84 84) u90 90),Z7354,(R Z483 u12 12)⟩,⟨Z1409,(R (R Z5223 u84 84) u90 90),Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R Z6067 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,Z6809,Z3214,Z3214⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4466,(R (R Z7639 u30 30) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1871,(R Z5370 u96 96),Z1871,Z1871⟩,⟨(R Z2671 u36 36),Z6222,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3357,(R Z6916 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R (R Z7119 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z984,Z4795,Z7772,Z984⟩,⟨Z2148,(R Z5637 u106 106),Z2148,Z2148⟩,⟨(R u88 Z2900 88),Z6556,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3881,(R (R Z7245 u30 30) u94 94),(R u15 Z302 15)⟩,⟨Z1259,(R Z5111 u90 90),Z1259,Z1259⟩,⟨Z2354,Z5962,Z2354,Z2354⟩,⟨Z3087,Z6711,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),Z4262,(R (R Z7434 u30 30) u94 94),(R u79 Z551 79)⟩,⟨(R Z1496 u94 94),(R Z5254 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2536 113),(R Z6098 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3248 127),(R (R (R Z6834 u30 30) u94 94) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4536 u96 96),(R Z7673 u108 108),(R u79 Z748 79)⟩,⟨(R u38 Z1933 38),(R Z5429 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2731 113),Z6298,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,(R Z6972 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3732,Z7141,(R Z87 u70 70)⟩,⟨Z1053,(R Z4853 u96 96),Z7807,Z1053⟩,⟨Z2211,(R (R Z5733 u96 96) u106 106),Z2211,Z2211⟩,⟨(R u113 Z2946 113),Z6594,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z354,Z4030,(R Z7267 u108 108),Z354⟩,⟨Z1302,Z5166,Z1302,Z1302⟩,⟨Z2378,Z6006,Z2378,Z2378⟩,⟨(R Z3120 u108 108),(R Z6730 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4328 u96 96),(R (R Z7585 u30 30) u94 94),(R (R u76 Z617 76) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5292 u84 84) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),Z6147,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,Z6860,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z788 79),Z4640,(R (R Z7694 u30 30) u94 94),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),(R Z5517 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u38 Z2769 38),(R Z6432 u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3501,(R Z6993 u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R (R Z7177 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R u88 Z1103 88),Z4899,(R Z7843 u108 108),(R u88 Z1103 88)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5750 u96 96),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2984,Z6623,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z434 65),Z4158,(R (R Z7296 u30 30) u94 94),(R u65 Z434 65)⟩,⟨Z1376,(R Z5196 u84 84),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6032 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),Z6758,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,(R Z4400 u90 90),Z7620,Z669⟩,⟨(R u100 Z1796 100),(R Z5310 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2622 113),Z6194,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R Z3316 u96 96),(R Z6891 u70 70),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z881,Z4692,(R (R Z7720 u30 30) u94 94),Z881⟩,⟨Z2084,(R Z5561 u90 90),Z2084,Z2084⟩,⟨(R u63 Z2811 63),Z6492,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3575,(R Z7015 u70 70),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7066,(R u65 Z22 65)⟩,⟨Z962,(R Z4768 u84 84),Z7757,Z962⟩,⟨Z2135,(R Z5586 u90 90),Z2135,Z2135⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6528 u30 30) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,Z7226,(R u65 Z238 65)⟩,⟨(R u88 Z1211 88),Z5082,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2341,(R Z5852 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3049 127),Z6691,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4212 u84 84) u96 96),Z7360,(R u76 Z496 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5230 u84 84) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6072 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,Z6814,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z727 15),Z4492,Z7643,(R u15 Z727 15)⟩,⟨Z1887,Z5392,Z1887,Z1887⟩,⟨(R u100 Z2679 100),Z6228,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3376,(R Z6922 u70 70),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R (R Z7124 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R Z992 u24 24),(R (R Z4819 u90 90) u106 106),(R Z7782 u108 108),(R Z992 u24 24)⟩,⟨Z2152,(R Z5660 u96 96),Z2152,Z2152⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6563,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3978,Z7251,(R u15 Z317 15)⟩,⟨Z1280,(R Z5116 u96 96),Z1280,Z1280⟩,⟨Z2358,Z5970,Z2358,Z2358⟩,⟨Z3093,(R Z6715 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z593 76),Z4282,(R (R Z7442 u30 30) u94 94),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6104,Z2541,Z2541⟩,⟨(R u127 Z3252 127),(R (R Z6838 u30 30) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4542 u96 96),(R Z7679 u108 108),(R u79 Z752 79)⟩,⟨(R u38 Z1943 38),(R Z5460 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2739 113),Z6311,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,(R Z6979 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z7150,(R u1 Z92 1)⟩,⟨Z1063,(R Z4857 u96 96),Z7812,Z1063⟩,⟨Z2229,(R (R Z5737 u96 96) u106 106),Z2229,Z2229⟩,⟨(R u113 Z2955 113),Z6599,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4040,Z7271,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1309 u30 30),(R Z5174 u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6012 u108 108),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3124,Z6738,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4346,Z7599,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5296 u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6156,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3268 63),Z6870,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z811,(R Z4656 u106 106),(R (R Z7701 u30 30) u94 94),Z811⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5528 u90 90),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2788,Z6444,Z2788,Z2788⟩,⟨Z3517,(R Z6998 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z153,Z3794,Z7185,Z153⟩,⟨Z1129,(R Z5060 u84 84),(R Z7848 u108 108),Z1129⟩,⟨Z2295,(R Z5821 u106 106),Z2295,Z2295⟩,⟨Z2990,Z6628,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R (R Z7332 u30 30) u94 94),(R u65 Z446 65)⟩,⟨Z1390,(R Z5202 u84 84),Z1390,Z1390⟩,⟨(R Z2475 u40 40),(R Z6043 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3175,Z6763,Z3175,Z3175⟩⟩,⟨⟨Z689,(R Z4414 u90 90),(R Z7624 u108 108),Z689⟩,⟨(R u100 Z1800 100),(R Z5327 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2633 113),Z6200,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3320,(R Z6901 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4704,(R (R (R Z7724 u30 30) u94 94) u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨Z2093,(R Z5565 u90 90),Z2093,Z2093⟩,⟨(R u127 Z2834 127),(R (R Z6498 u30 30) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3591,(R (R Z7029 u70 70) u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z7036 u70 70),(R u1 Z5 1)⟩,⟨Z917,Z4726,(R (R Z7729 u30 30) u94 94),Z917⟩,⟨Z2107,(R (R Z5570 u90 90) u106 106),Z2107,Z2107⟩,⟨(R u127 Z2847 127),(R (R Z6510 u30 30) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z172 76),Z3827,Z7192,(R u76 Z172 76)⟩,⟨(R Z1154 u24 24),(R Z5068 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2317,(R Z5838 u106 106),Z2317,Z2317⟩,⟨(R Z3013 u90 90),Z6666,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z455,Z4178,(R (R Z7343 u30 30) u94 94),Z455⟩,⟨Z1396,(R Z5207 u84 84),Z1396,Z1396⟩,⟨(R u104 Z2494 104),(R (R (R Z6058 u30 30) u70 70) u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3200 u30 30),Z6776,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z696 u30 30),Z4438,Z7629,(R Z696 u30 30)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5338 u90 90),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2647,Z6211,Z2647,Z2647⟩,⟨Z3327,(R Z6908 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,Z7101,(R u65 Z28 65)⟩,⟨Z969,(R (R Z4777 u84 84) u106 106),Z7763,Z969⟩,⟨Z2141,(R Z5604 u96 96),Z2141,Z2141⟩,⟨(R u88 Z2889 88),Z6539,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u38 Z260 38),Z3866,Z7236,(R u38 Z260 38)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z5087,(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2347,Z5882,Z2347,Z2347⟩,⟨(R u127 Z3061 127),Z6699,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4234 u84 84),(R Z7389 u108 108),(R u15 Z530 15)⟩,⟨(R Z1471 u30 30),(R (R Z5236 u84 84) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),(R Z6087 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3229 u94 94),(R Z6824 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4524 u96 96),Z7649,(R u15 Z741 15)⟩,⟨(R Z1920 u102 102),(R Z5402 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 Z2690 100),(R (R Z6250 u30 30) u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3399,(R (R Z6941 u70 70) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7131,(R u1 Z45 1)⟩,⟨Z1038,(R Z4825 u90 90),(R Z7790 u108 108),Z1038⟩,⟨Z2157,(R (R Z5725 u96 96) u106 106),Z2157,Z2157⟩,⟨(R u49 Z2926 49),Z6572,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4006 u96 96),Z7256,(R u79 Z340 79)⟩,⟨Z1287,(R Z5142 u96 96),Z1287,Z1287⟩,⟨(R u38 Z2363 38),(R (R Z5988 u30 30) u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3106,(R Z6722 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z605 76),Z4302,Z7486,(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5266 u84 84) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z6120,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),Z6846,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4548 u96 96),Z7684,(R u15 Z761 15)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5488 u106 106),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2753,(R (R Z6406 u30 30) u94 94),Z2753,Z2753⟩,⟨Z3488,(R (R (R Z6984 u30 30) u70 70) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z7165 u108 108),(R u65 Z116 65)⟩,⟨Z1074,(R Z4885 u106 106),Z7817,Z1074⟩,⟨(R Z2240 u108 108),(R Z5743 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2968,Z6614,Z2968,Z2968⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4130,(R Z7284 u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1356,Z5181,Z1356,Z1356⟩,⟨Z2401,Z6022,Z2401,Z2401⟩,⟨(R u63 Z3139 63),Z6749,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4362,Z7606,(R u79 Z647 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5301 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2593,Z6171,Z2593,Z2593⟩,⟨(R u63 Z3273 63),(R Z6877 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4664 u106 106),(R (R (R Z7707 u30 30) u94 94) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2066 104),(R (R Z5537 u90 90) u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2801,Z6464,Z2801,Z2801⟩,⟨Z3540,(R Z7005 u70 70),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,Z7043,(R u1 Z11 1)⟩,⟨Z935,(R Z4754 u90 90),(R Z7743 u108 108),Z935⟩,⟨Z2122,(R Z5577 u90 90),Z2122,Z2122⟩,⟨Z2855,(R (R (R Z6516 u30 30) u94 94) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R (R Z7216 u30 30) u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),(R Z5072 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2327,(R Z5843 u106 106),Z2327,Z2327⟩,⟨(R (R Z3017 u90 90) u106 106),Z6672,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z478,Z4188,(R (R Z7350 u30 30) u94 94),Z478⟩,⟨Z1403,(R Z5218 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2510 49),(R Z6063 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3208,Z6789,Z3208,Z3208⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4454,(R (R Z7634 u30 30) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u100 Z1860 100),(R Z5367 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2665,(R Z6216 u108 108),Z2665,Z2665⟩,⟨Z3352,(R Z6913 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,Z7106,(R u65 Z32 65)⟩,⟨Z978,(R Z4783 u84 84),Z7767,Z978⟩,⟨Z2145,(R Z5633 u106 106),Z2145,Z2145⟩,⟨(R u104 Z2897 104),(R Z6551 u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u38 Z267 38),Z3878,(R (R Z7242 u30 30) u94 94),(R u38 Z267 38)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R Z5104 u90 90) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2351,(R Z5956 u70 70),Z2351,Z2351⟩,⟨Z3071,Z6704,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4246 u84 84),(R Z7418 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1493,(R Z5245 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2533 113),(R Z6094 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3238 63),(R (R Z6830 u30 30) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4530 u96 96),Z7663,(R u79 Z745 79)⟩,⟨(R u38 Z1930 38),Z5414,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2717 49),Z6283,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3418,(R (R Z6966 u70 70) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3726,Z7136,(R u65 Z69 65)⟩,⟨Z1049,(R Z4838 u96 96),(R Z7803 u108 108),Z1049⟩,⟨Z2191,(R Z5730 u96 96),Z2191,Z2191⟩,⟨(R u49 Z2932 49),Z6587,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4022 u106 106),Z7263,(R u79 Z346 79)⟩,⟨Z1296,(R Z5146 u96 96),Z1296,Z1296⟩,⟨Z2367,Z5996,Z2367,Z2367⟩,⟨Z3115,(R Z6727 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4318,(R (R Z7580 u30 30) u94 94),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5289 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2550 49),Z6135,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),Z6857,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4628,(R (R Z7691 u30 30) u94 94),(R u15 Z768 15)⟩,⟨(R u104 Z2004 104),(R Z5493 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u38 Z2765 38),Z6414,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3495,(R (R (R Z6989 u30 30) u70 70) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7173,(R u65 Z127 65)⟩,⟨Z1083,Z4890,Z7839,Z1083⟩,⟨Z2248,(R Z5747 u96 96),Z2248,Z2248⟩,⟨Z2977,Z6619,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z415 1),(R Z4145 u96 96),Z7290,(R u1 Z415 1)⟩,⟨Z1370,Z5189,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6027,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3153 127),Z6754,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4380 u90 90) u96 96),Z7611,(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),(R Z5307 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2609 49),Z6186,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3293 127),Z6882,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z864,Z4680,(R (R Z7711 u30 30) u94 94),Z864⟩,⟨(R u104 Z2076 104),(R (R Z5541 u90 90) u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2805 u102 102),Z6488,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3559,(R Z7012 u70 70),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7050,(R u65 Z19 65)⟩,⟨Z941,Z4765,Z7747,Z941⟩,⟨(R Z2131 u106 106),(R Z5583 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2880 u40 40),(R (R Z6525 u30 30) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R Z7222 u108 108),(R u65 Z232 65)⟩,⟨Z1168,(R Z5077 u96 96),Z1168,Z1168⟩,⟨Z2338,(R Z5848 u106 106),Z2338,Z2338⟩,⟨(R u63 Z3031 63),(R Z6683 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z484,(R Z4202 u84 84),Z7356,Z484⟩,⟨Z1412,(R (R (R Z5224 u84 84) u90 90) u96 96),Z1412,Z1412⟩,⟨(R u49 Z2515 49),(R Z6068 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3215,Z6810,Z3215,Z3215⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4470 u96 96),(R (R Z7640 u30 30) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u38 Z1873 38),(R Z5371 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2672 u36 36),Z6223,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3359,(R Z6917 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R Z7120 u30 30) u94 94),(R u1 Z37 1)⟩,⟨Z985,Z4797,Z7773,Z985⟩,⟨Z2149,Z5648,Z2149,Z2149⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6558,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3884,(R (R Z7246 u30 30) u94 94),(R u15 Z305 15)⟩,⟨Z1260,(R Z5112 u90 90),Z1260,Z1260⟩,⟨Z2355,Z5963,Z2355,Z2355⟩,⟨Z3088,Z6712,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z555 79),Z4266,(R (R (R Z7439 u30 30) u94 94) u108 108),(R u79 Z555 79)⟩,⟨(R Z1497 u94 94),(R Z5255 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6099 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),(R (R Z6835 u30 30) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4537 u96 96),Z7674,(R u79 Z749 79)⟩,⟨(R u38 Z1934 38),(R Z5436 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2732 113),(R (R Z6306 u30 30) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3455,(R Z6974 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7142,Z88⟩,⟨Z1057,(R Z4854 u96 96),(R Z7809 u108 108),Z1057⟩,⟨Z2212,(R (R Z5734 u96 96) u106 106),Z2212,Z2212⟩,⟨(R u113 Z2947 113),Z6595,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z364,Z4032,Z7268,Z364⟩,⟨Z1303,Z5168,Z1303,Z1303⟩,⟨Z2384,Z6007,Z2384,Z2384⟩,⟨(R Z3121 u108 108),Z6731,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z618,Z4340,(R (R Z7586 u30 30) u94 94),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5293 u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),Z6148,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),Z6861,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4648,(R (R Z7695 u30 30) u94 94),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z2010 104),(R Z5519 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u38 Z2773 38),Z6438,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3505,(R Z6995 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7178,Z139⟩,⟨(R u88 Z1106 88),Z4900,(R Z7844 u108 108),(R u88 Z1106 88)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5751 u96 96),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z2986,Z6624,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z437 65),Z4160,Z7304,(R u65 Z437 65)⟩,⟨Z1382,(R (R Z5197 u84 84) u96 96),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6034 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),(R Z6759 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R Z4405 u90 90),Z7621,Z671⟩,⟨(R u100 Z1797 100),(R Z5311 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2623 113),Z6196,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,(R Z6893 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z887,Z4696,(R (R Z7721 u30 30) u94 94),Z887⟩,⟨Z2086,(R Z5562 u90 90),Z2086,Z2086⟩,⟨(R u63 Z2814 63),(R (R Z6494 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3578,(R (R Z7022 u70 70) u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7069,(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z4770 u84 84) u90 90),Z7758,(R Z964 u84 84)⟩,⟨Z2137,(R Z5587 u96 96),Z2137,Z2137⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6532 u30 30) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R (R Z7227 u30 30) u94 94),(R u65 Z239 65)⟩,⟨(R u88 Z1212 88),Z5083,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2342,Z5853,Z2342,Z2342⟩,⟨(R u127 Z3050 127),Z6692,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4227 u84 84) u106 106),Z7361,(R (R Z510 u90 90) u106 106)⟩,⟨Z1447,(R (R Z5231 u84 84) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6079 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3225 u94 94),Z6815,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4494,Z7644,(R u15 Z728 15)⟩,⟨Z1897,Z5393,Z1897,Z1897⟩,⟨(R u100 Z2681 100),Z6230,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3392,(R Z6929 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,(R (R Z7125 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R Z995 u24 24),(R Z4820 u90 90),Z7784,(R Z995 u24 24)⟩,⟨Z2153,(R Z5661 u96 96),Z2153,Z2153⟩,⟨Z2912,Z6564,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),(R Z3982 u84 84),(R Z7252 u108 108),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z5120 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2359 38),Z5978,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3094,(R Z6716 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z594 76),(R Z4288 u106 106),(R (R Z7443 u30 30) u94 94),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5262 u84 84) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6108,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),Z6840,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4544 u96 96),(R Z7680 u108 108),(R u79 Z753 79)⟩,⟨(R u38 Z1944 38),(R Z5461 u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2743 113),Z6312,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3462,(R Z6980 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R Z7158 u108 108),(R u1 Z101 1)⟩,⟨Z1064,(R Z4858 u96 96),Z7813,Z1064⟩,⟨Z2231,(R Z5739 u96 96),Z2231,Z2231⟩,⟨(R u113 Z2956 113),Z6600,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4046,(R Z7278 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1310 u30 30),(R Z5175 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2397 u106 106),Z6014,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3126 63),Z6744,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4350,(R Z7600 u108 108),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5297 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),Z6159,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3269 63),Z6873,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4657 u106 106),(R (R Z7702 u30 30) u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5530 u90 90),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2790,Z6448,Z2790,Z2790⟩,⟨Z3521,(R Z6999 u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3799,Z7186,(R (R Z163 u12 12) u36 36)⟩,⟨Z1141,(R (R Z5062 u84 84) u96 96),Z7849,Z1141⟩,⟨Z2300,(R Z5822 u106 106),Z2300,Z2300⟩,⟨Z2991,(R Z6655 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z4172,Z7333,(R u65 Z447 65)⟩,⟨Z1392,(R Z5203 u84 84),Z1392,Z1392⟩,⟨(R Z2476 u40 40),(R Z6052 u70 70),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3177,Z6767,Z3177,Z3177⟩⟩,⟨⟨(R Z692 u30 30),(R Z4416 u90 90),(R Z7625 u108 108),(R Z692 u30 30)⟩,⟨Z1808,(R (R Z5329 u90 90) u96 96),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6202,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3323,(R Z6904 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4708,(R (R (R Z7725 u30 30) u94 94) u108 108),(R (R Z912 u84 84) u90 90)⟩,⟨Z2095,(R (R Z5566 u90 90) u106 106),Z2095,Z2095⟩,⟨(R u127 Z2837 127),(R (R Z6499 u30 30) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3593,(R (R Z7030 u70 70) u108 108),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z7037,(R u1 Z7 1)⟩,⟨Z922,Z4732,(R (R Z7730 u30 30) u94 94),Z922⟩,⟨Z2108,(R (R Z5571 u90 90) u106 106),Z2108,Z2108⟩,⟨(R u127 Z2849 127),(R (R Z6512 u30 30) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3828,(R Z7197 u108 108),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 Z1156 88),(R Z5069 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2318,(R Z5839 u106 106),Z2318,Z2318⟩,⟨(R (R Z3014 u90 90) u106 106),Z6667,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z459,Z4180,(R (R Z7347 u30 30) u94 94),Z459⟩,⟨Z1398,(R (R Z5208 u84 84) u90 90),Z1398,Z1398⟩,⟨(R u104 Z2495 104),(R (R (R Z6059 u30 30) u70 70) u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3201 u30 30),Z6777,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4444 u106 106),Z7630,(R Z697 u30 30)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5339 u90 90),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2652,Z6212,Z2652,Z2652⟩,⟨Z3328,(R Z6909 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R Z7102 u108 108),(R u65 Z29 65)⟩,⟨Z972,(R Z4780 u84 84),Z7764,Z972⟩,⟨Z2142,(R Z5605 u96 96),Z2142,Z2142⟩,⟨(R u88 Z2892 88),Z6540,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z261,Z3868,(R (R Z7238 u30 30) u94 94),Z261⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5091 u96 96),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2348,Z5930,Z2348,Z2348⟩,⟨(R u127 Z3062 127),Z6700,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4238 u84 84),(R Z7391 u108 108),(R u15 Z531 15)⟩,⟨Z1490,(R (R Z5240 u84 84) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z6090 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),Z6826,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4525 u96 96) u106 106),Z7650,(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),Z5404,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2695 u84 84),(R (R Z6252 u30 30) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3403,(R Z6945 u70 70),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R Z7132 u108 108),(R u65 Z63 65)⟩,⟨Z1045,(R Z4827 u96 96),Z7794,Z1045⟩,⟨Z2159,(R Z5727 u96 96),Z2159,Z2159⟩,⟨(R u49 Z2927 49),Z6579,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4008 u96 96),Z7257,(R u79 Z341 79)⟩,⟨Z1290,(R Z5143 u96 96),Z1290,Z1290⟩,⟨Z2364,Z5990,Z2364,Z2364⟩,⟨Z3108,(R Z6723 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u76 Z608 76),Z4306,Z7488,(R u76 Z608 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5267 u84 84) u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z6128 u30 30) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),Z6847,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4549 u96 96),Z7685,(R u15 Z762 15)⟩,⟨Z1977,(R Z5489 u106 106),Z1977,Z1977⟩,⟨Z2755,(R (R Z6408 u30 30) u94 94),Z2755,Z2755⟩,⟨Z3489,(R (R (R Z6986 u30 30) u70 70) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7169,(R u65 Z117 65)⟩,⟨Z1075,(R Z4886 u106 106),(R Z7833 u108 108),Z1075⟩,⟨Z2241,(R Z5744 u96 96),Z2241,Z2241⟩,⟨Z2971,Z6615,Z2971,Z2971⟩⟩,⟨⟨Z406,(R Z4134 u90 90),(R Z7285 u108 108),Z406⟩,⟨Z1364,Z5183,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6023,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),Z6751,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4366,(R Z7607 u108 108),(R u79 Z648 79)⟩,⟨Z1765,(R Z5303 u84 84),Z1765,Z1765⟩,⟨Z2594,Z6174,Z2594,Z2594⟩,⟨(R u63 Z3274 63),Z6878,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4668 u106 106),(R (R Z7708 u30 30) u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5538 u90 90) u96 96),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2802 u102 102),Z6482,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3542,(R Z7008 u70 70),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7044,(R u1 Z12 1)⟩,⟨Z936,(R Z4757 u96 96),Z7744,Z936⟩,⟨Z2125,(R Z5579 u90 90),Z2125,Z2125⟩,⟨Z2859,(R (R Z6518 u30 30) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),Z3832,Z7218,(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),(R Z5074 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2328,(R Z5844 u106 106),Z2328,Z2328⟩,⟨Z3018,(R Z6675 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z481 u12 12),(R Z4190 u84 84),(R (R Z7351 u30 30) u94 94),(R Z481 u12 12)⟩,⟨Z1405,(R Z5220 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2511 49),(R Z6064 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3209,Z6791,Z3209,Z3209⟩⟩,⟨⟨(R Z719 u70 70),Z4456,(R (R Z7637 u30 30) u94 94),(R Z719 u70 70)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5368 u96 96),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2668 u36 36),Z6218,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3353,(R Z6914 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R (R Z7107 u30 30) u94 94),(R u65 Z34 65)⟩,⟨Z979,(R Z4788 u96 96),Z7768,Z979⟩,⟨Z2146,(R Z5634 u106 106),Z2146,Z2146⟩,⟨(R u88 Z2898 88),(R Z6552 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z268,Z3879,(R (R (R Z7243 u30 30) u94 94) u108 108),Z268⟩,⟨Z1235,(R Z5107 u90 90),Z1235,Z1235⟩,⟨Z2352,Z5959,Z2352,Z2352⟩,⟨Z3085,Z6706,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4250 u84 84),(R (R Z7423 u30 30) u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1494 u94 94),(R Z5246 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6095 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),(R (R Z6831 u30 30) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4532 u96 96),Z7664,(R u79 Z746 79)⟩,⟨(R u38 Z1931 38),(R (R Z5420 u90 90) u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2719 49),Z6288,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3420,(R Z6969 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7139,(R u65 Z70 65)⟩,⟨Z1051,(R Z4851 u96 96),Z7805,Z1051⟩,⟨Z2197,(R Z5731 u96 96),Z2197,Z2197⟩,⟨(R u113 Z2940 113),Z6590,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,(R Z4024 u106 106),Z7264,Z349⟩,⟨Z1297,(R Z5147 u96 96),Z1297,Z1297⟩,⟨(R u38 Z2368 38),Z5998,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3118 u108 108),(R Z6728 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4322,(R (R (R Z7583 u30 30) u94 94) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6136,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3262 127),(R Z6858 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4634,(R (R (R Z7692 u30 30) u94 94) u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z2006 104),(R (R Z5510 u90 90) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u38 Z2767 38),Z6420,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3496,(R (R (R Z6990 u30 30) u70 70) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7175,(R u65 Z128 65)⟩,⟨Z1086,Z4892,Z7841,Z1086⟩,⟨Z2254,(R Z5748 u96 96),Z2254,Z2254⟩,⟨Z2978,Z6620,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),(R Z4146 u96 96),Z7291,(R u1 Z426 1)⟩,⟨Z1371,(R (R Z5194 u84 84) u90 90),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6028,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3154 127),Z6755,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4394 u90 90) u106 106),(R Z7618 u108 108),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),(R Z5308 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),(R (R Z6190 u30 30) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),(R Z6884 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z875,Z4684,(R (R (R Z7718 u30 30) u94 94) u108 108),Z875⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5559 u90 90) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2806,Z6490,Z2806,Z2806⟩,⟨Z3564,(R Z7013 u70 70),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7052,(R u65 Z20 65)⟩,⟨Z960,Z4766,(R Z7754 u108 108),Z960⟩,⟨(R Z2133 u106 106),(R Z5584 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2881 u24 24),(R (R Z6526 u30 30) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,Z7223,(R u65 Z233 65)⟩,⟨Z1171,Z5080,Z1171,Z1171⟩,⟨Z2339,(R Z5849 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3037 63),(R Z6687 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4206 u84 84),(R Z7357 u108 108),(R Z485 u12 12)⟩,⟨(R Z1418 u12 12),(R (R Z5227 u84 84) u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2518 49),(R Z6070 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3217,Z6812,Z3217,Z3217⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4472 u96 96),(R (R Z7641 u30 30) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u38 Z1874 38),(R Z5372 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2673 u36 36),Z6226,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3372,(R Z6920 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R (R Z7122 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z986,(R Z4806 u106 106),Z7774,Z986⟩,⟨Z2150,(R Z5655 u96 96),Z2150,Z2150⟩,⟨(R u88 Z2903 88),Z6559,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R (R Z7247 u30 30) u94 94),(R u15 Z308 15)⟩,⟨Z1274,(R Z5113 u90 90),Z1274,Z1274⟩,⟨(R u38 Z2356 38),Z5964,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3091,(R Z6713 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),(R Z4270 u96 96),(R (R Z7440 u30 30) u94 94),(R u79 Z556 79)⟩,⟨Z1499,(R Z5256 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R Z6100 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),(R (R Z6836 u30 30) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4538 u96 96),Z7677,(R u79 Z750 79)⟩,⟨(R u38 Z1941 38),(R (R Z5457 u96 96) u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2733 113),(R (R Z6307 u30 30) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,(R (R Z6977 u70 70) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,Z7144,(R u1 Z89 1)⟩,⟨Z1058,(R Z4855 u96 96),(R Z7810 u108 108),Z1058⟩,⟨Z2214,(R (R Z5735 u96 96) u106 106),Z2214,Z2214⟩,⟨(R u113 Z2952 113),Z6596,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4034,Z7269,(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,(R Z5172 u106 106),Z1304,Z1304⟩,⟨Z2390,Z6008,Z2390,Z2390⟩,⟨(R Z3122 u108 108),Z6735,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4342 u106 106),(R (R Z7587 u30 30) u94 94),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5294 u84 84) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2571 113),(R Z6151 u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3266 63),Z6862,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4652 u106 106),(R (R Z7696 u30 30) u94 94),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z2013 104),(R Z5520 u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2781,Z6442,Z2781,Z2781⟩,⟨Z3506,(R (R Z6996 u70 70) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z7180,Z141⟩,⟨(R u88 Z1115 88),(R Z5057 u84 84),(R Z7845 u108 108),(R u88 Z1115 88)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5752 u96 96),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z2987,Z6626,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),(R Z4162 u106 106),(R (R Z7321 u30 30) u94 94),(R u65 Z440 65)⟩,⟨Z1388,(R Z5200 u84 84),Z1388,Z1388⟩,⟨Z2454,(R Z6035 u70 70),Z2454,Z2454⟩,⟨(R u127 Z3165 127),Z6761,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z676,(R Z4407 u90 90),Z7622,Z676⟩,⟨(R u100 Z1798 100),(R Z5312 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2624 113),Z6198,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,(R (R Z6896 u70 70) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z888,Z4698,(R (R Z7722 u30 30) u94 94),Z888⟩,⟨Z2089,(R Z5563 u90 90),Z2089,Z2089⟩,⟨(R u63 Z2815 63),(R (R Z6495 u30 30) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3585,(R Z7026 u70 70),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R (R Z7096 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R Z4771 u84 84),(R Z7759 u108 108),(R Z965 u84 84)⟩,⟨Z2138,(R Z5591 u106 106),Z2138,Z2138⟩,⟨(R (R Z2885 u24 24) u40 40),Z6534,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z244 u70 70),Z3861,Z7228,(R Z244 u70 70)⟩,⟨(R u88 Z1218 88),Z5084,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2343,Z5865,Z2343,Z2343⟩,⟨(R u127 Z3051 127),Z6694,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R (R Z4228 u84 84) u106 106),Z7374,Z512⟩,⟨Z1465,(R (R Z5232 u84 84) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R Z6080 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3226 u94 94),Z6817,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4498,Z7646,(R u15 Z731 15)⟩,⟨Z1911,(R Z5397 u106 106),Z1911,Z1911⟩,⟨Z2684,Z6231,Z2684,Z2684⟩,⟨Z3393,(R Z6934 u70 70),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R (R Z7126 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z1023,(R Z4822 u90 90),Z7786,Z1023⟩,⟨Z2154,(R Z5662 u96 96),Z2154,Z2154⟩,⟨(R u49 Z2917 49),Z6567,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3986,Z7253,(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),Z5125,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2360,Z5982,Z2360,Z2360⟩,⟨Z3096,(R Z6719 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z599 76),Z4290,Z7465,(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5263 u84 84) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6112,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),Z6842,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4545 u96 96),(R Z7681 u108 108),(R u79 Z757 79)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5462 u96 96),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u113 Z2744 113),Z6344,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3464,(R Z6981 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7159,(R u1 Z104 1)⟩,⟨Z1065,Z4877,Z7814,Z1065⟩,⟨(R Z2236 u108 108),(R Z5740 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2958 113),Z6608,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4048,Z7279,(R u104 Z386 104)⟩,⟨(R Z1311 u30 30),(R Z5176 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2398 u102 102),Z6015,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3127 63),Z6745,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4352,Z7601,(R u15 Z634 15)⟩,⟨Z1712,(R Z5298 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z6163,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),(R Z6874 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4659 u106 106),(R (R Z7703 u30 30) u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5534 u90 90) u96 96),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2794,(R (R Z6450 u30 30) u94 94),Z2794,Z2794⟩,⟨Z3524,(R Z7000 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3800,Z7187,(R Z164 u36 36)⟩,⟨Z1142,(R Z5065 u84 84),Z7850,Z1142⟩,⟨Z2303,Z5823,Z2303,Z2303⟩,⟨Z2992,(R Z6656 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),Z4173,(R Z7338 u108 108),(R u65 Z449 65)⟩,⟨Z1393,(R Z5204 u84 84),Z1393,Z1393⟩,⟨Z2477,(R Z6054 u70 70),Z2477,Z2477⟩,⟨Z3194,(R (R Z6768 u30 30) u94 94),Z3194,Z3194⟩⟩,⟨⟨Z693,(R Z4420 u90 90),(R Z7626 u108 108),Z693⟩,⟨Z1810,(R (R Z5333 u90 90) u106 106),Z1810,Z1810⟩,⟨(R u113 Z2635 113),Z6203,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3324,(R Z6905 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R Z913 u84 84),Z4710,(R (R (R Z7726 u30 30) u94 94) u108 108),(R Z913 u84 84)⟩,⟨Z2102,(R (R Z5567 u90 90) u106 106),Z2102,Z2102⟩,⟨(R u127 Z2840 127),(R (R Z6500 u30 30) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3595,(R Z7031 u70 70),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32846 ok32846)
