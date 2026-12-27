import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s30147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 7231952430489609371686) (lf 57349)) (node (lf 30239724216359) (lf 783705503489703952) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 819750793317351470) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 120959097602084) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3342691) (lf 990902974870536240) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1080943083460100112) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102157552558725185994768402) (lf 1080966172666970164) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946281) (lf 1062957277017636932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004497941) (lf 286744) (lf 8560226102284798001212) (lf 29139004497941)) (node (lf 65424633258023) (lf 1080966172666970136) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120885333) (lf 8855419042361449857082) (lf 8120885333) (lf 8120885333)) (node (lf 16577781943) (lf 1098959680723779604) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638221) (lf 1008911880586788928) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227823600260169882) (lf 1134992876326256668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 9298167932724164952142) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 990883183660941348) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3424567) (lf 846770192460939306) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1134986279256490000) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328513094792527882) (lf 9297978763947629002798) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 1098983323848310826) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3424633) (lf 7748461271151486107698) (lf 10537279629)) (node (lf 62126769446953) (lf 783718697226534936) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1008919572671742004) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 1062964968028889170) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 864780749122306076) (lf 9003002014245277368400) (lf 1237015)) (node (lf 35737953558581) (lf 15033171992) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967193) (lf 8855365002464456196160) (lf 8120967193) (lf 8120967193)) (node (lf 16980599019) (lf 7674647256766074994708) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 16912769148) (lf 221207) (lf 221207)) (node (lf 12685107357) (lf 117658213859356) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 1135030259722158176) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 828760191729549348) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 882803388063301680) (lf 13221601413)) (node (lf 15637749927) (lf 9297996761853464100880) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 117659421818926) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7231970454783723536440) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 954858784151683096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045637) (lf 117659958689846) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 747674506507878412) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959644179) (lf 878307492130979886) (lf 3959644179) (lf 3959644179)) (node (lf 66524816023577) (lf 117655797940248) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 123159127523406) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 7748479269057321205780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564815) (lf 819734300642705424) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 783718702192640040) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1062954524816015372) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 1062950674377408548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92368641507460) (lf 3293523) (lf 891816085010481200) (lf 92368641507460)) (node (lf 8633913991695749628042) (lf 927820696129224720) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434513) (lf 1008901982096457774) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 882810542942093372) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1008913528579162128) (lf 8560199078488010473528) (lf 1543675923)) (node (lf 33538930286613) (lf 138546787024920) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653364884) (lf 9298023806540972556346) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576213) (lf 7674674273965792755724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665770) (lf 6862972507520915324956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766813) (lf 131956025983066) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104127525053) (lf 9002947938064399990804) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 116559507521576) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1044940126843371540) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 1062963868517138468) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 7231970444888118886438) (lf 155659)) (node (lf 88859811084653856798556166) (lf 95667175669776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436399685) (lf 954858784151732270) (lf 5436399685) (lf 5436399685)) (node (lf 8121098345) (lf 134153237332004) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 3309933) (lf 1044949469739221040) (lf 1155085)) (node (lf 855780147877691534) (lf 85765396856856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953392339) (lf 1008911876090232884) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722499121) (lf 936857586962661446) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980732527781374738436) (lf 113262784528408) (lf 8707908141265799938108) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 927847081589604376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272537) (lf 9298167921729048674362) (lf 6510272537) (lf 6510272537)) (node (lf 8121131113) (lf 801722100888240148) (lf 8121131113) (lf 8121131113))) (node (node (lf 121506572181645) (lf 105564055994432) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 1008922872817385556) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 846770192460890148) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7674647268860702900266) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 8043600150440423374864) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 8043618181331607306286) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 103360468844592) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154255887) (lf 3219847) (lf 7674692309255023198258) (lf 3154255887)) (node (lf 11216124826914795094032) (lf 11274616856) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933397) (lf 1135023662652096564) (lf 5704933397) (lf 5704933397)) (node (lf 1153054011731804368) (lf 1062970471157170268) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5838921751) (lf 89620667629596) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 954876376337989656) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 8265105220901695832128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 6936804515414115024916) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 1135020366734786638) (lf 778263) (lf 778263)) (node (lf 16980123837) (lf 10469965852) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 105012755988492) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 936846584397053988) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1237127) (lf 3260741) (lf 1098976173398310960) (lf 1237127)) (node (lf 32438747488267) (lf 8265006115321614434320) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532684431) (lf 11677925422) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639371844329750628) (lf 1044940128856637490) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10035244966473436872716) (lf 756694357259911184) (lf 9002857885863061717048) (lf 10035244966473436872716)) (node (lf 8929061901273685835922) (lf 95665565057048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 12214796342) (lf 121510330785989) (lf 121510330785989)) (node (lf 16309182643) (lf 8560036924712169029644) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361547) (lf 1080959579020197934) (lf 10537361547) (lf 10537361547)) (node (lf 105565532897448) (lf 1135026961187029016) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294557) (lf 117661971955796) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 9002857866071852417044) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830097) (lf 927820693310210064) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268019740704) (lf 1080956277062271016) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315726437) (lf 105013292957716) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 990895278289027108) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138699) (lf 3244381) (lf 1044938474622779440) (lf 1138699)) (node (lf 15906349197) (lf 954842293893496848) (lf 15906349197) (lf 15906349197)) (node (lf 62128917192721) (lf 1135002771931463726) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 1062954528037240892) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570453523) (lf 107212048367632) (lf 9002947957855609290808) (lf 5570453523)) (node (lf 64325255864341) (lf 954863182198259736) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 119859250413626) (lf 1761367) (lf 1761367)) (node (lf 138554908754132) (lf 9002857861673805905932) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 85837127663781805736280084) (lf 1008906383028650038) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 8043564128240474112028) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053717661) (lf 15033368672) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513899808129212) (lf 8707854076080038838292) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 319523) (lf 8264843985735028801552) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 11275272232) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008067021611204) (lf 1098983322371915796) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359007) (lf 1098999263142838308) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 8560172046994641551398) (lf 1204357)) (node (lf 127005338443943) (lf 8855220860888101011472) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094343) (lf 6863008546213539004462) (lf 7047094343) (lf 7047094343)) (node (lf 108807751488355205487820840) (lf 860288695306485802) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1206980094371930122) (lf 3482023) (lf 1062970465587003440) (lf 1206980094371930122)) (node (lf 8781505959233624260750) (lf 10469212184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410819158163) (lf 13825065012) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991730552880) (lf 1044946177043005514) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117108525670547) (lf 10939727896) (lf 8560226106682844512324) (lf 117108525670547)) (node (lf 100617327796375) (lf 1008911876090232856) (lf 100617327796375) (lf 100617327796375)) (node (lf 794709) (lf 116561118134336) (lf 794709) (lf 794709)) (node (lf 8121032761) (lf 936830091722620948) (lf 8121032761) (lf 8121032761))) (node (node (lf 8117288054694580748428) (lf 14228414548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 105563585773596) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942032) (lf 9298167937122211463254) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1958111) (lf 107756703318052) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 7231970447087142141994) (lf 4630618117)) (node (lf 57728185999399) (lf 9297978747454954586128) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 105564793733166) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 114362027737136) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3506557) (lf 9002902918560800620594) (lf 9731956871)) (node (lf 63225878470707) (lf 1080956277062172696) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 1135030259721961524) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 1099005860212703327) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642887) (lf 837761900606865448) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 113257751363608) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139083) (lf 1008911877701107776) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 7748461254658811691028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 1080987066810892384) (lf 1319055) (lf 1319055)) (node (lf 1564735) (lf 1008892086491807772) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 860288693293219852) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 1098976173398310948) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 909828284765110320) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 113259361976336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 8855392014166615818286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 846777891391242296) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114908697059469) (lf 837759150552727568) (lf 7748515317645549535288) (lf 114908697059469)) (node (lf 64325255864371) (lf 105557411659800) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 8265105215404137693238) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867093) (lf 891789696731316236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111123) (lf 100066497314868) (lf 14698111123) (lf 14698111123)) (node (lf 105565532897448) (lf 131949449314328) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725987057693) (lf 14228062292) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 8560172037099036901396) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346521) (lf 1008885487810838544) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231151800) (lf 819747499211669544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 882810540257738772) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 1044942872669356068) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885902347) (lf 3408225) (lf 909834881834975280) (lf 2885902347)) (node (lf 129754989936780) (lf 963849493148254224) (lf 129754989936780) (lf 129754989936780)) (node (lf 132506252353681) (lf 954863182198259764) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 909834889686761540) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 95668450738200) (lf 9003056044246666379320) (lf 14161191059)) (node (lf 64324987297813) (lf 100063611633688) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 138550948364346) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 828743699055018004) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 864793393975787578) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 9297942725255005323292) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 16912449656) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 9003074038853966594068) (lf 1056887) (lf 1056887))) (node (node (lf 1400995) (lf 6420223621556246741008) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 7896161319033439420456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 105015708942372) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 828753594659766310) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 8560235097389424853030) (lf 1204359)) (node (lf 127005875364007) (lf 864770297587728400) (lf 127005875364007) (lf 127005875364007)) (node (lf 860229) (lf 8043600166933097791534) (lf 860229) (lf 860229)) (node (lf 1080992019110461608) (lf 909832139498405930) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731940491) (lf 3277173) (lf 1099008059235991600) (lf 9731940491)) (node (lf 35737416622097) (lf 1008892084880637976) (lf 35737416622097) (lf 35737416622097)) (node (lf 8043744303020015894674) (lf 16107044916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347177) (lf 1044949475577888848) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 116558702747794) (lf 756694358065217564) (lf 8707908145663846449220) (lf 116558702747794)) (node (lf 9076653869361651925142) (lf 13825064984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696345) (lf 131954281152576) (lf 696345) (lf 696345)) (node (lf 8389615707) (lf 6789203541226405904404) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615890572) (lf 16107462768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11658900736126696767540) (lf 864776898415689756) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1153045214564843680) (lf 1080983765390327898) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067569) (lf 120952453464100) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1155205) (lf 3408193) (lf 8117504234619358806058) (lf 1155205)) (node (lf 57728186064937) (lf 8043618164838932889616) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858300615) (lf 8855301942174068244526) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 129755190755376) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3408255) (lf 8560280139982768406578) (lf 13892706443)) (node (lf 102816619585683) (lf 837765192095219736) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820693) (lf 105565330604086) (lf 6241820693) (lf 6241820693)) (node (lf 16577896691) (lf 6936642381429482881036) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428900450345598996) (lf 1008898686447255592) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339638497305) (lf 116556286296088) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029675210) (lf 1135012667536113728) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 7231970434992514236436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564827) (lf 138549404860536) (lf 1564827) (lf 1564827)) (node (lf 516143) (lf 783718697629237288) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 909832137485139980) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 909828284765110308) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11342585991) (lf 3457359) (lf 1044936275599491120) (lf 11342585991)) (node (lf 12550758539) (lf 123154966773776) (lf 12550758539) (lf 12550758539)) (node (lf 7583965263) (lf 963865985822670894) (lf 7583965263) (lf 7583965263)) (node (lf 16175177957) (lf 936853738202202168) (lf 16175177957) (lf 16175177957))) (node (node (lf 114909770817677) (lf 927831143100301328) (lf 7674737348549831868472) (lf 114909770817677)) (node (lf 29140480991253) (lf 117653515960344) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 1080963974181027894) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 6789203536828359393292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8043618171440365453450) (lf 123156241842228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 8855193845887406506012) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218715) (lf 131955757547606) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224522429) (lf 9002920916466635718676) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6510092321) (lf 6420169578360718196752) (lf 6510092321) (lf 6510092321)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 945860935041040404) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 1098987168514752548) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11476770955) (lf 3514795) (lf 1062957271447273520) (lf 11476770955)) (node (lf 26941189349415) (lf 9298140877041540218896) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080987069898670224) (lf 864793387331960884) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911023) (lf 990899682979577924) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 107214597963800) (lf 8560172059089269456956) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 927843783054671896) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553853078) (lf 954865383637680186) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 936830091722522644) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230797) (lf 1080966176089964602) (lf 121506572230797) (lf 121506572230797)) (node (lf 7010609527555859234970) (lf 10469408796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 9298122896727891165262) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 882796790993436708) (lf 1007711) (lf 1007711))) (node (node (lf 10773348921001831055364) (lf 7600815242275805528080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6912860231) (lf 963862687287787560) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 108864469516324) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 1044926379994775590) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 7305739406784581795878) (lf 90117)) (node (lf 30239724199943) (lf 6715398548333900709904) (lf 30239724199943) (lf 30239724199943)) (node (lf 963883583311200390) (lf 837765192095268910) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 127556167467044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3211625) (lf 1044946171204288560) (lf 13624369291)) (node (lf 96218744414351) (lf 9298239956233342550032) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 1135009369000722484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946225) (lf 1062957271447494724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190542357) (lf 1335320) (lf 8707800054874742849596) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 102262634922008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167513) (lf 981886981401952314) (lf 5839167513) (lf 5839167513)) (node (lf 16577650871) (lf 6936723450620822208532) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682637) (lf 1008913531800387648) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 100066027552796) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1080977168320561230) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 1044926379994693668) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3506487) (lf 936842186350526506) (lf 1597579)) (node (lf 8486322024707295297670) (lf 7084369458605781860368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 7084387489496965791790) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449976939) (lf 105015306240048) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246853) (lf 3449251) (lf 8560118010396182773810) (lf 10537246853)) (node (lf 62125695639569) (lf 92362466721816) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820755) (lf 1080977167783411764) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011731837160) (lf 1098993770618060882) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691192343) (lf 10940022812) (lf 9003056057440805912656) (lf 3691192343)) (node (lf 31339772813353) (lf 16107044888) (lf 31339772813353) (lf 31339772813353)) (node (lf 991257) (lf 927847084408291392) (lf 991257) (lf 991257)) (node (lf 16980599003) (lf 8560090972305744085012) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 981897979403911246) (lf 221199) (lf 221199)) (node (lf 16980091067) (lf 119857237147676) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 1135039055815180400) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 846774590507466788) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 936846584397054000) (lf 13221666949)) (node (lf 15637881001) (lf 105562780467216) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 119858445107246) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930667) (lf 936853737799548978) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187857) (lf 89619861536784) (lf 7305757431078695960632) (lf 1187857)) (node (lf 1089973376620322978) (lf 963865983540641816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995510293) (lf 119858981978166) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 76969035464716) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959644171) (lf 11678277678) (lf 3959644171) (lf 3959644171)) (node (lf 66524279021593) (lf 1135024762163740696) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 131955220676686) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 8117414150532183326740) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627507527822) (lf 837748699420622864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1581121) (lf 819747494782468136) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1098983321835044876) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 1098979471933243428) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11275387012) (lf 3342675) (lf 909830483788398640) (lf 11275387012)) (node (lf 12684976269) (lf 8043735258429244735504) (lf 12684976269) (lf 12684976269)) (node (lf 7584096337) (lf 9298167915131978907694) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 945860937725395004) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812111379) (lf 1080953530431176720) (lf 9002920936257845018680) (lf 1812111379)) (node (lf 64325524332597) (lf 864791188308672536) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098995421161226388) (lf 113262180548666) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664461525) (lf 7748461250260765179916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51131384569877) (lf 12215148598) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 7084333436405832597532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218709) (lf 14630715482) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 8117513229723985657876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100813457) (lf 85771570872336) (lf 15100813457) (lf 15100813457)) (node (lf 1630403) (lf 119858042454056) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1044916484390510612) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1098992666072973348) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 7305757421183091310630) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 7822203192758487072784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581701) (lf 1008901980485484590) (lf 581701) (lf 581701)) (node (lf 66528037642281) (lf 860288695038050342) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559947) (lf 3342701) (lf 1062963868517138480) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 819740897712504856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092925651) (lf 1080969471201902644) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129454063665) (lf 1044943978019749958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980840614172431630340) (lf 117658683621400) (lf 9003056046445689634876) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 954868679756480536) (lf 101717107957927) (lf 101717107957927)) (node (lf 991319) (lf 1080966173204283450) (lf 991319) (lf 991319)) (node (lf 66528306077753) (lf 828743699055116308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730837) (lf 107215269593152) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064504349) (lf 102265050841116) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474257) (lf 1080980466855444564) (lf 141302345474257) (lf 141302345474257)) (node (lf 2056383) (lf 97859890708516) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3391803) (lf 9002812842170206535722) (lf 1089541)) (node (lf 57727112241189) (lf 8264961079325340647440) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 8264979110216524578862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 107764957872176) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3375485) (lf 8117414167024857743410) (lf 5301739535)) (node (lf 11216124835161333628944) (lf 927833887449874456) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 51132995625029) (lf 1008923970718318644) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011597586640) (lf 1098999268176199772) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12282159251) (lf 1134996726765027356) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 963883575726948376) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 8855401031261475225664) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 7231952420594004721684) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 1008923975214694486) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139101174472861) (lf 138548935098396) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 860280996711710732) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 990889780730806308) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1368199) (lf 3293509) (lf 846777889042399280) (lf 1368199)) (node (lf 58827831894059) (lf 8855301925681393827856) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297862) (lf 138550143057966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639378441600868458) (lf 1098976173398417458) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 82209907429036952849072140) (lf 783715955024183312) (lf 7305793459875714990136) (lf 82209907429036952849072140)) (node (lf 33538930286643) (lf 1135002771930857496) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206611) (lf 138550679928886) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 828739301008605196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550643867) (lf 1080971124630487086) (lf 12550643867) (lf 12550643867)) (node (lf 105565532897448) (lf 1080987063388209176) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718605853) (lf 119860995244116) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 7305793440084505690132) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4362346525) (lf 954842291477086224) (lf 4362346525) (lf 4362346525)) (node (lf 106115557171361) (lf 7084369471799921393704) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852597349) (lf 860285395295158292) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 1098981670956531748) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006739467) (lf 3293533) (lf 1062952873400696880) (lf 1006739467)) (node (lf 12617859212) (lf 9298113855443775946768) (lf 12617859212) (lf 12617859212)) (node (lf 132506252353743) (lf 837769590141796404) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194347) (lf 1098983325056270396) (lf 16175194347) (lf 16175194347))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 9002956965054864048184) (lf 10134659219)) (node (lf 33538661720085) (lf 963870381587218456) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116164807) (lf 123157785346106) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615636) (lf 9002893890470824935436) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393267) (lf 8264925057125391384604) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520916) (lf 138553498501216) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9335178535360133824700) (lf 9003001981259928535060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 352291) (lf 8855139796094808195088) (lf 352291) (lf 352291)) (node (lf 125358554259650) (lf 138549740404776) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892455) (lf 105014769303588) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 1062977062656868388) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 8560199068592405823526) (lf 1335429)) (node (lf 100616656707719) (lf 783705508053106704) (lf 100616656707719) (lf 100616656707719)) (node (lf 860231) (lf 7084369475098456277038) (lf 860231) (lf 860231)) (node (lf 132506789404841) (lf 860290894329774122) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206980094170578948) (lf 3506545) (lf 1098999263142838320) (lf 1206980094170578948)) (node (lf 35737416622121) (lf 927827290380009496) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361377491) (lf 14227767348) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107241) (lf 1062960575552520266) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670533) (lf 13087211544) (lf 8117513256112264724548) (lf 117108525670533)) (node (lf 135801968418983) (lf 1080969471201902616) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967253) (lf 117660629778496) (lf 8120967253) (lf 8120967253)) (node (lf 113643749955258445950943288) (lf 990873288056373268) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414157133615939732) (lf 14228676692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311925) (lf 7822284264148849655836) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714698912) (lf 1080981566367072342) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1958079) (lf 108856349163556) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 7305757423382114566186) (lf 2483200005)) (node (lf 31339370061861) (lf 7084387473004291375120) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523139655) (lf 7822284274044454305838) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726059) (lf 115461539381296) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 3539325) (lf 9002920932959310135346) (lf 11745239183)) (node (lf 92484965266054652776169490) (lf 92367030124568) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135158293) (lf 1135039055815114804) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896947) (lf 1099008064269221996) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429905047) (lf 864783498371137576) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 963886874261880856) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 9298167925027583557696) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 8560117993903508357140) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 123156242038880) (lf 1564833) (lf 1564833)) (node (lf 532543) (lf 9298167905236374257692) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 860290892316508172) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 846777889042399268) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3293515) (lf 936849882931986480) (lf 11208417415)) (node (lf 12550791339) (lf 116557896908816) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 954858786567913518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 882810542673657912) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940559) (lf 864780748316999696) (lf 8560172056890246201400) (lf 14026940559)) (node (lf 33538661834789) (lf 426008) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319253) (lf 8265123229802647207990) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867061) (lf 936825693676109836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550627467) (lf 102265520603188) (lf 12550627467) (lf 12550627467)) (node (lf 12886417576) (lf 1135039055815114776) (lf 12886417576) (lf 12886417576)) (node (lf 68725718556701) (lf 138552693194836) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 9002893894868871446548) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6509830169) (lf 1080943082922508304) (lf 6509830169) (lf 6509830169)) (node (lf 9445602264933595545760) (lf 102265856147496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315693637) (lf 882786897200971796) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 1062957271447273508) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033517067) (lf 3440993) (lf 936856480001851440) (lf 5033517067)) (node (lf 129754989936780) (lf 8265123208911926280208) (lf 129754989936780) (lf 129754989936780)) (node (lf 131956429430990) (lf 1008906378532012084) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 107214061027352) (lf 9003074058645175894072) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 1135007169977434136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951430) (lf 8265069188806141919290) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 846758097832935444) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186389) (lf 12483584058) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001260109995) (lf 819740897712701468) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232471708) (lf 8043735292514105196622) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056863) (lf 91262686642212) (lf 1056863) (lf 1056863))) (node (node (lf 1466531) (lf 756683905725431824) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 8265096200508301541416) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 105015977410596) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 846767993437683750) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 8560280133385698639910) (lf 1335431)) (node (lf 6715398561535624495238) (lf 9664102416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 860241) (lf 8264961095818015064110) (lf 860241) (lf 860241)) (node (lf 128108541542568) (lf 990896932791222314) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10537246859) (lf 3342709) (lf 6936804531906789441586) (lf 10537246859)) (node (lf 62126769446959) (lf 1080949679992307736) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929188018558074372242) (lf 983092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 1098992671106433104) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 116558232961156) (lf 89620667072540) (lf 9003056050843736145988) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 14227767320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120868889) (lf 12885884992) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 6936777493816350752788) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 983075) (lf 270363) (lf 270363)) (node (lf 11658900734477227950108) (lf 9298023790048298139676) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 843877) (lf 9298239996915272777818) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 127550328537124) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1220741) (lf 3440961) (lf 8560226092389193351210) (lf 1220741)) (node (lf 10920940896786848227366) (lf 8264979093723850162192) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 131405666967755) (lf 864786794020339758) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 134153237332016) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3441023) (lf 9003001997752602951730) (lf 11745222791)) (node (lf 133603213631667) (lf 864786790262095896) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433477) (lf 8855301946572114755638) (lf 7852433477) (lf 7852433477)) (node (lf 16846332147) (lf 7231790286609372577804) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 1080956280485314600) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 1135023662652096536) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 116562057658446) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 7305757411287486660628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826971) (lf 702640708586242064) (lf 1826971) (lf 1826971)) (node (lf 1581247) (lf 7084333443002902364200) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 945860934504169484) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 936849882931986468) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11342585989) (lf 3490127) (lf 1062950674377408560) (lf 11342585989)) (node (lf 15772115115) (lf 131951059927056) (lf 15772115115) (lf 15772115115)) (node (lf 5436465169) (lf 8265123225404600696878) (lf 5436465169) (lf 5436465169)) (node (lf 16980517101) (lf 945860937456959544) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 954852740864573456) (lf 8560181064089500958776) (lf 14027071633)) (node (lf 64324987412517) (lf 123151745187864) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 105565599039546) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389332) (lf 9002812825677532119052) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1286173) (lf 131952334995508) (lf 1286173) (lf 1286173)) (node (lf 67623924949035) (lf 756690507358601244) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890977949) (lf 14362280022) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 8117504222524730900500) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805813393) (lf 702640710196887568) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 8855301938875533361192) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 945837291984273428) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 1044946171204288548) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624254603) (lf 3162467) (lf 1098986069003108400) (lf 13624254603)) (node (lf 25841409253391) (lf 8855446040869469945872) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429430928) (lf 12482723892) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040714415) (lf 990899676537126980) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161436819) (lf 107214866432024) (lf 8707746011679214305340) (lf 14161436819)) (node (lf 1499191) (lf 954865381221548056) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8265105217603160948794) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 990873288056274964) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719730843) (lf 102265521111098) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029098) (lf 954848888547082268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 8265123242996786741326) (lf 778327) (lf 778327)) (node (lf 974943) (lf 909818389160312868) (lf 974943) (lf 974943))) (node (node (lf 88255274414891845003001860) (lf 8264898028930557345808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 8855446054063609479208) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 111063492804644) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 6936777503711955402790) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 7674674288259443916838) (lf 548869)) (node (lf 56628540203047) (lf 6862972500923845558288) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 864786790262145070) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 127550328922148) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3178861) (lf 945870276460675120) (lf 13624500363)) (node (lf 131403384971431) (lf 1134986279257047056) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 12885426228) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695761) (lf 1098986074036666436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801155093) (lf 548888) (lf 9002947960054632546364) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 1135009369000722456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794711) (lf 8855446063959214129210) (lf 794711) (lf 794711)) (node (lf 1112522164304265398) (lf 9002758786880050085908) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 121508719763613) (lf 1080969474624847936) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 8264961085922410414108) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 963886876543598676) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 1062940778772611108) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3522871) (lf 1044928579018031146) (lf 1335443)) (node (lf 1384489) (lf 100065222246416) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 102266258800686) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255283307) (lf 105015708942384) (lf 8255283307) (lf 8255283307))) (node (node (lf 702640716170477700) (lf 3539321) (lf 8707691962986127622194) (lf 702640716170477700)) (node (lf 62126769446929) (lf 819747494782369816) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933445) (lf 963886874261880884) (lf 5704933445) (lf 5704933445)) (node (lf 1085498367919587536) (lf 1044956072647655516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838675991) (lf 927831143905607708) (lf 9003074085033454960744) (lf 5838675991)) (node (lf 31339772813337) (lf 983064) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 8855392024062220468288) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 8707664924895688933396) (lf 16980598971) (lf 16980598971))) (node (node (lf 778267) (lf 1008919577168183374) (lf 778267) (lf 778267)) (node (lf 139100906021021) (lf 123155772080156) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 107764958093380) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 882803388063301668) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 990889780730806320) (lf 4765048839)) (node (lf 127555698237606) (lf 7822284257551779889168) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 123156980039726) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930661) (lf 945860937054306354) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 26939175854093) (lf 107212047581200) (lf 7674692312553558081592) (lf 26939175854093)) (node (lf 1089971177395601554) (lf 1008901980485435416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045589) (lf 123157516910646) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 828739301008506892) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107389979) (lf 1008901984982138926) (lf 6107389979) (lf 6107389979)) (node (lf 94300641405253634983526424) (lf 1008926169741606936) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725987057755) (lf 13825409102) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 8560136008302017871892) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1318945) (lf 864770297587499024) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 864783491727261736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 105013292859412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260685) (lf 882808885621522468) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11275468934) (lf 3391835) (lf 936852081955274800) (lf 11275468934)) (node (lf 15906349227) (lf 8265096187314162008080) (lf 15906349227) (lf 15906349227)) (node (lf 6510223377) (lf 1080959576134516782) (lf 6510223377) (lf 6510223377)) (node (lf 7584210991) (lf 990896933999181884) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 8560226100085774745656) (lf 3422724115)) (node (lf 31339638464533) (lf 12214255640) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 116560715481146) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 8117396131735627300876) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51131384569869) (lf 927841589735833654) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 95667980976156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890928797) (lf 138553095848026) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345131196) (lf 9002956945263654748180) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15101075617) (lf 7822122127965194256400) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 123156577386536) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1062954525352886292) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 1044950569250865188) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 7674692302657953431590) (lf 1106053)) (node (lf 100617059377319) (lf 7895990169053459496976) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047012421) (lf 1080959575597154350) (lf 7047012421) (lf 7047012421)) (node (lf 7584161833) (lf 105014769352746) (lf 7584161833) (lf 7584161833))) (node (node (lf 15944059559941) (lf 3285391) (lf 1098992666072973360) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 837755296490422296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211795902611) (lf 105561169854516) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184976) (lf 1044943972181205062) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 83418980840616371454885892) (lf 117660831105048) (lf 7674737355146901635140) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 963875879145439256) (lf 101717107957911) (lf 101717107957911)) (node (lf 712729) (lf 9298239979323086733370) (lf 712729) (lf 712729)) (node (lf 8121131065) (lf 846758097833033748) (lf 8121131065) (lf 8121131065))) (node (node (lf 121508719730829) (lf 1135012670153392192) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 8855274910680699322396) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890896033) (lf 8855446079352376918102) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023663) (lf 101158828245028) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 6936804527508742930474) (lf 1409392645)) (node (lf 31339370061863) (lf 8855256889685120040976) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053955576127045770) (lf 837765196256067630) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 107758515421232) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 3391869) (lf 9002857882564526833714) (lf 5301985295)) (node (lf 1466419) (lf 954855485616750616) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 1008926169741606964) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 1062977062656868447) (lf 1990771) (lf 1990771))) (node (node (lf 14429642899) (lf 783718705078321192) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 1008919572671741976) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 963875881427320896) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 7453313349478921994260) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 117658683899990) (lf 1319067) (lf 1319067)) (node (lf 16980091037) (lf 954848890963263516) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 105012756086796) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 1044932977064558628) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1630343) (lf 3342661) (lf 882806686598234160) (lf 1630343)) (node (lf 10994736881380318601250) (lf 864770301345923088) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8191291231262545068174) (lf 8265069182209072152622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441399517284) (lf 1098983324385181746) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10035389090458612408334) (lf 878297594512916496) (lf 7453367412465659838520) (lf 10035389090458612408334)) (node (lf 31339638579237) (lf 100059182432280) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330785941) (lf 8265069186607118663734) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 846753699786522636) (lf 2007157) (lf 2007157))) (node (node (lf 14698127515) (lf 95668451344430) (lf 14698127515) (lf 14698127515)) (node (lf 12886417590) (lf 123153356161048) (lf 12886417590) (lf 12886417590)) (node (lf 68725987057749) (lf 123159530176596) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 7748515297854340235284) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509830173) (lf 963849490866044944) (lf 6509830173) (lf 6509830173)) (node (lf 141300197728441) (lf 7600878305864728363048) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 860288693830090772) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 891820483057057828) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885787659) (lf 3318163) (lf 1098981670956531760) (lf 2885787659)) (node (lf 15839232170) (lf 8265105194513416765456) (lf 15839232170) (lf 15839232170)) (node (lf 123709085573265) (lf 864791188308672564) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 891820491177246788) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 89620666875928) (lf 8560280143281303289912) (lf 10403094675)) (node (lf 64325524299813) (lf 1008906378532012056) (lf 64325524299813) (lf 64325524299813)) (node (lf 118211661586583) (lf 131953878499386) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 81367081975828) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663780156267462668) (lf 100066497855542) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399583387) (lf 8855220867485170778140) (lf 103916399583387) (lf 103916399583387)) (node (lf 9298167940976811344028) (lf 16107110512) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872510601273245884) (lf 8707908119275567382548) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 417827) (lf 702640714760290320) (lf 417827) (lf 417827)) (node (lf 116561454579844) (lf 8265069178910537269288) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274535) (lf 12818186276) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 1099005860212703268) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 8117504232420335550502) (lf 1597573)) (node (lf 127005875314855) (lf 9297942718657935556624) (lf 127005875314855) (lf 127005875314855)) (node (lf 663621) (lf 100067235512366) (lf 663621) (lf 663621)) (node (lf 132506789388457) (lf 882810541734133802) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1206980094371930116) (lf 3539313) (lf 1062977062656868400) (lf 1206980094371930116)) (node (lf 26941189333009) (lf 963856087935844376) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605092909203) (lf 14630469684) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107217) (lf 1098989372571549770) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85771907383428) (lf 138549404860440) (lf 9002956971651933814852) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 105561169854488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256153) (lf 119859653066816) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 1044916484390125588) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 14631067738) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311901) (lf 8265006121918684200988) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 1135024762164019286) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 111055640854564) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 7748479281151949111338) (lf 4630683653)) (node (lf 57727649128485) (lf 102264245534736) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 7896071250339426730030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 120959097602096) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3359103) (lf 9002947954557074407474) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 95661001654296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820741) (lf 102266795671606) (lf 6241820741) (lf 6241820741)) (node (lf 8255332403) (lf 666609713886167052) (lf 8255332403) (lf 8255332403))) (node (node (lf 963870385950048390) (lf 11275624488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953542169) (lf 1008922871206674456) (lf 35737953542169) (lf 35737953542169)) (node (lf 120410684874907) (lf 1080969471739166784) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 8707691946493453205524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269911) (lf 123158389522528) (lf 1269911) (lf 1269911)) (node (lf 516155) (lf 1080949680529866780) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 882810539720867852) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 882806686598234148) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 945857082320945200) (lf 13355901063)) (node (lf 11745452171) (lf 117657408552976) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 8265105211006091182126) (lf 1712209) (lf 1712209)) (node (lf 16980484331) (lf 882806688410271800) (lf 16980484331) (lf 16980484331))) (node (node (lf 10805715085) (lf 878307490117713936) (lf 8707746009480191049784) (lf 10805715085)) (node (lf 33538661834773) (lf 113254932578328) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206597) (lf 1008906380142968886) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306044981) (lf 990868890009862156) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14698111115) (lf 105564055535668) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 138546787581976) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 119861129461846) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224653533) (lf 8560181044298291658772) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362346513) (lf 79172890460176) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231151776) (lf 105564391079976) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693605) (lf 909832138022010900) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 1098986069003108388) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597722763) (lf 3473761) (lf 990899676335603760) (lf 9597722763)) (node (lf 15839232140) (lf 8855419019271705673744) (lf 15839232140) (lf 15839232140)) (node (lf 123159329751184) (lf 1080963973643681844) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040943791) (lf 945863686705791044) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 10939170840) (lf 7305793462074738245692) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 864793387331960856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917328870719638) (lf 8265096210403906191418) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 882786895388770324) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230805) (lf 927843788759089210) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260109979) (lf 837755296490618908) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 8265096221399022469198) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 828753594659684388) (lf 1007735) (lf 1007735))) (node (node (lf 10773132748219717271556) (lf 7084306408210998558736) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 8265105207707556298792) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 107764957872164) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 882796790993518630) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 8707908129171172032550) (lf 1597575)) (node (lf 8486322024707362447522) (lf 1008885487811067920) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 131957033582760) (lf 1044940128319766570) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 86321394720901) (lf 3252619) (lf 7453313365971596410930) (lf 86321394720901)) (node (lf 62125695688721) (lf 85769960259608) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206032956583854226) (lf 16912449588) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419347153) (lf 1044950575089516626) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 954848892909928580) (lf 819744752848519196) (lf 9003074065242245660740) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 14362001432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991329) (lf 138551351017536) (lf 991329) (lf 991329)) (node (lf 8255135803) (lf 7231925398996240449556) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 983107) (lf 270359) (lf 270359)) (node (lf 12953559227) (lf 113260167282716) (lf 12953559227) (lf 12953559227)) (node (lf 876645) (lf 1080987063925211232) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 129749620228132) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1613957) (lf 3473729) (lf 828760191729549360) (lf 1613957)) (node (lf 12416524455) (lf 8855274904083629555728) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 9298023799943902789678) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 860288695843356722) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3473791) (lf 9003056040948131495986) (lf 13892706439)) (node (lf 133602945163411) (lf 11677319192) (lf 133602945163411) (lf 133602945163411)) (node (lf 5704818709) (lf 864791192066850870) (lf 5704818709) (lf 5704818709)) (node (lf 16443662547) (lf 8117234002149041668108) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 1134999476013858856) (lf 3959660571) (lf 3959660571)) (node (lf 35737953443865) (lf 1008923970718318616) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 117661569302606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 7453331363877431509012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 783705503086870544) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 95668786282536) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 990896930777956364) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 990893079265738788) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92368641507460) (lf 3162451) (lf 1098979471933243440) (lf 92368641507460)) (node (lf 15771984011) (lf 9664659472) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192783) (lf 8855419035764380090414) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 1044940129259290680) (lf 16980484325) (lf 16980484325))) (node (node (lf 936836693155233932) (lf 954870333050617872) (lf 7674755362948341383224) (lf 936836693155233932)) (node (lf 64324987412501) (lf 131948911951896) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 8855301948771138011194) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434528969722038816768052) (lf 7305739392490930634764) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 33537319477269) (lf 138549404860468) (lf 33537319477269) (lf 33537319477269)) (node (lf 67623924883483) (lf 783712100559470620) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103053766869) (lf 138552827412566) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527037) (lf 8560226080294565445652) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12953329821) (lf 6715317483540607893520) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 864783495485456424) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 990896931314827284) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 990906273405468708) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11476787339) (lf 3228003) (lf 936857579513495600) (lf 11476787339)) (node (lf 61026049810471) (lf 1008885489422041104) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 954865381221548084) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 1044942878508122180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7748434236364146507923) (lf 105564055535640) (lf 9002893916859104002108) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 963872580610506776) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272597) (lf 963872582892437562) (lf 6510272597) (lf 6510272597)) (node (lf 16577880247) (lf 1044916484390027284) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521223348365) (lf 1135009371618508858) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150620029082) (lf 1008892084880834588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 981897976518230094) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 936839987327189028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10773348927598900822020) (lf 8855193839290336739344) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118211393151111) (lf 1008898683561574440) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 114362027737124) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 9002812839971183280166) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3309867) (lf 8560118003799113007142) (lf 90119)) (node (lf 88859811120685952419553314) (lf 7084333429808762830864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575395639430) (lf 11677368366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032805) (lf 129755190755364) (lf 8121032805) (lf 8121032805))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 990906273405468720) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 783712100156669976) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 954868679756480564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695729) (lf 1098986069003329604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801187861) (lf 1597464) (lf 9003002003250161090620) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 12885426200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967255) (lf 1008908579166224442) (lf 8120967255) (lf 8120967255)) (node (lf 66528440295481) (lf 6936741465019331723284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103914386137229) (lf 1080971125838446656) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026781) (lf 8855256896282189807644) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 8855419056655101018196) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 1098969576328445988) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3277113) (lf 6936777505910978658346) (lf 1597587)) (node (lf 26940786663461) (lf 7822239221555506102288) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439435) (lf 7822257252446690033710) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 105015977410608) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3187075) (lf 9002839868166017318962) (lf 1171471)) (node (lf 11215908654132681310224) (lf 864783491727163416) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7852433491) (lf 1008922871206674484) (lf 7852433491) (lf 7852433491)) (node (lf 1153054011731837136) (lf 1044956066809110620) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3691175943) (lf 1008895937198424092) (lf 3691175943) (lf 3691175943)) (node (lf 66524279136309) (lf 16912449560) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 954868682172563520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 9002812830075578630164) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 1080977171206242382) (lf 188431) (lf 188431)) (node (lf 12953559197) (lf 131951865233436) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 860268902083624972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 891810587452260388) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1171591) (lf 3227973) (lf 1044932977064558640) (lf 1171591)) (node (lf 1400875) (lf 7896071233846752313360) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 131953073193006) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 990896933328093234) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44533509398541) (lf 734172510832263184) (lf 8560136028093227171896) (lf 44533509398541)) (node (lf 1089973376418857106) (lf 1080959575597105176) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 131953610063926) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 1044912086343516172) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361555) (lf 1008913530592428078) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719529) (lf 119854821228568) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555816989) (lf 138552290541646) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 8707709960891962720276) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 2214830105) (lf 9663873040) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288176160) (lf 11274715176) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 860280997248581652) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 936852081955274788) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11275468932) (lf 3490139) (lf 990895278289027120) (lf 11275468932)) (node (lf 15906201741) (lf 8855391997673941401616) (lf 15906201741) (lf 15906201741)) (node (lf 7583965201) (lf 9298239972726016966702) (lf 7583965201) (lf 7583965201)) (node (lf 7449927727) (lf 1044940129527726140) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570207763) (lf 89619862323216) (lf 8707800052675719594040) (lf 5570207763)) (node (lf 64325255864357) (lf 927841584031383576) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 117660227125306) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 138554908754148) (lf 9002839847275296391180) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85835946946058649289785356) (lf 981884785264377910) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 7822203199355556839452) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 131956428636256) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 8560280123490093989908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 303139) (lf 8043483056850111528976) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 131952670539816) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1062930883168428052) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 1044956066809085988) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 9002857875967457067046) (lf 1138821)) (node (lf 96218610196615) (lf 8264925050528321617936) (lf 96218610196615) (lf 96218610196615)) (node (lf 663623) (lf 1135002771930906670) (lf 663623) (lf 663623)) (node (lf 8121032745) (lf 860285396771553322) (lf 8121032745) (lf 8121032745))) (node (node (lf 1206973497100812292) (lf 3457393) (lf 1044950569250865200) (lf 1206973497100812292)) (node (lf 1071961176664227982) (lf 864776894657298456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361361107) (lf 1135012667535654964) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991998988336) (lf 990902981514461258) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 83418980840616371656237060) (lf 123156241842200) (lf 8560181070686570725444) (lf 83418980840616371656237060)) (node (lf 135802102669491) (lf 981890277923356696) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885273) (lf 113262583201856) (lf 8120885273) (lf 8120885273)) (node (lf 70926621024313) (lf 882786895388868628) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6936696433977169445004) (lf 13825761358) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 9297996768450533867548) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345375905) (lf 1008923972329013334) (lf 141302345375905) (lf 141302345375905)) (node (lf 2023615) (lf 103358119936036) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 7674674290458467172394) (lf 2483134469)) (node (lf 57727649128487) (lf 819734305072136208) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173196812426) (lf 9297996778346138517550) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846266603) (lf 111063492804656) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956875) (lf 3416479) (lf 9002893911361545863218) (lf 9731956875)) (node (lf 32439284441139) (lf 1008898681950502936) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 1080987063388209204) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 1099005865245966440) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159239) (lf 819747502097350696) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 1080977167783411736) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439131) (lf 8855446067257749012544) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 7674674278363839266836) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 1008926174237950042) (lf 1319063) (lf 1319063)) (node (lf 1135012671898730652) (lf 8855446047466539712540) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 860285394758287372) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 1062947375842476068) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 891813885987192880) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 9298023783451228373008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297806) (lf 927837188803641390) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639378441600868452) (lf 1098976173398679602) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731956877) (lf 89619861766160) (lf 7674728341350577111096) (lf 9731956877)) (node (lf 31339638579221) (lf 102258474123288) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 8265096208204882935862) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415221) (lf 882782497342357516) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550627475) (lf 107214061633582) (lf 12550627475) (lf 12550627475)) (node (lf 12416630952) (lf 1135030259721961496) (lf 12416630952) (lf 12416630952)) (node (lf 53332555767837) (lf 131955623329876) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 8117450179329202356244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214797329) (lf 981863889643962384) (lf 2214797329) (lf 2214797329)) (node (lf 869299194305118368) (lf 8855256902879259574312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258149) (lf 860290892853379092) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 936856480001851428) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033271307) (lf 3375457) (lf 891820483057057840) (lf 5033271307)) (node (lf 15839084684) (lf 8855401004873196158992) (lf 15839084684) (lf 15839084684)) (node (lf 132505178595473) (lf 12214255668) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 107212852920344) (lf 8707908139066776682552) (lf 12013707411)) (node (lf 64325524299797) (lf 1080963973643681816) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164759) (lf 12483231802) (lf 135804116164759) (lf 135804116164759)) (node (lf 138554908639444) (lf 801722100888141844) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 85837127663781805736230924) (lf 1135007172595253302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001394393243) (lf 783712105122873372) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520860) (lf 138554572243056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056891) (lf 9003056024455457079316) (lf 1056891) (lf 1056891))) (node (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 125357547602052) (lf 8855364989270316662824) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 105015306240036) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 1099008059235991588) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 8560226090190170095654) (lf 1138823)) (node (lf 100617059360903) (lf 819734300642934800) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047094341) (lf 7822239238048180518958) (lf 7047094341) (lf 7047094341)) (node (lf 131957033582820) (lf 882798991828877354) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321394720907) (lf 3178869) (lf 1099005860212703280) (lf 86321394720907)) (node (lf 62125695688745) (lf 981870486713761816) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206034056162730178) (lf 15033172020) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192074449) (lf 990906280049344592) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954848892909928580) (lf 138551552344088) (lf 9003002007648207601732) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 1135012667535654936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991317) (lf 123158187999296) (lf 991317) (lf 991317)) (node (lf 8389615731) (lf 1098959680723877908) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414155484147122316) (lf 15033720928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570810909) (lf 8855301932278463594524) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397716005126304) (lf 8855446081551400173658) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067577) (lf 114354578391076) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 9002857878166480322602) (lf 4630814725)) (node (lf 57728185999397) (lf 7822257235954015617040) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 8265006131814288850990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 127556167467056) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3383707) (lf 9002956961756329164850) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 819750793317302296) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852499029) (lf 8264979114614571089974) (lf 7852499029) (lf 7852499029)) (node (lf 7718199347) (lf 6567707499954620760076) (lf 7718199347) (lf 7718199347))) (node (node (lf 3825410069) (lf 981877088682983464) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023605) (lf 1080980466318344216) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407855771) (lf 9298239982621621616704) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 9002839851673342902292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269903) (lf 131952335061104) (lf 1269903) (lf 1269903)) (node (lf 516151) (lf 9298239962830412316700) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 882782499154460684) (lf 1892547) (lf 1892547)) (node (lf 1157563658807279808) (lf 891813885987192868) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 990893079265738800) (lf 13356032135)) (node (lf 15772016811) (lf 119856431841296) (lf 15772016811) (lf 15772016811)) (node (lf 6510223439) (lf 8855401021365870575662) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 891817741928415288) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14026940557) (lf 10939924496) (lf 9002893914660080746552) (lf 14026940557)) (node (lf 64325524299827) (lf 116553870114840) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330671253) (lf 9298167919530025418806) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305913909) (lf 1044912086343614476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698373275) (lf 1335348) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 92369446043676) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890978005) (lf 123159664394326) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224653501) (lf 9002902902068126203924) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509830161) (lf 1134986279256260624) (lf 6509830161) (lf 6509830161)) (node (lf 1153027620231119008) (lf 7600923341861002149928) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 936853735786283028) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 1044943972181000228) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10403029131) (lf 3490145) (lf 1044942872669356080) (lf 10403029131)) (node (lf 1433647) (lf 981863891657768976) (lf 1433647) (lf 1433647)) (node (lf 131955422773392) (lf 100063611633716) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040911055) (lf 945863680263340100) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 100066497314840) (lf 7748515319844572790844) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 12482723864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 8855392020763685584954) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 891794094777729044) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914386186381) (lf 1008908582051905594) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260044443) (lf 864776894657495068) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 8265105228598277226574) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 846767993437601828) (lf 1007727) (lf 1007727))) (node (node (lf 10773348927599102173218) (lf 92368640737296) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5839118407) (lf 8855401018067335692328) (lf 5839118407) (lf 5839118407)) (node (lf 15638257831) (lf 107758515421220) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 936839987327270950) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 9003056034351061729318) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1080943082922737680) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519692063694914) (lf 819750797746552878) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131957033566376) (lf 1062954526829281322) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 9731940485) (lf 3375481) (lf 7674674294856513683506) (lf 9731940485)) (node (lf 35737416572945) (lf 1134992876326060056) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056095482002) (lf 954876376337989684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419314385) (lf 1044950569250971730) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 116558702747780) (lf 837759151358033948) (lf 8560226107782356140102) (lf 116558702747780)) (node (lf 1515577) (lf 14630469656) (lf 1515577) (lf 1515577)) (node (lf 794649) (lf 8265069192104676802624) (lf 794649) (lf 794649)) (node (lf 16980599027) (lf 7305712375291212873748) (lf 16980599027) (lf 16980599027))) (node (node (lf 778273) (lf 1597560) (lf 778273) (lf 778273)) (node (lf 106115557187741) (lf 116558702215196) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 9298240000213807661152) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 134148203610148) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 846774590507466800) (lf 10000375941)) (node (lf 128105521160359) (lf 837748703581650960) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405666967751) (lf 116559910174766) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 860290894866645042) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892968591) (lf 3506559) (lf 9003074055346641010738) (lf 13892968591)) (node (lf 133603213598867) (lf 927837185984806936) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852433429) (lf 116560447045686) (lf 7852433429) (lf 7852433429)) (node (lf 16443662515) (lf 9002677717688710758412) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 864786796906020910) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023593) (lf 1080981565829988376) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 119860592590926) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 7674692292762348781588) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564823) (lf 79168327057424) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 8855220874082240544808) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1044940126306500620) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 1044936275599491108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9664774276) (lf 3227987) (lf 882808885621522480) (lf 9664774276)) (node (lf 102816082649227) (lf 138548129792016) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 8855446057362144362542) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 1098983324787834936) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 8117477220718175928376) (lf 1204243)) (node (lf 33538930286629) (lf 8053489688) (lf 33538930286629) (lf 33538930286629)) (node (lf 990909030104334484) (lf 864793391090106426) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676543674628493180980) (lf 7453313345080875483148) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 33537050976269) (lf 837769597188259894) (lf 33537050976269) (lf 33537050976269)) (node (lf 94902964506261946789871642) (lf 6715398554930970476572) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733455517) (lf 123159932829786) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664395965) (lf 8707800032884510294036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813469) (lf 6862891436130552741904) (lf 15100813469) (lf 15100813469)) (node (lf 680003) (lf 113260972589096) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 990873288258060308) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 1044949469739221028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624270987) (lf 3309923) (lf 1044943972181000240) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 9298167898639304491024) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020456222141603906) (lf 1008908577555300404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 1044942872669577284) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 107215269134360) (lf 8560181066288524214332) (lf 1220629)) (node (lf 30239992635415) (lf 1008908577555300376) (lf 30239992635415) (lf 30239992635415)) (node (lf 712789) (lf 8265123232001670463546) (lf 712789) (lf 712789)) (node (lf 16577781975) (lf 1062930883167944724) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638229) (lf 12886237248) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150619963546) (lf 1080949679992504348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 9298140911126400680014) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 945847186716147748) (lf 2105595) (lf 2105595))) (node (node (lf 1368103) (lf 756683910288834576) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 1080956277599633448) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 115461539381284) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 6936804525309719674918) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p30147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86e0f7821a880f0f8c20344fb8b0613ea27cc58309f113de2c184f6862b0efc18a4319877e0c62164c1f305910b0e0f982c2858f07cc163426183e20982202c3e3080910061f1840088070f8c201442d87ca10b2217c3e5085d12761f3849c89e7160c27944f58b0613d21e8c3bb07a10f4e1dd83d2879f0eec1e745958afe16522a0c5810a8114f62c0853c8a77160429d453f8b0214fa854c3e52151164e2bf85928b2315fc2c845978afe165a8e1c1dd238545862c19160833307cc0cc484f877e213a26dc04109b50fc602183f0a427177c37347dd91461f72908c0f10239483e2da86e68fff228c3ff482191462082906c04f0385482e33886a2a41317941f952078ca2195c2e25205817602dc01452038ac616520afcf1320ce057c76a5201894e12fc25d8f4ca3ff0f04059811ea3fb072c1c391fb827a05a28fcc0af038547d62ee861a8fcf210c3f34bcb8e4a0dea571c51b0a26140459e4aa58cda19ac2e248a191462282198c33115c62a9c1968aa495c70d041998bca86630d0c198833f15c544567a984a922290cbe19791f4a3ef052404d818e997b1eac32d876497a30f9431e85c486fb0ef41be432f865e0cf41958bd0865f2f741978cbca3eb2bc45598329162947ce078849ca3e30b24014825f02a60dfa8f7c04b044147b62ff85fb0f2947ae129837a856b07b415a51e9853a30ea24dc3e701e2126a8f3c72506f947963d783d2a3c70f9c24d421d83de17dc10e437f877a0dfa8f0c3bd0e4a0dfa8efc7970da61cfa8eec1db01420372147c3c1051d476e1dd81dd079d44ee14586758cf219d42e24c7783d601b412843d78f6a0f5a56fd13b15be3234636834118ed3236195833319192b7e89d8adf159a0cb456851d98f321cfa8ebc03123ab174c1f4484b90da212a8e9d15d02151f5643687d4a3a3178c3ae86e6a39f21343ebc8350fad47362d985b50e6145063009140a397041c0b4444f8afe11b405a844ea39311a40eb80a90f9721d444887cb0199471e3da81e507a9471605980dca3870eac8e0c7af07a946fe3ce83c4a37b15dc3d284690b1146ee0f083d4a373174439b864c8b331ed42cc51b780e6093a8dac25504ae10ba408c8a71021281e14b82a1140d16662bf81e50b313f4e7e985d90baa44727e9cfd30ba23f52183c3b7060d46ce0149145057a0c628d8c07b085546be2c191470052051c0e151ad88d211745284809916e20228d5c8af0fbd1c7e390871f0b89087e0f7821ea35301ec216514183de45028d3c3bb07ad44d62c280bf2269469603d842e891f1c9c247853c8ac315841d6876aa34718e42e251a1907e21de43c8876a33f1c740a28362a33b0ef4396866b0f29466e2bf85650b2946662c083bd0e5e1e521f7c04307dd465e0f283d683331b2407d82c4832f065c0d68198a2fb169c8be864ca32b0b7426380e50219464e2e781faa32302042dc85b70b6609840a78028a31f19c4353518d807e04528c5c0d701494626077803f030e04528c3c7250f2946163d58762a307192c8c0c8870fe545fe11a81f8a2fb2214453887aa2f7079c01781fca2f3189c32451778c5219228bac7fb1109211e4238887913a221a8b9c24500c945ae01c916a8f7b1ef444c86de909f1c0c0998318908b213c4538844a2e319fc23b516f802e003c02f516d909e229c3f7516b81ae017a8b4c5d7006a131c1f451678d321a4c3ca51658966039c08651638bb20bc40fe51618e0604cc27b515f821a45763fa87d3911a1f4a8adc84f114e1f028acc04107dd455e33786a6a2ab06c40d7828f0f1a0c6a08fc671051d0466391853c80cf047c008811880cb019c0068064a2a315fc2cc464f87ca4542325c64f0b3a192a355d14f02291a9635287830d55454e313864ca2a318f4042842ca29f03b407581c2a29b0f842f283eea26b19ec227428d87820a323b6c5850cf6114a3b5c76b0efe1db2403c1f3226900160028003100d220e2c2844e9027229c42743f187c20fc2400c8a710011eee3dd8882900f189c21047fd8ffa22a440947bf8f7e201a8a5c64d109e229c44243f18bce0fc226dc3e10bc20fba1f8c4db07e10a261e0828890a70f841f747bf8f7e214a401c7fd1152200a3fdc8a70ff5201644e8804a29322443e55147825a04c40145145825e04ac01443d587760f528a1c6a70bba1aa28a0c057044144fe41488b711550f1e1d983c6a27b03bc16246ef80b2016c01446e98dde16b4374513ba27644f419d832715c544f689d8cbd064a2c5289dc33706420cd457844fd8a2a144c27e8b40a2731a2c34490eea26b03bc35f82c4a26706bc0da8194a2632c946b485091ab542a60a4814d085d0b2e85482cb213e0b5c87442cb85c60b2c85a50a9a15243141689104930f0c2c1a6494b883643e20fcc1e703f125060f785b50576088a46ac941226223547e582cd2159250689a82e305960b7c7d848e5a2660b8c16f8f9e91ab0b441738fa2919b23344c388d5053a2502466c8cd12960a6447251379f1e0b6c81f5131a26244d689a82d705da3e8289acfc305a6429a502c29b054a2812899cf8d05da4172898cfb321360b6c8645109a2121a243429068a21341ac3459108a25b44b4897c46308b23502896cd6708ca296a466c29b054a2332895c04f00a6070a894c29b054a284a893c03f02393d8e25284b51ec5) (ReplayFast.packedGroup 6 0xc6a90cc48922c1050e0a1824ea3b30e749464717817e4862367c6cf0e2e4762968c7c910994a160ef9284a59f01041f052a3877a4a8a966c03b236600a2965c03d07d94b262fe8406a58f196c35351a183b24682962c1e30f5a454295cc25925714b0e1e3816b25831f9441f52bf8cc602ac3e7524d8f5a493295ec7b122a1463e3d5865b231d4a36946825307aa06b40d89288a5771e2492f52b9857200a295bc7b3237548be3d6922e8293051c0a486ee86cb04f41b252b5828e05240144365871e0d928e0c1e123814ace0a3811103254ac63c087870ed14abe3e4888aa55b1eb42ca52ab84a609aa954c65b04e94a9e37d8794a54b19a421a52a38e520df4950c6c30f294a7e3d983d4a53b1eec3f8528b82964a2a94dc04d00bd4a66396837ea52f02a433287cea52b094c92f81b723c14a4e09e838702d54a461ca879d078d199e0e4928f071e199a065c0a90532032a947c5510f361622946c2530efe1e0c1bf81b724bd472614e91c8a517094c944d25f0f120dfa1b2c71b06c94a1e2a0819906f94a163d88596a507179c1f9527f8f3a49fa940c7b30d5149fe1e3874124fb226441c527b841a0c6c0de811ea4f311b493bc0b523b948ee05381a3247547563d291d5237949d602083eca4e715642ca5271a28a0c6a937c0ad086d49b622a8590a4d71cbc2a052698cb21712933c09f013200a2646c5410a7e12242b946678e3604f41da85510f3607342bb886f10e220a48d5889906ca0d8c0b4816b0e821cfc646806d0c521ac40728649110a2004408887b049e0ad437b866710f948a63319228a4670a640549232a4cb00fc0525233878e48cc06552638e52053c15f8380a473199414d9238a4c302cc92fc253051948e691c88950d1d49763a087e78fce22ca92dc1450e3a0d9292cc2b90629495e130826ea4ab02cc8ee52538096087a928c5f7043d493e2f283eaa49b077c2b38596a497077c8a8524988aa1662923c66f016a1aa48a1921708a1491630084068a531c642945243a3021932920c1570e5e14fa91fc10302d148f63c684f8a4770d94123828ca473072c91bc7a7078d48d606692338f9a20fa918c0b3051948be2b39220a45b1ea41e3522b8166486a8d0c7a9078e46842c45229815610d2913c3f7086d22564208894a44b078c2ca522383c64542910c1df0b29487e8d98060a43b02cc129921b8ce20a3290cc67b0519485e2fa861aa40717841f551f1873a0b1a8f5c7190a4d47563a091bf913221c28dbc3bb07ad46d62a18594a367011c02481c2a32f451418c5195835622023e7c0cb0d1e1f3c44a51938cde11428bfc01700b9458e33786a0a2ab02dc144513b8ce20a2a88ac0fb0d920b1a08ec00d00320472646c73f0ba21d02503c1f323e123061df91b2917f0f0489d48bda402445245dc57f240522de1e091ea86630c94646432f86620cba457c2a3140d22b61d991be91530f648ea48a78c5646da451c7b30d4d22761f291b4912306cc8aa48798f62465a436c03322c5219e0f39192908700d48ca42b38b9e45fa0f6c1ed056507d60f381f487930ecc1e4424d83d60932128c1eb04a1093e0f5824e8b1315dc2c44309876e0c22105c1e90415081e0f48206841307a4104427f877209fa210c3dd08410c161db830486070edc1814361876a0d82140c3b9050107ee0f381fa83ef079c0fb41fd83ce07f215bc1ed056d0f161d983c487d30f641f4448387be120a23fc3df08fd121e1ef848689030f7c24045298af214a221ac57d0869210642188409063210c4184825908620923e7c8430f9d06ae43c81aa8fcb21e43f2485b90f2216a41ac87910cd1f3643c87cc8ff320d43fc47c9906a1f22435c86d10d51f1e43687c690c321b4430488f9122223a42cc89110b1202e448880a9033228c40c4899915e22b2432c8af10c920ae457882a902f22bc40b487d916e21f23dcc8b70f71215e45b8856905322dc414481d916e2072446c88d113120ce4468832904f22344134869913a21a2428c89d10a1203e44e880e8f8722743e1480d9152203243dc8a710f5002e453800a90bb229c42e477d917a1df245cc8c10ef922d645c877c910322fc3be487f91761df243ec8b50ef9169e43e85a690f721ec2d347ed9102169a3f5c87f0b4d06ae3f681aa8fd31fac0d547b98fd206aa005c7b900151f7e0e685770b1221c445787df027a05a4456871b0e7e21bc45b882905ba0d8a904c04309ae0fca1afc3b506bd0d8e1da836286cb0ed41b245278af2149a21bc57d086d108e1ee8422883f0f7420f448587be12127b1c4bd1ec50f861f0920897970ef45e541198b0204628f2c3bb23c90f5e0f283d6a3df07bc8f74bd183e22f428f3c3bd23cd47ce1f391f2a37b075c8de521583c247128d8c3e5236146961f291a4a2d30f648b4517b8baa45ea8cdc1df2335467e1da919ea3530f948d443ef87c20fba8acc3e122b1123e2c0848e823f0f0408f428b87820a2a148c3c10521114e2c284528a73160429c43ed87c20fb21f9c3e107e50fae1f083ea88570f94215442987ca10a289ec1f3227911362c2844c8897161422544518b0a114218bc3bf062d0c6e1df831a863b0efc18e449787ce125a1c0c3bd07010dee1de837a86f30ef41bc422183de0882111c1ef04450b060f982c0858b07cc162449f87ce127a24cc3e70931)) (q (ReplayFast.packedGroup 6 0x4fe634d8616a7ef3acc2608ea8a7bf4f7c2e785cd1be94f7e73e85db1c0539b69ef8e6d1c154fd641087e8a7e716cc32f47bb8f7618429f8c2a5053a30ca9f7c63123514fa61df83bb15be4fa2385c70b19354fb61df83bb15be0d3472953eb8b761b9a9f4c34d1be14f9e112834a9d170ef41df8e8527263902736ce6d1d1639f29dfc07904c13a2e9df840b1d154f96036808e9cdb4efc20c84131cd94f8e1de83c127c318f40428260a7bf382c9b983c1077e16a40258222a63f4f446ab931f16394f762908d56a7b718ac21053d9854a0a7461853d7866233229eac00b0fde07ea9e9ca4314120a6c52d53d189d244c4283850f16414f3e2d9842ca79b0ccc68d53cb877a0efc9c953c98bb20b6c0fd53c78a1e148453653c594e227542848a7ca78715f405681aaa2e310c40619170a78321843fb53bf877e0f049dec60100ae088a9ddd3bb0e221c3475753bb9cba1c2472f53b98c6246929dbc5e107dd4ed602f93b3802e02929d8c7ef0fee1fcc40987c7110e108404784610c9148262f09208a75f01bc3fb87c701254eb621c864ea75714ac8d253a9809a101a9d3c0730c56108a9d2c06f01254e8e35e86e4a743148c2868d2ca73f0ef41df80fb0d920b229cec6310cbd4e6e2f09372a7331f0c04753978bba214a9cac5c90d0e1922606cc8b053230329c9c6bf0585320e1c38c82a55f4abc049539180da024a9c7c01f02354e3639986ec98ef18a463b47c38f861fca9c5c5df0dd54e263ad86e897031af43ad86ec96eb2ddc5ba838917014e1e3b083aea70b1fc43dd87f3110e173c34386490b4218429c1c3bb27030efc1a6515d8066042c8ae81faa6ff17d4203537d8d6e03a4241537b877e0eec56f4e0b877e0eec1a68adf1c154de60fe86dd26ef22343fa53758e66056c1d75373807a214a9b8c5e707d54dbe35886dca6db0efc1dd8348a6d7012c10d52bd88d64af28c9c46f23254da61c988aca6cf0ed438d887c82530e2409486f9055e0c8418388ad26cb207441b53618b6a10149b0536383e207bc1455361892a13ea950c6c725414d7e37a82af064e0c129aec71b0e814d6e79790e905e23eea3dcc029240a1ee29acc03303e94d5e2f39158a6ab0a341478257042217129a9c78109f14d463328467053a1a429a7c46d269b1e0c8a8534b83c611c495e53498362220a9a3c6330cbd4a9605692a4a68b1e043c686a2a5eb151438c879b039a4a3c1cb92f4a687055c397853c816302bc0588028a68304f438d8362a5bb079496e533f8e020c7299ec47722a14cee1d383d4a6731be40948308a66f15440b55335905622d2999c551100946fe8df8742900b0e3c402533189f2364a6cac5210a123652997d14709f11f8e44787e2a65b0ccc09186f5061143be99690ef0e1a4492996c7090e2243ca995c50b16794ca628685231b1d4c9e28e851116714c961da871b0cc621f2991c13309f54c862a28a9ea63f1484898531d81f203d40e1531b892215ba98cc03d00c54c5e24484f2a62b048c0928cc0a6230744988531383be15942c9531187261e7419a83c4a61f0efc1a38878a61b0ef40a581c2a617052c1bf5309949a117c69153078cf602fc22852e782524b9a974d2f911a948b60ec922ca57f118c6b6461f8c3e297291dc14b23cd187e6b484691ad9152609f85492395187630e85a90c3d227633d8717017e0a3c44e820f0422101c22951d58f4a075c95f51bd82521be40d58823060d085e05d8217051d452624484f6818b04f41da81c92292059c062814382861fa28a4c7e102871f7409c40cd819a35b40a18d1a8f97178c37346cf8922137a341c67b25d1190e144839f837a0c720a1c143073e471c6b491490a8615142a68d630c863542322c7b50b29050e9818cef0286150c6b485450a9a358c6a883a70c8705341ea877f0a7a122489841439936050c9818d6882871c6c0eb8469237a21bc1d3882907aa0f3c3c181430f9602a491d8c48828746f443888990d9e21bc414871b23aa190c3228577076a26744cd879905460a743418be910fa0d1c0a18cc8a6070e9c8e340cd9a36033452e525d82d2068409c51c98202071c0b440cd9ada033498091c8a4931c643a051c9a60a45228dac29d16dd45266b491bd23b2472462440cd9ada326c98187b5019a46d48a447db90561f6a8a4cc9b175207245928cc919de0404157871b027a0d8c1ebd25d02d1033664d8d6d26061ed48da83bb19364c0c1eb834717d233bc5d482a307760f5c18f8c9b027a492459281c9020205a43f087e30fba45240668138a60b35a42a88ba8a60735a42348cef0f321f7c5d45301873a471a97fc03b00bd4bf6095831490eb216443a519f855e467a97dc2af06c54bce09492f2a5f303bc16052f7826613e297ad1bf0e7d4bce2bd83b50df20abc18392f1904a22e2977c0ab0152313a976c28f041e085c1a752eb8cc248ea974c0bf051d03360d380cca5cf1be418352e580be4b8e00c8114a5c31b640838f6aa5bf05440e152dd8f6a165a96dc347234e4b663c0878325a54b5e3f3816aa4bb1f944174805827a1c6c92e816a8fbf15443ef47b984aa0a3237bc3b510521ee41b18121055a0c622d3c1ff048e0a2a0a1c2af0dee0d842d3880502860d8a946c20d05160a243c6928c8d071ddc34191d4a5ab04040918138a5a70834147928d837a) (ReplayFast.packedGroup 6 0x1c60ae807127d20f7c9c184a103da176c01b84a11cbe176c01b940f1c1507b62ed803707d221343fc82510696372a0aec07127d20f7c6da8e411c1637440ae82fd2706394a0aece0b2832039416c803305623a140ae8e6103ea039425087ef0fee20443ea82b5021a1adc0b18e75099639e20aec03305b203947058203040d01c69f4807102ba07b2158c5d90d6207ec15a824d90221fba103c24d0fde07ec2cf859b056a1ff4103424d8ff62044241420384c650320f6cdb507be39046e882d9078207b460482631c2a502c70541ed9ba212fc25c8e85049a39e20aec07127d20f7c0f68da7097a0f7c6d782031b56039416c85db006e0f6470583bd077e0f046388c7d18120ac410081fb0fde1fe40ae420381ca0b6425e8e0b077a0efc1e08c7118fa080c60441ed83da12d40f684bd1bba093425d8de88733072c96141ed84c607b46e382631c1e0b645f942498216148c36e42038492176c01b83d903d2080410193d484a30b6412841ed8bb600dc0f68dcb1cbe0d2a087c0e9021d0d2e2ed8037077e0eec0fe81f9059a08941a58dcc83db176c01b83d904a20b640fe81ed0fdd09462ed8037077e0eec1f4884d0ff207f40fc82e5044a0d2c71e424d877a0eec0c682058ebe0eba087c6b7090901c69f483df00e238fc7308dcf1b6600dc2ed82d9021e1fdc42582051cd222a425e8dce84974f0c4404205806e176c71f8dcf05b2043c3f783d92812384c0f684b10986131c7318e65170239aa0f6ce0b03d20ef41df83c118e231f460482b10495043e70581fb044e389a038d3e907be06cc0dc80711b6a36bc6d3818f006e176c16981fd0fde1fe4087415d9c1607a41de83c102b9043e07283d90fd6043c102835703da36aa102c3d91c1607a41de83c11806080c00580691cd907b670581e9077a0f041dd82b1070e30140aec20504061fb4005862100d20982087c4bd16f501c69f483df021e37441ef8e4105a6382c1de83c100e238541ab940b180501c6072803305a64f8ca04862b1ce23a0431085ab0b760f742ea81fd0fde1fe4408815d0e6601c20aece0b03d20f043768e850d621cdc3f682b5040a303a038c03305a636942ea81fd0fde1fd43f98801102220cc44380711c2a18ac31085b31c56191c343867f0c2e39f2038c0e51c160ec41ab8629049a094415b8399073607b4323827d04f601c435986b50f4e057417f919497e7176c5f8c0371cbe07f2087c3bd17e2043c6e582d318fa0d5c5f9410f8bb600dc1de81b303720eec1758c7d190e0e1c1c481fd16f632a43fb81930ace1f54653851f021d2fc65f884bd1b952fc61698bf1097a2fca5c0c5e317012fce2ed80371b8e50243158de50c4216ac2dd81fd0fe6221c8dc864d271a37a25f8c2d306ae0ef463d48a5908222925b9c64104d92ab66e284c71c111fae1de83bf077631ac636838716e5120e10385a305690f7e1ef84831b524e7c6fa83bd077e0f041dd82c125f20b0c00f8dc50b6a1ab42dd85ad0d7e09847048deb155a2fc41d7818d04d21fac70087351c0d2fc67048df51b8a1ccc3f5c2691c0e18a45f883d91c1607a444487eb0c8e17b433f86171c052fc64259168955b0ef42dd83c104c237ac7048dff1bea37142588e0b1be60bbc55682791bd92ab61de83c1077630246018c0509ca0e241c38c0f0ad22d72433c7fb0411120e1ef84830bae37d2241c3df077a0efc9c98e0887bf0ab41ef85db0bb23a2a1efc3df2822504c556886717e6504ca0883df155a219c6d3939f1b7600dc2418e0b044e36b2433d39f1c1637644338e9d17e2375c1138e369baf00dc2414bf1a7963aba433d39f10ce12c426393cb1d45219e01b939f077e0eec9bd886717e20bc40fd87f70faa375c0ad916515be396a6ebc3bd077e4ff41604bf190ce00dc6eb8bf103f61fdc3ea810d02b64ffe01c93b4a7fb004400f80a497e30ef41df82e517e1219e4338e0a908f0fa44238648a6f70efc1dd8243069537661de83bf1bc20b0c6ec85ad0b6a3734121861a9bb34e7c1de83bf2726382c114831f1bb200dc6f493fd095e07ec72fc7f710960fa2556d37b1559375e06f93fe955b504c01b941107be4e7ca0b8aad1b76369c2418bf3a796370a556cdd7006e4e7c1de83bf01ae2ab472d848317e34e4c72f4aad806e4e7c9e58aad1d3a120c7574aad837e1e140d9878f048613dc27191511559120e178848303f52ab625e8bf117e614245564dd781ae10546eb53f98bba4fe2a0bce0b044e08941df83bb06923892a09d411273e0ab47058e751ba200cca0b9413090607eca0cc2271c55120e35784b301ce1fbc3fb87f510ba1f5444684830216143c36e541785e23a2aa0ac50f0905504e1568e8aa8230ef41df92f884970814125887aa81f07ec433c22704523892315c3bd07824efa1efc419055a0ef41df83df25f23a2c1788dd087bf4e7c73a83df1b6a382c2f6822b055a07a41de83bf07820b0497c82c31d16037c00f8dd10d5a16ec01984b304c2219c70a87ef10ba21ec24286290c56149474093b91ce1503670a940b84f238aaa04c3bd078218cc9df540783ee50168c086489b7336ac9f18db8a8070a743245401853a0a9455d53fd85ce0bc46e64e6d877a0f049fd4e0b9c164ff473653ff81ce0ef41df939f05921afc75153fd877e0f04120821ca7f709d4135863304c1))) (q (q (ReplayFast.packedGroup 6 0x1f0c0fc5249827e4b5c924534d820204e28b6c1e32699108e8b6842282db05b40cd816e8fc31b4c3cc87e10fca228445891df0e861dd4a21544b806607e2a24c45522a149762a1864490e707242a891d710e621c43ee91ab24b9511e0d08168a8830bc4a20544590424f02a21c6870e2551062638bf2a87f1e6c3ef543d880a02ec144543ba856015c33d9320a87314246c94ca39946287c22f8caea86f053c3774f83847208b47c15435a86a50dc4df8327138150de199833b142d50d65178c9b064a2752873d0e7193631d41998adca1cf439c19d832715dd439e66c832516a127e64fe89f913f711744fd4fd9a272439c34390e4979f2ac45ed832b179d2cce285851716653e9e59f83f7165d3bde7ec8ef705ba3e9aa19c5570c8950c601e805ea85f012427d4bf795622ffc2878bf6a85b055c1c0542b80ae087a690cd2108ae34baa14c817103d4cb63d181d1265903360668da2a84f0da416353278a3e4c9a535c9d70a3629aaa12c1071e4d4bce38d92f2a847148464d4f5f8a4230da7aecf5f1eb92eb65d68d889edb148c64d4f5f8d161a247b64f5d9ebe1a1c7ae4803801e005c0314209900608229b2c67b08ed3f867f0868926c93f867f5868b1fc14d963438fdea65b4cb49b283c49faf102c7eb542181e6070aa0fc18b00cd50760f091a6a8374c7424f456d841a0c6a04ac43b0c9d0246250856c800702540018090a83301343e9541781660a22a0ad413282a0cdc19a8b50a82b326c1a08adca82734d4645833b1625503e142867ca80f076c0c75385809a10127eec4671fb94d562ea9406849b1adc1264c03805e300a310c02f0c411ee69b187b8a5db19d49aa51bd8af646f294bc0bb25d9230614e92968b831704460420787be081a36dc5d10db54cde11a9384a3ab11848ea52e1839a4cda91cc7a7247148ce0ea9232a527154c97047df871a1f7a571c0f7252513f657184fca30f151c8c3540d805e07e28a5c033229536ce1de8db2a81700c41f453e78ba6454a945c3a12515032e0ea80ca9703132c5c053978f66469a961c12f25854d060209396a5230e3c9a0528f83964a428ebc1cd251d22ee3d688ba914f0f648eb41eb83d6229a43cc3bb10f121b60f3886ca32702d48c9503ba07609e480b53dd835a06dc06e4ce399c64f744be838712554f761c48395123d338e4b8898d071e24825f8ca3519d6117c67144c38bb6130c5f853d580da4f46314824ea78f14ac21752f78e064bda9e1c5f10be61e5299dc1dd26754f0637a830690eb094c6e545898b1221d421b53b1829a14f29c6c1df0b254dee3c687890d962a929bbc5b70b5e185a9b0c05508054cae0da81af03214ca600c812d26c14c8e1218064a64317e420252df80a2070a6a0d2df14b2116c6a052df88ca115c52852d1a5a211942318a5aa5a329642338d66a587084c18d45ed8bda082294ed29d05b20bc485a529d9ec20b6c7904f1f9e3e0b6c16c8f569e3f3c7c17890b09cbb397485e82f11e45397616d82d91edd36d6705822b04523972103c2071b694a4e0dd81b9246b4a8416345858b0a02d40e1490d83de0f8c300871e9217242c48685c49b1f072c0ea81d113752eb6994932a90d321a442f49ad935a14244d94b93953a04145d64b7796ee2e4c643810116152e4e083810315a12dde5478b77020a2e4a27ec4fd169a13f42818d8ea2430abc17b4fdd815648d27adcf5b1fba0bc4890527d87524702922c6730b89474e3c488828c8b079432251b98f061e243b145818b024b7a8c3c13f230d462e0e68168a30f07340b5517183964a4a8b3c4331a85459635e849ea2bf012c02f514b85ca07ea385c2e90e1544c601c807923153a2e25986dc9d0b2fec22b8bee9d034ddc0fd4e7d83d609e44534e798bca456236dc7350db539d63e493e49ce30bdc40c882c9cd303bc08a42b3805e0aca730c3e925a2024a72fc8130c8d394e2e781f89c831d7c3764e3d8096018a715c3ad0329385635f8e1381de0b1a1d8c5db0761375e2f393728aff38546eb857f0b06384a70ac57f0b0644c2709c50f27b91ef63de88489c1f1afc1634dff8b0616146e74dd79bae15fc9e84df5a4fa1cf21cdc037073537ce18e834c9b772d3c56d86d316992d266dd8df3168a15445a44df38a8e152c5a74deb8d7e1b9a6f4c5e526e537761d687689bb31c7499a919e9baf160c58e4dd18c6210a26e7c04d080537363cd87429b971cbc0ab837e908f189c2e988469b8f07bc1224dbd80ae49126ddca9726422a626d9c7ab230d36ae9e393c490c31f5443094150215369e022820899530f341d74c7d916a31c6415836298d7459c30b4c0980de189c9d847d38bea10123e2c7d30f89300e8af917a96f718c421648818b66087a421c63d085d20ce94e81f88ffb0eb413a47ed8c4e191c35a91710c911ad6037808e8d6705342a0464780de189c210459f83ce167a310d1d322f5167e9e0886c890b1c0c99144838b5616a421c840507bb005c21643b1806e07f215bc06f0c4e452c21042b184b2054c1bc424d81d20b4c15b824d03f9081e2ed80371b5e081c16982cd1b6636c41028dbd096a0ac41cdce5f0697176c01b81f885630efc1dd93e684a3089c0fc4205877a0eec0c58204840f2fcc28b8c9a84071fdc42580370bb60fa20fac523176107b628e8c9a82bb0adc421838f0dbd) (ReplayFast.packedGroup 6 0x556caaf878d0632541c122555f8132035ca8c95592ab606d43c68df3847a37caaadc1f301ee1bbaaacc0d70f06488caac49b7936e262414d894caab3016c04c80d72a324ddc3c980cf0f2203540e195592ab555762dc85bf0cf9556e6e38245228a014aaacc793019e1e4406a81c3069a555e099931eaa7b45841a6542184da50840f886eea6ef035c3c1951324464ddaa93c7a3078954661f1953ca6ef19cc33b80cf01ae035404c80590f261e443c694bf26ee16c4377931d2a3216048d2844d09ee101aa8cc12d263d50863c987890f2209b4a10954a900b34c46d08d071762537c3ce8804a9bf4c146d05439a60a35c2181c1230605363637587629a5354646c68d2929be549a6c6d5191b1a50e4a9b5519aa3234a4a938507161a0a6c5614d298a42143c69455199b1a54dc2849518aaab009c1635103a2061a1c880555385363122aa8cc9b2a6e0404a8a449189221502aa1ceff05ba3eba5bfd2b92a86552a5b8c6bf05892cce5bf8b71166554f61f285b728e302d422645bd8b7a322c66e838b172d2e4ea388b92aa5f0b6c79244918a7e12442b95413a82654bca9e405380a6541aaa7c1d9039a074c547554d8f261e443554d859936148ca964b7f96fe322c1ca8cb2966734dc1cb8b9689ff13fc28685230a32361227fcb33167213fc5a0554b8c6e0982aa4d5490a3e1474a9b55499b1a148ca935547a5ee4c7aaa2c4f3263d550e00f82c6aa834894239553f8bf21002a9ecc9b066a54dea9b8b50aa2316a4a88553b9a4e0a6c6295539a1923ca416e909aaa2b54545cc5537962a0a6c5645529aa522c1aa96d52d15a154d657982af160954ce0e581d115360a6c5435471a8e2041c59c55318dae526459d552f86820cdca96cadd05362ad2a95cb232a530a6c55e552796962c4414d8ac4aa4b52345905523a65e4c7aa90d2c30b814cbea5b932eaa3f07cc2e282bd24cd2e3e1c2839107262e3aa8ecb11038e2e525d6c4f9263d13f627e9327175953fe35f94feaa3707c4137551998b20a6c6964d299a523152690c67d0c6e09ba0b7c39129b64b040b74d1f9a42347c22e8d0e85970b2c64d55178bba52faa8acb6f05362ed2a89c7930f121e443c193c3297e54462d5867c9a0704fc09e8d02aa1f152c6af550d8dc646e2816cfff04f240b22dec5bd16fe0e1c64045bd87220e145c645b78b6e16f25b8d50d05360e441c98b70aa1b0e441c98bb6aa0f1e4c3c487910f06541aa85c635085936366ce8d3105363182694cd8d053634a203bc07700ea070aa84c00d001e03025fec0f706d20b025fcc051080914165fe850517f1541e8f682229217141c48555058c6a46a2a81c1ff0501540626f84e70d7a1b9aa7fd4b309c5498e013802524c62a92a7ec51f176153ee336866f270a1e34552932909f202c40d780dca9f319ac336866f0f1a01649c294f7048a537411154f7869a08f4242813329660c72a7ac1b7070153ce08094d4a9e3146c62854cf835e533aa77d13f26b9306661094d5183153b62458aa4a9d7048418e54d58e32152c09f94d4a9d30ccc6004f5f9ebe30eaa73c51b14cd539628d8d24a9c71e0c8cd4ad98a162b62a70d19b28dd289e28d8a26a9bf141c59f464383e207bc0f98642a9bb1e34961884f02664c84a5984faa9b7072c1c883c48d97124c3655479824644841579479102953662da85bb0cf9535e2a0864f070153560b487e78fce477aa69c57d02460312247c55d091d53461ca871b027a0d9439e81670baa4f92a22c6e711a91fa6a2287e8a99f06f406e54cd87160312a65c48b09ed16f62de867ca9931b843b154c783de07cc18b54c5863a530e88a9160a983154c1ebd291071e04f41eb54bf8be2185aa5ec3472839491633b9244a8a3514441f54bb82661214364831ca973122c098c4f709e604c420254b787ce0f8c27954b582660c748b094b383e60f9c36485c4a5b70d1c96d820d112152c601c8062a95f07c40f79416a95b1d7c37454ab891613caa54c48b22c1529e1c4871b0da21cfaa52c8ab23bd528e19b8ab4a943145c5a6549f866a326aa32c4f928ca13caa4ecd710dae3272a4dc541036a13ea6c4c5190a3e148c6c454998da21b4c56b54978fce05a2a4ac6d91935524e38d8360a923148c5fe548f8a3a2c92a46c5231ad1522e20e8540a91320841835017a1ca436420690ce9fbf52247ef8227202d522611a822f1ef9521e28d8a44a90b296429089c6a9071a542cc54818af23762a3fc4750d4951f660d82af185551e640e9478a8f7007c00c80c0a8f320a4181827906c151de099831ca8eb1e8436991bea8e7147456251bf8aa2475c1cb91be9f5b04940624dd9876e376277ec20d0489397672e8efd1f5a3fb294ed29d1fc63be416e8fa8a5e301342264fad85ba0bc47d646f9876e1be49789338a8e304045c9546f8a4614646c5546d8a3e51ae2918d9ca843053ca10837ca8d3158c2735467869a0912a32c12d0939518e0da831ca8c3048c9e04efd9cba3bf278fc7a50fbd3bde78f8ef6a8bf156429f545d969614745a84d1f88b2347aa2dc37103854d3e0f1934ea8b303dc0e15457841a0d32a2ac133063507ee01b81fa90cf219c3f754538032017a6d3c5ef1b4d514642d8436a89f06bc8a8544d81ee509aa21c1cb072a22b2432c86510714f9601787c327c94b5e01780030f87)) (q (ReplayFast.packedGroup 6 0x201428f89b3136920160e382670a3e022432c865b0c8226cc402926324cd181e02c85670cde19fc02d80c3044a1e243c18607078646ec0f0941d24fa0e741558243101a1a943f880d701a609bcaa6864f2a9655648fc801f026a0b04646852315a92dfe2068ef6965f2e146398cd72826334a56ac56f193653f4a1c81011ece3da475e8efb0b925032303c5230c0d26de3cb8d328c0f181c2b3496d93120cac4b646078b6e181c02c950728ce546c02d86970c2a26d6a7d931e8c0f0164337932100b602642db931f0c0e147c4d94607a28e48f22dbc51f1369159e4db80a103b6181c3168ad50b6e5444aae81490ace362a56ac783136e4cec050956d2a9126de4db86072a2e18b402d80590f06198456a81e31c5652f4a9b934f29b216dca88955d0cfa17ec85c8cdf2a5a0c7c5bf933f299e04cc22a8eeb15362b1c5978b131f4e02b43d1945129b53baea9686091dd52dfe0f18783061a2dfc1358c3b01a602c42cb82b9270d3bae2fd81e30c5a1e0c99f81bd2a9a197c72e875b244938ae3038ad51c5655b4a88951928b22b52715c0592a0e545c99a4ad58f062b54a5e954895ab26dc56a945c9b07507456f4ad5936e2b5481d94d900b2541c303951700b61e0caa491bb03c249f41ce826523a249bc6c194731c563baa81dc46308b22cb2775c609207538ae0698f1f0c12553472e4d83969a4afc7754ad5936e517405a89b70c0e545c316805b0f0655248dd81e124fa0e74134954d0cbe49bc06e85e308aa3baca948f1e936f181c3168ad503c626dc050956d0b6e5444aae81490acf197c2b38e2a936f01643038ad526ee1e0ca5e8cdf063e08f44db934f264216dcaae81e32172148c3c68d82a84f1d842cb4cdf8c5a4d3ca894c3b8f261e443c6831d03862b34a1349b78a461e0c9bb94bd15aa181ca8b862d00b654544db95511876544c0f180b508da5534a994c3b8f0652f402c934f264253642db8cdf07065444316865f074630ea66fc1e3047a42e402c932119361e0ca5e805b0f1a09ac5bf956b0562337a85cc05b0132033c8a290b8aa673ccc3458f2ea6ef2b54303951700b2541c99a956d2a2218b49bb95198c5a51e693e865ea8b3181ca8b80592a0e4cd4ab6862d26ef0d34a894cdf98760e2c1c88cdea66b09a48e39466a4df0b0c16094d9016a2b3285cc7930f221e3418e955b03852b563c18ad5283a552256ac31f15aa362e3c1933b2a912b563c1852315a92ec6080871b28f12b5664d9549237652f41ce927d0a3e07d466a8d071b42071c0808123055e49bc9484acf8bc6197a566c7930f2203cca2c460780b6016406182250f0619849bb8d8b078646ec99d81e1283a52f493e839d048609bc12391f92ab24f84aa581bd299e007caa68455058204d45d890b92ada4c84a6c951126e61b9c56682ab16a22b745a9880d1cba3bdc36987f10c0d2b36592879f2a522a245668ae1159e2b541db86f506ca1c6c2be9334a1731e0c8dd839d24fa4cec85c8a9b16a22b745a98b0116961e5c3ef50b98f0646ec1ce927d26761e247758f1f0c1232342b78b491ecf3d9c7f382d921713c7e28e8ada9dd7326c5a68a9d16aa3c7c5814bb18f0646ec1ce927d176255b499094d92a221b9ca8c46078c0e10347ea940d1dd55466137954b003e0b042919518aa53182472e5519993653ce72e84131ded2ec63c191bb073a09bc0f091f90242091ca0e831f24fa4cec2918bb0a88f2df46058cb1194231cca8c8c7ea827071ca794bb19936147c5d88d071b42071c080836524df1f6c09c4d8ba4de2c8c9378d8b288e504aa70c0d32445511e3c194e0a82751b4937d3772a9255b493794132a6e54a414d9574a827148ca09526fa6ee49bcaa44ddd8f121e0c2b38ddca827362caa487830a32466ca9d4d8ba88e504ca2393772a9255b402c932100b6362c937d56d03c6016c13782752ade47e26c5cd8b2ada16dca8d8661024206d40de94cf08aa148c5898a9b158e559c59783b32a66549c2be80ad107e06ac42d813d254a49bc580841d1f4e451c998c259010d362e3c695371b075454aa88d3518ca360c28693309b07326c1c883b32ada360c056857d038e1e2409081b5299e04e40a184550fb21f7409f88571076366428c92a5115a362c20e8da30ac614faa94d573069a04ccab851f98f261e44aa5955923f1511ea239528aaeb55cc1a681330a162b0aa23c523288d55c62858b0ca86f054ca1b5447a6ee5524ab6951129b2016499095372a2a5544ab8957707060e8caba8c3b838e1e0c3c694471876348c66f83b90afa02b409e81430242049427c8d2caaef1e243c187650ed2158c3755575863e55ce13786372a2555c69bb95492ada016c13a83af2adf16dca8d878d04de18dc12c83672ad6544aab6c1e3016a11b406e556b847a0d348a2831ca88f071cab4883b107e1f743f292250272150ca2355698f4e0f12ab3d52d16260e4454d519784b20d9c8cb5563863208f418e55598102552aa8cc1c7077204f438d86f50afa092aa89d5130cfa17ec122537781ae4ddcab1809901ae5464aac80cf01aa4ddc37785990f261e4498e81b50f1a559627b931eaab34ddc06b95592ac71664ab0d55f0a461474487555f9366147c48855598f26033c3c880d50386016c9bb80d72a3202648a38599263d4dde06b9519013201649bb9559036a) (ReplayFast.packedGroup 6 0x1d9a4c1c56713063d9c75e946c930714742b38fa71502147c585494f8a422c8a4a3c94f14052516160801923f123861c5838d17350af65658299162d063699f8d25057a1e0c470933f057a1e0c0c685671a4a4cfc15e866b03be25149df826c928b1e4c3c8814b236628b247fc65b1bb9238634a924a857b1e0c99f933b1662159c15e8b111dee274215ec56716621e0c99f933b11c223fc04d80a3128a4514a4d8d250cd619b43c4878d1306528c13482670cb24c2c5528d07057a08f402694bb128d260e598856714b125164a288de928f345c14c8c5491ff1e0c99f933b11fe2b024a2c98105322512470c8e1128e0a644c154a38ace349433788ff28fd26de3d189b6989b02ac0548c4ca93734bc53e547380720292a2ec39729a951660d783d4a8a3148c5cc416f820205ba9f8c299157947a603c826c986b30d45044d258ace1e0c99f933b158e2cc45378c6528a2146c8cd93f123d23492a28d33f0ace2cc43c1933b14de2b1ca108c64831b063491054218a36466c522541385d63d82560c34d15814f163c487830ac61da43b386e10a1e30749e28a7aa80323343c487830ac61da43b386e10a1e307450693c58bf24bda9d9d3f1250f4a1c6924c6783a2071c4f04c3d987a0a64633528785323142619c2a5053a30ca402c1c702022012522d28714894dde872870921d14a1e533829b14154836122804b14590af61a6956b00520af42e24a15942a293a598c51d1661461e1c68cdc983b18b45a3c65d0b892b06122804b2a0d253e56082a5183923a64a788e89663161c47f80890ace147c4ea8fa715922c54337935516622d1c9068b54968f1e0c99d8a9d19361e243cd83970fbe475c581886f10e20e7442b91ab07a20f549529187068e06b420e9287168d483632d947e80a71e4c3c88053241a088a9aac45f1a894d3e68d829918912e665cc829916dd34e663482991a7123fe47f878326764cfe2b393fea66b302c14e8cae8fcf1e8495f8a9b16022d4c09e85510e361f9c97052bf853a11a45438ab90fbe2b2a937cab5053a2b72931c29d183d315e8b08c5695033e9c75e8a80a3f3030456651e9854a0a64a78518da7fa4632894d4db13b30a6c4ec4efb8a1e291a69bc3410532528a629c0fb0939304e2ac8762972f2e5c6098a4d06762712609c335066e27525cbcc9b14320d044df4ac1982632ea47fc5f10ace34d430a8697172e23fc629866f0f1a34dc2918ac09a6f44a458a4c538532314c29188f098a7314c58a4b978cde1e345cb85231df52e5e337878d13aa23a4473850d0a322a9453894b914d12d8e5cb829d16c530f669b829d1879314e14c850d18a534c62348d18945b00e402f4a238a4229ba501ca23140628b247fc66f0c2a17c43c68d311b124c7c29194b7026223fca764c13853a304a5c9cb93153a2ce45aa8b0303920abca6049ef8aca4a124c5c98b07260e544ed498b93de0e44510498985320754a938a87072a2b2a4a7c98b0532253a4a6c1ad0b2d23fe4c48299129923ce47f829911e530ce28d8c32a3a31e8c3cf8a4aa32f238c14d88d2983b0a6460e4a038536280a6cecd9d1401303660682a5053a30126ceca1f05362862585cc61053a367249fc985053a24fa50aca1505362a0a560c8ff11fa2a9428b850b161652e458648f18cde1e3447988f1154a145c2858ac129722b0a894c5990cde1e342868c53053226244c58d2d0a322a94a5c8d2698a719bc3c6894d129e316455285192972314a77dc8c511862a946d5c5170a16272ca5c89cc97631b4c5d84d358ace34ae6328523158d317e349951698af36ac9e28f670a0e273261bc521158d291e53d8a0d948e283261ac29b148529be61a8a6e94f729ec14e82991a5530d662f82a5186d29ee61a82a518ad29be77d8a7a948f291c14d8a6e9a63159c6988d350a3a42e65888ef785322b1269ac51d13a134c658a89d49a5f318414c8d30962b2c5414c8ac898bf34bc14c8c5e98cb3bdc85c8d350532319285cd12923d13bde77b8a80a0772bbc14e8ab69f4f2d44564829d13a92b1e5639401138a0a6c4de4f699496287ca6d89ea986f0a7461b4ac79626274c14c8ac69ecf2b145a5829d13a13d7e7b382a5053a3d7a7b3cef70a423bee507829b14913bde8948a4c9dd7138c27384890add3af6291851f18c20a7453e4e2b98aa31842848c5898ab14842878c549b2f03c426e4d8b802600840524d078f1a548418c95551549337e00693b299ab1e243c194c898b736746d185511769181e53e8a850aa227b22dbca731b2e0a7462d45678ace4d2c2db80a10f064cec02c85670cde4c8498f86072a0e337c3c1933b0d2e519a303c0590cde4c84335866d0266181c66a4cdfa99e48f22dbc567269616da56ac7890f1a526a303ccd301b61a5406980d70f261e440e1860704ea0db4aac45b78ace16dc3c194bd00b219bc990866b0cda2b54669931f19ab1e34a7b94dc99a7185432c86a495ab1e0ca5e8ad50d2e53e498f4ad58d2a035ca8d80db01a6016c3c685af15aa181c66991972aae47e2669c5ad047a555c61d4b858c4e4d5256ac2750132035406794208b6f16dc4dacb250a3a2c82303c0d70d2a09ba2dbc5670f06181c32d85b723760e7429194fd1936071c080851f19aa3684a6f8d07100b0abc1eb45b78ace181c02c805b0a46196434a94fd0b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x19846398123288e0e741ea81ad06fa0ab40cc94611046216c0d58435027e10742a08cac87af073c3c18789194204041cb850f29aa35dc6bd85b7199a0d1c1e891a7109e0e740d682ad222a0f5c67945b7839e04041cb94d51af6143c6bb87830f1a146c4f28d7519e645241ce94588a2b19bc6d08bb31962360419d857d0a2a32c4080833b0f121e0c3c68cd702465334684839d07aa06b40d7837d0332143c27b8d908a2b36042be8bb30f0632c4080878d068e0f448d3839d035e342418c94cd222a04948b08d908a13074c0b780cd0cde159c3c48a7d14fe28744f4833b02020e5c0e394d50a1e29cc53685091456283c1ce81571b96193c6464509838e04043c18789068e0f448d3884f073a06b415691150fc20f5e1eb85430a79074ea4785210b6e05bc066866f193635c49aa8ba902020e5c2a8879b03a61e0c3c687df23ae21cc438831f23560f448d385090a2a05a41ce81af19fa33e48a48d028b6f14840d24589a22a12120d2c56714b905be066866f0ace1e240d2816f2172159c066866f0f1206940b785231a5d0be63308437086a0fd420e8ad482df1e242b380cd0cde0694330816f0f420be415e858916122a3c56880ab08be1b4c3ef91d725ea2bd44378b0f10ae055c21a841d0b6d082e022820a8b6f141c6468b0c8b1334dc14c8989150e2afc41f845f10ee475a17cc6610ace03343378789034a14840b7d54f19362c545cc8d3925de04041cb879b0aa205bc69193090b1221cc1fa8adf0a124bdc696416f8aa21e6c1cb8101066a05bc0638872834b08945cb81a5149229f44e889b714fe28744f48d8f1316549c369850f0202146c41d883f106e20e453694d514ca20643f28829113229cc17b82f909120ab4a688a3b02ae535a0d2c9c70a422972066c1a50ace1e0c066933b158e31944c185b70a36466c94345b78f064cec63294e3186507161c99186834b159c3c180cd2676319456381a50f064cec61b41a5a84229ba066c5670f121e0c3c680cd034a0d1c1e891a7236e0e0c1ce83a9038a06b40d78319055a445462b85b71f4e49bc7b387a10fce4afc0638a9b16021f7c5a945b78b6e21fc465829d0a422eba465c52116d521fe8da8bb48b6f21fc46588cd020214846828d9f07ae53542a1853d0b6d23362908cae91970a74465833b020214846318c2b0da639c494848cb8a424cd243fcc9b1616040443f8d0b13be368a43fc29d0f4a11a461687df18d11f862908a3a834b159c6328ac711962524a7281a5019a159c3f08ac712922d8c4658c65144630342b38ac7020224fc632833b119a4f144ec83830746291c43f8cdc9293232c2b38ac718ca069406687e1053225242878a7b0a4229bca7889d98ac62772465c567158e31940d280cd0fc20a9414e8b631ebe30cc6068567158e040449f8c65067623349e2856307060e8c4ee8c23148e21fe2bd8fac8fc3159c56381a518ca033460693d9187a2ccc68c81cf05322db4080850f0a36535453d8c5124323172303c553247d06962b38ac718ca03348e887e1172e06947b489eb107e1f94a73856718ca2b1c6ce8a4b0a1e283408088e30c0e28f48fe85430a422774537460791c60e8ca008a22834b159c5638c65034a521c2b380cd158e1f840d28f5f11a631942b189dd1df506962b380cd0fc221fc0d28607158e36740808b9718ca4744894829b1ebe20fc46587e523fa150c77d89d913bb04cc2b388cd031a1e0c3c692f7299616442fc843f183a348243fcac718ca0e8c43f83a318ca0a6c4658f5f2802276628d8a0a90ff234c7af9401290d1f862b38ac718ce31940668a151b3a30d44f58b330a36040453394d50a1e29d490c8a0c8c0f27644f041a5940a28ca066c5670cc22a041c18d35073a0ea430380cd034a49bc81d83b70dea0c9c3f08a9b16022d4c157871b0f2e27723f0c79f053a4afc5438ab915963d9c157871b252219144148543294906960d28cc7039e0a745af8c0118223084080833b027a30642908c1b2866305c2a987e12395069633083b706661bd44f38c9914422edc5c68797055e1c6ca30881f104220ac43f81a506c528860e7810113ca343428d852129aa33dc68294331a0127960808123066627924f3c6f50cc21e7c14e89e716ba2d8428d852116ce2daca19948116d1279e14e8333039e279c28d8a170a42040436994d5144219142a187e102d204f46138557185128861998c2b28fa4484a149460942f0a7460349e782460ccc6078c2f02022796157813d299a51843bc89db98e2207a066cfa7019a498c66c40cd839e326c1e189db053a2ed40668d0b1b4604040f282af13bf316c1eb49db82460c946168b6f18d20abc0809291299a20b43bd94888c0f1984a1a860713b6274c4e089bb137e270c4eb879f076e1bd4157871b13bb4a44416882b104222d40d493c093b7181c4ed89dd142e28c40e38521020228aca6a8a292866289a4edc607286a276c50f89eb142228f45d88a8293b7198430386f5286a1e7c290851b141e19145108a3713b627944ef85572902279a51bc543038e286c08087e129aa05a409e8a370aae28e2510c6f5144229ac5208557290229e2507ca7f147627a45078bb11439181e7d38c9b145e27b451f8a85038e040415783d70a8619143034b17a9de0d92540c9830ace471c5638567238e148c6324a038ac6) (ReplayFast.packedGroup 6 0x233683d84bf1e1d232e01f84cd2421231635786de9173265c23189988a0b1414285851d17e921fe43f88958a3a147c559487fa9222aba43bc5630b2d21ce307860d1ad921c63648c5290df17649f248598ba63f4a412c82520fe102c83b48258826106483747a1904a1e8483b840920fd2096839907d081a422237bc6f7104920c680b84170822432a412d54f2a39206e3c685f9026254fa3f3c1d1121d1f869938d8929422cd23efc7a707911a3e3d3868e8f43104420b906e8f2325b4488432d86820cb447b4743912a48da3a0c255013209ba37bd54f03a2072c54c45b784a6052c1d0837e8acf094c1d1826c8a1302241354503a92e1d02248c0d7244510de8a4856e87af054424842f98bc637aa15ed34f14b9074e4ed93c0834b1e4c3c8863704c2556403e81c283430ed437a8327055e22e44128831031b4f04066c1a106c502b63c180cd015a4cec28188ff034a10dc15e8b1511e61e5c17c86410d2a4a144f7854303a60634a4c83d7071a1d0c4598841160e075469b9368886f148c05681a50f0614220d2c567034a271a17cc2f9086d069629181a48a2b0e3466d418d819a19643498783015a4cec336866b031a1e240a583a106fa0fd42e282bb1581140e05687832676159c28189c727e22c1a281c0ad0a061e0c99d85151a2e0a6462245158a0614843c180ad0a134cec9a745038ace121652e83f78a42296217cc0ad031a0e8413a416fa5ee13fa056c0cd015a196c0b7843683a72ad414c8ad082df063405680cd0cb60e8c13a40ad82de03342849483015a03340b781d30a124c3c8e38383073a21e418f8567031a07941fb851501520ee433785030cda19ac330878d2a3616dc37b87970b3211542428a93151223bc5458a8d0afa171437a871b0a1637643be8a95152e216424982f8890b1e34335866d0cde0ee405486f70b6e198456987a10fbe242447d848511f11f7e337866d0cd619843c685c52972019c374937b092615c49498b2915d22bec242c57d09091e861dc87a10afa142c57e848515d51e865738af9165615ec24246f78b6e2a7c570891715e62c140e495350b8a04f48de8b432972019c3748b3b2a6250922dbc913153a326c5788b030b8a07245c982af027a52e48de8b408a2b19b44788ac887ef19641fb450983a602b42848299160d14260e980ad27e22aea1ebcaf505322ae2056c1d302de033433785670cc226ec4de89d513ae27241dc857d015a4c3c8e389bf13820e7424289c2815b159c0e989d511862314066866f0cda19ac3c680ad1b561712056c1d30ace275c4e28d8f019a2e5c4df9369106e202441f885b0cde27244de80ad0cc2334c1eb8455244e2732281c2c1003e25120e9c0cd02de074ca41816f03a6471c1ce8437831a159c1fbc26f22de552a0e9c1d30ace514429189ec87eb07c413541d38a46074a1ebc0cd031a19843c686150cb22b0413a826f02660ebc12383672a060c720faca4f072e28620e9d34f0ace2e5c2b380cd0cde07d450980ad03a629341ca879d11ce15f447481c702de1e0c3c683c5107e1f941eb845519a62a9464d810107ea29c48a885910a8605a40d7813f09ee124c53b43f58766071c09281ab0a0604fc2c88a690aae29da1ebc56703a629341ca81c70f3a0f1441f885b10761f74066866f03ea284c05686610f1a10dc1fa8c9b02020fdc53884f9024204e20faca61189e0a6469141d39a722a120b7c0cd0cde06342b387890f0605bc0e981f5169a2b6c4e88a99165a2d3c6dd8ac5189a07241cb857d077214241ce83d107aa06b41be8515063e0f5a28ac455018e334c6f58ee88a132b6c5a78a99072e1e243c186610f1a2bfc09e871b090a2bb41a391a70dee06b40d788ab0632477c88a85430a7a2d22242c71b0f2e1bd415788b510564a421ebc3b90afa2b6c1cb87970f121e0c33083d107aa0d1c0d681af15da1bd41eb8b3d090a06641be8aff027a1c6c1578c7c890b1e3427b43d795da2b6c3c4866107ae0df49798afe87af2bb43c48661055a066497391bd104604fc42d8b45291610d20fac1d31ad2325c19d8ba5019a07d422a8cd30a12031c0b781d30a2a06343378d690ace325c08086d3072e143c1eb839d1aae12141a38ee71bd6213a242cbf113ca33121ebc7830f1a0f543f38ee9035e1b9ca65931e83eb074c0fa80cd02de074c284866f189a14546b481cf0f0619843c683d7063e0cec19983d1234e32846058c7307060e740d7857d07721e821ebc0cd02de074c28485150cde31346b481cf0f0619843c683d70b6e040436983970a1e1f7c1a383d1234e0e740d78319055a445417b881b102a216c414843725220fd42428cfa8fbf03340b781d30a1214543378c4d1ad2073c1eb85b70202143c1cb857d0f1a1f7c1ce87e1165e334465b94cd024213dc244851b199d1f861cb89e519d51f7e066816f03a6142428a866f189a35a40e783d70b6e0404369850f072e1e0c3c4878d07aa06b40d787df06fa1f845978cd122921f9e03386e91e911f860e78101072e5354287851b13ca33d467d914919fd1f7e330878d055a066417b881b102a216c40e843728c20fd427d8cd08b6f15f43cb87830cc21e3460583b90b6e0d1c1e891a707060e740d787a198fe0c6409e871b055a44541b1882f10b606ac21b812507ea121465545b798160ee42be87890f06)) (q (ReplayFast.packedGroup 6 0x113e2ba922303c61e0c3c287ad0b264c742d285710932127422784510b7613b485481c294f3105473f472b8f621eb453c872b08ce2baa574c455036245443d88ae895d736643688d9a8b4b15f42bc85a51ae529e65318a770da229e2574cae90afa15e42338d3f016a295a574c5791ac12b9e25d8e7e95c314645a24ad98aee2b562bc8d5e9597037c1f54ac182ae49aa4a6c7ad12992afe6ad8d5d0da235222d2c57d0af216924a6c559129a277a55dc71f0f29225e56a844a8e57298c2338d868e4f1c9c39585c490d719bc4414869aaa635b2431c0b508a1217e02183f290a315ec2bb8d568faf020c21746498be61bec2e245af9a8e1b446a245a59afa1b446bf459f808201ec05244ad87de138220fc4bf1bbd092631885c481bf2ac406f85e10bca092420d8eac849317842e385a9083638142078e8d275215e42bb84552596092474f84c909123a9c39a8d5f1aca1eb42c8424989421abc20f84ad1d4e218c42e84d70fae225c6f1803305e2039c12445558ab64e3206fc0df156112ce26691f2895b15e42bd86af08fd037e20a80df083639fa240c0d50b09037e20a80df081e39ba20fc5790af61abc256841f10d211fa20fc5790aee1cd4256855481bf10546fb85a51cee037c6e984b30b3e120206fc4150b4a39dc22a86af0bba3a0c6fb8da50b6216bc2bc85750af65064026803b10d636dc55d802901be121c42f8851083e39cc2238649229d2aee02694190aee02e403d88830f0628b49119524957301ec014486b8d5e15e42bd886b0fde2174253847e8b4b177420a8e831bee36942d885af0b8e16a42ba8a3f009a16946e9803b01e200a403480771b6e00bc4358c090fee1fcc73987c7110e02140478e1708ce45da435c03b1572275a03bc0770c93035451645a5882a37dc43684150bba3a0c25f85790aee1fdc2d2886b157639ea310c0790051169620a8df700660bc42ee8e83097e16ac3f787f70fe6204c3e38887083e39cc9d58db70b4a29fc291870d0c4239540048243011e030c03245a5882a177474185c70b4a19243448e2c95771cd42aa407580ea01ec441441f8afa15e4313841e957308940314ab3846e452a558cab1082a3a1a558c41b27363ac2240c5790af6039c2404aaf81e200a254fc7b10b212a762f283ee9537135c0e942b58d6e0ad254cc7af07a11fa62558bf284a3176c12840e388d2118465040e181c6038407287e8952f194c9344843810a210a54ac46f0166047c549c05715252a26895822295032a2417882db1e39299e8db8a671502471c3d9920b0ce2099411e828a94cf1ecc3388a8114ce1aa2549c60108092a3637f84f895172a0c64d4a899dea0b747d24a878b6616ac30d4a85a5420b0a541c52315b12a068db934b264529fe2ec937894fb1b44a4a4a7b8d8a1b043ca4a758df61e5436284fa94e7354c64986d31aa129c65bd864f016e0a32537c7d30bea2fe402b811e94db17dc1104a6b8f2e1c6c1b2913f0e7d299e238806494cb1aec35c879494c30ea48e34a4f8bba185a526c655168d29260f187b5234d291e35a915b0c8d2916235866f0f621aa2520c021085d28fe2768055080d27f62d485ad0262519424e8019080927c64f88bbf13fa0a645ed49bfa76629124a7c94f137e08dc1188f72947b17f43ca4a3ba786185a390c5ab0b761c824facc0d1b3927c64fa82a5053627c24facbbb053a27d2390c7211b1928e69b18029240a012c1474a378c122f22519c2270466401a148c1ef052128c6009801b00c128ae273916509bd28a60ea87a71fba0f1a513c5b517f1288e0308047009a11424a7d059129e3e32028c40700a2220a258c04d00c110a6847907709623c520e9c04307d9067631c8428833706740cd81d2819b20ec41b8821105203341834a218ad21daa50ac7890efe1a8a507c7890efe282c3514271811209c2506d10920c9282e30986150e3d281601e8e3c93df189c9ca416582c2059478649ed8bca197a1a1c3e3068527ae867841921c920c680b883121a6102486d48fb97820a6c5ee46378c6e23ea465c189119521de3d6887690b3190442c49e9839e319a4f3c6fb2995277e391945e93bb0ccca3049db8e0652ea4ecc6fb2651275e2ea940c93ab1c0ca2a49cd8c0250aa1d2c3a524752186073886093874164826840d209d2706026942e937f3fe41148f9a937b17eca1d49bb887e4c824a7c22b1fe123ce150829b17790d0e2fc85c4867f253c6b6433d91e60cfc19e8d1a867f0cfc1a18b06936f078c2cb494f929e359a4d6c70d0e22425a19ec33d164926ae06b86a49223004400c80629217242c4d689109217242c487850f1355242e290890a931314bc0ac48cd919a12ec25e8f168fff035c13a423b84761ffc41d498396ae2f4c1c38bd4927f24fc8868413222124fe20c840b223d244e7ef891288af24fc89784571a8525b6009801b00c525260269320928b102c20c8415223d22f645e9201097a12947b2493fa25e359a48bc293188d087e025821e9213242483448f991f23a12489cf97211208ac7fb49099f1e08ac7f948ff95622a9c14d8aa091f717eca0748f997ca11745ef467d8bf210fc33e407380e64f6a47bc5d71fd923ce5548be906822f52478cf2b1e6e12bc79848ef8b9e449210fc5fb043d23a647484c7096243aa474d0d70966434236fc6b10dbd) (ReplayFast.packedGroup 6 0x181432294668b4b16943228aa68b4b2fec5ec85798f661a8a0cdc327055e066a0c6c81d10520632267c9cd017e2a4a24bc14d03be156c0c9444f878219e43ca444983b602840ca4425954a1aa21f3c5f508010f9626a937082ab1eb42ac859082a305540a8434380722ae206fc0df157e4dca0cfc3a7253d037e06f8b050e55037e55f83430f021124a5b8455033e125c1f2878315fe037c45c85c5084a220c05a92d081bf11541a18781089252dc24b8aff033e0f943c1877f01be15dc227848907ce10942bc444f8f561b92224c851033f125c1a187b50f5a1ec42bd84cf0b4a35646898d5d033e155c2248d48833f037c3668779033e1dcc2bd8455271a2c745d08341072a113c6fa95268b4b133c2bd8d5a8aeb213c43891608a6707841e7449795b2125c267c3430f5a1ec41f2878101be115455f86e5099e2be439583fb0c2d133e26784d5160213da227c0df0d9a1dec0cf87730d0a1a24299444583c6164a1f2c3e5092e0d0c22287b101be1af42d685b50f02115427b8617035e164c22793710e55113e2da85ad0c2e037c26a872a888b15dc1f28ad487fb533c27b43e587fa0d0c3bf80df0d7a0f9429e81b50f0215ec2bb84f71aad0ff61a184550efe037c35e83e50a7a06b42c943e58aee0f942ab952487cf112c55d888287cb0d0c06f87510dd10d0e06f845506860ff41f286bd0d720f9c56c8af109ed0f9e06f83e50d7a0ff42ba84550b5e111453c43e5957e11541fe85a507ca0d0c2ba857715d6113a1f2c3e707ca0f8c44b444fa48a2bfc57d87270b8a109444181c1089e1e522d2c34315b115e657585c487fb21441a1d26d07fa0d0c2ab8496868715ec1a18d4907fb11548a881b107fa06cc2d2926d0686037c2ba84670ce615e49b889931322353c395866f0bbe2bf22bcd26d0ce60d0c2bc8d4a8ce715e42ab8b1f0a46358a2d2d26d0af211542d28557244629dc29189ce8b4b0d0c06f85790aea11548a89223035e06c40d98a631562236a224c51b1639107e0ab872f06f90d0e1a184a101be4dc457c8af30e550d0e20f8ad9068606c4a24441f868606c422a9151068607042ba80df083e29942bb84550892113c22583e5132e2afc57d453387922294389444f8f0e13ac55d4449816a07040de857508aa1e5422483e307f6037c2bb8455132e1c9c2f185df0d424b42224c4fb0a66112a20fc343037a1e3422484f887fb19dc1fd84508687037c2bc857708aa107c227878d06861af427b81af22a22b821a1c78d296e19cc25080df28ca0ff42d285e707e6004c1a145a581be26bc46e9244889f107c06f857508aa220c22885af07f6037c2509371089e19042bc845515b2488c8ab85a4935f15e42bb8455002626bc911805e889f0f9406f844f0bc618c4520444f89423a0c25e84a51bce47cc750424987ca178c124441f889e2afc20f45af94ca1af4565441f88aa11441fe83fb110610941f280df0aea15dc2d7841f0b8a2bf4565c6b9037e13da20fc5770026107c4cb934b00bd16be1f286bd0a5617142c88996889f2afc06f84550b5e1af43c694b70ce619dc22785c4957f037c558c5e711bb177c39545af8f1a29e427b844515e1113e3378577083f11544cb89992446119c46b40df88aa2ac406f841b089e2bb4565859122a2155c0d885af11ba107c1f5888315ea2b9a46ec5af15da11545659151036606c40d7844f0b22155c55f80df0aea264c4c88b0891b7237446d8b0995fe2bf43c692451607124c27b4afd8e4e1e5444186fb084a17122d7caed089e115456585910aae15f469d8ab1089e2bb422a8acb0b2215642be85ae959711542278aed157e1e045818afd08362ac42be8acb1a762b9c582d41915f12b2e22a844f15da2afc3c08acb1607155c8a48b01835e164a57ecabf15da113c06f8afd07de0fac2ab848909c12bf622a80df089e2afc3c094b715fe2bb43d88afc95ff16d42dc83fb15f52bf630b872a957f15ec6ad8aed089e037c558857d0af6115455f8aff0da22bf42c891510ab206c46bc841f11052bf65588aff0da22bb42bd87ad1ab9107e20f8afc95ff2bb4227857b08aa2bfc2ab85910b261ec40f18a5508ce356257fc57b1a912afe576844f156215ec22a87830b2215642ab8abe883f12841f98043096e107c29584bf094e376a0a8c15100512bf625d84b7094e39ec2958e7695f749142258451084a06f454685c495f3103c20a8e6e95eb19bca5f4af38bea4ea2578c1b5037a474c2a04aed8aee5492575c90f0a4626ca55dc1b7088e1502227c44f15b129e627a84f3037a1e34228444f892e2aec22a844f09ee06bc8a887b10f0606f406f937314f12aee22a87810f1a45440d88aeb11062aea575c44f08aa1e048a881af09ea0f8c91186ff0df61e3406f8579148218c435385a495d34b041e24a419482171224bc5790af63552227c44f15b22ba42bc8455092e1e0c3d885a503c6164c2648a7981be15f42bc84550e56185c2fa84511a7d1cae20d8a78892f2b64574845507ce037c2bc85750af6488c8a885a503662aec3378a7b110611446aa899509d60fec8d18794889f2b645748ab10af21154227872b2496125c2b88590892f15e422a8ab115b22ba422785a50e5645440d980df092e2aee2be85791a7d125e1f385790aea19bc53d8451092e13ac1fd89951575169652b84671ac1))) (q (q (ReplayFast.packedGroup 6 0x373c9908c1928d62d2a60cc3bb0f664adc1ce8c18983b078405a80dd08de359a550c9cd1542311460dc3bb12220134a588dff0f6a471c8db956d073a373c9908c19869e48d458a4aa1982e2f042918aa0982f22544e68353146530460a9933097ff0e249ae48fb91f62ffa605c0b508de037244ac61d0bea5064540861b08de450c3d887b311e2302c44a8293181f147c55e4c0b988a0a4c5f24bc9900609825a0c41927d928ce5198f8316812f160269318977314b43984a119772089c5084bb99d9208d47604a818cde252245cca81117124ee5dc8bc4925b24ec496829b12652ee65e4829b177118b6316862f0f292f565ea82991779232649988c9053224b2604cbc513e60a645dc4bfb8b524fca5fcc67f16920a944fb4b898e0652d250fcbf919162e2450f4bf997f228641518bc497f30a8415289f297ef0ebc1354bf58cea1714319828c97e30c44a2d4bef8c5a18cc9184b178f36154458b4bbb8d06542c5dd4bdf85420a7c52d4b4994862d245ea4bdb8b564faa5eccbef08be2fea5dfcb1501f703ec8b04bbb8c9e0a2a5dbc32f1fb22fda577c8870c952b765778add06560c946454bb19fc208cc7ec4b9b875e09d25ccc3a723b52e5e234943e9627078c06e4ac798ca2b1c28d89be95bb2b741908b1297270c9460f4b89853e2f225c0c6830c9d2dd61cb8ce096df44248814b6da1a2129c86b4aef98ea2bbc19a8cba896f3d4c25b8f4e8c4307c402683e3007218825b5c2790c5217b4003824e8b4b03c42d24b6996d208bc11a8f8496d33fac113901c96cf2d3425284b509762d9c11782271fca3f9c5c08fec96cf2d9c11a901920362e0480f4b679f0e3dfc5c08f8096c715cc2b78b618a56138a5afd31b0ae52d761eb856e96a71364a0f4b4d969a3de41178fd0969b08d41139010961f2c3c11a822720252c3e7ed822f1ef5292e2dd8b0e942308bc76348af915e292c5084b49854634625a3c29f05262822525c2950526292a508ca11053e30e25a2c0b5015e10b25a0ca331eea08bc7df4a33846a28ca59ecfbf0e123f0a124c6bd04912cee33880ac966b47a413a4b338f021e343544b318cb609b2430c4a910c12cbe3ad8ace965b02cc1474b2b816a19bc237888296534af423581b1110618c48ab4b158e0651da588d04905b23c5a45cc8b91fa92c3e12b88be95f7132c57d4881885e2c2c44045318c7214c42174b0d88722a4a585c8430e2e10aa584c5b50b5a185a582c5310339120e241843910a6003400793cf08092c069cd841321792bfe2f3885295fb42f420990b095f71af4295849c95f30b6c17682f11e352bd657a82d905d642b257acf4905a63c9a578c20d051d2bb609193f513b92b9e2a592488b1316244274ae1801e00e492b4ad984f24f5256acb75171e23845c44acb8bba1a6c32f4abf83164e1a55dc3a907a92ae6157909a956315fc5324aaf8afe1e52553c583254d29f62da85ad0c3529e698f8a7793ce1f82539c08925c10b2695082c894c716b432f4361848e0d820cfc1dd033d290627393c709c5273e0998703109e0c741068352935f00ec55749938f3a04fc2a5839893230d4c18d49178eea0d8a483c7b307a1240e1d48a9891ef2a4c97b48f385ba3e7a1c6c7b3283904261c6810891e3346c2918b0691d323a447848dd94e629f4a4e48db920e240c01442b5856a527c59242b5866e0d0456940e981d20ad244fc5cf03ed2056318842e8f8b2c1c9e68cb8840f081c6d445d38ba62f5461882971a31174e479891717cd15562dc85b10c2d0ff69c685d311b64e341fe8565249a077c45286e9014215548a887810f8a4b2c44f94cf09ee21c420a929c87fb174c9c68565249a077c45286e9014215548a8878107fa1f1496588db102a55b4a6784f709f221c4a0c929d082e397246dc0a1031609d240ad4b7117207cc43889c109ee4584395812d07420b022e9d38d0aca49340ef88a50dd202842aa91510f020ff43e292cb296e4d2c43388150ba649e4a0c94cf01ba13dc058887101e2397494e841711732a0485782d91ea5174e926938d0aca4b2c37492790ba610547f184bb14e5174e3748fd528323f443848a7314fa35c22e6c5d30b9a175c89248ab8b9a23da452cc9b0a462b4a44fcfcf114a106c44f8fd0914b103c7e6489f809a55b43e946198bba186432f4897963635242878d508c3316cc2d5861890cf16fc2d8865e90a316cc2d58616852307c414843fd813a55b40ef8555271a15948a88781013a1f1440a8011270a16d424e83fc902b533c27c47c5a71a159427f477b866e0e4c36982f68ea3178490b472ba56a063a372caa50d451ae623592848d4310e4a0c46818baa50144eb4673a2de2dea326d14f0b4b00ec08d459b949a1d920b2c6290c99058e0b28eb502c63b3217acb9f1aa615446a642098f8a042a036c27900d906a62ec8e811189066e2f2939c831b0104052406d80da06342ce859b0412093a0c6c1f902821fbc2d08801049d050643381f882130c9c15786f50e361e5c369818d102a227c455912105ea1c4c39f873d097217240cd882d25220d8c0a0860f006607e43fb87d50a4604220cdc6d30e361e5c1578327031a22ac39e86410e7e150c37a889f0e26181440a82f5019a066c45682fb10420c144ee93c1045606a40d086610d0214742d28673162215e45a5467383fe) (ReplayFast.packedGroup 6 0x6c43c183d50522508c47a42918f06170c0f980250b62004c99d83a9022a1b9c94e40a7834215dc4a18c5d03de07c4148892512ea0d749b182890f1a19840538643060225924bac9430522249415281f303e2410c1ab9022924b31a44cc42919286068414881f303de07c49b1913b05121e24a7a8978921f31740f781f12276269a148cc5d03e60a9414891a106ba25d45bb89a30a8e151449283a513510d761528a28852331740f88383052225d41fa826d011219048ea41a198b6250c62e89a518d226c4331857d03e607bc0f894af26c60a2446f88d90f1a1e0c3c480a7036e06c4321838112d225dc1db830113020f541c1890f136625640e7879f03420abc814835d15d90c061db81f303de07c415287a703aa410c8118ff706b20bfe1ad82ff06024652634c1ef03e244ea46ccc5b1286317463488d911bd31a662d894318ba11a423089a498cf3ea47dd82cf1df1236622e88d898cb127c270429183e607c41bc837b036e1e241484c6392aa25741c4895298bb02fc33d829098b7250ca57936303de1a0c0f8913b051206c43c1933c95cf07c4136826b0c8202245734c57a20e3f2416d90aa95eb03fc16e8af498a7170c2d886e6952b07cc0f883a11529314605083f4989f07c45984c4d83e230e46c5826a987b07bc7f94c3983e249f495b8c3790ce09b248bc917060d2bd60f98af51f952dde0ab8b76895330dc25284a91e5530de79884bd21a130d60ef8565032130ce081810516f130c65c09416985f19eca854c2d9ad2351422e8d6c985717dc12091ee89ab01ec93243e189aa0f82532c6950d3a29920b1c3931755057e0b1815e97bf0e3c6474b7783e607c4397838093e3362c1fa48af915e27c25a4cb4917be2dda614c5dd0cbd2dfe0eb88c188d2230245cc8b916fe3972613c6af095e29fa611c725074632f2125c57d0495306e33786a297f32cec3514bf58f5e50725eac247055a524a5e9c341288519a61c791fa849719a41254abb8f5e2aea5c7cf631e9e12a48894b6d89463d324cfcb6d0976129487548db88e611ec348c0b508a5009e20d910e804709d4137839d04c100763d3829b0d210056013801d0046005446d8523133d2d361ca91c925824c423cac4a9097a43da0b4c1cb027e05a20ddc1bb0f2907ee2ed81fa96071fec1054845908a191a54ac14b06f10e6e2ed839a929f2c0c54a488189c61d7c26f420b8bde082a3b6ca33129d133e0c584e289272be457a43ab83ba0eac8f243e3817e1db2030ce0f222a03dc08c402b80562ec42498a8126c601341f18061152618048a088fb0266200c2678a9700ca22045954b03872a2b5254acad5171e320a440cb031101133e015849300c2133c540925f009a019454a91dd231e228ca588b9a962f154c5d24983a1d23f8c16f910480c3124c6ff802b15022ec434191ff2832013420285e9036206f489d825317aa1ec4030803d007600e40db947f0f561ecc3d8913b04a6091c320869d04ca063c5a68bd317d62d5c5f28983162d2d364898b4c97ab17f41e088950f2a482c32d8475239a165429684f6976336f43418dce89271874015804d092617a405980648927124c0324b7797f22f9a249c49315260134a588c1a937b397420c88b885ab0b541768af485ab0b5478082d71ddd0b5616a82ef1f6117a63419321051d124e0158dff17aa133c5498dbd137a450438b88fb0266019427b84930bd207844e79261222917a61e085e924fa273a2f4cbf12229124e5fa8bd51b7a45045498065009a52c4031803d00762444401802b137a133c61182a10926037444192151eba076c5bb92191101124e6de813311f613dc54987170c0207bc1e08dff07c6036c0e18c2704a6095c13a81590a6e124c3ca85c50bd232a45d84c2782664c3409984f7222a09d41d389ce98472f545498065009a52c46114bf597aa019402694b117ea2a4c611d56d067d306628f948e982f139c3f04bf587c600ac5ea81ef099e18046de9141026623ec27b8bf515261c5c3198065009a52c4ab680630076200c4de83c11bfe30649e3913501b6305c610c7550e921e5260bc13309ee10dc9869115182e307e64d8c1d8a463c7a21bc4370ae530661f1802b17aa07bc26786011b7a450409988fb09ee2fd4032804d2962018c01e803b09ce2a4cab687e097eb1af45fa4bb195261c5c3008dbd03de0f046ff83e3109e1afc5fa8bb101b62fc41634bf58bc62fd260bc60d1cb92f5601583c11bfe01343419321051e06dc0d880b3243e00f45a68477122500ae015806496d3471c23d4b6788722dea489c41512252d1e5a38c31052a290a587c8471bf52a8653d849c94232f544fb48958d4e1aa4426c5f523e916763d8922088e316740c7442191f60c6a015c9cd009a030c44a8063296200ac01e84710b0e2a840f08c17086202d406e8439084221fa2cec14b27f510865088b4d161e01bc523808f16d21f043e48b6710262134a05859d0841305e550927d009a018c48894b1139a37fc6e78405264216a42d98c190cbe09d41ce8ae0954311c42c38c1710fd23fe23786a491f717f438193a888e301344b694b1112a0f8c5508c17183610142d485b510fe11c447f852311f511c623887b10849306eab6887e9543273460d8aa110fd30663d98c1928392a864e68c1b1542013448894b1112a37fc5198297183a)) (q (ReplayFast.packedGroup 6 0x26c2065c0a704f6032c1ad827d06b2032406f802107720bfc1bd898512d648cc0d18455249a26c21bdc0df0042029c46087cf08aa49344cb40c981920c0662880de83b302d444140c98646037c01091c301be0084917837b014e09dc1cc838512b2233c4ad89f503b211a433280c90fbe0c044a8832b11e90e661bd81f303e200845e580a711a225e44a9897705320754332846901921f7c19b897a86f7037c0f88021014e234c4c283f504da0224320922f13021e945bf4273a45e260206fc9f107ea037c01087ad092109c60538293052e261206fcc4d01be07cc0f88021179609c4490827312e109c606f81f303e200845e58271123e0e1448d427183e607c40108bcb01be0e1c1c8895281bf0c044b180cb01be27c4061897f1872235a06fc1f303de037c7fd82af187a029c14d832312b5037e13880df073205b4053827b04fa15dc01083b903e20d6415782ff16620dea1ccc1d903ae07344908c39118d0dee3d2895a81bf0c0413881f303e200845e580a7077207bc4bb892712d204f40b689f104da30e41918641130226c491c81cb0f4e199414d80df1fe609ec17f432d962a4c7a191cc4f0041068e2bb80a7077207cc0f787a9245a20fc41b81ab034621f2138c02104e247044f8427f897629fa138c0cb004207c4136865b04e225fa139c38b12a909c61388387124509c605381f120420a6c4cc40cb83e607c40108bcb12e5032641e888f107e1f3405381f10d1e09c4065402181920084139827f06460dec4ae43238b8607cc2d8944484ff0fd400d80130142017a010c021019209cc6e381f104da0fd40f79341044a190c0f9801b0b7205b413f8323059a0e647f9905f05fa0ec43f787fb041641842038b1506590e660b68021019209cc13f83231b8e07c413683f503de4d0432181f30b720e64804832d062e4fe447d900d0812402a196c32d0f210e661668225014e07cc0f785b903e20bf413c903107621fbc3fd8811041603a48199035147e0c544a84323814e07bc0f883c71f1d09fe05381ef03e240b48254273804a004c139895d04fe24ac1c88115122a04041cc427f92ba0fd40538a95014225f44758385053209fc21942738c8609cc54a83230726318a191c3f504e6056c3ce831f03e209b4320895704fe1ae438d873d1166210419188ac8d730fd40508a95014e234414c843398a641b213fc16d014e07cc0f781f1086509ce18f837b04e6255c0b681f104da029c0f981ef04fe10ce89b82db078f3e2413c8f7684ff510c41c88990f3a190413f873c8733029c0f781f11e1a3c1c13c8f0284e70dec48d80a70b8616c40f781f10dce09cc494437b87260e5448d43498f62466a191c1d503a2230c05088ec84ff07cc0f887150e360dec4b942738da641b48078279206d05b605381f303de07c4813903f04f23fea010c0c9004210741918643014e16fc0f781f1126a0a4c51883f504da02844338ce316562424565906528324184219898e815339d442a40218646190c0b680a9004209cc49040218c860084671827398a228c2010c64304e600842df81f104fe078c1369063085a4af4433427f8c8609cc0f883f504da418c9f793b91b16219c2ad86b883471bc4a7540a9864602a406489a1071225ca054c0a90193190c4bf40a99342190c0b68273014e1e740d1883f0f9a0fd40448923014209fc46f80a903aa032213fc0a703b2235c05480c884e7029c13b829311920fd4050891883470f1c91687e682db0c8c32180a702b6338c4d083990692068c09e8971126225dc47182930aa220fc41b88390fca202444c816d0eee09fc100830112bd05b63ce80a703e607c4485873f0c821b34139808902da03fc47e43498c860c8c0ad8ce313420e640128013069220bc41f88b111c625c44c0871b25221e6c2a8873f121e255416d88d8921f0b744aa48e3814e07c43ce81cb251e0a4c1fa826d126224e4044864126650d263f286430646056c67189a1073207c41a489810a124b821a4c7e503e607c4471928f107222641a489770aa24b848c5808901fe09cc3208dcd0d9a23f64a98af915ea3e8a1a4c7e50692238e053829307ea29cc49c4349869215444cb48d9822a3bca1ccc8d902b64d2c4f84349a51e20e444c879d027a07c45ff827107310c8e191893d11c625bc0f981f106f2052c49580a70402190c4c6829303de3fcc1c8895c864707cc0f883790296190c191834912420e4c48d48e780624e421a4c64306460e544bf43238c86029c1a483230402243a1a4c1f303e20de40a5837b0e2a238c5bb80a712c2259c497891d0526072c2a588fc864707bc4718643121e239c19183491ffd243e0f981f106f2052c5bb8933126e24643ce81cb15cd23f64c9827124fd239e0f981f106f2052c48d81f103e60dec38a8643014e239c47e897f12170a4c0e5927e91fb2ddc2a5899491cf07c45b946439872190a471c1f303de07c41bd83790f0e518a321c1f10c8630da46cc1f1186d09c632082708c871ecc99d89f0814f250c0f781f1282e029a22fc8ed0a4224a21aec9150a4226e2180c1f303de2c54148c5c30b6216fc2dc890a83433bfc1678fae814f029c4a18c5d18b631a423c40a79286068405394af11b2243c22f8c6911c5029e0d08943014e52bc461852111cd029e4a181a1014e0a4428f88fc85234d8c0f881ef0512) (ReplayFast.packedGroup 6 0x104c7e84b3188323f5a272c4e509fd2c4652e89c7148603245124a6989da070a4e5c9cb0a4629a2396c72d0aed1b2e39386ca95f324bc8f14af5930a0ccc65c4af1897a12fc25c91168e0320f420246fd8e021bf42bb49a582a214fa31cc639155d1cfe39f89a495db0b648524ad799362b5c2908ca695d33ed47df840d1f6d2b9e91287e0959718cc2bb4135803e04d250ed1ad14392ae63a58757155d26363dc876880ab01544c640878b0602c40434ab58832430254bca970e221c348854ab38f0a1e4c3514aa5954a43e420990f4954b102c20c90fe954300843c8837e952f432438490c6952b1dfc1be4a8983fe382c49983130c5a15da49cc1ff1c16070c2e08938950b00643ef49198482246253dc18302f2070a53ac9b31df129ce172915c94cb43241788f28949b03bc1e442bf857e15da29bc5372209292e3a78ab0947b08f49294a3b8b52088a51cc1e101b928c6483861694530ba47e54a239252088a4d8c0ef00511cee39a873b20d90fd64d883f4941f011c9784a0b88263b42503c2e505d23e7a4fdcc9b29d22ad24f8c083038514f60a8853c93cb06cc0e080dc93a31e043c686a69373189ca01415982b2070a39fc0810e7d26ce17282e91fc50a7e14a829f18090db6137836d04e926c61788b10935f0da40ac49a99f6e400c113904e8f87031c01787c30d69269e2d784f4934b03cc0e146b5805e1ad2211c6270845268e7dd9053044e40124cbc22d04663df229bc2f11e7d0f2649982c4865314dc0dd423b84021e74194823b07912656393853e90f701bc43d4209805a082435a4993955e1d8c1de83ae931f263c17282cd1e41263e79782d9213d03f606e93dd01fa02c24c6c4f12591164e2c98591035e4d4a4c2c32b068233224c0c9490f4125f66f4939b0d4925ee2379156918304ac07e4493892623047794325864a2ae24bcc8631445097e324932e82a7097c0a9928892ef0d9c88a49758f5a49ca4b9caaf0afe26ea4b8c69d299d117622e89d092df39ac16d8e3e92d700ec35549698102070a4b3c1cb066a4d324b2c42d085618e429e496181aa033c0b881c291931e342fe81d9080915fe2bf88c891c715fc471483d8afe20f2463c57f118d22ae2bf88aa92bf15fc532495d8afe2a12316c57f0c5925662bf8aa092af15fc61049538afe2fc2164c57f0591113e2bf844e80ef15fc03b464d8afe19324a8c57f14e9253e2bf9234928715fc51d493d8afe29ea49cc57f151124de2bf93c2926b15fc6d949338afe4a82498c57f261924be2bf931c8d7315fc35c492d8afe4a8a495c57f236524a62bf91ec924f15fc8ce46ab8afe1aaa492c57f229d070e2bf81c29247072c1c38ae923f924862bf8a7b283505c62bf81710d55247e2bf88c9080924762da86c1063a558c9294919807238f248bc04b0482494248ad18122f1243e2348bec90f745ec01793988bdf17bc43d45018a261404655490b994e141c6524909801a4b8a47ec03b02291b7e2ec82db0dbd1836304860d16b5080e10181fa856b0ad468d8b07067632122a2c547175615145d145478a8e15446b248f585e2326a46fc8df196110966698643084a1a9c30987a491e71eac96342319b6a08c2288c5110a322c82476d54305e254ba475c00f22fd238e01c921e91c3273497b47bd8bae130439a87bd1151237e5be854b195923667628ee705b63b6246bc2f11e31234e821908d05b63e5a468d05d1f1a0b6c81e48658a962192467c48909e9006e78b8f0905b63bb2009c01b0026017a464c05525bd231e35c819091871f340c848c19f960b747d148bf817a00a2459c0a3013616ba432c13f23d62194a2148b1939a44d454948ad88c227ea455c6310bca17d4429800d001e101c21786490e4e31aa447c5b90b62186a1b7c36f075d03b60768171022916262c48a9313a921f62ab8595035e452242ac3ad032d210602180f109a2046a41ec5f91479005600a8a4c9013005452547e7802a26ba1a1c0150685166e00a859a8e4f00543934649802a1922372c0150dc9054600a81508e5700543954425802a10923efc01514711f3e00a8a0e8f9b005495a47b9802a282a3d4c01524e11e9600a8a968f37005495c4791802a50da0a4c01502911cfe00a955a8e7b0054a8f471f802a491237cc0150f7102c600a80b08ddf00549764675802a19d235cc01525991a3e00a92668c9700549034643802a2a92303c015140d17ee00a88be8b8b00548d745c3802a1c7a2e0c015228916be00a91468b0700543774029802a00a22bbc0150b89124641d8837104220a448b44338e6a192a1fac8f31f1508c67058e03046237c21e3c7890d5106ee0dc81ba84f716b413d401d8cca00721d8c3c3129d09c6138892c87330e8c94a42d587060b521bdce0b15610d6e2c185ae84a300dc12841d78b86075a06fc5c301bd0d663388af08647176c45543018b9e2aca17fc01504ee029c902427d8716279213dc5b529fd09ce0e3860683af1bf4a9041d58f3646fa0d1c57b0df105b63ce94a681bf1bf42e040cb870a2382029c5fb00a50326195932c80430c8c18080df0042470c06480a701960a6414e89848197465c05340c983e209b4320826b11ae037c01080c903ae075413940c983de03247f981f1204205b4714808901be008406581a30f4a1e9c13941a381be00844c287a9245e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfd4954423b843a196c4d5821d0cb64d14a8d87ab0d4619ac9058a8125520e8c5708cd8843b144410e91ff14da00642fb86e72456098c90e867107820d7411d869f0c360b242ef8ae884771b9c10e91ff228248ac13394af013e0264668421d843a1444349823b10fd087610e887e857f008415f837e843b087411dc6e701ae274411d450599fe070a11dc35d0a221b9c06a809f01320284302838d0a0a506437b931f265e029c4b1897f13420a4c11d4505a32601344d1425f81ee070a10ec5110dce087413480210d321a6c32c8653013e026444a825f0a0908761ae838d065e0d74288869b043a1a6444a939b19c1095e12b922a93534fb42058e568dcf1b9c62982748dcf0d741c6832f0dcd08a67058229045a37b20d2d4cf034a1a9a373c51127361b9a207c40f219e102c86c46e786ba314c28883f508de5064615887f0dce102c4d44cf399e6382a1fac35d04de30ac8ff83f52832338443f43f5a4ee2cac8c993e1005617d448883671f1a413430d88fd0bbe3c2c46683f517e5338604e86e7081226a2629c35d071a0cbc288869b0d321a4c1ae8895248e21fc615809d19c226a2373cc5320991446288921d26d634b2288c35d071a0cbc43f876d2282012c8f785a90b6a4dcc16186e700c600eca79851095d3235460f451195d2270c11a851117e6434a69bc063009a3362696c35d196f1db443f4c79829e1a3a575c2c113b20b0a1aecc51069e090c1ae4acd833e0d321aec35d196d0f1e3c88d2c86bb0d3c5af934b06ba2bac1a7823d23fe016c02c934b069a0eec3d983a703c20e7460583c70d4a28542bc80d30e0202b4aa68acd104a4dcc2f394f3183d0f1e9a583c686bb0d74628d27d06992ace0448ab309b601c215fc25b057e0df25efcbdf18f12dd602d83bd18223142065c0cb16e932362d784f686bb32dc1a7835d16bf09a42c3c24313550d761a7824306b9117e02d85830b5e24bc27d435d869e08f48ff805b0b0e030c1ae86a511fe2854559826f01a6036c327834d074e0e742bc86ab015a2b340d295592a9604d4646856f0a8a3c4c76a904521023e6484882d910f50d761a780590b0e190469b834d074e2d7c2c3955f06ba307ca3a845e9a6f0d3c2c3834d078f07841d387b3077609946f4805b00b24c7c3f083c701a61a543558c3d0a5d0f1e0f08c0b0f660eec59983c7299e1c0427c4b5f83c2302c3d983bb08aa2ccc1e394cf0e022eb2297c52f00b6139c2718b6316be021a69acba91ae250fc6774d2f838634b604082608a9b161c2a64a2b86e609aa26fc4df125e28aa4acc1a504dd153e49789588a9b0bd42a6854f175534963dc8aae8caf08348ff464b8cae1eac32585c3154d348e54985f513aa1002690c91713aa2bca685c0db01a6070a5b9cb73155d33d607f83f4959b2b3416047698f561da2679ce25044e37c2670d39b1a161024629cfb5044e40024d1c88f016a2cac8c9846f18162bcc92389978f021e14629442b99c233d2041c083085502764d1899719e5025e04b809d005134361b5894e9a174e6ca0c8d09a09a10248274d0795624e2a682c7890ed118fe3c3863e88432734210440f882a103c8654cd5aa1a3352494ce0b1251335666a864291c316cc8d242b991c22c5210dc21b057200a2681c021032a065c01d87cc840f081c0384d01877e170401481c301ee0c7267fc1510fad03f6a6780fc8a5f139c271817b0a5e15ba4a2d2cf00e124fe920849c804f24fc4a2840f004d33f620a84191d312a364a88a8d0aed33ee77180e91db11bfe37f860298ab04b462a44cf8ade133c2b54cf98ce2087a67bc3510ed933d683e840b20e533ce7cb8ff70452414a671c3bd0385338620a840f20dd3376492892f09c533664019522999f38f46674cd78b5e170465d4cd193a2548a667c8030b8226421bbc3bf02661c0c0e18377155d23de47b8b14999b4c7caa38a93162932ee2f98704996f4adc1a64caf9ba2021a656cb2715ee04245724cab964a147c6b44ca9a7422c1a653c41b20ed329618c8b930f021e348a14ca1848226aa63ec521192d2bd657a93d694eb035463e49b394ea26cc1738f60991f323c16882e91e41323e7b082cf2169320e09881bd11052e4e37e8318873f0e7c08f4b4b969632ba4fdc6fd06390c9e4fd832706762e4a193c327159131862758aae85230a4437e4c55891a13d2562cac518aa318263fc8a306a531f606789250b0521662eb85db10b23fba396c3810e521cb2639c5df15621b9a638caf11ed531ae558893d09c51f9e3f38071125d03ee07d884e96ff17d45464927877a2abc4938b7e98c71e3c0df84f88c7f18fc3244c5d8f0e317255bc78f037e2eb2193c327156d317631f86fc96972d2c0808bae98b7275498f4c53807201ec1a185af125e13da628c7910b5e070a397c72f2859313e3d586a28ddb178c4af86ec989b053c0e180f3070130f655887ca826b005c09a4c398202517261bc93d23c50f1e3bf83c6888f015422381c28323076c0c840d98f0e0dac18e40d181b203440e14c218dfa2aba542c01715090b767e18fa105ba3bc2602d19b08f12ffe2da91e297e324ac0314aed9f822bb479a422184ee029c1e08aaf051e1bf42ff822097db29043f04bcb925208825bfc7290aed2dde26e84fc950b00345424b73954e1bfc2bb4b5b8aa22de2598cb311f9a) (ReplayFast.packedGroup 6 0xe3e1c78a6a8ad707cc3cd452f8cb2037c00987a50c86180a25bcb47142111be17582ed1e6d0afe014814f829e0afa1b8c4b506e1108657884b6871b3c3c7c882d920810dc625d8c7086db138c273855f093d0b5e06f8064857341ec7c882f11e1d0a464d9935a81bf4d2c06f4219838e30e20ebc52f0b0e0e4c1ca8b7c833b0bb416b8faa81bf037c0ce87a9033a086406f81d70522099c15c429184320db495b819d013e0264148436d8432037c0eb819d04c60ae691582b9263d0a4606f81d713a20d4c18c94c70b81095e5c981ef0629088613a836d075d086606f819d0f52075c10c80df033a533c5998319063a33e494083528433086423794192a8e067210cc21904ae1a640eb819d267649541a989348433095c32c8653299e037c0ce8219122e2c54148831c8433095c34c81d70d26225432c86530cb6533c9cd819d077e085c9b191ff0166086411085770d761b1439389510ade2dda12bc1d7033a533c06f89d1063a33e463f8318834b09bc1b58260825f0dc413640df81be075c0ce81a508de464c33788ff13a2228c1c6812f139a48740d281d72326067433780df11fe11bc4e88b2b11460e3409789cd0e2e095412b80570ea217d40f984210d1e1cf407785df17d910860d2846f24ee037c33788a311e62e6a097c5f5063627540978406871b0c2c1868990834b0e340ce87e7071a06940ce809903e6027c2e081d7077e035406781c314fa0d4ca2692b6871b069406f89aa86d709bc1b38274834b06740d2897b18b50cb6327826e834b037c0eb819d077e0c2c186835323fe1ecc0f091bb073a0694196869715c6342a196c0df033a0c2c8ff81d706a61ecc0f091bb073a0c344ac86a2834b069413740df833a0efc06f809903e6027c2e086590ca61bf40eb8269256e0d4c18d81f301aa033c02588810385037e0eb832d1816464c2378bc5009a0784a678b2b0cb206740f986530dfa196c1a982f906362734300871704aa1e9406f803b17d90cb61b58659033a07cc32986fd03ae0efc196869d0d2a2abc488826b06e6253a196c659033a07cc32986fd065a533c4bd831a86d7075c4018b7b065a0e3432c819d03e6194c37e8ccf007637a4132922b0cb60efc2b583af05760dac3218aaf12e21084aa3456b92220e8488a82c70b6a1b1c13d92530d6615ac995831a8b0f32241cb8b948a5f2ecc699839119610cb60eb832d256e0d4a196c19d0cb207cc32986fd03ae0c2c1868991073a1ecc0eb819d077e24444a789492a8d075e0ce81d7065a027c04c852f004217042c3846f0bfe195c47f89d1047e0c7232bccd3013e02642e086530dfa558a2ffc46f19a62cac01086570bfe23fc309826d17a20aec9f0458783ae0cb42c3819d065a14bc01081d7199a17fe32c86530dfa026404f8347130e035406780591a0114be0eb8b5f065b06740eb823d065a14bc010819d04d6016c02c879b222a16268b0931e8a5f16246f4805b03ae090c32d819d04ca17fc2379277128239a40f982f90a5e1f822ffc19d0bfe33324a0d4cf1666558a2ffc5890cb6099402d81d7047a06741a381f30bfe4c7c3f08bbf243232ba3d4c46f199916260ce81d7077e546c2c486a5268a23fc11e805900b6036c069826f1a0202040e1830d19991bde2878d908b13090c0ebc19d0b12194c32c86f7013e026413481d700421e9437e82150f511bde0ce858900b6195c49a8dc712c608543d281d7015e194c02c865b071a25f4a678ca523ba250437b8b2b12f525f60ce858912c611bc4bdca932a8d258e32b8245126b196432989170d36533c18a831b03e61bf22c4c19d0b12027c04c80d719422744447d4c70f51220607b868e8b13016c02c819d0cae4c7ca8d884f13aa245c13788ff0f3616223f3cd232a8d14461d1911511010cee19d8d2686bb0cdc19a8b3884770abc09e8490843b3064a92419d843a067432d87ab12f60d741c6823b1356035c4be941911e62cec56f825d9a12414a11dc21d00b2067432d87ab06ba0e3456f825d24161a8c2888b3b1502270a0cec88f043a067411d84db013e0264044805901ae035406789d1263e55842c187e71919223e11d82690042194c10e819d09b6027c04c80890c2a016406a80cf0b061f9c98f8649191908ee0ce823b04bb0874137951b0c2a184c4479385263e1f8462a858304ba15dc32494aa911f016c02c86150c262cac8c9846f17a2021420389d10b061254646423b843a067434d94cf04751bde9f08bf684771a6434d823b263d1b9e49e84f684771f844f39561084906760ce89ab047517fe0a48791075d14469b98a3b04890b266568b2484770d7410e819d11fe1a9406d80d31b8e09bc327931f183e549428f8cab16ea32b20cec21d06ba371c32c819d245619c405982550dde016c3ef823b08de276498f423b833a48ac133821d01660d746e386590dde533c53c419d843a0d746e3819d0132027c12293bd01ae2ccca91419d8476034c06d869d08de1f8410e805906ba371c12281ff277a088c70585ff14464c7c98b91cd033a2dd211dc21d299e2ccc1ae8bad277a091210ec35d071a0cbc164809f0476087432d87ab12f6035ca0c89d1111e33621fac3a304c10b2611d8c2b23fe087432d951b150e0b2434b83f5126a2b8469b43f5950e196c2f9861b0bbe09bc6118bc8859308ec10e865b2736)) (q (ReplayFast.packedGroup 6 0x2c2c50e43e1813a0b5c30e8339067a00ac51d43cb97d20a5c6b64339869e027401592f706530ca459283338a1a356a194c50b0a462c7211cd547069d07767998fbf05b2428a0bac26f135a09d204ec803013a2444032817512da08e447e85330316077211cc17505ae187419e823920b105d604e891111fa017403280db0076018c4b68353077624ac0ba81730c8a0f543c08d3683370ca42a74147877e17042c081c3028e15ba04ec09d2596019402e809d03360ccc37487e10f5a4894a5687fe86671ba49c4874f15cd066e466809d05ae1874494409d8336375c16b861d00ca066c04e88a5122208e453c8880813b02742f195010eba065c0af91c106a60cf4306905885732dc435f80f781ee03cc67182c283370b5c30e819b007a38f419c834f065a1db464d82b915462f0c1999058867301740cd9319122237a45e282d70c3a019406d83bf12560ce400d832d06a6551c8e386450aca155c4d743398186326c15c89631dae3e6c84a835310f6551c841846d0c8a155c041432d8c163e3478582f120b90ae664d860f146d08e64398be70c122fa20cdc2d70c3a22941f084190571056631a842e82ab0eec1e5839d02b1038e5918d590a1e35b204ecb2f0eb62f6a02ec09d02aa00f402e93dd13ca22c204ec2d7013a0554071819b178a08e202ec09d0336055416b80e311d600f4137863d00ba012c1968bbb1439038e0718155178a4e6c844841320f9066e6f481558672066c0329215013a055451c433980ca066c51c80af139a2902196c8eb115e10b211cc5d3260e0cb20cdc19b04670b5c30e419b8336087e015802683370cf4071835320a505560578a1c81c723e4502809d05ae055407182330679038e10f88f9178a4e6c502809d05ae23ac19e91b71206038c0cd9307143905560aa89d3043e23e45e282d70cee05549ee821f11f200f404e82d7065a09c40cd85e51ba2174c1f9848f0cea29c20aac21f11f200f49cd8a05013a0b5c475805d009628cc0aa913917cd08ce90a853317ea18e40cd826e843f08cc11c88f9178a4e6c50293072ada218c10f8cb6847308cc47c8bc5013a0cb4a67803d0f3617946e88b1307e6233c98f423391f200f45e2939b140a017402589c3067a46dc44a4155833620540aa846881c722b40718339047208cc22e80c71d8d07761dd88fd03ba231c8ed48f9923a23e44e6806491f3247404e89c911f2247616b891d00561874013491d940a0b5c19e861d123929b67c68f0b05b240f2520cb7b01392876137863d0045281e5b084e6915f00ac98388ae940b01941a983bb299e4f740f0858505ae166422b4639873a4f8231ac6350c7123e62cc88f893a702741dd94cf27ba07842c289c9947202bc4e448c782e6231a4e6c0b5147124a6649892907c127263278b7b04dd23e616b912c8cef4c1c2e9461997b62b3a305ca071dda0b9c78b40e39946038c50e43e194da3e6a10dcdcf275219dc0ec409d80ca027410d859905ae2c4c05985d28437019404e859906a655b410d939b2832182a10dc3e100ca02742cc835324461eb43c08b13016602bc9ee89e503c624ac1fe94cf0c322f1401e8b9b04360c6c19789c2843707bc9b5821b063118661f08065013a16641a992230f5a1e04222956d299e0b5c47c833d0dd2132c12e84f71b9d0f8604e806524461eb416b861900ca02742cc835324461eb422282d709f200f41f089ed12c629043b68be8935b094c1d748b183c22fc227cc4f9194e41ca27cc4150543106484440f181e223f2115c02b2736244a04ec065045600ac16b88b128e2533c98f887f067e4bdc27c82a1069e1e0404e941d1a3d244e43f9547069e28ca47cc353135908ae1158895140a08aa458c065299e279402588b1175a551c3c08787179508ae16b861d0455182e19e825c8457019416b860b11f221fc489822a91f32734aa3936a8c17485489a8353067a414c82c88f9185a182c19f4499893222f222ec9d308ba2722543c36b058d22569cd889510fe0d3c3b64a7986d6383a536cf1505e2425a00dccf5003529ae91e8a8c94c713d427c84c90f024892520c5b317de494a51dca3b21a6102c86d4a3b8826106486549ab806e26aa511cc6316e528461df8c2093f32eec4c349d9a3c622f24e8cb6308a5270e82990590822413a4d6c963067a35b482d90530d0a41624d5c02f00663aea4d1c783134311cc22989879086107c9f0497f89f213cc0968afa92fb1edc8cc497b95562f341958bd684e31acc13849718366063a115c22b20ed18363068bb50c1e2d624b1c9ad20b21c2482e490f8b6a127a456c9f917b227e4456890e92b31c7c22849538cea0a3a234cbe713ee11a45f24941852a0a8c6234935a186431c20690c084573fd41158f90925335445f0860b1a9d2476826841920b1245e37e888e91ff16ec53148a3938e29742878a54912b2f14aa348819e2a3e6c16c904686170c2c499852e8f7f07ac3df93a6901306bc0c7472b80421caa3f3c6c912391f3e2d588088b0f19ac2c347a998d21f3a13dc5bb04f51bbe35986ee8bf71acc2fd4229845233ca3cdc6311689054e05b81528e7b04ac92c46bb88c248a2359d4af0025195e29584c90b5610bc00f85ad0939190e0ff892887735584a91424b8772092a301c631148101de00b807681c30edc07045ff877e254a2c3c7b11651) (ReplayFast.packedGroup 6 0x16448a881b3146d12ee25d93ec94e32e241a64a378ec2008451b47578e961d5c4e44a69847a0172532c02b12921a0c0564a63809a28b2520c04d137628de3a4875516e620f49d449b78f5a26da519c7ad2449289e7098b14944717ec9de4a1d9dda2fcc787436f83860dbc5574a1784520d322fdc7170bf52816a2b8682913b0f04009865d0caa1eb423b86830cf602fc10886ef0b86292c3b38b730ab222722fdc5fb152616a4a1e49f98f5a25d439181b3126d27965628e2b0a3a2b224f0c85118510afe01093e1010a0afa4e9c7450e9e250a4e6cd9709cd2726508834c80fb1a0c13593fb00fa270e5c093e080fb01f422942ff85fe0a224d7c2850df126b62b582609323286c50b8c98931b193c135449b927a126a4c5c2a51a210dde099858b0b1a0ddc69749898d062cb423b497b8c9e455246fc54511bd20260898808850707fc70581f10506083c12a814c92f3028c014490b8452242a4b6cdbd22c24ef22fdc717152617ec513828892d3130479c48558ad221524b0cbdb13f60d324a5c1b70362063a496c1ff1c1522fe60883ae86eb0c3418783750376070a1d8c3bb077a032e45f8ad50762032a45fc3b117be2b5205cc0b9117d19f6316867d155d013e02784508e3f32145c8838b19b50fee38f83fa8dff550423b43fb87f61bfa494c6430029247637b84f692270bac1768f529223003c9c746c58e921b145dc44b38be6255a24dc4b30a5a318424d490b96e619da47cc4bb094a3a8a0cdc19b0f1a13ac61b419b8c5a19f461b819b14d11b1e97c913d0d8e4c2a1bac1c306ea181a475c5c10639110e19185d90b9e446a161c2c112ba0b0c04e844329b1126e49e849a918f1e0446348e5a2c213f2463c7870f1a2dca0cec19d18ad1f5e16194d912b90b4e41e8014833b06747f482d321751bde3c3878d0f1e2dca282ccfd27d9124e31887d681ef03dc162443d8c6210f4282448f891e124c7f182ef1df111d606f84750d491536393854088eb306c23a43e78a9a2c5c6b5432f865e0ba41688f1a865f3d2416790ac84b724b412d83e683eb0cbc71241d783ae11940fa440180fa25a21f3c92d0ded0f7620084030b660f7205ec3e7080e005c05e88151105145e28c8517164918ee06f801313190dce1b9863a916341b4835873520cd22be04289f8915b062493241f5931607d44f0407f80fe070a283cb43169e141c5aa48958dc21b8c2bb46b989c613b435c487f8146026c44746e789fe17d42f98b7f28ca13cc51181af0a5a1652324cb7f0aee192437341fd8baa50140fe425b84b615da439cbdd05322f02404c1110df1146e2f0885e80a301441f34501993614043d045139936144c28d8ada8e63438438490e28c7718ec39844ef89de2be2382ca930e09015602a8452900717d4229460b81be11d22e9c8e50ba6182c83647a19216326a3cdc9370aed1db637e831a8e0b275420093610bfa0c6a37bd2990aed1ae627184e709d610da33bcaaf107a1c122bfc017003226242bf46758dee368231ac925224d183e17690c48c1b29947d9460b85ce3e3a303c09d058d174e472904a8a2b145468e44b9870a0e4c67844219ec62e3c25c8b6c86e30dc42104537882a252a249c2ed2825123e29b8fc688c3290c2308d0e88d318b4614408382a2020a22ecc1100510fce6a28d3d0a1e2c621cac107020a2a420b1c163190a2de41ca8c9c87c31f744b34351861a0da40e142d5813a181a11cc2d50925058e0b18d1d072e2e420b1c39102c508a63a78745142106160da880882f706140bd81c280bb019411c83c10776037c2e9805d2962013403280d7007208e43c98979077e0eec06f8e31067208a47128bcf08b225ea19cd36d04730174a58804900ca00e44b0833900ca017406a94b1009a00e44018239236e469c3c083b884730ce402e806501ae166402e94b1009a08e219cc06501be187402e80391c7a0ce41a8927506a628cc1f9805d1cf2019406f861d2962012402680d714c60f845db43f380ba00e471e806501be1874519887e87c30174a58804900ca035406b80391c7a45443c0899086a3019402e80df0c3a52c402680d7004d0d3e3c18a848673019402e80df0c3a52c4024804d01aa035c01c8e3d069e4d5c19c91510f0226441a88270869f019402e80df0c3a52c402680d70f410ce630e954719ee21fa0c0c01b192505de0c08177038509c619689631935097e1df809d25f908ae3c68c5c832316a4907414d80520276079825e80bb01740a6809d077606446f4931900ca25b440189111212036c35c817304e90886492811a813b053401d809d0056017416b827107c24e6c6f4931900ca200c4888e3d1212036c08d87ff09ae05cc35c8785244a244a0a6c2210322053401e8e3d013a00ac9cd91b71225088602e819100ca036c98c814d008e0124401803d1c7a37a411591c726e616ac2d6834f18762cb4011414d80ba064403280db263224446f4809d00561ffc11592cb26e616b42f3804914c622ec1108565029a3192110c221075e0ef4495422b8322027401e8e3d0455064616b861d03220fcc8db8339013a00ac0b7834e87e70274015835308b9064619c87e0829b05342af819086730ce416b861d013a00ac1f991b708bb0cf451d43f3a63e027401588030672017416b806501a60f84a0e87810f064c5c2398453102a))) (q (q (ReplayFast.packedGroup 6 0x1f340ca4111822604440144327864e439c14e943480ff124c03f881488e308344ea446f8a262b5a177d1f708e10b8e64e8c85071231ea170c2ef099a0b845148ef285c30b8c1708f0085df18342378fc305de3bc237bc7810ded183e307898305c60b9c7e3472b8e564dda307c9830c1e3eea395c70d0e22448a35cce130e55133617282df05ce3d22197ca9719360cbca9c449b899a126a158c8d505621ae2395c8d50d73032c346ca971935199652e82a51ad9180e64c8a1b054a32122c9c09d0581163ea878d6a88c3118468c43ef8bca0fbc42a458994be34741528d6e8a1b4404384910488fb11f443243c3878613242c943c389e613d43c0944e86db37a40434369a49e021a161c2a517210aae2c4834c8337083c4d74115952644d44b640d98df2088a053d0690e1241b2043c01900fb090c02e401980ba066c00c80d9004d006600c80d9113a035c06d80d3014e0d1c03e83a726764c0c08a826a80fb006444e80d701b6034c053834700fa0e74135894906d209642c7407d814e0f0c11280d9104a227406183231662035c06980db00b60eec35589ab03f21fcc40782a70556199400c80ad068e115403e86410a1a06d43018265079a0b0c45c8c9b0c121e7c346889310b62a0c096836d01a6036c02d83bb0d56035c22a874b10ce55b4043841d1ba24a94a19852b117a327a301c0d701a6036c41280ad238e09ac4a489a08a1b029c06c889d01ae034c06d805b07761aac00c83471a160da45fe88b911490db6273837105fd0da6010826b0c660f1a08ac9491345029e44e801901b201f40538115069a0da41b683bf1a16219c0a4436d826604ac47f836d09fd0da61df81731a1604cc4128ca906d2148c2868c590536364a1b4c3690a162b2414d8b5086d32b0c14d8b3e822b029c44e80d301b6035c02c805b0032036403e826b1a061cac47f8115003e244412c8565058e268439f8824822b00843018582814f227406980db01ae016c06c807d022a1ae41c18265075e0ef41a680a706d222e2053c3bd08aa08f432080a70f22342c18683bd01a6036c58a872f07021dfc3c48921117a138c64940a79236029c4aa923912b50da618683691a151ae603e889d01ae006406c802104d618cc1e386b8929309ac01089488d73035c135802100b60d341df8d0b0b82096435c49499292007c736809c9293160c12c82c0822b045407586ab2a9a007c3c7878502aa39b244ec0d9104a22744a4890b068e0eec00c80d9015a2da41e683c9117226424a4c90b00760454981847a913b006444e493fa5fe23ee0bf81731255227606c8d2b1049006644e823d0032099414481bd03620a2c3c1878d01b245445d6489d847a0064132889d05150bfe2918b1a803308f400c803904ce0bfca0b890a8033036400c80268bf313144b44019847a1a0c359898911f611dc23980110032036c8e385f892170044a2948fb8cf6227423b844384aa160a191c44306463f542e58fd0913b505c9b247579c0205846e2474b93a211ca35cc0cb1549180e736892486df1a0c1b745f9803e1e3413582870ead163e1ea8a9527f51416145828f04ce252a05cc0b908a1126679c82f121f91206457826a888f3e641cd907486ef0ef416040d981b217e44a4867b147a0ce453284f886df25ec6174339809a26ea06cc0d9033701f430c40d981b20ce41b7805b009a01f45fd8867080a101c93b80b503b218c467f819b0fc21ae407888fd09ba45840758437069a1e3c0f0844686df013403e8bfb080a11b410e41e5813216bc240419b83c6488c4cb8b1281b301f430c80d9009a01f48b78a2d00be00ec0cd81e50c0616645fd8405080e220c35c83a7129507962cc87e0833703641a6819b1a5613e20cdcbb10bf6094ca6189ce82ab0ebc1de836e81b3013402f803b00220ce411e8a2d22de11ec03e8bfb11fe11dc5b38989080e11043e5837701b20d3416283bb03ca4c0c3da89bd033650cc2718a3f02a9066e0cd88bd192503661df88fb162a04cca2682c7038603642c7867c86ef09ac73693fb238e18cc1a6837722c2139c49f407d80fa12642828027104a036c93e805d0e7f1e343a580ac8a0b49f432a865d0bf2252439f867b147a29c2169d3b904d501f624c807d0f5a19549128761004219743a48a1118a101f624c82d3004e2adc03e42d3913a1414ab0890b0e8a1d3c52582d29217197432a889d0a0a28dc19c849900b61f8427389cd0162477447e489d893249f432a865d2ac2285c24c80d301b6035c19c80590caa19743f08c51077e23ec51b8cdd1572139c68188fc8e7f17e49d44499867208f432a865d12161eb453084990f121e4c39f8027009a20f453884068e7f11dc21f867b015a209224cc339047a242c53087ad0026195432e873f113a285c24c489d951a009a24cd16f245e4ffc7368a610f5a004c32a865d08ee22749fd872516e61d9c5018559148210bc4128453137e011c24c805e9217004c32a865d08f64b442828027009a017c01d890b14ca0a861509072921728dc60b87450e9e292c485464d8c9a063a3abcd0106991d2e05986b3047a016c02c9417069a09546804499802200ec24c473f8caa19743a589c880fb558423980d701b6034c229833900b2016c11e927d0caa197467f875700fa09ac392825906fa1cfc2c1434380264ff41a14a8d8f5a) (ReplayFast.packedGroup 6 0x34c06d847307ae117c2ee8a4f18be197c2f985f50d2209741328ab91c164fb47128e111b62395c6f88045006e01b222fc3d700ba090406f80e303ca11cc34180db01a6035c9cd85551612016402d82430ffe09bc22f85eb0876021442193e30052160466b855a8bd710c40618691015a187222fc05d0482037c07181e508e61a0c06b83d708624e6c12180c30bea1a8430b85df0bd6117c30ed05b209a3e347659051006e291a2f5c0d701b6034c02e805b0c710f5e02e824101be038c0f284730d06036c06980d72736155402c805b04860f5c3ff826f0bd618742fa8d210c2e177c56f8639877649f44e886ab137518763488783283a0ad22f5c639010a210c9f1802915be17042c0455b8c7225f21ebc0df0aaa2c2442885dd0f9e293c62f865f0be617d4348825d0ab62ae212ec48104d6021448b80f683cb4e6c06f885101c601741208243044a030c0f285dd149e317c32f85eb0be617d4431845707ae09722adc3bf15bd0f5e3e782b484bb414c72c9005219e3eec86c8ab9008a094401b85db117205043fb90dd04f21f1c35a902f04ce3b820f2d39b00ba090c1eb81e52832103a0f2c3d72736037c2aa885101c60174120805900b6090c34180b504ba2bcc50380ad03b233fc22f83bb03ca263222fc0df2a91097622880ad04b90f5e02e824100b6090c1eb80b508be51c4228878d0f06507456f888f063601eca67445f87ae02d402e82410d06037c2aa885100b2090c5798d2115be0eec4c681e1234e1a3c3c1812d03b216048d243d781be1554584885101c60174120805900b6090ca0c855b07ae177c22f861d299e1db456f461d819e0354373445fa4fa484a1ebc0df08ae017402c861d04de033c06a868f014202648d4873d077649f48d38a75013a1e043bf8c8f08be0f5c5ae88df10cd1cf613786e7942e1a3a30ec61d131a0ad230ec05d00b2033c06a868f04c6097c2998ade8ab71d04596878d0f06223c6c140e381be1554584885103c6038c2ee8a4f18be197c3d688bb0dcd11b68268f8d20ae4174260839a81c7037c2aa8b090c3a11b4a0c939b00ba090c1208a0310d2177c3ff80d308da035c0f1805d00b2016c2ad80e307821d0466e802881c701748db80d704de11b406987ff0ab6038c62a858304aa1cf22adc26f0c9e017402c805b09fe27542ad92250f021dfc4d289fc8ab709bc8db805d00b6037c56f88771352156a43bc9a7133e09544d7455b83c6016402d892f093a160c0a889df0ab622fa434c0df16121874069805d04821b145018243236e1cf606f862b90d2148ca958b068c3b18ac30e80df10a2037c137826b0bba197c3b089b68c57026402e80df0c5615542c1462b941a033c0f192c50c56187402e826d0142090c8db83af13623132315c0df0bba028431587ad10ee26dc3a48067128a250a315c0df13c118760f1805d048609040f88a130c3a033c00f805900b61cf42d485b30b6a18ac3628925013a4644130826323ce484c514c2e111491cf602e82410e7a45b4596473d8e7a28363c292228e7b017430e80cf03c607c45098263048646dc06f89250c2e28342ef82e11b09187606f861d0aaa284c1218241003e21440f191c504c21cf4ab69419273646dc50ccadf081d283606f861d048646dc9cd82b51419285e12f8ade9427016c058858300f22c4a506c243140f413420a9052940711b4a0c80df0c3a090c9cd91b7056a413c205904c94031e0c682444b8d2e341a03fc44b08a206f403f49c180be270427f449f927a2dcc24f404fa77a013c11149ff8cb6021a060c047018127ce5b289e305322e424f2c04d25fd18be273862f09c527461d3827490ef078c43b486990d2346a071c0e313a231242878abc93a3038c62049cf891e307a4e6c5c1069926fe0e581c715a1038e06f80e3053632a217fc2ff1aa126ee3f08eeb263d26c63bf9222935f34446a7829b187d126624c8fc49357037c1b649a38bca021a4d0c687055125f69f08843074625f239dc7390e76426239bd0910e6e424a4ccd061082641a21b9c93306e62aba4cbca07108525160448944931f1e0c3c48764931b28e40578022930716ac4ac497b8baa490c4eb496996de2832476c83d080d2166584938a8cef1d143a786768b9b23b485f8fef05b23dc22e5c8591fa517262e685c92236174488c45c98b92172c88e4965993a2d6c64b421f843e13e24adc98f18cd2486663810919d90a7e043826e85270a7c1494515924251ec24f44b989721452100ca2f142608044ff4955803e123464643c9841a1a0a1bbc377079114ee4b2853a92a706bc32449499b1e2a3a432c865143524e68cd87831011219e843903910ce4052494c295180d246e0d888ba829f007c0a7826092232c1c5918547854a271a2a2c5470a8a2e9245cd1a913191bde37b84f6913b085429748938e56183c64d486784f2279214fc29f18110a4e4f98a1905262802432cc850532301a42ac8dd2191205637087450e9e24a20b8c1b902e108be1178b6a8b1f4ba4170434399be0d0a2a3c5470b1d1f3e06f94788d8b1acc4a944938efe124a317c62f0d891f3635987ce8f3f07cc4d8474b83e22b2a39fc01301be266231fc78d0c7d18360f789388b3707cc5444171835a05c2289c3bf0d551336010859a89271e2468643d185c244f446a43cf87a20f3c3c19348832b)) (q (ReplayFast.packedGroup 6 0x1a4c2ee80df0026194c21286fd142224f4499831925861c9c8b081af26fe01fa05ec0df00261a4c16b861302821a6c34c85dd047e194c21286fd14222e24499831d0e4e06bc05e807f80fe4544666424f918e13ca0a0d39b01be1a6c34c81b322a2070434993ed028211446a0840b1d11050642686130d361a6434980df00261e940a086ad1bd2090c9f68e591bfa00dc2058e8915e60d6c74d82e70e1a09fa0a0c0df0026184c3d2869b0d3206cc8a881c10d263504228808f082a4fb2088c5f500a2320c324408f8bea1774429924f001a1f4c20389e7037a06fc455888280d704cc51140078a9a15ba000c007217a000420d90b4800f0e94000841521690006824806b1ffa3ec4113808f217e000485980070fde09444eb90af1db6136c2418afc800f000485981111f62023c85f85d500d63ff411388010ff621746d390b109064eb421c90af205600dc31493d5049e3b6c00380092362050429283dd0b4613a424390b70a5642ec0bec4b5073500060be8edb02223ec404790bf0baa01ac7fe8227055209440fc90af0002136c85e89ef22ea17b2154c17d1db604440358ffd1f62089c3f787fb1b4e42c4140c0d714c505f604790bf1f6217540358ffd044e00bc4eb87ef0fee1fcc40987c7110e1fb2088cfb1011e42fc2ea806b1ffa089c0888edb13ae1fdc3f987c7110e05f485989b90d6905f60358ffd04f240ac9d690b11602102c857411180d63ff413c902b022242cc13188ae8223023c85f817d217a1a1c0358ffd04f240ac7d881eb215e04443f9888713dd044603c81f11f62023c85f85d500d63ff41138e4d28963c9c965913102e204420f5c5d5122a09420bec06b1ffa09e481582771f62023c85f85d509b642bc12887f3110e035c13188af216645e433f829d08f64f4c13191c6811f0a047d8806b1ffa05f485782510fde1fec400808f044e099c81582791b4e07ac85886a121650a067d8806b1ffa05f485782510fde1fec047822706ba099c122902b005609e46d390b082fb39e4047c08f02fa37a4857417d80d63ff47d882510fee106420587c7217a42c435083b8811f01ac7fe8fb1044e39340618de9215e0e6c20c84b5081612f425290bd217642c479390b70d360ce423d858b093501ae1d690bd2092023c34390bf0d1642d4035835d054a19fc061847b236e182468d408f875a42f40be808f1bd242fa047c08f007a01ac061915e811f3ec482483ad217a08d42e790af06961fcc4439179081a42cc85883ad217a105c58690b480d741241d690bd00d642bc20690b1055200aa035c3ad217a412422490bf009607fc7d88e4f1c9600f4031823d214e1044035916b1db501ae34382350b9e00bc15993e506761a043fb87f30e1e1c1c31186250f8e203c3be808f1342202c035828088230eb485e90b50552104485842a9847a0eb485e9049089242fc343804b1f6208d42e78601080e213c9de8a2304ee0aa440687f1056607dc76d826311a911266f490af075a106485e43b99db63ec435a90b2875b090402e43ab9b7a213c51143a5a73642ba1aec9ab264642f46f4817d883242ba0b8c909008e00340b8817d12550cee4eb86810fe216843dd42cb96e623b204dc019075a48bc16580a301360cec433802125624cbc646835d091a1f821aec04d00510cee917931e859700643fe42298aea13f20ddcb1b03760d7419d41bb99360d046434183804222cc0c24019875a48bc32d805d003211ec0ed80a100b2219c68140198452017432d8183018200649068229245e196c02e81bb0306030400c8655075a0b2c01d8197165e224a165c0190dcd08a6917865b00ba06ec0c180c1003219541d680210142052402d805923ba1124a0380af165e1e7c39582ca8377115422b927725a1060e1d287fd26ae060a0c9cf2d213a0b647dc4183875a09d41d681830ed503061d6819301821dac0dd818383062aec0c48561144248bc237823905c221c4472834c83770eb40c982748183177c06086170bea17cc1d6922f037608a48998bac845315a442c41bba45e030404d80a30bbe185c2fa85f30771064e06083ad004248bc32e865508961d6c3a78745008a11ec96883a513fe0eac5278c5f128617cc2278229037606cc1de8e0b1cb2064c70a8e311c860bf44a3444b808a03041d6922f08f64b441d289ff0c1e112a1d2c3a5249d112e9178c1e87df06e44b843a59cf20fba1a9ca5308ca35320bcc913093103060cf865b0182090c1a940c1875a112c3c98a01018209d406f818302f2238a060c3ad131e19ac50085690cde19c406f826d04ea2cd4130818302f20e9435f938b048a03042ff805288971eac1d6802105ae23cc35182750c761ee40c48ab30ad2112c65e48678ad21f82428c24500b91f3e01793af28191e6e112805c80ab06f402a44ef89de070a3b6cb3d0e221c347f647438292017239ec05d0dcf457c12246518b1a139a1bac37501ed18e63d585df0e8a19443498a4b0f3518763418a6e8c17530c58a45eba952289a2c3c52d0a9d0d26239834908ed11ce30584728ab711ac8b145558f624af48a1858712a61aa222fc97716290a6e02c805c803b0a6c3a1801c87af037c22b425d898e080a0f2c26f166a09641d740e3a7da0e6c9f4406da09a0e6c7c6404581be1554584885101c60174120805b048608949cd81e501ae) (ReplayFast.packedGroup 6 0x37a4119424d81661b12119c08710a108c627b84f50bfa1012105cf390403105c7a241d783ae1e9c3ce8d6e83af34643cc8d1c831f4bfc0c741d3894227620dfc27507ea09ba0c4c1892a0106e63418601260d00be0e981bf1ede00bc75f81b903ae035c0e0c03d253500be01781b99ec2106c7b7402f9e0200bc7b785cf1bd23dc40e089d70fde1fdc3f988130f8e221c0dc8f5708263dba0fac06f13ae108c31387cf0a9625ea002c8851116204c3fc80051ca507067b781c11e01074e0e98f5283af104c7ab41d3837e10647b741c1846a3c5a0dfd39b1ea606fc20a8f60837f06fc9cd8f52837f06fc0228233044a09041218f011e2e3c1479b82510fde1fec0e08f571b4e082c13b82fb064d07061198f011e2e090478282510fde204c0df8045009a1a84a0c85f5145a3d642188ebf0c8e293c7b841bfa7363d4c0df840b1ead06fe34d8f711e2e19fc01586a11e0209047ac81eb1e0906e624187ed1eb106ce166800083531ec45fc419d8bba317c30b84b317f506260038189033a2cec940419d800e37a40138a810d521ec432d80df033a37a401381a9009a28b46f4802713ca08f4135890b13760d3498f83a1162a0c344f382c683530644265953d275106763d88de9047a196c00380df04ce099401389e5033a06a44cb82f9090106a66f48007004e099413387b11666196c0d480510322273a0d4c04d0f6221ac0de894b086e101c0c889ba833b037c6a0853703ae157c4a5811d10d506266f4800709f1061e51693ff008e012453d41558d5219bc4c0414185e2080a08ec84305a5045e427859b13a90246a5f88030c2d01e6458873b0e6d00fe9c1803f077a0efc048858f00f206fc3c281b30f1e16544658c9b09ee2a0a071ce3b095e38ca048c1b30f0a01e40c381bf0f2607043c783bb0b2a055445d941e80f3022408b83df27da00fc0df879303821e140d9878f0776038c0c4809127d200dc03c88cb11f205543998e3b1c461e6c71982db035101e60718079037e1e3c1e083bb1a52232c27b409181c6232c705811d022e4fb404493e904a21fd444687f710961fbc42e85db006e038c0c483df007e1e2c3c281b9028206740008e6b049a0d5c710940927c63acc3b28541012222a20cec5db006e12bc0ce82ed12dd067635788c514fe1ccc2b785250a1611fa0a0c11727da02249f480e303120f7c01f8ea31c8a0b6c0a0841900fa3a720a0ce631c8a382c72d82fd0fd5047601f8e3b023a045c25d411da7d200fc71d8089022e0f7c71180e30312045c9f68037077a0eec3cd8e2727921fd444686df0e66032a071c089022e0f7c9f6803f0f364fa401b80e31c76388c71a84c105b64f2435887f50f7a223471c86df04d21ce471340e381c6061c01f878b0f261e143c783bb04d2264a071c03f01c6045c03c808907be06741e083bb13ea028473287850f161d9c1d840e3822e4fb43cd84b501c5045e0e981bf0f0a06cc3c784d109ae13dc2ca931e80f30eec03c81172702382c0ff8244822f01e401f936d0462037c70583bf07820eec9dd820110e607d203cc05d044a050406f803f09b64fb49f485cb06961fbc3f98801110e047403c8543022d01e606f867f1c1609e48bc8ea91c7222b403c8e7d1c3d09e67058e931d1e38bc456806900f2386413c93d0823b13549f1818704d9045e9f493ed06961fcc443803f0b9619fc08b93f701c5045e8bc843322ee3a549f18e20807f017401f84d309b206cc3c28595037e1e3cab2403f877e0eec1a6811d031200fc08b83dd1215047601f83e901ae017c08e809b1c1607fc3c782450bbe4e8c4e043dd808a0f721f4c1b30f0a165c3f043d3808a0f4c68543dd81aa033c31a83d3925a2142149c29301be24ea1dcc0311cc100d601a810d239e0fa21d2ca2d009621421c3c5e30c72274a1c2c1e30b0e48921bac06f255d052e0a586c706f10d765d89306863b1ebc18e435b923a06fc5b9431d83c20f4a18cc93306e90ace017939913ad05360f993e3010a0532154ce0f05c109fe0f7809d04fe1174303427f83de027418889f10051093e3c0830f06ed08fe2448557268506b695d88b682231abc74540bd9dfa52fc969408f8e3e023c5c5838516f1023e1c3839118f501fe9c2882480a34e1401340078d3601fc003808f263e0b5c30981410d321a4c06f8013017a0142047c5990699014606f801305ae184c3d280510d26037c00982d70c2605043258007047e1a6c34c85dd0b7624cc5588aa70df6093c3938131011e04442aa93b9099e1202028c69301be004c16b861302821a6402880bd927a1e92028c69301be004c16b86130282192c34c85dd00a230f405e40518d362a7c3f0400785ae184c0a0869b0d321a4c2ee80df0026194c212893d12662ac400380bd09fe231c365824f00a2044205ec4ad09b9001e05e800705ae050434d86990d26037c33980df00261094558893d27362bcc4858451017206c401d9397117a31ac0dd840e809f36f4983804e817b194c00386930d32050434d82d701be004c2128ab11266184c2ee88c70d9601468b78158800f050434986990d360b5c06f8013084a24f432985dd017a4e6c34d82d70c261a4c02885dd0cb6050434c80df0026109449e800700fe2862003c0df0026067c9cb8599035a001a05ec8c7022213ca03fc0bd05ae184c0a0869b0d32)))) (q (q (q (ReplayFast.packedGroup 6 0x38c08684a10dd2041a086c39b161e381a083ce0b155a0f1c0f58dd5098e3a52071c2250f261e14353867f07820ef4038808904de4f8402293ed0062382c1dd87330182038c3af886513e61d5c12885db07361fbc3fb87f3020e204c3e388871bca1fb46ea40e381c6381c6fd8aad108d038e705825123060f1a01ac01d1b9204349f683bd07764e7c9e58e3301c638ec07385d722d221244468165006a4dd4462416585e237b2086d3ed1c4637b416c835717e503ae1a58dec803b03949f6803f01d636b40188ded0f36176c0fc87f70f8e043471c82651c1a4f9447381c927da105407280eb021a38e41328e0d007e36b49f68ded0bb61e6c01881f90fee1f1c473815b000e50447118383077a0eec1d7817d003a021c3ae846c821b4fb407280eb1bda176c3cd803f1b5a00c40fc87f3110e03fc1de83c10776043470693e11c5e1f3c9ba93e6821b176c01881f90fee212c45387f3110e1f1c3f7880127ca059447340eb807e0114a0893ed0f160ef43c987850f1e0f041dd879b01d604342a181e9000e172c4c9815b04de4f84432818b096a0e6c1dc806f1bf507a602283bb078234aa086c79b007e081433f81e9000e09bc123810d1b8236a45c28db883d303aca08803f03d10816075803f008a50441e083bb13ea07a6086818b9b5e36a416d8dc2821b03ac3cd941127da0f041dd810d04ca05f47008eab1c8e386c2ed82db27ca001c606417d877a0eec55f410da7da03ac3cd9411007e0f6470581e9077a0f041dd85cb021a062c1d7826f0e664f840be8e091bde381c6fd86b10c4e0adc8be843107f250646fc417d87361284a0f410d8f160ef43c987850f1e0f041dd89931c02056c3e7826f27c23a3a075c79b28224fb470583bd07822d4c103803101d6380412885db0fde1fdc3f9880110261f1c443810d1d522b6470d93e11d1e1f0c3f68e96821b0ef41dd82650eba386c1d7815b11cd03ae9f6820700621e6c01f83bf077603ac1cd8def069a382c6f882fd27da0ef41df83c1077601144a3867f000e381c137884727c237ea075c4b527d903969f680e501d608147528e030f3605f2075ce031d5e0394a088e491c6e382c0ff83c10776089c16d938301d5039670593ed1c6e380c12887f70faa37841e983bd07760f5c75793cb1c92039416c810d075e1d7c2618ea4821b4fb4018815b06ae04321ebd3ed1c0651046f043d387a236fa103c20707a300fc0384165839245dc9ea8c7711ce05942a987990cd21f8c9a8401d9c160bf416683bf07820eec6008c6d003a31d21e3ceb3288237921d8c0d703710dee79c8f431e8212ac1cd435b8d3e1a5c639415d898e05721abc4bd27d905762eb80e50d620572197c3db0bdd03ce06f82c117fa1f5c079858482371afc72040ef81de010c08d41118baa04420dac1b5035e06f404e830d23c20b02187c4c925950446088886c8617035c0b8c17125fd04463fa888d0fee00cc17886af10c2044217cc03f14e90b8ea088a4c83eb17540fa4171807e05c216ac01112a90b4e0f7881480ef00fc03b414d8f5a0532127c78d049d01563c68054857f1e2c24942b18cb2268a00cc0df00310a4e6f5896085070c3c18541478022051a13ccc6314d50656010819484b707c41e3423389720b8a114c1e312e906e606f8275003209aa0a6c7231825046630a861304b5045635480070d4d03e63d5847481d7091414940dd942a037c00987ab0ec61b8437240b188e61a92057c0df1a8102560e381c90396271200cc01903c618cc0f8804504ce55b46f4823303fe18dc7058095258a19744ba87ad1176034c37f854f0e920d6c27f4095808a37a411981ff1c16021c02e8059003209948e3826703c608a431981f117f623fc04a80d3015e1d0c68185650c9902be022805d00b602bc1298283023102be0ff8e0b008a016402d81f1078e088c0e1860d06220ac204ac05d00b2016c0f19223238a0374a678781044602bc4d69562809f01144284019845200640228de904ca26ac119804f17f623fc04a83d1183d0256022805d00b63bf40258027275225b4427856b2229013e02e805b0096011413394cf04ca18cc0f8865d009e085477e82571126170c0a782bf29660f5c05881150899013e02e805b0096011444983d7016a013ca8393bd10c5013e0f881b90dde0a1437c804f092a1bda00cc09504ca18cc00c865f134614cc1148c2913da23fc0f8805d00b6016406d80d3046611cc0ff8e0b01d61a446de80f909e21e1c38183d3277a0b543a187910233032c35c832e812b18cc00c8c2913da025402e8059067208cc23983e32a8e541a00cc229023202543c98019008a017406d80d306da0ce44b5847307c602b41384119a4fa197413282290c6607c402e804500b24dcc1b68473046607fc705811901d61a4448682ca81d711cc06980db00b2016c0f88085029a10f42c188d50b5e170466e892f01d62b7c25487a0823307fc70580d301b6016402d863303e21e043aa80f908a602144218cff0b0624bc08c40f983fe382c06d805b03e236f413c83d3080213dc1e380f90fbd09e60f885af026609549de42298c66178c32f805d00b2016c2f1863303e21d6c3a2874f04f215dc44a86bd0a7a0b4c0ff823d06f60a1431b950704ce55b411442d38bc607c43198279112a0fac022823284f31d3c3a280450c86) (ReplayFast.packedGroup 6 0x119c22c8a5082fb0a449c9895a82af2ea46778d71133a266c69a86668233055c0e6817d02ae046453082070a42080a08cc157023206b406f8a5f18960a545f5415782fa055c530821c82af30640be81ad033e055c08c80df14be2eac64e8d711ad6471c987839d199609f46784157823205f45938a61136904660d6867f0e7e05f43d981e903da0814104819f152202b459281150da6115497a81d5287e2c7c3208af70af20e740ab81188413147c0f6420583da147c101c205155107b60f68207035a05f40cf81e90e66037c0e68203138e278c0e482192866295a101c1e903da07340be81ad040e067c3998203040a0a545b281c9043250cc62142038e662d5c55481c90432080a103c1ad01be081a0f6c17d035a07b459081e9033e2e9408083970f6602b46b482190a1e357c6ab8209073a107c8cc80310e060b8a104c19f174a1ccc0e48d691642143c6ab82191abe1224675810922c233120f6c1ad02fa067c0f487b301be471c98780ad073a045423581ed144a29740848a3483db1ccc0be81e90592471c1c191b7063e07b46648ba919de351409181010afa03120f6c7330a460b220f4c17d035a1ecc06f81ed03d2286c6038ad3192e067c0e791c7261e2de40568c9b073a31bc08a879718f61bd4091846b0e3604f41258c90840f29645f28295188908160d680df157a0a544e341e9835a037c50d8929178d07360d680df14ba2fa414a8c48835b05f40d681cd14b625045f381e91ade264419f91b7238e35b41a3839d124107a60e6817d14c20cfa0e6c17d039a07a46258a61040907a60e681ad14120a8c5de817d132207a45b29303040907a60f48c25073a471c102cc0f188907a65cb8c45236e31241a38109182907360d6817d053a0a5c4fb81e913c608141c1839d075228d44c88a5f039a0d1c52e8109144907363cc813d0e3646dc52c81cd287e154434485030202271a102c1ad053a05f452e89c7238e0fda0f4c1ad02fa4c0ca428a5c835b06b40be927d040207a45d54201814208020f4c17d00ba06b41028a9116f22ea41ce8b8b02122e0c1a391b703d108165d48a91238e07a62908ba4835b06b40f482050a463122102c1ad03d2148c1e54203a8662f8a0d6c17d24fa06b4569821d14924c041a382c8835b05f40d6852303d608720fcc41d158107ae93e8d7119362924980834719de3324402854b2866358a0d6c1ad03f205f40f58201874e06e20fcc17d035a02840f5ca91173e2ea493e8bab0da2019c3748c33005d06b60d681c883d32c8c55e8297155107260ad806702061ba446e802e8207056c0818b1b072a2b4a081c1010206324a0d6d27d02fb18ac06f817d035a2c1a0bec0df02fa06b629182bc8317196c9a2816882fb2af414c89c682d7148c68d4169803a196c3d58d250d45059607180ca829f14fc2a2410d8d4a44b2039cb8702122ed2018c0731e8a00c49cd8f3880e701cc2098f3a80e700c479c8073038100c60b483ad1e0600c47a38f0d021a3d14343840d1e763bcc12881eb0fde3cf440087fb045e105c78393ad1e7d0436786810d048600ac0a7410d821a053e2058f3a821b3c0c7868f29045a3bcc12887ef0ff604340398af3005617d44ea814f0c2a0c9a0a7ca311e1a3bcc03980311e8e09b413a8b350c42053c31e8f3d03d619fc695414f804215dc1308729029d043678182770d06369ca0c8f3a8153397c3f7407380e63ce401887ff008a080479f407380e63d142f09159037101ce00e80df00623d1c01080731e7e1a140dc8099019e017406a93570b06027411c8c9880e71ffc018c01d006201cc79f81651e8a1a6c0ce40739bd204346f480a900e6471c96840319bd200c20b4c4191e8900c6018816901523cfa0b4c0310d3605a2054c007041500c60188f3f01524b44086c045041502a60188f3f25ba01cc4db8bfb149e082a039cf391e1a34ac5a4820b0812090479d8683283100c679c8f0d021a3cf401891c700e611dc5a48d2b0d060f2411e8adf1e5101ce00c80d704d500c6239847b0862030c00c80d71e0e3ae403980310151043679c810d08e611ec21c804502d504360be8631238e0434ab688b8821b3d0c786802108ee2d24695843b044a2624108823d1de60434124837a82fb035c9dc8343092e11ea0b5cf3b081a3d120b2cde902c905a67a2816588323ce2086cf391de600bc17085f90405024608080908087010c734410784a60a34144820f0f124aac63c837e81d7152c38c813f039620fc41c87e5106a22640b4816b0a52149c8ef80e7041103963b08a9881c7094c1bc81b70359025659a947304e9024619a8f2881134224829908d0e163c42038c5d50b9e425200ec01d1c1607fc02e938327360912037c09513d2252201fc2d50d1d00765a0801c806b024423b401d803a00d401f80711c3a01bc6df83c1077a4f847488e6707761e6c70193df0f9e056c047407180de01141e083bb020e09d2037c08907a100fe01a801d1c1a0f041de93e11c5e4fb4038803f1b5a00c403780e302b6024c3e387f727da1e6c07540e39c4e0ef41dd808e80e3389c1de83bb011e0fbc0448070806b00d4123801d0a1201c201ac247003a00fc135401d81ca007401a83c1077601140718107800e34aa071c04507820eec69583c1008a0eec25b867f07820ef4038808904de4f849f68031044a)) (q (ReplayFast.packedGroup 6 0x44b41b7894c8277037c09d412b827a0e2c084814502960abc08c8277018605f441f88370922216c41481a706be467c1b182470f7e1dd43bb8717060a07fc89d828b05120dbc0db8193054a04aa0c9cd611a86277c896843482fb0e2c084814502fa549c592417d82122c1a0a5c2af0212207c40e882b106e0d8c3b783c5160d0516157838b027a017411281c70202048c1988491028a207c09f882b018a1de41b14145a7820c1c68d877129b504fe157838b027a208c40f87e5102e20ac0b3912105e621bc1af413b855e0e2c09e8119160e2c8c0e583212ad220ec41b882110520d7c1b182470eea505c0ff8304827304246b88d1d03960d541d7838b00ba04643d18337078a20ec41081391996083459381c90202143c01885eb1ab904e61aa82fb055e27740f4410980ba046496d91d9027249f40f4813f027604240a1c5231ae1042693e8145039207a40848cb519de14840a18cea82130424664880503d64c12084c521021208640a58cc4828b2e0c5d48b8b02122eaa09fc201027104ee09c811923b249f402e92db1eda07a209cc13f1eda04fc09c83a9074e04648ec805d25b604ec02e811925b6476409c83a7075204fc0a28a5f19e235c4665827d1755051602e811925b605146648b83039208640a5d433198505160a18cef17524974402414382122e2c0e48219286633a209dc13b025104fe09c83a9023201748ec92db03d104e68e38139136904ee02e811925b604ec2908cc8827714846778d71175250e44024139a38e017408c91d925b6147c6b48cc5192e33ac0948109238635aa083c0b30d66041a07fc0b30d664a34106825f0885038e00e8119012202cc02e86b3043a4954050928b00b2016c0a48d0b01c64a3412a85c081c748bc0f481190a320bfc49c8c34812302445cc8091120604648ec91b700ba4b6c0f480e301fe04a66628a59174a35a413e8cea81ff017408c809125b6476448181e901c646dc07f85210c3d03fe2908d3481c702448db8c7d193502460488602818f28b413540bb817e1bba048c9110232024407187890cf603fc0f680bb04a60e840378205020204a40638a431972343c1db81230afa02ac09c81430fb204ec09f88570702345435d819903f1031e094809101760e84102806f01fe07b41c18911054a55a410480c68253024405d83a303ae0e8410280ff03da244468c8cc729b6041609180c787c220ea05dc0ff01220e0c48880bb03fe031c68c8cc7019235b2063c911018e073c08c80e301760a140ff80ff03da19ec048838304ee0a9465c8cdb1a1e0edc0918207055e15f405582050606026c411881f0b12216c0d5882b0d7605143df9492818f02ec0ff80ff01220e0c58840bb8232031c07180ff0cf61e0c3c68091003a046414480bb036201741228477145a4bfc137817d08d2509c89640c781c604641b7867b0122017413182452832007407f81ed0232038c33d8091121611dc16080c7127e23f2063c17d032606b48b38a5b018e3b7207fc01d0232038c3c6805d041a4a34448831704a60a1c77e8b090c0d038e00e805d0232038c106928d25b20a3c12981bd062a242c4a740e381220e0c488811903da038c07f809b0b1204a452d8a43144a28d40e881052ad104a607f809b0b12038c0f68091070624440e78129054a32e466d81091a3504ae35d8d0e8253046468c8cc719da4da4082c2af107620dc41088290606169ca4940ff81c607b404883831222081408080ff020a0a946638ced024604f415780c509221dcca6d41059972336c13e8d1a81ff081403781ed01220e0c4888a5b148608245128a35047655a2071c1ed0122046412983a124be0a2c05b80e281e30ab439740e382321c5c02e824128e609bc23b85fb1bd220c2048c9110232038c102810101222a1407881630732023a078d2ff0061024602e81190f1a0244106928d062e15b40a58253025600ec1544091823219ec48880e3040a040407881cf03da02446878cb90afa02ac1db8123028604f409f8cdb10ea3452048c1ed1222038c102810101e204641528391198e02447288123231a03149558cec81c703c448881cf00ba046404d858901c603fc15281050f1a1e2433d85b719da068c6638129064a2bac6ac41a3841a15b443f814b00760612082c91101fe03c415280e302321acc54281a3006204140e6820328d9068e08c8a850136075207fc0e30136244408c80ff0076068c54281d5901207520d1c05d02321e343c485b719b6052c65c92f90649052e106928d04aa223a07fc0e301e2244408c8031020a073407f87830cf6118460282b5218903fe08c86b3150a080c68b8d31056a11ec86240e3813616240eb805d02321acc1c982331a32094c94580e302a616dc38b928d0296252c0cc87870e2a1e2468781ed1972028c1458663191a07fc0d18d1281e3290c07883930722297c04d89e281e324441048a43066a074452d87a702320f1441d87dd01e2278c09c80ff020a073424286b304060d3c8cd420980ba04640918125144a11c452a40f182b602444b380f102460494512916114a9081e488810100ba046438b928d1a1e07b4a698cb8840b2e9c16189e28407077c2b291f7256625e40cb41d5856a07520f6cadd0f8a26142a341e985922b4a0abca5d02ae35a2058c1a9016107563748854839b353c4c58a52835b) (ReplayFast.packedGroup 6 0x20fc41b81ab26ce20a497540a5811a042400580df00c2021c037808f012202ac0e381d700ba04641e4820d165a19840528829105620dc05b8d1b078a0c7c44880fe816f0ed405b8d1d1a1e344c38d857d0de622d205bc3412a4d0296005811900ba0834a0b82470122042406f8061010e01bc046808f01560d9405240ab83ae017408c8ba717222eac5c18ba9174207441e483412a4e15ec3798b9d264a20da048c08f011a002c02e811901220834a0b825319de143c6734091811e02340378cc90a1e3302047c08d00de0184005810900ba046405b8091011e094ca0b820d1706332463781c90a420864662823f1985023e047805d02322e2c66d8cef196a510c1068b1510760ab440c8c7b02021dea048c0b702120234047806f010e002c06f806103ae017408c8091172207441e28b83106e083458a882917aa505a048c0b702120234047806f010e002c04880aa816f0184052c0a5193902ae046806f021232e40628c84812304f402e8119288620fc41b87e5105209cc1b282470e2e48c4a0b878d0f0619e41068cc9197e1484662887d198611f4098408f80ba046418f847115e90236037800b01be042403081d700ba04645488b23160e2b9459383b30792083458c9417164a15f4331824704a62bdc38d8365105220ac41b88b528861bcc18f8471163901be043800b01be042403081d7018604640378a91160e2c9c0958ad30642536c09d883b107e2bdc40c88210fca094c93094170f1a07fc99c8b1d011a128459286f501d60c2458f812122910236569810316361b642a482f701e22c7a037c10902d601bc043c00b0212017408c8383020e023a037c32b03a2002c06f810900c2075c08c83c5106e20a40379417048e094c2918ba91ae20d94677406f8656002c09180df021201840eb81d1078a20ec3ee81ff01922ea44b38c9a80c30184084811900ba002c0b3873300de021c452406f85f6023c06f811915222e9c5c88b8b16f207444c281232ad20abc41d8837104220a4181830703fe1dd41b0941680c3042408c805d0016059c04780df00de0834a0b8b2d18620ad412380190f1a02345488ba717222ea45c581d12ad220dc414852124b62e945d189df029a15640309462811b002c08c805d00de0834a0b824702120ad40b3808f0e66037c0438c9919362b4c6428c7b137e55a441b88290a42496c64b8229192901be08c805d0016059c65a8b83024a31ba005c109001608140378733010e180a037c00b0122022c084800b0122017408c836d041a01bc144826f016e51ca037c25504a651cc5cd400b80ba046435986710272058c005854300de0f24106814b06b21f3489d89c3036e06f405b80ab017619640468a15029d02ee00e85430dfa27ec88a853b0a8a1ec41b940ab803a184c30a869f132a1bf41b989fa80df00740058543023219c402e86b300de1ec404680ab0cb6062c3dc87631a0e2ac448d86ee815704241a680ab00ba01bc0b1846b02122b7c09c808f0176091454983af126902ee0848139000e4ffc5cd40ab80ba01bc9b9808d8c2a19640d4408b82120d32037c00b0a86058c22a8139023219fc02e806f003a19c435987ab0cb6062c3dc87630c2a2ac405d847280df055c0f489650a4204a2005c13900ba04640a2800b0296148c08c805d041a44ec1238a9115ee2c9c1c786d315a5002e0a28163043a11ac0848139011e01bc56f81691522271c5838901120a2b9457b8b1907661e8ca93813d0afa02ac491883f107206ac07087e51132049c8b8808b011a002c3e8810b019a2b4a085caf705922c9c0b6810a82d3148c0a2c139021233bc5d48b25027a05a46648145193505a60848d1b00ba04640a58d71169a326a09cc13902c70464338811502a71ec410e413980ba0464129913b04220834338925f036e1c5c35984730f620414905861504de1cb49fe8376820b194c32c86710d66094c92f913b036e08442bb89270d861cb2052cbab010f0464082816302720e8c1cc8153255619c405280910082021c2b3413982c6041408482b50272017408c86b3011e336c6778a3503961e8ca9382a5107633b445086710cb6062c0b487a90c0a1bc438986cd0dae14748c28ce50ac633aa0b1c1050272017408c816719de148c57b4105821204e402e811902c633c46b8825302fa1624a0b8105041a332a0bec11904a6042468e805d227607fc1068ccb01922c9a082c1091a3a0c840e580df1ade2c9c082956882cf0e8c083413982720334092c193024a148c664412582120ad41aa805d023208340a580c50c160ccc08087a30a1e248c6ac8543054a29542908a331aad031602e8119041a04040e38109056a089435982771a36031452182a7282e2cb4406824704aa1e343f8817d071604f41af882d105e20643f282f705e6059c36a940c818b017408c83c91a1e15f4106810107160d540628121024a344c38194c483270424583810902560ad41c5813d00ba04643598ae5164a0834a9388371052052c4889417165a091c12a878d06be05f6156805b11d5052e10687cd0d6619c40c581690c2a1bf2066c10905f6051409580cd06421f12095c1cb160d0336084814502760abc1c5813d023209dc0a5812b160e297437a93c12a4e4d7c06681a7107e20dc0ff87770e3a216c414868314ae0d7c52882470f7e10d489d828b08aa))) (q (q (ReplayFast.packedGroup 6 0x4b4423d817b1dfa02b497f808880cf1d8401086fd01c603a407280c101361d6c033924f017a06ec56388cc81c7037c0608761063a00843ad86550cba05ec07f80e3067a2b7c77e80ad12c6174c64d40ff8dfa2b7a074c7610eb61d2465e40c18eaa1d2407485dd018103a63b0875b01d2036492784d70ac607aa074c0e91bd228ea074c65d0caa1d8401087550e9203a4239843f02424c7a074c7490ec21d6c3aa80ff099a158c074858d245e196c3aa874901c6053421f814508ed03a637d84fe81b327ac20a841b21a502be0f194e1016102762c180cf013900260f7803d0096002402e8a9b07e2089412093730b52171c1f6830b1082128411794310186036c06980af0b06066c912877f0f0614f406c826f10860bec0b58227062203a487790f3214a0b6c0bf40e981d223440fa88d881d307dc3f7881119f603a443d909c833709bc119819b12d907d64eb81f50e624cdc87041f58c4e07d4340868721d901ae0358dbc82ff17640fb87f5111a1b749b786ad0d5e4284188913c82e705cc0bf80a4848716cc2d58092847f026c65940c18182024a11dc5f5012508b69cd8a0b1dad073e22081ce8443002c84441598a724ec42cf414b82b2052a10cc5b5058d07f617582ed005d07469b985a9275106ce3d8855a82c30b9c0d941118f5a1d6c2c840938c3601b430b408b9f3e2fcc83d402d846a173c04540098012375c11040098d9a37a4110819500124dcc116800b1f1a195c016905a801337a4004800b20b50026110819500124b2c264800b1f1a00b60889054801308842e88219032a0024765905720a200b40b081d08013002477290df005a189c7de82f103fa1a1c9cd90ec801308ec76f80090f92222c219868727364382004c161005a131404980091f720bc4601423b8e6a17448a9888911161f1c3fc886d1d8a058401693a483a31cd40e8422f80164152116d3730b6216a46f4821925964e6c01e84e1045a036c069805d00b2214405d88c30b0608bc11991b714660792119d5470e82088a117ca3f02d609ba116d39b045300f439e422780163e3210cc4db04310886005905c8433035c1d241dba966095a0cac00b1e150036006914c822f275410a8116822701b416b409783b64acc0108097032e044c0ca40dd80da196c627950d01b9085e03686a484172a442918ba88263337c024813084134c843e986a2840f2b7c51d4205808e114a101c06d01be45ca036c00b03f2090c10e84a1044a21e49cd82b500d907fe451845b07e507e628b82fe83db0dac1d741eb85c2307a0ebc32d209a3e3482e825d1e1504c60238130811f0b9404741b7801601b2097c25313e903460f9812501a6036c3c8814a803b075c00e80d5037100760eb91c10d7e04bc3ad874f0e8a006400e81b706fe445406885970555034606881b8836f00640db814b15420172097c1d70d7e07ac0a582b9061a04bc05241eb819e06e40ebc1d707464e4a0ebc1eb03ae1b8c27f41d783ae1afc37583a31c2a14420f5d161074644520ebc6bf07460b1c0088afe83ab1d4c3a380aa821b115408641419e2241cc0a08f9683a30dd48a941cf8462100a0e6c007149d072e02289e4821310e4026810883930914015410988e62c142c5810883871ec435141b59e96104c7a84115967604520d5c09d005105160598a930bf62cb42f48253028a206a0c3c75d0042061a0d1c2dd034600bc0d3c2d90001068e16d88d6833b2a1402f401d803a06d2079c01d01e5064e00e8384831f0074110418b803a09fa0c3c01d070d05f600e818682f700740ce4177803a23ea0b6c01d09dd05ae00e840082d300741654167803a127a0b1c01d0631056600e835082af007433b4153803a164a0a7c01d0a29053600e867c829700743034145803a15fa09fc01d02b104ee00e8cdc813b007404e4139803a05ea098c01d02ed04ae00e84de825300741414127803a2ae2092c01d1a15048e00e86ec824300745b94119803a31aa085c01d1879034600e80d0821300743804107803a292a081c01d12e5040600e896a81ff007441e40f1803a2572075c01d0c59038e00e895681c300744a740cd803a24f2064c01d1561031600e85808183007449b40bf803a24ca05dc01d125d02de00e85c48163007435540af803a2492055c01d155d029600e81c281230b341728f22811f0b9c017408d803a1004130408b90661842043c0af08ad01be17c805c80c30404157813f13b9002e08488f10016017408c86b300c219c403780c1031501be08c8061001601740378087041a44ec1ac81b1036e19c410b83c901be02c41338265031d021e00e811900c20174037820d06b206f43e686710d66184c30a89fb0aee054c499406f80c2054c00e811900c219c40458a8502122b7c06f805d044a1acc08a806f241604146f492ff22e608443d2895f127a23a41198087243609947d9839b2181021e00e81b7036202fc48f8a3a80df007402e811900c219c408a800b01162a140848adf01be1acc3098615048218749cd92ff145a1a0c3e6811f08e615dc0db81bd06b630d449e895111d2225a030c11900ba042400580e300c21994291891080c30074359925500b605241b6834d1a161d042e0400b811a01bc043800b01be042403081d70232023c04883b50156071c09e80a51972332c664931519821c6c5e9857b0de6) (ReplayFast.packedGroup 6 0xd40508045075a00dc341802d0486010a016c04504ea01f48db916f01ee27d412181a5037e00b40004043806a0114032827501ee45bc1d6939b006e1a0c050807d236e08940df8b0924260ad40eb4037801611dc0218036806b545c05085dd008a27843d68a4f13f217cc0bd81270b2a164408e81b10069028602292d10016033c01b403f814200fa083c5bb0576098207fc0bf0472140207bc90b25fe05dc47e40f5965a0672079c5d511dd03be0b9890881db17d40e640e98be6073204fd1b9189d00060d1800105ce027a072c1910be617c40ea40d5838a0352071c0a102e1035664583891901033e022847a818b196c1b440a98b7202a204ec0f5013902e614d8130804b009416a40b5831603da059c0cd029d007e00f8146815f041c0ab40a98b520fea052c6c102d9027e16882e91ddd00060178001059e068a04ec4ed17fe28fa04bc47b006d025600588248107020c04a804f801600dc9cd804e812b115404a867f0e7e037c029821d0f6245440d884550bc2480c53e83c312b207fa04ac0830ea2014a041c06d00a708a46f4804f0d4a002c01b9373259601742f389631ada118c22c8d691a8a111491183fd2ada13243c1805303b1013e6f48229009e002415a91b7043901ee1f382f480e3002c04d875d02be082a029c03900f60d0c02280cf00b2035c06a80951b8e091401482f900a6210c327809f018a04b41ae40538756014c617828c80a7014c2d985bb0c1a260c0414053805210b467f88631182014a01fc05d007200fc03d8343008a033c02c80d701aa025404b810100e1025e03d80bb0d1e16e42df85b1085e214c29a80a5147e009a04ac0d503e60272038c03f068601ec02e8095047a2eec06b89ab008a089404f800b006e106c03881e7110242548128ff9208e423c78a93590c521adc3f7832f10ba41fc04b84a1259610a204fc263130d025e9be810f09d2149447093a8812b035406b8059019e011403d80391b8e00a404e82f90176036403d915926ae0fb42d581a309c210bc64d8557183900fe9ff805d0072016406b80950436232404b83ed22b216c401f409781ae011400584f8812b025406b9471008a037c01c809707da088422b83c30651025e06b8045004d025601c93b501ae106c060408b897a065203bcf7316063e4a03aca450fc101ce54385bb0349018e0458a1d00c63e745f9907880c7018c5f9886d20e202a476740639d863e547c88845114d01860368064808706b46a1845b14b500f603681a88067017403a8045008600f41008c1903c20d1ca4691c70f6a4c040398061006618240058880806708045d48075183200f4031948d238e0d1c9808383063e33bc38d8cc900661f6c0e392d480eb3db401e4073879a00ec0574063807a49f40a1406181e602cc0a94043807a010c93e80df0a46368a021c03d1eda080460c80df00860e0c1cb91c7175d010e60c81e101be010c1ce930107aa06e45a5877f013e00c40768e6906f9010e01e80df00ba08941a3804300e62e32021c0df063e35b406f8ced038e037c0618061198d00f660c927d00ba0d1c590930103d100ce09e92fa805b2c2490940219bae00b4010817101c5008601e92cb005a135c021805d00b2025c2688021046206f40d780b080434b2c01684d700ba016404b803d0042038c03b80cf01aa0be42898134805b00cc6f492cb09424e6c03187ff0059018e9cd8455001602e2019cde9259600cc03193130129018e6f492cb00860d2404a403380864e6c6f492cb09420434239802d806225a47e391052202123c2868037006600b42d18a7e80874dcc2d5807500c64b2c071830b01ae28b49ff81c122de0124021842f119e125c98f40a7801641a203ad3730cf6018c21f805d0bc202b44cc4063807a038c03a878d0f061e2433d91590bc2029c05a8063015a02e601b841b20d102d600b8a0f027e0a6c0be8158814f4b2c07180e500ea45642f0867b0cde37a4264805d131e02b44b480a700f2368a03ac0e300ea00f401093730b5602e402681d1005216bc0e080b503b2035406291a481730084431890b017103969ab80e39bd209d2060c00b006d02f62ea833a808701341024037806e42346eb8042811304dc5394043854200dc84685df047610aa01bc79b008600dc78884bf0281010e9cd90890e1200dc78888f51f2d00de05e8a9d006e1e6c0448f972112173c060908d0e12010c82188d326de226c3fc889e808700dc84480c1211a1c2484580bd0f3602247cb80e309a2135c84290870d5e1b6c44d87f913ae104c769907d009a010c8c480970381038e07780bc81830fc405ec03709f1022601b84f90112421425184a7210e0f9484640898942169201bc089210a00dc25284a3017a41ca01bc089210a3e5c01b908700fa414c06080e3211a1abc2ec870d0dba226c01d804527361fe483981fb0856089425840e381c641cc20581cb20f9038e01b908709b2177c42f40c185ce0b3416f908d208641942ef84d9023502f69049086806f01f48298037276e02247cb80bd059a410c403916115e610aa05ed3b720e6022484287e91f2d00de7cb93b720e60224842908d00fa414c173870d006d022604484d10a35022602289e5085501de03b82f8806f00dc61340678182039456f865d0caa1d8401086fd2586038c07487490eaa28443ad80670ac6)) (q (ReplayFast.packedGroup 6 0x6606b800304dd005e5fa91b7173202c44dd400f801a09ba004c00d10a1000e00e805d00b6034c06d8045000600cc5cc80b1001609c2001c00b00ba016c11280d701a6036c22a80c30012214c02785a90b8e16b40dc8a69001e0d340ad82fb02962c549d4822d00064b5c03b87c08013007402e805b01a6036c00484a1031e2332004c01d003201142e4800903e2017411280d701a6036c06182ff0276160c034825903720ebc0ad807107360ee4761400f801200640f8805d00b6035c1a68087008d002606980db0136017408081f1003a016402d800f04aa00a405d801701b60174007801924fa4b2c45d84730d060f245028adf0011003e02180d301b6026c02e80d7003204040f8801d00b6037c9f08055017644542c1808102d6017c00f809d014a018c46d87ad001d018e05688cd0301007e250946909ce11cc2ae8431003e236c056801b00c5017e42992cb061e16a445d91b9147e236a02ac04327c2034c06d809b00ba035c080801d00b6005c42992cb0b5622ec27081b904b60234239874d0eb201540819544802f138c00b404383e2017402c805b01a6036c3c8804304b206aa00fca3f09da243a00ec01f00ea29a400e86e90942375c02e822500cd007e03a8a6903de007c00e86e90942375c02e805900b608948db941d0efe2e6402f800b134a1514223405f81a6036c03a8a69003a375c032801f03de2e6408086e9236e017a03acdd701ae011406f8851053e01144288033069a00740c88dd700ba01640f88075029204940998407012901d606980db020207c4022885100660d3400e8bdb00ca017402c805b01ae06e40f2817503da00a412d80bb1181007e00e86e909960644032805d00b2016c06b80d301b6546c03d8a69012611cc00f8b99283a15bc3c0877f02a201d42a0401f84de007c042816b04aa01544b69544803f546c014801f044605d405b931e812701ec53480d700ca546c1d8801d03221ba402e805b01a6036c8db8565075e07940ba87910c1901ee06b80652a360ec400e86e900ba016c022885100660d3403d8565075e021e0f287910b82049203dc01d0dd2132c022885100660aaa03ad31f021225fa038d0791f220acc767406581be186400ec05d24fa034c06d809b0202016402d80d703f21b84371806500e229a400e834d049a2c541d887470ebe546c13783a327c22694429812a80e307e437184a100ba49f402d822510a6019e15a81b680cb034c06d805d001a019c04d810101ae01c202fc47300ba016402d805f084e1b3c014405f81ae210c1374047875e028201dc1a11f8100de17282cd1e4900962ef80e50125005e45e82fe802351bc59b400f832602aa006c00d001e0db4012819f01be00441a4816f069900466f4836d00ba01b4013800d801e2a4c1b680250136037c008826704ca003497f8405264214140c882ef03be11cc04389ce8023003c1b68025033e037c1a68dcf009a242c063938511ee0e8410c400f86da037c007803b004a038c02f400f808e005c007828106da00940cf80df00ba005c33780650d3a011c00782b10026194c0068169002200dc3c381851be501961b680df00bf003402f404784d2011a007c36d01be00940cf8013001e01940d791f71399003e1b68653004a19bc06f80170d3a067c1588013001e028c0cb894b08a614c44e4406585620db4429865301be004c00b869d04f20094337805d00da29140cf809b021601943d2834d0dfa2272032c11901fd011e1b6804700ba01b403a404786da009400680170d3a0ac43298047074219bc04d80df002637a403d8a11021618ba023c0df25fd005e00b806506da037c00980470f4a01740368a45026629da032c36d00ba01b4522931e808f017400b836d00da2914032931e802f0db4337805d00da4a041a6400d802e009404d836d01be004c02e806d047a011c024804d023e003403d83470562194c14986fd13f614bc08386c913b609ac077813909c901ee0128acd06d900961b680250076037c97240259bd2009403d836d0cb60ac40c4805c804b02fc1b686950d3a01ec32d82b101be01740368025021602a40628a4511ee37a4a80865109c6155c05940c586da1a5434e807b0ca6196c15880df0026042c054834d238e19141ce85571bd2242c271862f02cd02fe1b686530562017401280bf069a299c05440bf81be004c37e820d073d00961b686950d3a037c009805d00da02fc3d28025020a4a5c108811f01e244540de81cf025100961b686950d3a02a4012834d260203c2012c36d00ba01b40548a450d3a1a5403d86530562037c00986fd142204a46e78025018a39e401b40c586da037c00986950d3a02fc32d80a900f60174085806d148a04a46e787a507fe19440b1950900bd02a66f4836d0d3a196c34a810b137501ee03d82ff06da196c09186950d3a493c32982b101be004c45e80cd06e215c429681211216074a03dc36d018a02a4927805d00da01ec3d8811502a903161b6924f0cb6017405480c50f62045446640c58ae60dc203dc36d0cb601ec2b980df06a63d6c64940a9818a1ba2050c0cb004101962da82150151010e1d191e6806f1dfc15f8a2b01c100d631f822b197500b6050802d006a00dc48c8039008a28b49ff80f50092011c05c81df126209b412193be806f00b405080450f0605f491093fe805b) (q (ReplayFast.packedGroup 6 0x60418007001200344528037000200940098687001e10640024009914a29b416682e51e1100060038083114a000403e89bc800f01dc0038089001a29e2003c08300ee017400380150112002200ac347073a0b02004c00d0106001c03b824f14d201a41a6826f061a0d9c4bb82c70b6a041c341938509f6138c27f4007914a023c3cd800500120e6a001c0070006256a008c2df0021004e04881dc80230b94018400180022292003c00700e9000e0038002801f001ca0a400981160012003c05d0022003c0198063050201a401a806d0032001c009882526ae021c04480790b3a0022008c011001e01b400c8033002700e4034828100dd0046009931e801f0044007804f047a0152008c04f000e005400b8275047a09bc036801100c1005e3378047002b01b400c800700be19ac00a8043010a01a403b804900e6008c6f94015802601b402f866d148a01fa002c01d00ca413406c8fb521a6003486a8a3b005609145868a93219a10c43138235000a4e52007c7b1001d004e003803c8023001c2bc400f800e00a2006c00d000e00b2006c01500220034003800f1936004c6c28962801f0034008800f002d0056008800f001a005400bc8d50106000200ac0111bd20c8c00b803b001a003c0038c9b0eda00544b1807100f63bf41328225048a1a340fb804b011a1fbc3fb87f50c1220443ea888d15be010486990f1214605740ca40159bd2001c38b85fb00ce009a008c011002700ec00b40119bd2004432a85e3001a061c00b8111000e019c007875b0e9e16540d78257040e1d143a785e3087e004c0574011800e1862007c01500ee0b142da800d039a214400a8077058a16d45b881cd0332003400b91b715be001c0258085008212a427182710022262c007403b801a46da00ac03f00960c441898017001a00ec02e8041236e15b410a805104e21afc00a87ca80a3001c315403f801a005c428803b800e00340e680e9048617dc18d81af185205ec9564017800e003402e80170bc6177412280750006012c020872b0522326a00bc05d012e001c0068095048a005c4818003268e288c0298026802f003402e8095048a005c04b80070c824c7c3f095490422083c01d8a2304ca1d2c4f3848b00a601040c184e304f60b4c0b2803e8077001c049803b010a014204ac01700ba001c58480e901da0254aa48bad037a1bba04bc097000e003404c85e30bca01d40018851043e1cac06c8213008226cc64d4099aa8e025c003800d0e0a01741228efd042a25b46de8a3f109e03ec27581db0d9203ac32a863100061edc8f883ce812f03b4aa340958486001c00689031851005e00380168127001c0019306811b035411f85bc811302e4035400f801e272a00bc00f002d021e007818c810b003ca184083801e03da040c00f02e101ee007812e80ef003c4854075801e4b42009c01302410056009801480e3003c50f406f80264cba035c00f145901a6007916e80cf003c23b403b801e11e2009c00f002500de576803700750196041802d00a5018e007817c80bf001c0e14057836a102c20c8f54808b003c0e04041801e4bfa01fc0a7004200fc02b8031008a1af405380210082016c8608711026e08dc17283010fea209c1a2841305f643d402f80210392417a02fc5e3277a18043a585fa80b710640534045814e0084022403f814e008401f8045801a010620c90fa807f00c401080a7007e039c3ca8041008a015e20c8fc4808b173c11b80888083008455a80a6807f106487b40358226026c06f8cdf296200d402b856324ea026c06f8cdf000e06cc3d5803d0412209201ac09b01be337ca588007006a28040368c4e806b011403687ab000e037c02d87470136037462793fd19be4634390866f2a0a00fc02f8007008a01b4627866f2a0a098c02d80410069017e003802901be004c17f84210d7a127457089a480b701140368007013d011605c94b0806b1eac06f8013000e4a0c2f38cd50dc21b9401a81d4807f001c1d187250ed100660039344802f4b4404b4003800611ea007c017043a4dcc2d592cb003200fc006951b00ba003c001805b299e078c22291c502d62a6c26481a501f900fe00b804500a5006602e809900c6002c02280191b8e01bc13840198032002c022831f007e017a031c00b008a000c6eb84f880c30aac1a6845f263d017e20d8f9a80b33e4c2098f9a80af001c07c40558d06011a027c0430439011e23980468087037c030804301061ec400382d700da1a8c19c8b3b1049011e0898043800e1a92019c007042d00a6036920a800f001c34d8de900520252003cde90052001c0134029801a0174101805d001a037c00380130c021e946de8033166600a44838de900862b7c06c4043a4f604cc3f391608067017400680df0026194c0148659000e1a5434e82030c02015c6de8a930f4a05a408b8a4501921ca42c78c1e8053001c014805d001a36f4122402980ba001c021803322c200a2021c00d000e0912019c00709da180400686590052194c0ed4029801a09141328a22803f1764079401d822600b200cc0030181005e022800b000613e2004c5071b2a19d2001c0450032002406d80d300ba016c00e80d70006003c0228019229a005c02c80df003e36f4549806b075655b43f089e701a1007e51d8b3115be4bdcaa384ff151622ec0b088ff0169) (ReplayFast.packedGroup 3 0xe800b000a10640008045000500060008058800b00047cd40039f22000600380011bae000a000c0050012000403e800d00ad000603e8001114a0bac552800d809a01aa004c8a5000200440ca82eb156a007405340038006001e0408005801a000413a4003800222940fe802102f228a403e805a8003020c0008dd7000237a49cd88a5003e000c72e801b0b9a1a1c002802f05b6001c0448eb6800f22943cd940d017a1fcc3698aee800b0bc40d34003811200046f493730b5a0dac03b82c6800300040038083001601f4452888108320e32000c0070106229400091b70005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30147 : (runProg 6 (evenMask 217) (s30147,get4 s30147 0) p30147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,Z7333,(R u1 Z3 1)⟩,⟨Z922,(R Z4799 u90 90),Z922,Z922⟩,⟨(R Z1812 u100 100),(R Z5418 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6218 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,(R Z7542 u88 88),(R u65 Z237 65)⟩,⟨Z1155,(R Z4901 u124 124),Z1155,Z1155⟩,⟨Z2105,(R Z5529 u90 90),Z2105,Z2105⟩,⟨Z2860,Z6562,Z2860,Z2860⟩⟩,⟨⟨Z471,(R (R (R Z4085 u38 38) u76 76) u102 102),Z7715,Z471⟩,⟨Z1356,(R Z4999 u76 76),Z1356,Z1356⟩,⟨(R u44 Z2245 44),Z5699,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3062 127),(R Z7052 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z711,Z4538,Z711,Z711⟩,⟨Z1499,(R Z5114 u90 90),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5834,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7184 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7400 u88 88),(R u65 Z29 65)⟩,⟨Z967,(R Z4825 u90 90),Z967,Z967⟩,⟨(R Z1894 u38 38),Z5442,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z6346,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z287 86),Z3860,Z7572,(R u86 Z287 86)⟩,⟨Z1200,(R Z4922 u76 76),Z1200,Z1200⟩,⟨Z2136,(R Z5562 u90 90),Z2136,Z2136⟩,⟨Z2906,Z6667,Z2906,Z2906⟩⟩,⟨⟨Z512,Z4146,Z7829,Z512⟩,⟨Z1395,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1395,Z1395⟩,⟨(R u44 Z2261 44),Z5729,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3152 127),Z7100,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4618 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u86 Z1534 86),(R (R Z5159 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2514 49),(R Z5871 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R Z7215 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z7491 u88 88),(R u65 Z68 65)⟩,⟨(R u68 Z1006 68),Z4848,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R (R Z5475 u38 38) u102 102),Z2010,Z2010⟩,⟨Z2753,Z6410,Z2753,Z2753⟩⟩,⟨⟨Z349,Z3886,Z7633,Z349⟩,⟨(R Z1282 u90 90),(R Z4959 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2153,(R (R Z5619 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R Z6901 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z630 15),Z4328,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1413,(R (R Z5045 u76 76) u124 124),Z1413,Z1413⟩,⟨Z2347,(R (R Z5792 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3201,Z7122,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z754 79),(R Z4738 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5220 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6094,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,(R Z7236 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3704,(R Z7513 u88 88),(R (R u68 Z190 68) u100 100)⟩,⟨Z1075,(R Z4881 u124 124),Z1075,Z1075⟩,⟨Z2040,(R Z5504 u124 124),Z2040,Z2040⟩,⟨Z2806,Z6494,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z408 1),Z4036,Z7664,(R u1 Z408 1)⟩,⟨Z1300,(R (R Z4978 u76 76) u90 90),Z1300,Z1300⟩,⟨(R Z2185 u108 108),Z5662,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,Z6975,Z2997,Z2997⟩⟩,⟨⟨Z689,Z4426,Z689,Z689⟩,⟨Z1469,Z5090,Z1469,Z1469⟩,⟨Z2384,(R (R Z5808 u38 38) u102 102),Z2384,Z2384⟩,⟨Z3223,Z7157,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5278 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6158,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3454,(R Z7276 u82 82),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,Z7343,(R u1 Z12 1)⟩,⟨Z940,(R (R Z4804 u38 38) u102 102),Z940,Z940⟩,⟨(R u36 Z1819 36),(R Z5424 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2664 36),(R Z6230 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z247,Z3816,(R Z7549 u88 88),Z247⟩,⟨(R Z1176 u88 88),(R (R Z4907 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2110,(R Z5538 u90 90),Z2110,Z2110⟩,⟨Z2875,Z6574,Z2875,Z2875⟩⟩,⟨⟨Z481,(R Z4092 u76 76),Z7730,Z481⟩,⟨Z1366,(R Z5004 u76 76),Z1366,Z1366⟩,⟨(R u44 Z2249 44),Z5704,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u44 Z3085 44),(R Z7082 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z715,(R Z4546 u124 124),Z715,Z715⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨Z2478,(R Z5848 u124 124),Z2478,Z2478⟩,⟨(R u127 Z3254 127),(R Z7191 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7416,(R u65 Z34 65)⟩,⟨Z972,Z4833,Z972,Z972⟩,⟨(R Z1918 u102 102),Z5449,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6359 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,Z7581,(R u15 Z308 15)⟩,⟨(R Z1205 u22 22),(R (R (R Z4928 u38 38) u76 76) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2140 44),(R Z5571 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2910 u88 88),Z6694,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4182 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1399,(R Z5029 u76 76),Z1399,Z1399⟩,⟨Z2319,Z5739,Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z7107,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4646,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u86 Z1541 86),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2525 113),(R Z6034 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),(R Z7220 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3637,(R Z7500 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1037,Z4855,Z1037,Z1037⟩,⟨Z2022,(R (R (R Z5479 u38 38) u102 102) u124 124),Z2022,Z2022⟩,⟨(R (R Z2776 u22 22) u38 38),Z6438,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z374 u4 4),Z3982,Z7642,(R Z374 u4 4)⟩,⟨Z1287,(R (R Z4964 u76 76) u124 124),Z1287,Z1287⟩,⟨Z2167,(R (R (R Z5623 u38 38) u102 102) u124 124),Z2167,Z2167⟩,⟨(R u113 Z2958 113),Z6929,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4358,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5050 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2355,(R (R Z5796 u38 38) u102 102),Z2355,Z2355⟩,⟨Z3211,Z7127,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z760 15),(R Z4743 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1631,(R Z5232 u90 90),Z1631,Z1631⟩,⟨(R u49 Z2542 49),(R Z6114 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z7244 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z194,Z3745,(R Z7519 u88 88),Z194⟩,⟨(R u86 Z1122 86),(R Z4887 u124 124),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2050,(R Z5508 u124 124),Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6526,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4044 u124 124),Z7672,(R u1 Z426 1)⟩,⟨Z1304,(R Z4984 u76 76),Z1304,Z1304⟩,⟨Z2189,(R (R Z5675 u38 38) u102 102),Z2189,Z2189⟩,⟨(R (R Z3014 u90 90) u124 124),Z6991,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z694,Z4454,Z694,Z694⟩,⟨Z1479,Z5097,Z1479,Z1479⟩,⟨Z2393,(R (R (R Z5812 u38 38) u102 102) u124 124),Z2393,Z2393⟩,⟨Z3227,Z7168,Z3227,Z3227⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4764,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u38 38),(R (R (R Z5283 u38 38) u102 102) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2593 u82 82),Z6166,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3460,(R Z7289 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,Z7359,(R u65 Z21 65)⟩,⟨Z950,Z4810,Z950,Z950⟩,⟨(R u36 Z1824 36),Z5431,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2669,Z6302,Z2669,Z2669⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3830,(R Z7562 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1181,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1181,Z1181⟩,⟨Z2116,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2116,Z2116⟩,⟨Z2884,Z6618,Z2884,Z2884⟩⟩,⟨⟨Z492,(R (R Z4114 u76 76) u124 124),Z7751,Z492⟩,⟨Z1381,(R Z5008 u76 76),Z1381,Z1381⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z5718 u38 38) u102 102),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u44 Z3091 44),(R Z7088 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z719,(R (R Z4594 u38 38) u102 102),Z719,Z719⟩,⟨Z1512,(R (R Z5139 u38 38) u102 102),Z1512,Z1512⟩,⟨(R Z2501 u108 108),Z5859,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3260 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z7434,(R u1 Z42 1)⟩,⟨Z979,Z4837,Z979,Z979⟩,⟨Z1977,(R (R Z5455 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2732 113),(R Z6374 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3878,Z7604,(R u79 Z331 79)⟩,⟨Z1248,(R Z4934 u76 76),Z1248,Z1248⟩,⟨Z2145,(R Z5583 u90 90),Z2145,Z2145⟩,⟨(R u49 Z2921 49),Z6707,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4206,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1403,(R (R Z5034 u76 76) u124 124),Z1403,Z1403⟩,⟨Z2329,(R Z5748 u124 124),Z2329,Z2329⟩,⟨Z3175,Z7112,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),Z4710,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1553,(R Z5188 u124 124),Z1553,Z1553⟩,⟨(R u113 Z2529 113),Z6054,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R Z7226 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7504 u88 88),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R (R Z4868 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2028,Z5491,Z2028,Z2028⟩,⟨Z2781,Z6451,Z2781,Z2781⟩⟩,⟨⟨Z383,Z4002,Z7646,Z383⟩,⟨Z1292,(R (R Z4968 u76 76) u90 90),Z1292,Z1292⟩,⟨Z2171,Z5639,Z2171,Z2171⟩,⟨Z2977,(R Z6950 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z657 79),(R Z4370 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5054 u76 76) u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2364,(R (R (R Z5800 u38 38) u102 102) u124 124),Z2364,Z2364⟩,⟨Z3215,Z7134,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z764 15),(R Z4747 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1654 u88 88),(R Z5245 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2546 49),Z6130,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,(R Z7254 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3759,(R Z7523 u88 88),(R u1 Z211 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4892 u124 124),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2076,(R Z5514 u90 90),Z2076,Z2076⟩,⟨(R u127 Z2841 127),Z6538,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4062 u76 76),Z7686,(R u65 Z441 65)⟩,⟨Z1308,(R (R Z4989 u76 76) u124 124),Z1308,Z1308⟩,⟨Z2235,(R (R Z5679 u38 38) u102 102),Z2235,Z2235⟩,⟨Z3018,(R Z7041 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z702,Z4470,Z702,Z702⟩,⟨Z1490,Z5101,Z1490,Z1490⟩,⟨(R Z2399 u102 102),(R (R (R Z5816 u38 38) u102 102) u124 124),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3233 63),Z7172,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4769,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1762 u100 100),Z5292,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6186 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z7308 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z7385,(R u65 Z25 65)⟩,⟨Z961,(R Z4815 u90 90),Z961,Z961⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5438,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2695 u124 124),Z6318,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u86 Z276 86),Z3847,(R Z7566 u88 88),(R u86 Z276 86)⟩,⟨Z1190,(R Z4917 u76 76),Z1190,Z1190⟩,⟨Z2131,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2131,Z2131⟩,⟨Z2896,Z6642,Z2896,Z2896⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4122,Z7766,(R (R Z508 u76 76) u90 90)⟩,⟨Z1390,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2257 36) 44),(R (R Z5722 u38 38) u102 102),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3127 63),Z7095,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z723,(R (R Z4610 u38 38) u102 102),Z723,Z723⟩,⟨(R Z1522 u22 22),(R Z5146 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2505 u108 108),(R Z5866 u124 124),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3266 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3615,Z7470,(R u68 (R u65 Z62 65) 68)⟩,⟨Z988,Z4844,Z988,Z988⟩,⟨Z2004,Z5461,Z2004,Z2004⟩,⟨(R u113 Z2743 113),(R Z6394 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3882,Z7627,(R u79 Z341 79)⟩,⟨Z1273,(R Z4954 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2149 44),(R (R Z5599 u38 38) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2940 113),Z6890,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z586 u4 4),Z4238,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1408,(R (R Z5040 u76 76) u124 124),Z1408,Z1408⟩,⟨Z2342,(R Z5752 u124 124),Z2342,Z2342⟩,⟨Z3196,Z7118,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z749 79),(R Z4730 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5208 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6070,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z7230 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3684,(R Z7509 u88 88),(R u68 Z173 68)⟩,⟨(R u86 Z1057 86),(R (R Z4872 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u36 Z2036 36),(R Z5497 u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u86 Z2792 86),Z6466,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z394,Z4018,Z7653,Z394⟩,⟨Z1296,(R (R Z4973 u76 76) u90 90),Z1296,Z1296⟩,⟨Z2181,(R Z5650 u124 124),Z2181,Z2181⟩,⟨Z2984,Z6959,Z2984,Z2984⟩⟩,⟨⟨Z669,(R Z4406 u90 90),Z669,Z669⟩,⟨Z1464,Z5070,Z1464,Z1464⟩,⟨Z2377,(R (R Z5804 u38 38) u102 102),Z2377,Z2377⟩,⟨Z3219,Z7151,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z768 15),Z4753,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5264,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6146,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,(R Z7264 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3763,(R Z7529 u88 88),(R u65 Z226 65)⟩,⟨Z1130,Z4897,Z1130,Z1130⟩,⟨(R Z2080 u102 102),(R Z5521 u90 90),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2850 127),Z6554,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4072 u76 76),Z7694,(R u65 Z450 65)⟩,⟨Z1314,(R Z4994 u76 76),Z1314,Z1314⟩,⟨(R Z2240 u108 108),(R Z5691 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3037 63),(R Z7046 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z706,Z4502,Z706,Z706⟩,⟨Z1494,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5827,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7178 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4776,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z1771 36),(R Z5301 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2632 113),(R Z6198 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R Z7317 u88 88),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,Z7334,(R u1 Z4 1)⟩,⟨Z934,Z4800,Z934,Z934⟩,⟨(R Z1813 u100 100),(R Z5419 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,(R Z6222 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3794,(R Z7543 u88 88),(R u65 Z238 65)⟩,⟨Z1167,Z4902,Z1167,Z1167⟩,⟨Z2107,(R Z5531 u90 90),Z2107,Z2107⟩,⟨Z2863,Z6563,Z2863,Z2863⟩⟩,⟨⟨Z472,(R (R (R Z4086 u38 38) u76 76) u102 102),Z7716,Z472⟩,⟨Z1362,(R (R Z5000 u76 76) u124 124),Z1362,Z1362⟩,⟨(R u44 Z2246 44),(R Z5700 u124 124),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3063 127),Z7057,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z712,Z4540,Z712,Z712⟩,⟨Z1500,(R (R Z5118 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5835 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7185 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7404 u88 88),(R u65 Z30 65)⟩,⟨Z969,Z4827,Z969,Z969⟩,⟨(R Z1896 u38 38),Z5443,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2701 49),(R Z6350 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3861,Z7575,(R u86 Z290 86)⟩,⟨Z1201,(R (R Z4923 u76 76) u90 90),Z1201,Z1201⟩,⟨(R u44 Z2137 44),(R Z5563 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2907 u88 88),Z6670,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4154 u38 38) u102 102),Z7831,(R u15 Z518 15)⟩,⟨Z1396,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1396,Z1396⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5730 u124 124),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3153 127),Z7104,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4630,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u86 Z1535 86),(R (R Z5160 u38 38) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2515 49),(R Z5872 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z7216 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R Z7494 u88 88),(R u65 Z70 65)⟩,⟨(R u68 Z1016 68),(R (R Z4850 u38 38) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,(R (R Z5476 u38 38) u102 102),Z2013,Z2013⟩,⟨Z2755,Z6422,Z2755,Z2755⟩⟩,⟨⟨Z353,(R Z3974 u76 76),Z7634,Z353⟩,⟨(R Z1283 u90 90),(R Z4960 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2154,(R (R Z5620 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u113 Z2953 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4334 u38 38) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1414,(R Z5046 u76 76),Z1414,Z1414⟩,⟨Z2348,(R (R Z5793 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3203,Z7124,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z757 79),(R Z4739 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1606,(R Z5222 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6098,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R Z7237 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3706,(R Z7514 u88 88),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R u86 Z1110 86),Z4884,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u36 Z2047 36),Z5505,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2814 63),Z6510,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4038,Z7666,(R u1 Z411 1)⟩,⟨Z1301,(R Z4980 u76 76),Z1301,Z1301⟩,⟨(R Z2186 u108 108),(R (R Z5672 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3008,Z6976,Z3008,Z3008⟩⟩,⟨⟨Z690,(R (R Z4434 u38 38) u102 102),Z690,Z690⟩,⟨Z1470,Z5091,Z1470,Z1470⟩,⟨Z2386,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2386,Z2386⟩,⟨Z3224,Z7159,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4759 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5280 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z6159,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3455,(R Z7277 u82 82),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7344,(R u1 Z18 1)⟩,⟨Z941,Z4806,Z941,Z941⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5427 u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2665,Z6246,Z2665,Z2665⟩⟩,⟨⟨Z249,Z3817,(R Z7550 u88 88),Z249⟩,⟨(R Z1177 u88 88),(R Z4908 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2112,(R Z5539 u90 90),Z2112,Z2112⟩,⟨Z2878,Z6590,Z2878,Z2878⟩⟩,⟨⟨Z483,(R Z4098 u76 76),Z7731,Z483⟩,⟨Z1369,(R Z5005 u76 76),Z1369,Z1369⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5705 u124 124),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3086,(R Z7083 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z716,(R Z4548 u124 124),Z716,Z716⟩,⟨Z1506,(R (R Z5129 u38 38) u102 102),Z1506,Z1506⟩,⟨Z2494,(R Z5850 u124 124),Z2494,Z2494⟩,⟨(R u127 Z3256 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7422,Z35⟩,⟨Z974,Z4834,Z974,Z974⟩,⟨(R Z1919 u102 102),Z5450,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6362 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z7584,(R u15 Z309 15)⟩,⟨(R Z1208 u22 22),(R Z4929 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2141,(R Z5573 u90 90),Z2141,Z2141⟩,⟨(R Z2911 u88 88),Z6698,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z550 79),Z4186,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1400,(R Z5030 u76 76),Z1400,Z1400⟩,⟨Z2326,Z5740,Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z7108,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4678,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1542,(R (R Z5164 u38 38) u102 102),Z1542,Z1542⟩,⟨(R u113 Z2526 113),Z6042,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7223 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3639,(R Z7501 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1038,Z4856,Z1038,Z1038⟩,⟨Z2024,(R (R Z5480 u38 38) u102 102),Z2024,Z2024⟩,⟨(R (R Z2777 u22 22) u38 38),Z6445,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z377,Z3990,Z7643,Z377⟩,⟨Z1289,(R Z4965 u76 76),Z1289,Z1289⟩,⟨Z2168,(R (R Z5624 u38 38) u102 102),Z2168,Z2168⟩,⟨Z2961,(R Z6947 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z647 79),Z4360,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5051 u76 76),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2358,(R (R Z5797 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3212,Z7128,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z761 15),(R Z4744 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1644,Z5236,Z1644,Z1644⟩,⟨(R u49 Z2543 49),Z6118,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R Z7247 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3747,(R Z7520 u88 88),(R u1 Z195 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4888,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2064,(R Z5509 u90 90),Z2064,Z2064⟩,⟨(R u127 Z2834 127),Z6530,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4046,Z7677,(R u65 Z434 65)⟩,⟨Z1305,(R Z4985 u76 76),Z1305,Z1305⟩,⟨Z2229,(R (R Z5676 u38 38) u102 102),Z2229,Z2229⟩,⟨(R (R Z3015 u90 90) u124 124),Z7000,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z695,Z4458,Z695,Z695⟩,⟨Z1480,Z5098,Z1480,Z1480⟩,⟨(R Z2395 u102 102),(R (R Z5813 u38 38) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3228,Z7169,Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4765,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5284 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2594,(R Z6174 u82 82),Z2594,Z2594⟩,⟨Z3463,(R Z7290 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,Z7374,(R u65 Z22 65)⟩,⟨Z951,(R Z4811 u124 124),Z951,Z951⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5432,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2680,Z6306,Z2680,Z2680⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3831,(R Z7563 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1187,(R Z4913 u76 76),Z1187,Z1187⟩,⟨Z2121,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2121,Z2121⟩,⟨Z2886,Z6622,Z2886,Z2886⟩⟩,⟨⟨Z503,(R (R Z4116 u76 76) u124 124),Z7755,Z503⟩,⟨Z1382,(R Z5009 u76 76),Z1382,Z1382⟩,⟨(R u44 Z2254 44),(R (R Z5719 u38 38) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3093,(R Z7091 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z720,(R (R Z4596 u38 38) u102 102),Z720,Z720⟩,⟨Z1513,Z5141,Z1513,Z1513⟩,⟨(R Z2502 u108 108),(R Z5860 u124 124),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3261 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,Z7435,(R u1 Z43 1)⟩,⟨Z981,Z4838,Z981,Z981⟩,⟨Z1978,Z5457,Z1978,Z1978⟩,⟨(R u113 Z2733 113),(R Z6378 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3879,Z7611,(R u79 Z334 79)⟩,⟨Z1256,(R (R Z4935 u76 76) u124 124),Z1256,Z1256⟩,⟨Z2146,(R Z5585 u90 90),Z2146,Z2146⟩,⟨(R u49 Z2927 49),Z6710,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4210,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R Z5036 u76 76),Z1404,Z1404⟩,⟨Z2338,Z5749,Z2338,Z2338⟩,⟨Z3177,Z7115,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),(R Z4714 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5189,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6058,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R Z7227 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,(R Z7505 u88 88),(R u65 Z128 65)⟩,⟨(R u86 Z1051 86),(R (R Z4869 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,(R Z5492 u124 124),Z2029,Z2029⟩,⟨(R u86 Z2783 86),Z6454,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u68 Z386 68),Z4006,Z7649,(R u68 Z386 68)⟩,⟨Z1293,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1293,Z1293⟩,⟨Z2172,Z5643,Z2172,Z2172⟩,⟨Z2978,(R Z6952 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z658 79),(R Z4374 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5055 u76 76),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2367,(R (R Z5801 u38 38) u102 102),Z2367,Z2367⟩,⟨Z3216,Z7136,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z765 15),(R Z4748 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1655,(R (R Z5249 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2547 49),Z6131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R Z7255 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,(R Z7524 u88 88),(R u1 Z213 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4894,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5517 u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4064 u76 76),Z7687,(R u65 Z446 65)⟩,⟨Z1309,(R Z4990 u76 76),Z1309,Z1309⟩,⟨(R Z2236 u108 108),Z5683,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3024 63),(R Z7042 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z703,(R (R Z4478 u38 38) u102 102),Z703,Z703⟩,⟨Z1491,(R Z5102 u90 90),Z1491,Z1491⟩,⟨(R Z2400 u102 102),Z5818,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3235 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4770 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u102 102),Z5294,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2622 113),(R Z6190 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z7309 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,Z7392,(R u65 Z26 65)⟩,⟨Z964,(R (R (R Z4817 u38 38) u90 90) u102 102),Z964,Z964⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5439,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6334,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u86 Z281 86),Z3849,Z7567,(R u86 Z281 86)⟩,⟨Z1191,(R Z4918 u76 76),Z1191,Z1191⟩,⟨Z2133,(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),Z2133,Z2133⟩,⟨Z2897,Z6650,Z2897,Z2897⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4134 u90 90),Z7767,(R (R Z509 u76 76) u90 90)⟩,⟨Z1392,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1392,Z1392⟩,⟨(R u44 Z2258 44),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3128 63),Z7096,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4613 u38 38) u102 102) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1525 u22 22),Z5147,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2509 49),Z5867,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R (R Z7212 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3616,Z7471,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z995 u4 4),Z4845,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z2006,(R Z5462 u124 124),Z2006,Z2006⟩,⟨(R u113 Z2744 113),(R Z6398 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3883,Z7629,(R u79 Z343 79)⟩,⟨Z1274,(R Z4955 u76 76),Z1274,Z1274⟩,⟨(R u44 Z2150 44),Z5605,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2943 113),Z6891,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z618,Z4242,Z618,Z618⟩,⟨Z1410,(R Z5041 u76 76),Z1410,Z1410⟩,⟨Z2343,(R (R Z5789 u38 38) u102 102),Z2343,Z2343⟩,⟨Z3197,Z7119,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z750 79),(R Z4733 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5211,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6078,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R Z7231 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3686,(R Z7510 u88 88),(R u68 Z179 68)⟩,⟨(R u86 Z1058 86),(R (R Z4873 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u36 Z2037 36),Z5499,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u86 Z2794 86),Z6470,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u68 Z397 68),Z4022,Z7657,(R u68 Z397 68)⟩,⟨Z1297,(R (R Z4975 u76 76) u90 90),Z1297,Z1297⟩,⟨Z2182,(R (R Z5654 u38 38) u102 102),Z2182,Z2182⟩,⟨Z2986,Z6970,Z2986,Z2986⟩⟩,⟨⟨Z671,(R Z4410 u90 90),Z671,Z671⟩,⟨Z1465,(R Z5071 u124 124),Z1465,Z1465⟩,⟨Z2378,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2378,Z2378⟩,⟨Z3220,Z7154,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z786 79),(R Z4754 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5265,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6147,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3433,(R Z7269 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,(R Z7530 u88 88),(R u65 Z227 65)⟩,⟨Z1141,Z4898,Z1141,Z1141⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z5523 u38 38) u90 90) u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),Z6555,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4076 u76 76),Z7695,(R u65 Z452 65)⟩,⟨Z1341,(R Z4995 u76 76),Z1341,Z1341⟩,⟨Z2241,Z5694,Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R Z7049 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z707,(R Z4506 u124 124),Z707,Z707⟩,⟨Z1495,(R Z5108 u90 90),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5828,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7180 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z888,Z4780,Z888,Z888⟩,⟨Z1808,Z5307,Z1808,Z1808⟩,⟨(R u113 Z2633 113),(R Z6202 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,Z7321,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z7336,(R u1 Z7 1)⟩,⟨Z935,Z4801,Z935,Z935⟩,⟨(R Z1814 u100 100),(R Z5420 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,(R Z6223 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R Z7546 u88 88),(R u65 Z239 65)⟩,⟨Z1168,(R Z4903 u124 124),Z1168,Z1168⟩,⟨Z2108,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2108,Z2108⟩,⟨Z2871,Z6566,Z2871,Z2871⟩⟩,⟨⟨Z475,(R (R (R Z4087 u38 38) u76 76) u102 102),Z7717,Z475⟩,⟨Z1363,(R Z5001 u76 76),Z1363,Z1363⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5702,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R Z3068 u124 124),Z7067,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z713,Z4542,Z713,Z713⟩,⟨Z1501,Z5123,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5841 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7186 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7408 u88 88),(R u65 Z31 65)⟩,⟨Z970,(R (R Z4829 u38 38) u102 102),Z970,Z970⟩,⟨Z1911,(R (R Z5445 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2705 49),(R Z6354 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3864,Z7576,(R Z295 u102 102)⟩,⟨Z1202,(R Z4924 u76 76),Z1202,Z1202⟩,⟨(R u44 Z2138 44),(R Z5566 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2908 u88 88),Z6690,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z519 15),Z4158,Z7852,(R u15 Z519 15)⟩,⟨Z1397,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z1397,Z1397⟩,⟨Z2295,Z5735,Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z7105,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4634,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1536,(R (R Z5161 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z5915,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7217 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R Z7497 u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4852,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2015,(R (R Z5477 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2764,Z6426,Z2764,Z2764⟩⟩,⟨⟨Z356,(R Z3976 u76 76),Z7636,Z356⟩,⟨(R Z1285 u90 90),(R Z4962 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2155,(R (R Z5621 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u113 Z2955 113),(R Z6905 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4354,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1418,(R Z5047 u76 76),Z1418,Z1418⟩,⟨Z2351,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2351,Z2351⟩,⟨Z3208,Z7125,Z3208,Z3208⟩⟩,⟨⟨Z758,(R Z4740 u76 76),Z758,Z758⟩,⟨Z1629,(R Z5224 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2540 113),(R Z6102 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3376,(R Z7238 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3735,(R Z7515 u88 88),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R u86 Z1111 86),Z4885,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u36 Z2048 36),(R Z5506 u124 124),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2815 63),Z6518,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,Z7670,(R u1 Z414 1)⟩,⟨Z1302,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1302,Z1302⟩,⟨Z2187,(R (R Z5673 u38 38) u102 102),Z2187,Z2187⟩,⟨(R Z3012 u124 124),Z6978,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z691,Z4438,Z691,Z691⟩,⟨Z1471,(R (R Z5093 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2387,(R (R Z5810 u38 38) u102 102),Z2387,Z2387⟩,⟨Z3225,Z7162,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z794 79),Z4761,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5281 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6162,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R Z7280 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7346,(R u65 Z19 65)⟩,⟨Z948,Z4807,Z948,Z948⟩,⟨(R u36 Z1821 36),(R Z5428 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2666 36),(R Z6294 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z258,Z3823,(R Z7551 u88 88),Z258⟩,⟨(R Z1179 u88 88),(R Z4909 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2113,(R (R Z5540 u90 90) u124 124),Z2113,Z2113⟩,⟨Z2880,Z6591,Z2880,Z2880⟩⟩,⟨⟨Z484,(R Z4100 u76 76),Z7734,Z484⟩,⟨Z1370,(R Z5006 u76 76),Z1370,Z1370⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5706,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u44 Z3087 44),(R Z7084 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z717,Z4550,Z717,Z717⟩,⟨Z1507,Z5135,Z1507,Z1507⟩,⟨Z2495,Z5857,Z2495,Z2495⟩,⟨(R u127 Z3257 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,Z7423,(R u1 Z40 1)⟩,⟨Z975,Z4835,Z975,Z975⟩,⟨(R Z1920 u102 102),(R Z5452 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6363 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7587,(R u15 Z320 15)⟩,⟨Z1235,(R Z4930 u76 76),Z1235,Z1235⟩,⟨Z2142,(R Z5577 u90 90),Z2142,Z2142⟩,⟨Z2912,Z6703,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z551 79),Z4194,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1401,(R Z5032 u76 76),Z1401,Z1401⟩,⟨Z2327,(R Z5741 u124 124),Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z7110,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4686 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u86 Z1546 86),(R Z5176 u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2527 113),(R Z6046 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),(R Z7224 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R Z7502 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1045 u22 22),(R Z4857 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2025,Z5484,Z2025,Z2025⟩,⟨(R (R Z2778 u22 22) u38 38),Z6446,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z378 u4 4),Z3992,Z7644,(R Z378 u4 4)⟩,⟨Z1290,(R (R Z4966 u76 76) u90 90),Z1290,Z1290⟩,⟨Z2169,Z5628,Z2169,Z2169⟩,⟨Z2965,(R Z6948 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z648 79),(R Z4362 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5052 u76 76) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2360,(R (R Z5798 u38 38) u102 102),Z2360,Z2360⟩,⟨Z3213,Z7131,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z762 15),(R Z4745 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1645,Z5239,Z1645,Z1645⟩,⟨(R u49 Z2544 49),Z6122,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z7248 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3756,(R Z7521 u88 88),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4890,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2065,(R Z5510 u90 90),Z2065,Z2065⟩,⟨(R u127 Z2837 127),Z6534,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4050 u76 76),Z7682,(R u65 Z437 65)⟩,⟨Z1306,(R Z4987 u76 76),Z1306,Z1306⟩,⟨Z2230,(R (R Z5677 u38 38) u102 102),Z2230,Z2230⟩,⟨(R Z3016 u90 90),(R (R Z7039 u82 82) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z696,(R Z4462 u124 124),Z696,Z696⟩,⟨Z1481,Z5099,Z1481,Z1481⟩,⟨Z2397,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2397,Z2397⟩,⟨Z3229,Z7170,Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4766 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5288,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z7291 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z7379,(R u65 Z23 65)⟩,⟨Z952,Z4812,Z952,Z952⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5434 u38 38) u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2686,Z6310,Z2686,Z2686⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3832,(R Z7564 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1188,(R Z4915 u76 76),Z1188,Z1188⟩,⟨Z2125,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2125,Z2125⟩,⟨Z2888,Z6626,Z2888,Z2888⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4118 u76 76),Z7758,(R (R Z506 u76 76) u90 90)⟩,⟨Z1388,(R (R Z5010 u76 76) u124 124),Z1388,Z1388⟩,⟨(R u44 Z2255 44),(R (R Z5720 u38 38) u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3124,(R Z7092 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z721,(R (R Z4602 u38 38) u102 102),Z721,Z721⟩,⟨Z1516,Z5144,Z1516,Z1516⟩,⟨(R Z2503 u108 108),(R Z5862 u124 124),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7438,(R u1 Z44 1)⟩,⟨Z983,(R (R Z4840 u38 38) u102 102),Z983,Z983⟩,⟨Z2001,Z5458,Z2001,Z2001⟩,⟨(R u113 Z2738 113),(R Z6386 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3880,Z7617,(R u79 Z335 79)⟩,⟨Z1259,(R (R Z4952 u76 76) u90 90),Z1259,Z1259⟩,⟨(R u44 Z2147 44),(R (R Z5589 u38 38) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2930 49),(R Z6887 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4218 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1406,(R Z5038 u76 76),Z1406,Z1406⟩,⟨Z2339,(R Z5750 u124 124),Z2339,Z2339⟩,⟨Z3194,Z7116,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z747 79),(R Z4716 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5190 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6062,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),(R Z7228 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R Z7506 u88 88),(R u65 Z129 65)⟩,⟨(R u86 Z1052 86),(R (R Z4870 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2030,Z5495,Z2030,Z2030⟩,⟨(R u86 Z2788 86),Z6455,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u68 Z390 68),Z4008,Z7650,(R u68 Z390 68)⟩,⟨Z1294,(R (R Z4971 u76 76) u90 90),Z1294,Z1294⟩,⟨Z2179,(R Z5648 u124 124),Z2179,Z2179⟩,⟨Z2980,(R Z6955 u88 88),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z659 79),(R Z4378 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R (R Z5056 u76 76) u124 124),Z1447,Z1447⟩,⟨(R Z2369 u38 38),(R (R Z5802 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3217,Z7142,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4749 u76 76) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1656 u88 88),(R (R Z5259 u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2548 49),Z6138,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,(R Z7256 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3761,(R Z7527 u88 88),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4895,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5518 u90 90),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),Z6546,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4066 u76 76) u90 90),Z7688,(R u65 Z447 65)⟩,⟨Z1310,(R Z4991 u76 76),Z1310,Z1310⟩,⟨(R Z2237 u108 108),Z5689,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3025 63),(R Z7043 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z704,Z4482,Z704,Z704⟩,⟨Z1492,(R Z5103 u90 90),Z1492,Z1492⟩,⟨Z2401,Z5819,Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z7176 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z885 u22 22),Z4773,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z6194 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,(R Z7310 u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7395,(R u65 Z27 65)⟩,⟨Z965,(R Z4822 u90 90),Z965,Z965⟩,⟨Z1871,Z5440,Z1871,Z1871⟩,⟨(R (R Z2698 u100 100) u124 124),Z6338,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z284,Z3854,Z7570,Z284⟩,⟨Z1192,(R (R Z4919 u76 76) u124 124),Z1192,Z1192⟩,⟨Z2134,(R (R (R Z5558 u38 38) u90 90) u102 102),Z2134,Z2134⟩,⟨Z2899,Z6662,Z2899,Z2899⟩⟩,⟨⟨(R Z510 u90 90),Z4138,Z7768,(R Z510 u90 90)⟩,⟨Z1393,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1393,Z1393⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R Z5724 u38 38) u102 102),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3140 63),Z7097,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4615 u38 38) u102 102) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u86 Z1528 86),(R (R Z5157 u38 38) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2510 49),(R Z5869 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3617,(R Z7489 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4846,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,Z5463,Z2007,Z2007⟩,⟨(R u113 Z2745 113),Z6402,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3884,Z7631,(R u79 Z344 79)⟩,⟨Z1277,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1277,Z1277⟩,⟨(R u44 Z2151 44),(R Z5606 u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2946 113),Z6897,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4250,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1411,(R Z5043 u76 76),Z1411,Z1411⟩,⟨Z2344,(R (R Z5790 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3199,Z7120,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),(R Z4736 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5213 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6086,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z7234 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3697,(R Z7511 u88 88),(R (R u68 Z188 68) u76 76)⟩,⟨(R u86 Z1059 86),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2038,Z5500,Z2038,Z2038⟩,⟨(R u86 Z2797 86),Z6482,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z403 u88 88),Z4024,Z7660,(R Z403 u88 88)⟩,⟨Z1298,(R (R Z4976 u76 76) u90 90),Z1298,Z1298⟩,⟨(R Z2183 u108 108),Z5660,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2989,Z6973,Z2989,Z2989⟩⟩,⟨⟨Z683,(R Z4418 u90 90),Z683,Z683⟩,⟨Z1467,(R Z5088 u90 90),Z1467,Z1467⟩,⟨Z2380,(R (R Z5806 u38 38) u102 102),Z2380,Z2380⟩,⟨Z3221,Z7155,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z787 79),Z4755,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5266 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),Z6154,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,(R Z7274 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3769,(R Z7532 u88 88),(R u65 Z232 65)⟩,⟨Z1142,(R Z4899 u124 124),Z1142,Z1142⟩,⟨Z2083,(R Z5525 u90 90),Z2083,Z2083⟩,⟨Z2855,Z6558,Z2855,Z2855⟩⟩,⟨⟨Z455,(R Z4078 u76 76),Z7696,Z455⟩,⟨Z1343,(R Z4996 u76 76),Z1343,Z1343⟩,⟨(R u44 Z2243 44),(R Z5696 u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3057 127),(R Z7050 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z708,Z4510,Z708,Z708⟩,⟨Z1496,(R Z5111 u90 90),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5830 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7181 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z889 u22 22),Z4781,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1809,(R Z5308 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2634 113),(R Z6206 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,Z7331,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3524,Z7340,(R u1 Z8 1)⟩,⟨Z939,Z4802,Z939,Z939⟩,⟨(R Z1815 u100 100),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2661 36),(R Z6226 u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z244,Z3813,(R Z7548 u88 88),Z244⟩,⟨Z1171,(R Z4906 u76 76),Z1171,Z1171⟩,⟨Z2109,(R Z5535 u90 90),Z2109,Z2109⟩,⟨Z2872,Z6567,Z2872,Z2872⟩⟩,⟨⟨Z478,(R (R (R Z4088 u38 38) u76 76) u102 102),Z7729,Z478⟩,⟨Z1364,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1364,Z1364⟩,⟨(R u44 Z2248 44),(R Z5703 u124 124),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3080,Z7071,Z3080,Z3080⟩⟩,⟨⟨Z714,Z4544,Z714,Z714⟩,⟨Z1503,Z5124,Z1503,Z1503⟩,⟨Z2454,Z5844,Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z7187 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7412,(R u65 Z32 65)⟩,⟨Z971,Z4831,Z971,Z971⟩,⟨Z1912,Z5447,Z1912,Z1912⟩,⟨(R u49 Z2706 49),(R Z6358 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3866,Z7577,Z300⟩,⟨(R Z1203 u22 22),(R Z4926 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2139 44),(R Z5568 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2909 u88 88),Z6691,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z529 15),Z4174,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1398,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1398,Z1398⟩,⟨Z2318,(R Z5736 u124 124),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z7106,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4638,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u86 Z1540 86),(R (R Z5162 u38 38) u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2524 49),Z6030,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),(R Z7218 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3635,(R Z7498 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4853,Z1023,Z1023⟩,⟨Z2016,(R (R Z5478 u38 38) u102 102),Z2016,Z2016⟩,⟨(R Z2775 u22 22),Z6434,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z369,Z3978,Z7640,Z369⟩,⟨(R Z1286 u90 90),(R Z4963 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2156,(R (R Z5622 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u113 Z2956 113),(R Z6914 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4356,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1425,(R (R Z5049 u76 76) u124 124),Z1425,Z1425⟩,⟨Z2352,(R (R Z5795 u38 38) u102 102),Z2352,Z2352⟩,⟨Z3210,Z7126,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1630,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1630,Z1630⟩,⟨Z2541,Z6110,Z2541,Z2541⟩,⟨Z3378,(R Z7241 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3739,(R Z7518 u88 88),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R u86 Z1112 86),Z4886,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u36 Z2049 36),Z5507,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2824 63),Z6522,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4042 u124 124),Z7671,(R u1 Z415 1)⟩,⟨Z1303,(R Z4983 u76 76),Z1303,Z1303⟩,⟨(R Z2188 u108 108),(R (R Z5674 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6981,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z692,Z4450,Z692,Z692⟩,⟨Z1478,Z5095,Z1478,Z1478⟩,⟨Z2390,(R (R Z5811 u38 38) u102 102),Z2390,Z2390⟩,⟨Z3226,Z7167,Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4763,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5282 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6163,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R Z7287 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7352,(R u65 Z20 65)⟩,⟨Z949,Z4809,Z949,Z949⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5430 u90 90),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u36 Z2667 36),Z6298,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3829,(R Z7554 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z4910 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2115,(R Z5541 u90 90),Z2115,Z2115⟩,⟨Z2883,Z6614,Z2883,Z2883⟩⟩,⟨⟨Z485,(R Z4106 u76 76),Z7738,Z485⟩,⟨Z1371,(R Z5007 u76 76),Z1371,Z1371⟩,⟨(R u44 Z2252 44),(R (R Z5717 u38 38) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3089,(R Z7085 u88 88),Z3089,Z3089⟩⟩,⟨⟨Z718,(R (R Z4590 u38 38) u102 102),Z718,Z718⟩,⟨Z1510,Z5137,Z1510,Z1510⟩,⟨Z2500,(R Z5858 u124 124),Z2500,Z2500⟩,⟨(R u127 Z3259 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z7427,(R u1 Z41 1)⟩,⟨Z977,(R Z4836 u124 124),Z977,Z977⟩,⟨(R Z1922 u102 102),Z5453,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6370 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,Z7596,(R u79 Z328 79)⟩,⟨Z1236,(R Z4933 u76 76),Z1236,Z1236⟩,⟨Z2144,(R Z5581 u90 90),Z2144,Z2144⟩,⟨(R u49 Z2920 49),Z6706,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4202,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1402,(R Z5033 u76 76),Z1402,Z1402⟩,⟨Z2328,Z5747,Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z7111,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4694,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1549 u90 90),Z5187,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2528 113),Z6050,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R Z7225 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R Z7503 u88 88),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),Z4858,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2027,(R Z5486 u124 124),Z2027,Z2027⟩,⟨(R (R Z2779 u22 22) u38 38),Z6447,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u68 Z380 68),(R Z3994 u90 90),Z7645,(R u68 Z380 68)⟩,⟨Z1291,(R (R Z4967 u76 76) u90 90),Z1291,Z1291⟩,⟨Z2170,Z5634,Z2170,Z2170⟩,⟨Z2972,(R Z6949 u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z656 79),(R Z4364 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5053 u76 76),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2361,(R (R Z5799 u38 38) u102 102),Z2361,Z2361⟩,⟨Z3214,Z7133,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z763 15),(R Z4746 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1653 u88 88),Z5244,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2545 49),Z6126,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R Z7250 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3758,(R Z7522 u88 88),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4891,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2066,(R (R (R Z5512 u38 38) u90 90) u102 102),Z2066,Z2066⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4052 u76 76),Z7685,(R u65 Z440 65)⟩,⟨Z1307,(R Z4988 u76 76),Z1307,Z1307⟩,⟨Z2231,(R (R (R Z5678 u38 38) u102 102) u124 124),Z2231,Z2231⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7040 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z697,Z4466,Z697,Z697⟩,⟨Z1483,(R Z5100 u124 124),Z1483,Z1483⟩,⟨(R Z2398 u102 102),(R (R Z5815 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3232 63),Z7171,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5289,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z6182 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z7292 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,Z7380,(R u65 Z24 65)⟩,⟨Z960,(R Z4813 u90 90),Z960,Z960⟩,⟨(R u36 Z1830 36),Z5436,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6311,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z275,Z3842,(R Z7565 u88 88),Z275⟩,⟨Z1189,(R Z4916 u76 76),Z1189,Z1189⟩,⟨Z2130,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2130,Z2130⟩,⟨Z2891,Z6638,Z2891,Z2891⟩⟩,⟨⟨(R Z507 u76 76),(R Z4120 u76 76),Z7765,(R Z507 u76 76)⟩,⟨Z1389,(R Z5011 u76 76),Z1389,Z1389⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z5721 u38 38) u102 102),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3125 63),(R Z7094 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z722,(R (R Z4606 u38 38) u102 102),Z722,Z722⟩,⟨Z1519,Z5145,Z1519,Z1519⟩,⟨Z2504,Z5863,Z2504,Z2504⟩,⟨(R u63 Z3265 63),(R (R Z7208 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z7443,(R u1 Z45 1)⟩,⟨Z985,Z4842,Z985,Z985⟩,⟨Z2002,Z5460,Z2002,Z2002⟩,⟨(R u113 Z2739 113),(R Z6390 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,Z7622,(R u79 Z340 79)⟩,⟨Z1260,(R Z4953 u76 76),Z1260,Z1260⟩,⟨(R u44 Z2148 44),Z5594,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2932 49),Z6888,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u44 Z581 44),Z4234,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1407,(R Z5039 u76 76),Z1407,Z1407⟩,⟨Z2340,Z5751,Z2340,Z2340⟩,⟨Z3195,Z7117,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z748 79),(R Z4722 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5191,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6063,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u124 124),(R Z7229 u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R Z7508 u88 88),(R u65 Z130 65)⟩,⟨(R u86 Z1053 86),(R (R Z4871 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u36 Z2035 36),Z5496,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2790,Z6458,Z2790,Z2790⟩⟩,⟨⟨(R u68 Z392 68),(R (R Z4014 u38 38) u102 102),Z7651,(R u68 Z392 68)⟩,⟨Z1295,(R (R Z4972 u76 76) u90 90),Z1295,Z1295⟩,⟨Z2180,Z5649,Z2180,Z2180⟩,⟨Z2981,(R Z6956 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,(R (R Z5064 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2375,(R (R Z5803 u38 38) u102 102),Z2375,Z2375⟩,⟨Z3218,Z7144,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z767 15),(R Z4750 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1657 u88 88),Z5260,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2549 49),Z6142,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z7262 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3762,(R Z7528 u88 88),(R u65 Z225 65)⟩,⟨Z1129,(R Z4896 u124 124),Z1129,Z1129⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5519 u90 90) u124 124),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),Z6547,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4070 u76 76),Z7691,(R u65 Z449 65)⟩,⟨Z1311,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1311,Z1311⟩,⟨(R Z2238 u108 108),Z5690,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3036 63),(R Z7044 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z705,Z4498,Z705,Z705⟩,⟨Z1493,(R Z5104 u90 90),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5824,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7177 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4775 u38 38) u102 102),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u36 Z1770 36),Z5300,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2624 113),(R Z6195 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R Z7313 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z7396,(R u65 Z28 65)⟩,⟨Z966,(R Z4823 u90 90),Z966,Z966⟩,⟨(R Z1892 u38 38),(R Z5441 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6342,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u86 Z285 86),Z3858,Z7571,(R u86 Z285 86)⟩,⟨Z1199,(R Z4920 u76 76),Z1199,Z1199⟩,⟨Z2135,(R Z5559 u90 90),Z2135,Z2135⟩,⟨Z2902,Z6663,Z2902,Z2902⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4142,Z7779,(R (R Z511 u76 76) u90 90)⟩,⟨Z1394,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1394,Z1394⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5728,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3151 127),Z7098,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1529,(R (R Z5158 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u49 Z2511 49),Z5870,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7490 u88 88),(R u65 Z66 65)⟩,⟨Z1005,(R Z4847 u124 124),Z1005,Z1005⟩,⟨Z2009,(R (R Z5474 u38 38) u102 102),Z2009,Z2009⟩,⟨Z2750,Z6406,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z346 79),Z3885,Z7632,(R u79 Z346 79)⟩,⟨Z1280,(R Z4958 u76 76),Z1280,Z1280⟩,⟨(R u44 Z2152 44),(R (R Z5618 u38 38) u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2947 113),Z6900,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4326,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1412,(R Z5044 u76 76),Z1412,Z1412⟩,⟨Z2345,(R (R Z5791 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3200,Z7121,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4737 u76 76) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5219,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6090,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7235 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3701,(R Z7512 u88 88),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1063,(R (R Z4875 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2039,Z5503,Z2039,Z2039⟩,⟨(R Z2800 u102 102),Z6490,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z406,Z4034,Z7663,Z406⟩,⟨Z1299,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1299,Z1299⟩,⟨(R Z2184 u108 108),(R Z5661 u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2990,Z6974,Z2990,Z2990⟩⟩,⟨⟨Z688,Z4422,Z688,Z688⟩,⟨Z1468,Z5089,Z1468,Z1468⟩,⟨Z2381,(R (R Z5807 u38 38) u102 102),Z2381,Z2381⟩,⟨Z3222,Z7156,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z788 79),Z4756,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5277 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6155,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R Z7275 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3773,(R Z7536 u88 88),(R u65 Z233 65)⟩,⟨Z1154,Z4900,Z1154,Z1154⟩,⟨Z2104,(R Z5528 u90 90),Z2104,Z2104⟩,⟨Z2859,Z6559,Z2859,Z2859⟩⟩,⟨⟨Z459,(R Z4080 u76 76),Z7702,Z459⟩,⟨Z1355,(R Z4998 u76 76),Z1355,Z1355⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5698,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3061 127),(R Z7051 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z709,(R (R Z4518 u38 38) u102 102),Z709,Z709⟩,⟨Z1497,(R Z5112 u90 90),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5831,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7182 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z917,(R Z4782 u124 124),Z917,Z917⟩,⟨Z1811,(R Z5310 u124 124),Z1811,Z1811⟩,⟨(R u113 Z2635 113),(R Z6210 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,Z7332,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30147 ok30147)
