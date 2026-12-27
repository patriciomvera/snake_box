import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s33955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 990902975072010314) (lf 57349)) (node (lf 7046766631) (lf 702640710196887568) (lf 7674692304856976687146) (lf 7046766631)) (node (lf 12027736550504854511682) (lf 1135001672419278892) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892515) (lf 9298113889528636407886) (lf 1892515) (lf 1892515))) (node (node (lf 13624369291) (lf 3162451) (lf 90167201529868) (lf 13624369291)) (node (lf 1071961176664260774) (lf 9297996761853464100880) (lf 101162318364728) (lf 1071961176664260774)) (node (lf 1513271052884099088) (lf 9297978763947629002798) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911055) (lf 122609640030220) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691175955) (lf 3539327) (lf 7305739396888977145876) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 837755296490618908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295802005) (lf 14362001460) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259417144) (lf 1004418176631062564) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 188431) (lf 107215269134388) (lf 7748461263454904713252) (lf 188431)) (node (lf 33539064438813) (lf 8264925063722461151272) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767837) (lf 113262583201856) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 105015306715186) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204359) (lf 3162419) (lf 114362027966544) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 6862963493724590800912) (lf 7969840214434912895026) (lf 90068884532266470469812234)) (node (lf 99740291233317385788735498) (lf 7600923344060025405484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15369543845) (lf 9150566961834990714964) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301723143) (lf 3375457) (lf 990893079265738764) (lf 5301723143)) (node (lf 7583670313) (lf 7896134284241535614992) (lf 7969930291925018607676) (lf 7583670313)) (node (lf 50033618214931) (lf 116559910174766) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541456) (lf 1004396185324437524) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14564139159) (lf 1080971122617221136) (lf 846758101054357524) (lf 14564139159)) (node (lf 31339772813353) (lf 9297996768450533867548) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 1135030259721961524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 1004403883113906214) (lf 8255135803) (lf 8255135803))) (node (node (lf 4362346513) (lf 1135014320964337722) (lf 8117450188125295378468) (lf 4362346513)) (node (lf 139100906021021) (lf 8264979106917989695528) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218709) (lf 9150539929242110165056) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050849) (lf 1004410481660166204) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1351813) (lf 3350935) (lf 122610042863704) (lf 1351813)) (node (lf 3020251149) (lf 7822203192758487072784) (lf 7453331383668640809016) (lf 3020251149)) (node (lf 14765654218) (lf 7896161321232462676012) (lf 14765654218) (lf 14765654218)) (node (lf 13282160193960349040680) (lf 122606687084582) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10035389081661512728588) (lf 3309929) (lf 114356189265932) (lf 10035389081661512728588)) (node (lf 63225878470707) (lf 8855419019271705673744) (lf 936856481612562500) (lf 63225878470707)) (node (lf 8043744303020015894674) (lf 9150548926545760272430) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582643) (lf 945837291984273428) (lf 16980582643) (lf 16980582643))) (node (node (lf 12550627475) (lf 774711499381112872) (lf 945837292856688660) (lf 12550627475)) (node (lf 136902151184553) (lf 8043708243428550230044) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711885015) (lf 138550679928886) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227422780) (lf 1004403883382341674) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 88255274414894044026257412) (lf 14362894422) (lf 972867686445547556) (lf 88255274414894044026257412)) (node (lf 1564859) (lf 7896134297435675148328) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 116562057658446) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 909834883244310596) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 891794094777597964) (lf 13355901063)) (node (lf 59927477723149) (lf 1134986279256490000) (lf 8117477220718175928376) (lf 59927477723149)) (node (lf 114912858267791) (lf 864786790262145070) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314408036) (lf 122607894986764) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 8117306064141126238228) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 9150341751067296202780) (lf 972891875701358672) (lf 33538661834789)) (node (lf 121510599237843) (lf 1080963973643681844) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147447) (lf 1004396186398179364) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 981891932693938220) (lf 6936741473815424745508) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 6715389554328785485864) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 9150449853951027707962) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 1004406082942500914) (lf 909407) (lf 909407))) (node (node (lf 100617059377319) (lf 1117009268907638868) (lf 8117414160427787976742) (lf 100617059377319)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909264) (lf 136353804124246) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277077) (lf 936857580520210502) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548869) (lf 3211559) (lf 122609103339594) (lf 548869)) (node (lf 57728185999397) (lf 7895909104260166680592) (lf 891806191956049962) (lf 57728185999397)) (node (lf 127008023109831) (lf 7822239236948668891180) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 9298122896727891165262) (lf 1990851) (lf 1990851))) (node (node (lf 80999653353768227677749252) (lf 3408215) (lf 846770192460890124) (lf 80999653353768227677749252)) (node (lf 3154485289) (lf 8855301925681393827856) (lf 7969876248729490063420) (lf 3154485289)) (node (lf 132506252353743) (lf 8264979110216524578862) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 120959097602060) (lf 1974385) (lf 1974385))) (node (node (lf 1237127) (lf 774708755769425936) (lf 7969822183543728963604) (lf 1237127)) (node (lf 101717107859607) (lf 963856087936040988) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254355) (lf 16643981364) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130745) (lf 1004423674189283364) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269903) (lf 123158389325876) (lf 828752498637864996) (lf 1269903)) (node (lf 68723839311925) (lf 11274715176) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839366271999406669852) (lf 123158187999296) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067577) (lf 882810542673657912) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3424565) (lf 972892974609006674) (lf 1597579)) (node (lf 102815948431499) (lf 7822194185559232315408) (lf 7969876243231931924530) (lf 102815948431499)) (node (lf 15772377291) (lf 8265006130714777223212) (lf 15772377291) (lf 15772377291)) (node (lf 6912794663) (lf 9298239993616737894484) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745239183) (lf 3490145) (lf 936852081955274764) (lf 11745239183)) (node (lf 4362412049) (lf 9298086833846011674640) (lf 7969939299124273365052) (lf 4362412049)) (node (lf 102158438020455122562727954) (lf 131953073193006) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 860290892853379092) (lf 8255332435) (lf 8255332435))) (node (node (lf 1777849) (lf 878297595318222876) (lf 7969876226739257507860) (lf 1777849)) (node (lf 66524279136297) (lf 8855301932278463594524) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882133) (lf 105565330604086) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980598971) (lf 1004411579695415334) (lf 16980598971) (lf 16980598971))) (node (node (lf 319523) (lf 927848738507571264) (lf 891802893152731172) (lf 319523)) (node (lf 139100905906333) (lf 7896071247040891846696) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218653) (lf 8855401031261475225664) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018049) (lf 1004417078730031164) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 120953259155548) (lf 13221798021)) (node (lf 59926403964965) (lf 9150368766067990708240) (lf 8117414170323392626744) (lf 59926403964965)) (node (lf 44535523139655) (lf 9298113870836938735660) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449976939) (lf 14966128703) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 3244397) (lf 118754235842572) (lf 3422724115)) (node (lf 102816619585683) (lf 9298167898639304491024) (lf 945863681135755332) (lf 102816619585683)) (node (lf 1744981) (lf 9298140893534214635566) (lf 1744981) (lf 1744981)) (node (lf 16980582613) (lf 1004421474092253204) (lf 16980582613) (lf 16980582613))) (node (node (lf 14698373275) (lf 878307491728326696) (lf 990873288862040084) (lf 14698373275)) (node (lf 1531963) (lf 9298113862040845713436) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 9298113876334496874550) (lf 16711950553) (lf 16711950553)) (node (lf 139105067049149) (lf 1004411579963850794) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1026915284316102818) (lf 16107724912) (lf 90167202086948) (lf 1026915284316102818)) (node (lf 4362575929) (lf 8043744278822639026216) (lf 4362575929) (lf 4362575929)) (node (lf 53332555800657) (lf 131955220676686) (lf 53332555800657) (lf 53332555800657)) (node (lf 3457287) (lf 1004418178778546244) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1187973) (lf 3244363) (lf 81371108376588) (lf 1187973)) (node (lf 12617883818) (lf 7896026197850478526480) (lf 7969930289725995352120) (lf 12617883818)) (node (lf 131405532684431) (lf 963865983540690990) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845590572) (lf 107758515421196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182836931262867980292) (lf 3375485) (lf 6936723450620822208532) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 6862963500321660567580) (lf 8117540285406610391122) (lf 33538930286613)) (node (lf 121510330785941) (lf 1008908577555300404) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 1004406082002976804) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719730843) (lf 1135014320024813612) (lf 7969759141945038684196) (lf 121508719730843)) (node (lf 9224227824150620029098) (lf 7600833269868454576168) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 131953878499386) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 1004411580500721714) (lf 2105591) (lf 2105591))) (node (node (lf 100617059360903) (lf 1080981565829988387) (lf 909818391173873702) (lf 100617059360903)) (node (lf 1613893) (lf 9150368781461153497132) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 136354072559706) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 1004421477447696454) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 945870277333106768) (lf 155659)) (node (lf 12416524455) (lf 6346436645261274316816) (lf 6936804531906789441586) (lf 12416524455)) (node (lf 1035941177349128326) (lf 7084387488397454164012) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315726437) (lf 9150593980134220103758) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 93465736462348) (lf 9887652997285959254020)) (node (lf 4362461225) (lf 116557896908816) (lf 7969885255928744820796) (lf 4362461225)) (node (lf 16174948497) (lf 105564793733166) (lf 16174948497) (lf 16174948497)) (node (lf 7584194665) (lf 14966128652) (lf 7584194665) (lf 7584194665))) (node (node (lf 14429642899) (lf 819744752043212816) (lf 7231970434992514236436) (lf 14429642899)) (node (lf 135801968418967) (lf 7084369465202851627036) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 981901273039798324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 122606553202724) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1564823) (lf 878307492667850806) (lf 7969840206738331500580) (lf 1564823)) (node (lf 33538661785629) (lf 6863008542915004121128) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218715) (lf 7822347334334842257472) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034801) (lf 1004413779926663224) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3424567) (lf 115461539561554) (lf 1089541)) (node (lf 6862972516324592599178) (lf 8855211853688846254096) (lf 7969939293626715226162) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 113261241024556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 8855446079352376918102) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3195235) (lf 103361072824332) (lf 11745222791)) (node (lf 11216124835161132335144) (lf 8855391997673941401616) (lf 972880880853516348) (lf 11216124835161132335144)) (node (lf 118211795902611) (lf 9150512897748741242926) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056435) (lf 882786897200971796) (lf 2056435) (lf 2056435))) (node (node (lf 3959660571) (lf 13087506460) (lf 7453376399873705295892) (lf 3959660571)) (node (lf 66524816023593) (lf 116558702215196) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549291054346977364) (lf 8265006136212335362102) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846250171) (lf 1004421475300212774) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 1008913531800387648) (lf 909817291930681380) (lf 1368227)) (node (lf 9298023808194401632412) (lf 113260972589096) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16980353181) (lf 8855419045659984740416) (lf 16980353181) (lf 16980353181)) (node (lf 9482761497348356702400) (lf 1004421476776607804) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9666409167489918418951) (lf 3195205) (lf 122610311331932) (lf 9666409167489918418951)) (node (lf 3020201997) (lf 864770297587728400) (lf 7674728341350577111096) (lf 3020201997)) (node (lf 43435743043599) (lf 8265123224305089069100) (lf 43435743043599) (lf 43435743043599)) (node (lf 7181262891) (lf 105014366601228) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403094675) (lf 3457393) (lf 7248609292) (lf 10403094675)) (node (lf 837769598262853778) (lf 6715371533333206204444) (lf 990899677141106756) (lf 837769598262853778)) (node (lf 51132995625029) (lf 9298239972726016966702) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110080740) (lf 81370840555540) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 18143888187405) (lf 783720904101576748) (lf 6936723459416915230756) (lf 18143888187405)) (node (lf 94902964506261946789871642) (lf 9298122869240100470812) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626206978123) (lf 9298140897932261146678) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980353213) (lf 105014769811498) (lf 16980353213) (lf 16980353213))) (node (node (lf 1368103) (lf 954876383787122766) (lf 801732000116785190) (lf 1368103)) (node (lf 1153027620231151800) (lf 9298140890235679752232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106390194929471084095471648) (lf 119860995244116) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3260685) (lf 107764958167108) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1006739467) (lf 3359055) (lf 846766893925957644) (lf 1006739467)) (node (lf 3154468903) (lf 9150404794865009737744) (lf 8117513249515194957880) (lf 3154468903)) (node (lf 8781650092566125265038) (lf 6863008546213539004462) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 122608834625548) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981059645553156100) (lf 3473789) (lf 7748398204264028389396) (lf 10182981059645553156100)) (node (lf 11363464596172608782372) (lf 8855211860285916020764) (lf 990910672257384536) (lf 11363464596172608782372)) (node (lf 121510599237829) (lf 927847081589604404) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 891817740586237988) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651873428) (lf 878307492130979886) (lf 7674647265562168016932) (lf 990895282651873428)) (node (lf 1548349) (lf 8264916056523206393896) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 8265069188806141919290) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 936846585403932722) (lf 2056439) (lf 2056439))) (node (node (lf 8486285992611741450374) (lf 1008926176385433690) (lf 972868786225610790) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 864785690750517292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892581) (lf 138553498501216) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 122608834904134) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 990906273606893648) (lf 1204357)) (node (lf 32438747504683) (lf 8855193839290336739344) (lf 7748461271151486107698) (lf 32438747504683)) (node (lf 12175328519692063694914) (lf 8855274919476792344620) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315693605) (lf 8855401042256591503444) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154255887) (lf 3178845) (lf 891813885987192844) (lf 3154255887)) (node (lf 7583834159) (lf 131951059927056) (lf 7969903270327254335548) (lf 7583834159)) (node (lf 50033618231379) (lf 8855301942174068244526) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541456) (lf 860277698713649172) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237141) (lf 963877532305375248) (lf 7748479269057321205780) (lf 1237141)) (node (lf 9076653869361651826838) (lf 7084387479601361141788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1008923970718318644) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 1004396186532397094) (lf 8389615707) (lf 8389615707))) (node (node (lf 999903581216882830) (lf 1135014320695902262) (lf 7305793448880598712356) (lf 999903581216882830)) (node (lf 106115557187741) (lf 9297978760649094119464) (lf 106115557187741) (lf 106115557187741)) (node (lf 16980353243) (lf 9150512907644345892928) (lf 16980353243) (lf 16980353243)) (node (lf 8657969217) (lf 105015709335608) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 990910678095855704) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 6715398548333900709904) (lf 990889781536456754) (lf 8633913991695749628042)) (node (lf 14832771269) (lf 123156845821996) (lf 14832771269) (lf 14832771269)) (node (lf 66527500754985) (lf 9298239996915272777818) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3178857) (lf 945863679390810124) (lf 1187857)) (node (lf 32439284441139) (lf 8855401004873196158992) (lf 7674737355146901635140) (lf 32439284441139)) (node (lf 120410953375891) (lf 8855392014166615818286) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 909808494965243924) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 936830093333495828) (lf 10537361555)) (node (lf 12416639145) (lf 131951865233436) (lf 12416639145) (lf 12416639145)) (node (lf 123709622509781) (lf 116560447045686) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727732019293) (lf 122606687453222) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29140078370853) (lf 13826023502) (lf 7969939285930133831716) (lf 29140078370853)) (node (lf 516155) (lf 123156577386536) (lf 516155) (lf 516155)) (node (lf 778331) (lf 9298167925027583557696) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 122608163848252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 3342661) (lf 738671705165299724) (lf 1630343)) (node (lf 7315234829) (lf 963849490866274320) (lf 7453376419664914595896) (lf 7315234829)) (node (lf 114912858300615) (lf 9298167914032467279916) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250155) (lf 122606955347980) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161207443) (lf 3375481) (lf 7305649324896429572116) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 7822176177757792567324) (lf 972886378411655238) (lf 8929061901273685835922)) (node (lf 51133264076821) (lf 12214255668) (lf 51133264076821) (lf 51133264076821)) (node (lf 138555109966036) (lf 122605479493652) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 51131384569877) (lf 864785697394393132) (lf 7969741127546529169444) (lf 51131384569877)) (node (lf 103916399648939) (lf 9298167905236374257692) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 7822284280641524072506) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 860288695843356722) (lf 1007727) (lf 1007727))) (node (node (lf 56628540137479) (lf 963886881576763476) (lf 828753597881057318) (lf 56628540137479)) (node (lf 565315) (lf 783720896652492844) (lf 565315) (lf 565315)) (node (lf 9445746397716005191888) (lf 138552693194836) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457297) (lf 107759388057668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033517067) (lf 3178833) (lf 945846087204503564) (lf 5033517067)) (node (lf 131403384971431) (lf 7600896307069098344464) (lf 972878681561825336) (lf 131403384971431)) (node (lf 53331750412305) (lf 7896026214343152943150) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 114355585286156) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295474325) (lf 3383707) (lf 7969795161945964691476) (lf 14295474325)) (node (lf 31339772796951) (lf 7084333436405832597532) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368533) (lf 1080969471201902644) (lf 14564368533) (lf 14564368533)) (node (lf 2039929) (lf 1004413778584485924) (lf 2039929) (lf 2039929))) (node (node (lf 270359) (lf 1008913530592428078) (lf 801730900873592868) (lf 270359)) (node (lf 68723839311931) (lf 783718697629237288) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 8265105217603160948794) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 1004423675128807474) (lf 2023663) (lf 2023663))) (node (node (lf 2751782949) (lf 1117015865977405536) (lf 7453313361573549899818) (lf 2751782949)) (node (lf 1026937276495052932) (lf 963864884029063212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876131) (lf 7896161339924160348238) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 936859779543466058) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 1004423676739420234) (lf 90117)) (node (lf 57728185999399) (lf 6715317483540607893520) (lf 846770195682263082) (lf 57728185999399)) (node (lf 12027736546106338197510) (lf 6863008545114027376684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990891) (lf 8043744299713359953998) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3227987) (lf 972868784883023884) (lf 13624500363)) (node (lf 1071961176664260750) (lf 105562780467216) (lf 7305793462074738245692) (lf 1071961176664260750)) (node (lf 15101206735) (lf 102266258800686) (lf 15101206735) (lf 15101206735)) (node (lf 16040911023) (lf 118760074313740) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691175943) (lf 123158389325859) (lf 7453313349478921994260) (lf 3691175943)) (node (lf 93696104730988573316399126) (lf 864776894657495068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8117540287063797563540) (lf 14630469684) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710259286072) (lf 972882533879054372) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 778263) (lf 1597492) (lf 7969822192339821985828) (lf 778263)) (node (lf 68723570860061) (lf 8855220874082240544808) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 116561118134336) (lf 68725987057693) (lf 68725987057693)) (node (lf 1827007) (lf 97863783407666) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1335431) (lf 3309875) (lf 114356457824336) (lf 1335431)) (node (lf 102816082665643) (lf 7084324422609508073488) (lf 8117414167024857743410) (lf 102816082665643)) (node (lf 14698537163) (lf 7822284272944942678060) (lf 14698537163) (lf 14698537163)) (node (lf 1892455) (lf 9298140914424935563348) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 3408225) (lf 101162049536012) (lf 5301985295)) (node (lf 4362444817) (lf 8043708236831480463376) (lf 8117504244514963456060) (lf 4362444817)) (node (lf 102158438020456222141603906) (lf 117659421818926) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17181843664) (lf 860285395295158292) (lf 17181843664) (lf 17181843664))) (node (node (lf 1515669) (lf 1116999919636250640) (lf 7305793440084505690132) (lf 1515669)) (node (lf 66524279136309) (lf 105563585773596) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 7084387493895012302902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 1004406082137194534) (lf 16980599027) (lf 16980599027))) (node (node (lf 6509830161) (lf 12885426211) (lf 882795693897973796) (lf 6509830161)) (node (lf 106115557073053) (lf 9150422822457658785832) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890928797) (lf 9298113881832055013440) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050817) (lf 1004411581171810364) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1613957) (lf 3375425) (lf 118760074477656) (lf 1613957)) (node (lf 7315234859) (lf 7895990169053459496976) (lf 7674692312553558081592) (lf 7315234859)) (node (lf 14765605060) (lf 8265096202707324796972) (lf 14765605060) (lf 14765605060)) (node (lf 13282196222757368004648) (lf 105015977697340) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14026940559) (lf 3342697) (lf 114356457701388) (lf 14026940559)) (node (lf 92484965266054652776169490) (lf 9298140877041540218896) (lf 936856481880997956) (lf 92484965266054652776169490)) (node (lf 8929188018558074372242) (lf 9298122879135705120814) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712098005) (lf 1004418175557320724) (lf 16712098005) (lf 16712098005))) (node (node (lf 14698111123) (lf 878296496611885096) (lf 8117540251321749930004) (lf 14698111123)) (node (lf 16711688377) (lf 8265069172313467502620) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930389) (lf 8265069186607118663734) (lf 136904298930389) (lf 136904298930389)) (node (lf 114852675792889672121417788) (lf 882810541734133802) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 95119098552453) (lf 14631329882) (lf 972867686713983012) (lf 95119098552453)) (node (lf 1564855) (lf 8043735271623384268840) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 117661569302606) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 1004413780731969604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 936830091722391564) (lf 13356032135)) (node (lf 103915460059301) (lf 7084369458605781860368) (lf 909828286778523704) (lf 103915460059301)) (node (lf 131405532717255) (lf 11677368366) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824881924623630630956) (lf 105015977410572) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 3539321) (lf 738671709728833556) (lf 1220629)) (node (lf 33538661834773) (lf 6420241642551826022428) (lf 972891875969794128) (lf 33538661834773)) (node (lf 14564368595) (lf 864793387331960884) (lf 14564368595) (lf 14564368595)) (node (lf 7986667575) (lf 1004400584444756004) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280076) (lf 1008900885470511148) (lf 7305676355290286866468) (lf 85837127663781805736280076)) (node (lf 138001394393243) (lf 6862963506918730334248) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855819) (lf 116560715481146) (lf 138003407855819) (lf 138003407855819)) (node (lf 909375) (lf 882810542271004722) (lf 909375) (lf 909375))) (node (node (lf 96218610196615) (lf 981902379597906006) (lf 846767996390572070) (lf 96218610196615)) (node (lf 1630403) (lf 7822203208151649861676) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 138552827412566) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 1004417079401119814) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 90119) (lf 3227943) (lf 111063493083210) (lf 90119)) (node (lf 7046897705) (lf 8264843985735028801552) (lf 7969930282029413957674) (lf 7046897705)) (node (lf 118211393151111) (lf 8264961094718503436332) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 8265123242996786741326) (lf 1990819) (lf 1990819))) (node (node (lf 9887580933094851559428) (lf 3178841) (lf 891806189405683724) (lf 9887580933094851559428)) (node (lf 4362461229) (lf 9150449830861283524624) (lf 7453376421863937851452) (lf 4362461229)) (node (lf 132505178595473) (lf 8855274920576303972398) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946281) (lf 120952655151116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1499287) (lf 878296495001272336) (lf 8117396136133673811988) (lf 1499287)) (node (lf 135802102669479) (lf 1008892084880834588) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587159) (lf 16912449588) (lf 48934106587159) (lf 48934106587159)) (node (lf 17249018073) (lf 90166933315620) (lf 17249018073) (lf 17249018073))) (node (node (lf 1564827) (lf 138551552344116) (lf 7231970443788607258660) (lf 1564827)) (node (lf 35738221912093) (lf 954855485616848936) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441861148) (lf 131954281152576) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067569) (lf 882806688410271800) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335443) (lf 3522869) (lf 1004421478253002834) (lf 1335443)) (node (lf 129205167038635) (lf 7895981161854204739600) (lf 7969903264829696196658) (lf 129205167038635)) (node (lf 14698504331) (lf 8855301941074556616748) (lf 14698504331) (lf 14698504331)) (node (lf 16040911047) (lf 8265123247394833252438) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892722831) (lf 3514795) (lf 945859281344233484) (lf 13892722831)) (node (lf 7583834153) (lf 7896161305839299887120) (lf 945859283089244220) (lf 7583834153)) (node (lf 102158438020456222074355730) (lf 136351119769646) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 846758100181942292) (lf 7718199347) (lf 7718199347))) (node (node (lf 118759605059732) (lf 107212853116956) (lf 8117450179329202356244) (lf 118759605059732)) (node (lf 35737953542185) (lf 9150449837458353291292) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769431) (lf 7600923349557583544374) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 1004413778718703654) (lf 16846315739) (lf 16846315739))) (node (node (lf 352291) (lf 963877535526600768) (lf 891802893421166628) (lf 352291)) (node (lf 864795044787617948) (lf 8265006128515753967656) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16980353237) (lf 9150548936441364922432) (lf 16980353237) (lf 16980353237)) (node (lf 17248952545) (lf 1004418178241675324) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3522881) (lf 122610311299164) (lf 1105927)) (node (lf 59927477723179) (lf 9297942718657935556624) (lf 846777891995222072) (lf 59927477723179)) (node (lf 61028331806795) (lf 8043744281021662281772) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255283307) (lf 105013292728332) (lf 8255283307) (lf 8255283307))) (node (node (lf 5570207763) (lf 3309933) (lf 118754504278028) (lf 5570207763)) (node (lf 133603213631667) (lf 9150666003643397701648) (lf 8117540277710028996676) (lf 133603213631667)) (node (lf 51133264076883) (lf 8855446057362144362542) (lf 51133264076883) (lf 51133264076883)) (node (lf 16711983317) (lf 990873288258060308) (lf 16711983317) (lf 16711983317))) (node (node (lf 8043618171440365453450) (lf 11275624488) (lf 990873289130475540) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 8043744272225569259548) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454570708) (lf 8043744286519220420662) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17249050845) (lf 972882534281707562) (lf 17249050845) (lf 17249050845))) (node (node (lf 8412490009117514285188) (lf 16644333688) (lf 7674647266661679644710) (lf 8412490009117514285188)) (node (lf 96718788228421268288241696) (lf 8265105207707556298792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095537232) (lf 136353267253326) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178765) (lf 1004421477313478724) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384581) (lf 3260747) (lf 747687700647411724) (lf 1384581)) (node (lf 103365704237220) (lf 8043600150440423374864) (lf 936849884542795832) (lf 103365704237220)) (node (lf 8781650092566125297862) (lf 1008901980485484590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314358828) (lf 122608700391436) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 7969741118750436147220) (lf 10182981046450943836164)) (node (lf 31339638464533) (lf 94568469331996) (lf 972892975212986450) (lf 31339638464533)) (node (lf 14295916741) (lf 1080966172666970164) (lf 14295916741) (lf 14295916741)) (node (lf 16712130743) (lf 882810541331480612) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730837) (lf 107214061076526) (lf 765702103586127908) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 7822194198753371848744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 136351925076026) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 909832140035276850) (lf 2105583) (lf 2105583))) (node (node (lf 127005875364007) (lf 1080981571400237142) (lf 7969930279830390702118) (lf 127005875364007)) (node (lf 1459221260487139394) (lf 9297942734051098345516) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 942187) (lf 138553095848026) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 990900776048754758) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 1004418179583852624) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 6420223621556246741008) (lf 7305739413381651562546) (lf 12416524453)) (node (lf 1035945575395639430) (lf 102266124582956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 9298167932724164952142) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652997286160605188) (lf 3391835) (lf 882803388063301644) (lf 9887652997286160605188)) (node (lf 3154452497) (lf 117657408552976) (lf 8117459208518689669180) (lf 3154452497)) (node (lf 132506252353681) (lf 7822284274044454305838) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194641) (lf 12818677772) (lf 7584194641) (lf 7584194641))) (node (node (lf 12282159239) (lf 878301992559493136) (lf 7305757411287486660628) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 100066027552796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 1008922871206674484) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 105014367191076) (lf 2056315) (lf 2056315))) (node (node (lf 1826967) (lf 13087719478) (lf 8117414159328276348964) (lf 1826967)) (node (lf 68723570810925) (lf 100066832859176) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853205) (lf 7896134310629814681664) (lf 14832853205) (lf 14832853205)) (node (lf 8658034785) (lf 1004418177973239864) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 122609640210514) (lf 1409392645)) (node (lf 8633913991695816810658) (lf 9150359758868735950864) (lf 8117540267814424346674) (lf 8633913991695816810658)) (node (lf 14027415749) (lf 116559775957036) (lf 14027415749) (lf 14027415749)) (node (lf 15503777959) (lf 9150593984532266614870) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 3228003) (lf 103361341259788) (lf 13892706439)) (node (lf 11216124825265393434640) (lf 9298113855443775946768) (lf 990895279094595644) (lf 11216124825265393434640)) (node (lf 133605361361107) (lf 7896161322331974303790) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990867) (lf 1004410478975811604) (lf 1990867) (lf 1990867))) (node (node (lf 6107144219) (lf 954870333855924252) (lf 7748542319452104507412) (lf 6107144219)) (node (lf 106115288719529) (lf 117658213859356) (lf 106115288719529) (lf 106115288719529)) (node (lf 1549304248486510676) (lf 8855301946572114755638) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846119099) (lf 1004423674323501094) (lf 16846119099) (lf 16846119099))) (node (node (lf 1400995) (lf 1080971125838446656) (lf 7969930278730879074340) (lf 1400995)) (node (lf 1135011022429847708) (lf 116559507521576) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9298167940976811344028) (lf 9298140903429819285568) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3162371) (lf 1004423675799896124) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3227973) (lf 12818677864) (lf 1171591)) (node (lf 7315234853) (lf 9664102416) (lf 7748515317645549535288) (lf 7315234853)) (node (lf 100949364644900102929465358) (lf 8855419034664868462636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 122606552645644) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3482023) (lf 6789140490831622602772) (lf 12013707411)) (node (lf 1089973376620322978) (lf 6862945485923151052828) (lf 990899677409542212) (lf 1089973376620322978)) (node (lf 51132995624981) (lf 9298276001523035996206) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110080724) (lf 122605479460884) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 51129505521685) (lf 878297596391964716) (lf 7231871364596804927524) (lf 51129505521685)) (node (lf 94905178124558541550665770) (lf 8265123215508996046876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398212635) (lf 8855446061760190873654) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606779068) (lf 122606955855914) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 30239724216359) (lf 963883583041880142) (lf 6936804525309719674918) (lf 30239724216359)) (node (lf 140750441922748) (lf 8855446054063609479208) (lf 140750441922748) (lf 140750441922748)) (node (lf 106390194929471083827036192) (lf 123159530176596) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293453) (lf 107759119622212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1812045835) (lf 3457359) (lf 882795691481792524) (lf 1812045835)) (node (lf 7449468967) (lf 9297978747454954586128) (lf 945857083797553208) (lf 7449468967)) (node (lf 8781650092016033906830) (lf 7084369475098456277038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 111063492804620) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 3506557) (lf 7969759133148945661972) (lf 10537312403)) (node (lf 11363464596172608782356) (lf 9297933718055750565916) (lf 990910672525819992) (lf 11363464596172608782356)) (node (lf 14832836821) (lf 954868679756480564) (lf 14832836821) (lf 14832836821)) (node (lf 16577781943) (lf 1004411579561197604) (lf 16577781943) (lf 16577781943))) (node (node (lf 120958896808090) (lf 13087653934) (lf 7748434241857140441124) (lf 120958896808090)) (node (lf 35738222026805) (lf 8855211866882985787432) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817045) (lf 8265096210403906191418) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 1004418177570586674) (lf 2056431) (lf 2056431))) (node (node (lf 8486322021408760414342) (lf 1117012567442522202) (lf 990883184466690086) (lf 8486322021408760414342)) (node (lf 11953940565910645915652) (lf 11543150636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925349) (lf 136355548954736) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 108864469827654) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1004423677142073424) (lf 1335429)) (node (lf 25841543503883) (lf 6420241635954756255760) (lf 7969822200036403380274) (lf 25841543503883)) (node (lf 12175256455500754599946) (lf 9150422824656682041388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 6778560549) (lf 9150548947436481200212) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301739535) (lf 3277149) (lf 909828284765110284) (lf 5301739535)) (node (lf 7583686673) (lf 136349106503696) (lf 8117477222917199183932) (lf 7583686673)) (node (lf 63228026200147) (lf 9150449847353957941294) (lf 63228026200147) (lf 63228026200147)) (node (lf 17181843694) (lf 1004392886789505044) (lf 17181843694) (lf 17181843694))) (node (node (lf 14563860629) (lf 981891930814890000) (lf 7969840197942238478356) (lf 14563860629)) (node (lf 9076653868811560468630) (lf 102265050841116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1008926169741606964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 860285396503117862) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830097) (lf 878307492936286266) (lf 7674728330355460833316) (lf 2214830097)) (node (lf 139101174472891) (lf 7084387486198430908456) (lf 139101174472891) (lf 139101174472891)) (node (lf 14832853149) (lf 8043735284817523802176) (lf 14832853149) (lf 14832853149)) (node (lf 8657838145) (lf 122607895380024) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 990910671653404760) (lf 4630683653)) (node (lf 1417261) (lf 6862972500923845558288) (lf 990889781804892210) (lf 1417261)) (node (lf 120960239354052) (lf 131952938975276) (lf 120960239354052) (lf 120960239354052)) (node (lf 66528037642281) (lf 9150666047623862812768) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973581) (lf 3211625) (lf 108858899480588) (lf 1140973581)) (node (lf 32439150206995) (lf 9150548910053085855760) (lf 7969903274725300846660) (lf 32439150206995)) (node (lf 133605092909203) (lf 9298113871936450363438) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 1004413777510744084) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 936830093601931284) (lf 10537361547)) (node (lf 136901614297257) (lf 136349911810076) (lf 136901614297257) (lf 136901614297257)) (node (lf 14564384981) (lf 123157516910646) (lf 14564384981) (lf 14564384981)) (node (lf 70926889492573) (lf 860285396771553322) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88255274414894044227608610) (lf 14228676692) (lf 945846088681275428) (lf 88255274414894044227608610)) (node (lf 516151) (lf 131952670539816) (lf 516151) (lf 516151)) (node (lf 778327) (lf 9150666030031676768320) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 891820484734795844) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 828743699054886924) (lf 11208351879)) (node (lf 33538124849165) (lf 981863889644191760) (lf 7969885253729721565240) (lf 33538124849165)) (node (lf 131405666967755) (lf 9150666019036560490540) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 105015306240012) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 3408249) (lf 7674584206371291693076) (lf 12013756563)) (node (lf 33538930286643) (lf 7895963154052764991516) (lf 8117540281008563880010) (lf 33538930286643)) (node (lf 48933972254741) (lf 954863182198259764) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 860278799299035172) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 878307491996762156) (lf 8117315080136474017828) (lf 51131384569869)) (node (lf 103916399648923) (lf 9298239962830412316700) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 7896071256936496496698) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 1004403883919212594) (lf 1007711) (lf 1007711))) (node (node (lf 88859811120685952419553314) (lf 981901280086278228) (lf 828753598149492774) (lf 88859811120685952419553314)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 119861129461846) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490065) (lf 122608700719172) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11476787339) (lf 3211601) (lf 972867685371379724) (lf 11476787339)) (node (lf 131403384971407) (lf 7896044212248988041232) (lf 972878681830260792) (lf 131403384971407)) (node (lf 62127843434513) (lf 8264961095818015064110) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 122609505796108) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408773) (lf 3408255) (lf 801722104512135188) (lf 14295408773)) (node (lf 93694038668630720082395158) (lf 95667980976156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804037) (lf 1135012667535654964) (lf 14832804037) (lf 14832804037)) (node (lf 70926621024345) (lf 936838888822538276) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 778273) (lf 1080971124630487086) (lf 6936804524210208047140) (lf 778273)) (node (lf 33539064504365) (lf 7084333443002902364200) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398294557) (lf 8265123232001670463546) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 105015306682418) (lf 2023647) (lf 2023647))) (node (node (lf 31338833174565) (lf 1135030264486920288) (lf 7748461266753439596586) (lf 31338833174565)) (node (lf 1630279) (lf 981879282806980652) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8043735292514105196622) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 1004418179181199434) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 111063493050442) (lf 155653)) (node (lf 3825541157) (lf 7084252365015470014480) (lf 7674728333653995716650) (lf 3825541157)) (node (lf 12027736550504384708614) (lf 7084369473998944649260) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925315) (lf 8265105228598277226574) (lf 1925315) (lf 1925315))) (node (node (lf 909820593553129611) (lf 3277139) (lf 91266444738572) (lf 909820593553129611)) (node (lf 1071961176664227982) (lf 7896071233846752313360) (lf 7674728343549600366652) (lf 1071961176664227982)) (node (lf 16174948559) (lf 7822257252446690033710) (lf 16174948559) (lf 16174948559)) (node (lf 16040714415) (lf 118753631862796) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838921751) (lf 878287698908119056) (lf 7674674278363839266836) (lf 5838921751)) (node (lf 101717107957927) (lf 10469408796) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 15033172020) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 1004421475165995044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614215221262) (lf 116561319460916) (lf 8117396144929766834212) (lf 86441664369572614215221262)) (node (lf 35738221977645) (lf 819747494782468136) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 117660629778496) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 122607492759602) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597575) (lf 3375413) (lf 122609506025552) (lf 1597575)) (node (lf 96218878664843) (lf 94567664025616) (lf 846774593460338738) (lf 96218878664843)) (node (lf 15772278987) (lf 7896071249239915102252) (lf 15772278987) (lf 15772278987)) (node (lf 7047274567) (lf 8855446078252865290324) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3440993) (lf 101162317971468) (lf 9731956875)) (node (lf 7583834157) (lf 8265069165716397735952) (lf 936852083566051388) (lf 7583834157)) (node (lf 102157552558725185994768402) (lf 119858445107246) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 860288693830090772) (lf 1990771) (lf 1990771))) (node (node (lf 1777813) (lf 1135014318145765392) (lf 7674728321559367811092) (lf 1777813)) (node (lf 35737953558569) (lf 7822284264148849655836) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 102266795671606) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 882810541465698342) (lf 16980599019) (lf 16980599019))) (node (node (lf 6510092321) (lf 12885450816) (lf 882795694166409252) (lf 6510092321)) (node (lf 139101174472877) (lf 105564391079976) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980386013) (lf 8043744292016778559552) (lf 16980386013) (lf 16980386013)) (node (lf 17249018097) (lf 909830485197799484) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 118754504335448) (lf 11074183301)) (node (lf 33538124898341) (lf 8264925050528321617936) (lf 7748479288848530505784) (lf 33538124898341)) (node (lf 14765654212) (lf 8855392013067104190508) (lf 14765654212) (lf 14765654212)) (node (lf 13282196226605860028456) (lf 122608834625599) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13959831694) (lf 3178861) (lf 990907372917112844) (lf 13959831694)) (node (lf 92487031301390908245950482) (lf 8855446040869469945872) (lf 7969939303522319876164) (lf 92487031301390908245950482)) (node (lf 8929206032956583854226) (lf 8265123225404600696878) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980533461) (lf 972882532805312532) (lf 16980533461) (lf 16980533461))) (node (node (lf 12550627467) (lf 878297596123529256) (lf 972858890352525332) (lf 12550627467)) (node (lf 16711622825) (lf 8043735265026314502172) (lf 16711622825) (lf 16711622825)) (node (lf 15101272277) (lf 8043735279319965663286) (lf 15101272277) (lf 15101272277)) (node (lf 14020102025498287898684) (lf 1004410480452206634) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 125905692598437) (lf 15033720928) (lf 990882084955062308) (lf 125905692598437)) (node (lf 1564847) (lf 8265096200508301541416) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 119860592590926) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 936856481008582724) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1187975) (lf 3162443) (lf 945837291111350284) (lf 1187975)) (node (lf 103365704237220) (lf 100065222246416) (lf 909828287046959160) (lf 103365704237220)) (node (lf 113813078204559) (lf 927837185984856110) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148749317144620) (lf 122608163454988) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 29139004465171) (lf 3187075) (lf 738671709997269012) (lf 29139004465171)) (node (lf 29140480991253) (lf 774704901304713244) (lf 990906274210873424) (lf 29140480991253)) (node (lf 119311307530389) (lf 12482723892) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130803) (lf 860288694903832612) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386186389) (lf 1008913530458210348) (lf 7674611236765148987428) (lf 103914386186389)) (node (lf 102816351084699) (lf 7084324435803647606824) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 117660227125306) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 1004410480989077554) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 127005338443943) (lf 1008923975214694486) (lf 7674728331454972461094) (lf 127005338443943)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 123159932829786) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 1004418178912763974) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 111057922941002) (lf 155655)) (node (lf 101716168335525) (lf 9150287701274697891856) (lf 936842188229836842) (lf 101716168335525)) (node (lf 1035945575865442498) (lf 8855256905078282829868) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8929278100447367282850) (lf 8855419053356566134862) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652990688889487364) (lf 3211609) (lf 945849385739436044) (lf 9887652990688889487364)) (node (lf 3154485265) (lf 9298023783451228373008) (lf 7674737350748855124028) (lf 3154485265)) (node (lf 16175079633) (lf 9150422825756193669166) (lf 16175079633) (lf 16175079633)) (node (lf 70926084186217) (lf 122610311200780) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1761431) (lf 878297594512916496) (lf 828743702276407316) (lf 1761431)) (node (lf 100617327796375) (lf 1080949679992504348) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 981897974504865844) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249018041) (lf 105014367158308) (lf 17249018041) (lf 17249018041))) (node (node (lf 1826971) (lf 864791188308672547) (lf 7305757420083579682852) (lf 1826971)) (node (lf 68723839311917) (lf 1008898681950601256) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890978005) (lf 136352327729216) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067553) (lf 1004410481391730744) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3359031) (lf 990907373118521426) (lf 1597587)) (node (lf 129204227498123) (lf 8043555114444149587984) (lf 936846586007912498) (lf 129204227498123)) (node (lf 15772246155) (lf 9150449846254446313516) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 9150566962934502342742) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 3539297) (lf 972880879511109644) (lf 11745222795)) (node (lf 7583637521) (lf 8043735258429244735504) (lf 8117540273311982485564) (lf 7583637521)) (node (lf 120410953392339) (lf 138550143057966) (lf 120410953392339) (lf 120410953392339)) (node (lf 13651140118578511626290) (lf 1004406080929234964) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1269787) (lf 878301993364799516) (lf 882786897804951572) (lf 1269787)) (node (lf 66524816023605) (lf 9298023790048298139676) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769429) (lf 7822284278442500816950) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315707) (lf 1004418176765280294) (lf 16846315707) (lf 16846315707))) (node (node (lf 417827) (lf 981891934036115520) (lf 7969903257133114802212) (lf 417827)) (node (lf 1135012671898730668) (lf 8855301938875533361192) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 14832803997) (lf 9298122889031309770816) (lf 14832803997) (lf 14832803997)) (node (lf 17248952513) (lf 972882535489667132) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 120959097733212) (lf 4764917767)) (node (lf 59926403964941) (lf 819734300642934800) (lf 846777892263657528) (lf 59926403964941)) (node (lf 44535523139599) (lf 8265105209906579554348) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315742795) (lf 81370235961356) (lf 7315742795) (lf 7315742795))) (node (node (lf 5570453523) (lf 3342701) (lf 120953259130892) (lf 5570453523)) (node (lf 133602945163411) (lf 9298275985030361579536) (lf 972885278631592004) (lf 133602945163411)) (node (lf 48933972369477) (lf 9150593962542034059310) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980418773) (lf 1004423673115541524) (lf 16980418773) (lf 16980418773))) (node (node (lf 1286173) (lf 13087604776) (lf 81371109064724) (lf 1286173)) (node (lf 67623924949035) (lf 8265105201110486532124) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 8265105215404137693238) (lf 1794139) (lf 1794139)) (node (lf 17249050813) (lf 1004421475568648234) (lf 17249050813) (lf 17249050813))) (node (node (lf 1026913085091496068) (lf 16644595832) (lf 7969795171841569341478) (lf 1026913085091496068)) (node (lf 141300197728441) (lf 9298122875837170237480) (lf 141300197728441) (lf 141300197728441)) (node (lf 106389051217826615441096736) (lf 138552290541646) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195149) (lf 990899676537126980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384593) (lf 3293515) (lf 765702099425329164) (lf 1384593)) (node (lf 12617883812) (lf 8264961079325340647440) (lf 936849884811231288) (lf 12617883812)) (node (lf 8191291231262545068174) (lf 1080959575597154350) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 108864469516300) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 3416479) (lf 6936741465019331723284) (lf 10182981059645083369476)) (node (lf 33538661720085) (lf 8043555121041219354652) (lf 972892975481421906) (lf 33538661720085)) (node (lf 117112149942421) (lf 1135009369000722484) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 882795693293994020) (lf 16577880279) (lf 16577880279))) (node (node (lf 103364630364308) (lf 878301994572759086) (lf 765702103854563364) (lf 103364630364308)) (node (lf 9224227824150619963546) (lf 7895981175048344272936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 138550948364346) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 1004413779524010034) (lf 2105567) (lf 2105567))) (node (node (lf 6715398561535624495238) (lf 1117010368419266646) (lf 936839988938145830) (lf 6715398561535624495238)) (node (lf 1459212463387459588) (lf 819749693805723692) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 942147) (lf 131956428636256) (lf 942147) (lf 942147)) (node (lf 3522845) (lf 1004423676470984774) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 972891875097378896) (lf 1106053)) (node (lf 101166412513444) (lf 7084306408210998558736) (lf 7453313365971596410930) (lf 101166412513444)) (node (lf 8486466157489704943750) (lf 7822257251347178405932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258149) (lf 8043744303011894837332) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3490139) (lf 936846584397053964) (lf 1171471)) (node (lf 7583686697) (lf 119856431841296) (lf 891816087292264508) (lf 7583686697)) (node (lf 1080987069898670224) (lf 7896071250339426730030) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584161873) (lf 7248535564) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429642887) (lf 878307490117713936) (lf 7453331363877431509012) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 7822239228152575868956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 1135023662652096564) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615731) (lf 90167202013220) (lf 8389615731) (lf 8389615731))) (node (node (lf 1564815) (lf 981891933365026870) (lf 846766896878944292) (lf 1564815)) (node (lf 68723570810909) (lf 7822239234749645635624) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766869) (lf 8043708263219759530048) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034753) (lf 972882535221231672) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 115455969452114) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 9297933711458680799248) (lf 972875383026942002) (lf 8633859947400709554314)) (node (lf 14832771275) (lf 117659287601196) (lf 14832771275) (lf 14832771275)) (node (lf 1108016365720617126) (lf 9298167937122211463254) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13892968591) (lf 3309923) (lf 891820483057057804) (lf 13892968591)) (node (lf 11216124835160998084624) (lf 8043744265628499492880) (lf 990895279363031100) (lf 11216124835160998084624)) (node (lf 120410819158163) (lf 8043735274921919152174) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990835) (lf 891794096455729172) (lf 1990835) (lf 1990835))) (node (node (lf 3959644179) (lf 963877533110681628) (lf 7969903248337021779988) (lf 3959644179)) (node (lf 12953526455) (lf 119857237147676) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248956297302) (lf 9150449851752004452406) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9298289549712696230074) (lf 105014501376038) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1466531) (lf 1116999922857476160) (lf 936838889426518052) (lf 1466531)) (node (lf 1135012671898615964) (lf 117659019165736) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1826911) (lf 8855446067257749012544) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 122608163815484) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 3260741) (lf 7248609375) (lf 1237127)) (node (lf 4094009357) (lf 927820693310439440) (lf 7969876246530466807864) (lf 4094009357)) (node (lf 100949364644900102929432590) (lf 9298140892434703007788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 122606686879756) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 3424627) (lf 6936714443421567451156) (lf 14161191059)) (node (lf 1089971177395601554) (lf 7084306414808068325404) (lf 107759388131396) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 837769590141796404) (lf 46734814781461) (lf 46734814781461)) (node (lf 136355684057300) (lf 105013293449236) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 33537050976269) (lf 107213926858796) (lf 7453232293481722200100) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 8855419025868775440412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 9150593966940080570422) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056863) (lf 105014769844266) (lf 1056863) (lf 1056863))) (node (node (lf 30239724199943) (lf 1008919579315667022) (lf 7969822193439333613606) (lf 30239724199943)) (node (lf 140750441922744) (lf 9150593959243499175976) (lf 140750441922744) (lf 140750441922744)) (node (lf 123709890961617) (lf 131955623329876) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326221) (lf 122608700686404) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2885787659) (lf 3490127) (lf 891802890870751244) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 7084387473004291375120) (lf 945857084065988664) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 100067235512366) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 111057050353676) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408787) (lf 3539325) (lf 7305712375291212873748) (lf 14295408787)) (node (lf 1499191) (lf 783712100559470620) (lf 118754504409176) (lf 1499191)) (node (lf 121510599237781) (lf 963875879145439284) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577650871) (lf 909832139095752740) (lf 16577650871) (lf 16577650871))) (node (node (lf 120958896808084) (lf 927848737299611694) (lf 7969795170742057713700) (lf 120958896808084)) (node (lf 35738222026797) (lf 9150359772062875484200) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057755) (lf 9298113878533520130106) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 972882534818578482) (lf 2056415) (lf 2056415))) (node (node (lf 8486322024707295297670) (lf 1135026965952036954) (lf 91266713714726) (lf 8486322024707295297670)) (node (lf 15369674949) (lf 927836086473228332) (lf 15369674949) (lf 15369674949)) (node (lf 1990885) (lf 138554572243056) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 108858899685446) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 114356189388880) (lf 1597573)) (node (lf 32438747488267) (lf 774698304234946576) (lf 8117396152626348228658) (lf 32438747488267)) (node (lf 12175328513094792527882) (lf 9297996777246626889772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1876165) (lf 9298122900026426048596) (lf 1876165) (lf 1876165))) (node (node (lf 3154239499) (lf 3342685) (lf 945857082320945164) (lf 3154239499)) (node (lf 4362444841) (lf 138548129792016) (lf 909830485801779260) (lf 4362444841)) (node (lf 50033483997203) (lf 9298023799943902789678) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175186128) (lf 860278798225293332) (lf 16175186128) (lf 16175186128))) (node (node (lf 1515671) (lf 1008895936393117712) (lf 8117414150532183326740) (lf 1515671)) (node (lf 1515577) (lf 8264979100320919928860) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1135026961187029044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332443) (lf 1004400584578973734) (lf 8255332443) (lf 8255332443))) (node (node (lf 4362346525) (lf 13087752250) (lf 7748515306650433257508) (lf 4362346525)) (node (lf 103916399599773) (lf 102265856147496) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053766813) (lf 8265096213702441074752) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 122607895412792) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1004423677678944344) (lf 4630814725)) (node (lf 3020251173) (lf 7084333429808762830864) (lf 7231970454783723536440) (lf 3020251173)) (node (lf 120960239354052) (lf 136350985551916) (lf 120960239354052) (lf 120960239354052)) (node (lf 13282196226605860044900) (lf 9298240000213807661152) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5435957261) (lf 3228009) (lf 972891874627551244) (lf 5435957261)) (node (lf 63225878454323) (lf 9298122862643030704144) (lf 7969930296323065118788) (lf 63225878454323)) (node (lf 133605361344659) (lf 8265105211006091182126) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 936830092729516052) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 7969939277134040809492) (lf 12550643867)) (node (lf 16711622839) (lf 138548935098396) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 131953610063926) (lf 136904298930391) (lf 136904298930391)) (node (lf 68726792364093) (lf 1004400584847409194) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88255274378863047984037892) (lf 14362001443) (lf 945846088949710884) (lf 88255274378863047984037892)) (node (lf 516143) (lf 136350717116456) (lf 516143) (lf 516143)) (node (lf 778319) (lf 9298239982621621616704) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 1004411581708681284) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 846758097832804364) (lf 13355835527)) (node (lf 59927477723173) (lf 1008885487811067920) (lf 7748542339243313807416) (lf 59927477723173)) (node (lf 114912858300559) (lf 9298239971626505338924) (lf 114912858300559) (lf 114912858300559)) (node (lf 1126030764498567338) (lf 122607492284428) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14161240211) (lf 3424633) (lf 7748371182666264117268) (lf 14161240211)) (node (lf 31339638579237) (lf 8043537106642709839900) (lf 972888577166475338) (lf 31339638579237)) (node (lf 51132995510293) (lf 963870381587218484) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 1004393987374891044) (lf 8121147507) (lf 8121147507))) (node (node (lf 85835946946058649289785356) (lf 11544059948) (lf 747687705076613156) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 6420241649148895789096) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 8265006138411358617658) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007679) (lf 860290894866645042) (lf 1007679) (lf 1007679))) (node (node (lf 88859811084653856798556166) (lf 1008922877850550356) (lf 7674692302657953431590) (lf 88859811084653856798556166)) (node (lf 614467) (lf 6862972516317008347180) (lf 614467) (lf 614467)) (node (lf 1153045214564942040) (lf 123159664394326) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178773) (lf 909835989198389318) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624270987) (lf 3244369) (lf 990882084149297164) (lf 13624270987)) (node (lf 131403384938639) (lf 8264979093723850162192) (lf 990893080071340088) (lf 131403384938639)) (node (lf 62128917192721) (lf 8855256906177794457646) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943823) (lf 115461539381260) (lf 16040943823) (lf 16040943823))) (node (node (lf 954848892909928580) (lf 3441023) (lf 6936804515414115024916) (lf 954848892909928580)) (node (lf 93696104730989123407855654) (lf 9297942725255005323292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 13825065012) (lf 121510330671253) (lf 121510330671253)) (node (lf 66527500640313) (lf 1004417077119418404) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 221207) (lf 1116999921649516590) (lf 7305739405685070168100) (lf 221207)) (node (lf 33539064504349) (lf 95668786282536) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 8855446063959214129210) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 97863514972210) (lf 2023615) (lf 2023615))) (node (node (lf 57727112241189) (lf 6198808649475800924176) (lf 7969822195638356869162) (lf 57727112241189)) (node (lf 47834057990151) (lf 1008900880973856812) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 8265096221399022469198) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 972888583004946506) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 111057654505546) (lf 286725)) (node (lf 7046766629) (lf 85771570872336) (lf 7969876238833885413418) (lf 7046766629)) (node (lf 98531217821735768159698950) (lf 100067101294636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925283) (lf 8855401038958056620110) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3424597) (lf 91266713174028) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 8265006115321614434320) (lf 7748515319844572790844) (lf 8781505959233624260750)) (node (lf 14027448465) (lf 7896044228741662457902) (lf 14027448465) (lf 14027448465)) (node (lf 8855513644349823500462) (lf 122610042732556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237139) (lf 878294295977984016) (lf 7748461254658811691028) (lf 1237139)) (node (lf 135802102669491) (lf 954848888547082268) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 16107044916) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130777) (lf 990882084351082532) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269911) (lf 119859854393396) (lf 828752498369429540) (lf 1269911)) (node (lf 35738221977629) (lf 864783491727261736) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861204) (lf 119859653066816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105473) (lf 1004406083345154104) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3391797) (lf 972892981051457618) (lf 1204363)) (node (lf 129204361732267) (lf 7600833256674315042832) (lf 7674728338052042227762) (lf 129204361732267)) (node (lf 13893197963) (lf 8043645201829859950636) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 9298167936022699835476) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3473761) (lf 891816085010481164) (lf 9731956871)) (node (lf 7583670289) (lf 9150512881256066826256) (lf 936852083834486844) (lf 7583670289)) (node (lf 102158438002440724053245970) (lf 123156980039726) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 1004403881905946644) (lf 7986896979) (lf 7986896979))) (node (node (lf 14564139157) (lf 878296495806578716) (lf 7748515297854340235284) (lf 14564139157)) (node (lf 66524816023607) (lf 8043645193033766928412) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348821) (lf 7822257256844736544822) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599003) (lf 1004410480183771174) (lf 16980599003) (lf 16980599003))) (node (node (lf 303139) (lf 13087801408) (lf 7453376408669798318116) (lf 303139)) (node (lf 139101174472861) (lf 7822284270745919422504) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101304989) (lf 8265105220901695832128) (lf 15101304989) (lf 15101304989)) (node (lf 17249018081) (lf 1004413780195098684) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 122610042896472) (lf 13221666949)) (node (lf 24741897609229) (lf 8855220860888101011472) (lf 7969840217733447778360) (lf 24741897609229)) (node (lf 1695823) (lf 9150539918246993887276) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 122609640030271) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3195245) (lf 990910671452045324) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 9150593946049359642640) (lf 8117513256112264724548) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 8855419035764380090414) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582629) (lf 972858889748545556) (lf 16980582629) (lf 16980582629))) (node (node (lf 14698111115) (lf 107213658423336) (lf 972858890620960788) (lf 14698111115)) (node (lf 1116998273120780456) (lf 8265096193911231774748) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711885013) (lf 8265096208204882935862) (lf 16711885013) (lf 16711885013)) (node (lf 16980598973) (lf 891817740988891178) (lf 16980598973) (lf 16980598973))) (node (node (lf 774711505958748292) (lf 15033983072) (lf 990882085223497764) (lf 774711505958748292)) (node (lf 1581121) (lf 8855392010868080934952) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 123159127523406) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1004417079266902084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384583) (lf 3195211) (lf 972858889278226444) (lf 1384583)) (node (lf 11611226276) (lf 7822239221555506102288) (lf 7748569360841078079544) (lf 11611226276)) (node (lf 131405532717199) (lf 954858784151732270) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314407980) (lf 107764957872140) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 46732801187861) (lf 3219847) (lf 6789149498030877360148) (lf 46732801187861)) (node (lf 33538930286629) (lf 6715389547731715719196) (lf 990906274479308880) (lf 33538930286629)) (node (lf 14832804051) (lf 954865381221548084) (lf 14832804051) (lf 14832804051)) (node (lf 16712130791) (lf 1004403882979688484) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230805) (lf 1080971124496269356) (lf 7748398213060121411620) (lf 121506572230805)) (node (lf 7010609527555859234970) (lf 94569274638376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 123157785346106) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 891817741525762098) (lf 2105595) (lf 2105595))) (node (node (lf 100616656707719) (lf 1008923977362178134) (lf 7969876236634862157862) (lf 100616656707719)) (node (lf 1728707) (lf 8855220876281263800364) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 131956025983066) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 972886383981690950) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286727) (lf 3326247) (lf 122609103372362) (lf 286727)) (node (lf 11342766245) (lf 9297861653864642740240) (lf 972870985248866346) (lf 11342766245)) (node (lf 963883583311200390) (lf 9150404810258172526636) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 9298140911126400680014) (lf 1876069) (lf 1876069))) (node (node (lf 9887652997286160605194) (lf 3277145) (lf 972870983906312204) (lf 9887652997286160605194)) (node (lf 7583686701) (lf 113259361976336) (lf 7748524327043827548220) (lf 7583686701)) (node (lf 15101206673) (lf 9297996778346138517550) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695761) (lf 6980100108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 107212047810576) (lf 828743702544842772) (lf 12282159251)) (node (lf 135801968418983) (lf 1134992876326256668) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 1008919572671742004) (lf 48934106488855) (lf 48934106488855)) (node (lf 16711884985) (lf 90166933577764) (lf 16711884985) (lf 16711884985))) (node (node (lf 1237135) (lf 864791188510081078) (lf 7674692301558441803812) (lf 1237135)) (node (lf 68723839311901) (lf 1080956277062271016) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305051) (lf 138551351017536) (lf 15101305051) (lf 15101305051)) (node (lf 8658067521) (lf 1004411580903374904) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 1004423677276291154) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 8264916043329066860560) (lf 936846586276347954) (lf 102816082649227)) (node (lf 129207314800843) (lf 9298023798844391161900) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 9298140915524447191126) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706443) (lf 3162467) (lf 990895278289027084) (lf 13892706443)) (node (lf 7583834129) (lf 8265096187314162008080) (lf 972880880585080892) (lf 7583834129)) (node (lf 133605092925651) (lf 8265069182209072152622) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023667) (lf 882810540257738772) (lf 2023667) (lf 2023667))) (node (node (lf 1946378259) (lf 878304192388087836) (lf 882786898073387028) (lf 1946378259)) (node (lf 66524279119913) (lf 113260167282716) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987498068) (lf 7896071254737473241142) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846250203) (lf 972882534013272102) (lf 16846250203) (lf 16846250203))) (node (node (lf 1351843) (lf 1008911876090257472) (lf 909817291662245924) (lf 1351843)) (node (lf 1135012671898730652) (lf 9298023796645367906344) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053717661) (lf 8265123235300205346880) (lf 139103053717661) (lf 139103053717661)) (node (lf 17248821441) (lf 972880879981101116) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 120953527591004) (lf 4765048839)) (node (lf 4094009381) (lf 837748699420852240) (lf 7305793459875714990136) (lf 4094009381)) (node (lf 61028331806791) (lf 8855401020266358947884) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315742763) (lf 122605478772748) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 3285391) (lf 120953527566348) (lf 10134659219)) (node (lf 133603213598867) (lf 6346436651858344083484) (lf 972885278900027460) (lf 133603213598867)) (node (lf 48933972369429) (lf 9298167915131978907694) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461781422292) (lf 105013293416468) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 51129237069845) (lf 1080971124227833896) (lf 6789149506826970382372) (lf 51129237069845)) (node (lf 67623924949019) (lf 8855401011470265925660) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398278219) (lf 8265123229802647207990) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 1004423674591936554) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1026915284114751620) (lf 16913031292) (lf 8117369124431514189862) (lf 1026915284114751620)) (node (lf 106115624304824) (lf 8265123222106065813544) (lf 106115624304824) (lf 106115624304824)) (node (lf 106390194929471084095537184) (lf 117661971955796) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244301) (lf 1004423676336767044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92368641507460) (lf 3342667) (lf 828752495148040204) (lf 92368641507460)) (node (lf 1433647) (lf 8855256889685120040976) (lf 7969939296925250109496) (lf 1433647)) (node (lf 8781650092566125297806) (lf 1135002771930906670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 108858027065356) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840616371454885892) (lf 3441021) (lf 7305676346494193844244) (lf 83418980840616371454885892)) (node (lf 93089501971846011145191444) (lf 8264916049926136627228) (lf 990907373722501202) (lf 93089501971846011145191444)) (node (lf 14295916693) (lf 12885426228) (lf 14295916693) (lf 14295916693)) (node (lf 16577880247) (lf 1004410480049553444) (lf 16577880247) (lf 16577880247))) (node (node (lf 120956816408724) (lf 878304193596047406) (lf 7305712384087305895972) (lf 120956816408724)) (node (lf 9224227823600260169882) (lf 8043555127638289121320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 7896134307331279798330) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 936853737799548978) (lf 2105535) (lf 2105535))) (node (node (lf 8486322024707362447522) (lf 1135024766928781398) (lf 972868785957175334) (lf 8486322024707362447522)) (node (lf 1459221259480481796) (lf 837764092583641132) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 106994141370981130044981282) (lf 136354475212896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 108864469794886) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1004421478118785104) (lf 1138821)) (node (lf 1400875) (lf 92368640737296) (lf 7674674294856513683506) (lf 1400875)) (node (lf 1663051) (lf 8264979109117012951084) (lf 1663051) (lf 1663051)) (node (lf 7315693637) (lf 8265105231896812109908) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973575) (lf 3539291) (lf 846777889042399244) (lf 1140973575)) (node (lf 4362461201) (lf 123154966773776) (lf 7748542341442337062972) (lf 4362461201)) (node (lf 1728595) (lf 8265006131814288850990) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 14966161420) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429905047) (lf 13087408144) (lf 7674692292762348781588) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 9150404801462079504412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 981902372551442484) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 122606553235492) (lf 8389615723) (lf 8389615723))) (node (node (lf 1826959) (lf 1008913531129298998) (lf 846766897147379748) (lf 1826959)) (node (lf 106115557187757) (lf 8264961092519480180776) (lf 106115557187757) (lf 106115557187757)) (node (lf 121510733455517) (lf 8265069192104676802624) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969249) (lf 1004421476508172344) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 122609640243282) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 783705503489703952) (lf 972875383295377458) (lf 8633913990596238000266)) (node (lf 14832722117) (lf 119858310889516) (lf 14832722117) (lf 14832722117)) (node (lf 66528037642343) (lf 9298167939321234718810) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842263877932630150) (lf 3342691) (lf 936856480001851404) (lf 7600842263877932630150)) (node (lf 1466419) (lf 8265105194513416765456) (lf 103361341620284) (lf 1466419)) (node (lf 133605361377491) (lf 8265096203806836424750) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 1004411578487455764) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107389979) (lf 981891931620196380) (lf 8117504222524730900500) (lf 6107389979)) (node (lf 136902151184567) (lf 123155772080156) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549304248956297300) (lf 9298023804341949300790) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2072701) (lf 105014501408806) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1135014321366990912) (lf 936838889694953508) (lf 1351717)) (node (lf 532543) (lf 119858042454056) (lf 532543) (lf 532543)) (node (lf 794719) (lf 9150593972437638709312) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 103361341546556) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3293509) (lf 14966161512) (lf 1368199)) (node (lf 7315365933) (lf 954842291477315600) (lf 8117450199120411656248) (lf 7315365933)) (node (lf 100949364644899552838074382) (lf 8855446056262632734764) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250187) (lf 105014769303564) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013723795) (lf 3252619) (lf 7231862348601457147924) (lf 12013723795)) (node (lf 1089973376418857106) (lf 92369446043676) (lf 972886378143219782) (lf 1089973376418857106)) (node (lf 51133264076869) (lf 864791188308672564) (lf 51133264076869) (lf 51133264076869)) (node (lf 138554707312852) (lf 81371108990996) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 51129237020685) (lf 878304193461829676) (lf 7674593222366639472676) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 9298140883638609985564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104575551798932480008470554) (lf 105565599039546) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007735) (lf 122606955888682) (lf 1007735) (lf 1007735))) (node (node (lf 56628003266567) (lf 1135020368882270286) (lf 8117396146029278461990) (lf 56628003266567)) (node (lf 1597507) (lf 9298275998224501112872) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 136353669906516) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375377) (lf 107764958199876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5033271307) (lf 3539279) (lf 936838887815544844) (lf 5033271307)) (node (lf 96218744414351) (lf 102264245534736) (lf 8117540271112959230008) (lf 96218744414351)) (node (lf 62128917192783) (lf 7822239238048180518958) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 122609103093772) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312389) (lf 3359103) (lf 7748434233061047418900) (lf 10537312389)) (node (lf 31339772796967) (lf 6715398554930970476572) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368581) (lf 1008911876090232884) (lf 14564368581) (lf 14564368581)) (node (lf 9150697582724241866934) (lf 909817291058266148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270363) (lf 963877534318641198) (lf 801730900605157412) (lf 270363)) (node (lf 35738222026781) (lf 9297933724652820332584) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 8043744288718243676218) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 1004421476105519154) (lf 2056383) (lf 2056383))) (node (node (lf 1384489) (lf 1080987068958376032) (lf 7305739408983605051434) (lf 1384489)) (node (lf 14295801989) (lf 954857684640104492) (lf 14295801989) (lf 14295801989)) (node (lf 1876163) (lf 138555109113976) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 122608834936902) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 122609505992784) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 6715389541134645952528) (lf 828760194950823986) (lf 90068884478223274941366282)) (node (lf 12175328519691862294538) (lf 105564659515436) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1876133) (lf 8265123246295321624660) (lf 1876133) (lf 1876133))) (node (node (lf 5301723147) (lf 3318163) (lf 972878680487821324) (lf 5301723147)) (node (lf 3020234769) (lf 7822347307946563190800) (lf 7748569363040101335100) (lf 3020234769)) (node (lf 63228026216531) (lf 113261375242286) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541456) (lf 1004393986301149204) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1777815) (lf 1008913528579162128) (lf 846758100785922068) (lf 1777815)) (node (lf 35737953558581) (lf 8855274910680699322396) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1080987063388209204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255266907) (lf 860288695038050342) (lf 8255266907) (lf 8255266907))) (node (node (lf 6509830173) (lf 963877535123947578) (lf 7969876235535350530084) (lf 6509830173)) (node (lf 139100906021037) (lf 7896044225443127574568) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305045) (lf 8855392024062220468288) (lf 15101305045) (lf 15101305045)) (node (lf 17249050865) (lf 882810542942093372) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1220741) (lf 3522875) (lf 118760074444888) (lf 1220741)) (node (lf 4094009387) (lf 95667175669776) (lf 7305757431078695960632) (lf 4094009387)) (node (lf 13960298692) (lf 138550008840236) (lf 13960298692) (lf 13960298692)) (node (lf 108807751488355205487820840) (lf 105013293342740) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5436088337) (lf 3260777) (lf 990906273405468684) (lf 5436088337)) (node (lf 32439284424723) (lf 8265123208911926280208) (lf 8117504248913009967172) (lf 32439284424723)) (node (lf 8929206034056162730178) (lf 8855401021365870575662) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 1004417076045676564) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698127515) (lf 774711497837576227) (lf 8117513229723985657876) (lf 14698127515)) (node (lf 12953526441) (lf 7896134290838605381660) (lf 12953526441) (lf 12953526441)) (node (lf 15101272279) (lf 136351656640566) (lf 15101272279) (lf 15101272279)) (node (lf 14020102025499227553852) (lf 860288695306485802) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 88255274414891845003001860) (lf 14362632278) (lf 8117540260117842952228) (lf 88255274414891845003001860)) (node (lf 1581247) (lf 138549740404776) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 9298276011418640646208) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 909834889686761540) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 882786895388639244) (lf 11208417415)) (node (lf 59926403915789) (lf 1080943082922737680) (lf 7969903268128231079992) (lf 59926403915789)) (node (lf 131405666967751) (lf 819750793317351470) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 105015708942348) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161436819) (lf 3449251) (lf 7969732111551181389844) (lf 14161436819)) (node (lf 31339638579221) (lf 8264898035527627112476) (lf 972888577434910794) (lf 31339638579221)) (node (lf 12544200349672429731860) (lf 981884780365135924) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8121147479) (lf 860280998322323492) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127537679366701088780) (lf 13087637548) (lf 747687705345048612) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 774711498374479912) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 8855301948771138011194) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 846774592856358962) (lf 974943) (lf 974943))) (node (node (lf 88859811120682653817520134) (lf 1080980466318344227) (lf 7969840207837843128358) (lf 88859811120682653817520134)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 131955757547606) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227925) (lf 1004413780866187334) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11476885643) (lf 3293521) (lf 90166933094412) (lf 11476885643)) (node (lf 855780147877691534) (lf 9150422809263519252496) (lf 990893080339775544) (lf 855780147877691534)) (node (lf 1513271053890756686) (lf 9150404811357684154414) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040943791) (lf 115455096930316) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 3506559) (lf 7231952420594004721684) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 819740897712701468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803989) (lf 14227767348) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259417176) (lf 945860936114782244) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 778267) (lf 1135014320159031342) (lf 7453313358275015016484) (lf 778267)) (node (lf 68723570860085) (lf 7822203205952626606120) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 9298167921729048674362) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 122607492726834) (lf 1958111) (lf 1958111))) (node (node (lf 3825541159) (lf 6346382602065745772560) (lf 8117396148228301717546) (lf 3825541159)) (node (lf 56630687883271) (lf 1080958476085526572) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892547) (lf 8855392031758801862734) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 1004421477716131914) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p33955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103e1f1840e898b0f9c262451b8b86146a28ec5c30a390f461df83d08bbb16fc2ee530f8cf24c3a2b7c5c10add15ae2e0856a8ad317042b4456d8b8215b22edc5bf0bb517662df85d88bbf16fc2ef441587c61052a11c33d28454fbe1f393eea79706cc9e554358c3e4e429dec1af27794d162e19344a6f706d49bd535387864d4a141c1ed03e618b414147f18fe20612a19c03b07e14ece07793b307e150c606594029063237c418542f8cf61a6aa16c13d02d950ae064940284fb1e1413e8198882b018c3198414a85302c4056802e87e30f641f85427803a17dc0e554258bfe00940f8542387861bac0858316a84316dc3cd85cea5fb051497e541f853e0a8454444c387ce130aa0ec3c501521a8aa0dc13102c150660a380a50331505e3c9852d0b025014a0ac19f115a05843f6c84d0fd9504e09b8721093215622e9c5b70ba50fe602183f8a823170c2df854aa81f4b348a284dd25e1503633b86750c19502e1e1810b062550262db8793275a1bfca03c8a511bb237c46e54058b6e067c2c085ce9b63367c6d484991b61500e1ec803b01da4ecc1f844c38d7e130aa00c13b02d9130e06f84c2a7ff0f9432d860c86d70f041b553fd8c9e01d42f7821f116e205e4208816a7f7035426253f9a7da4fc29fbd3f709a2132c8cf53f7a372135c8ce53f59e123c042658f04a7e71dac3a953f180ae07ca9f7c5c10b8612fa9f6c6310c5a1e129f5c22306d10b160d682c4a7d30f9c06a84c2a7cf1ca41b553818f3e4e029f2c7a307a14f8e1f384c2a7c3042c18c53df874216c49ed436d87820db29eec3c10e520db29edc13d02e54f2e32d8083046d42463c48740850b0f1414243cf877e0f3a0e7c1af0c3e073a044c0750c9e02249e593d2a113424484482432165424612b823f2121480e12a9202a7b3184c32153d785024f56341867f0c1914ce283853287db0f641f653d3835601d411053bf849a4efa1eac7af07a94f460d7820d062e07d29e7c43108b611129e6ccab1b1a0a5c54d53cba6621f2a9e4c7710ece1c429e3c10d0a3d4f161e086b10d6a0dba9e1c03707e54f060d5807904410fce30b83f2a77f185c32783d9035601d401b822110220fca42bc89f10ad4ef6310804903994eee30f86d0a7734d0407647e3913e1f8a9dbc751276b13cc36953b390b21f9642087e4a76317ec2fe8734a62318cc98853af81ce05829d6c52d0b9d4eae1df87af07a14ea63d18752a74f1ebc1e953a5815203129d1c3a727431e8c1e9539f8f1e0f2a9cec5b70f2e11f42e8539b87b2185c1f7539990421f72391c7230f3a1e129cbc3e30b8a170c20a53958f5e17829c9c079043d20864728820a72306bc02281cca71f0a541558a3ca71b037c26342ff87760bfa166c02f262a0b3418b481991f220620afc5b70ba2057c45187e991da1fa2391c7250e4618329c5c6530d0d072e0d781ca83e306c40f8531183624c429c4c3bf07a911be2e280b508dd4e1e39584b30ad54e1642488a9915622a29c1c721026e0d52398c3c10e624e0633a8784a6ff16fc2d185dca6fb17041e087330f094dee35f80df05a94de6357860d0dce1b529b3c5ef26ce19a29bbc615037d4dd6314804f08094dce33d869e8f871f0c93c5371853619029b7c7290f0923269ab87fe8f7b1ef44648664a6db1ed4427536b840e08f40de53698bee17c42085367918a23944575365842e099a9b1c20723054d860d3803504be07029afc68f26bb193433247e18c9e093433247bf90aa1efc3f080eaa6b70fbc334935990a64d5e46b88c8a6a31a4432047c38c1e187c30e918324aa0f6401e935110061f0c42b83eea6a3187c8c1861d24aa00f4307935726a920469a88810a6af187c8c1825324f54d5610381bca6a71bd408b831690cb21949a8c8e5109d4d3e42987bd11924d363488664a697219447287faa69304640cc53478d7a1ccc16b53458dea045c28f534381de4d06400933f919e1f8299ec0912677219447287caa66b055c04946a38cf60a12335c7270ad517862df85e08ccf19ac2f286668d3b1a743b586a2a667193433440d18bce1902067c0d1019e0662403c627266a190c999880688df1a142375339878a0a0a99bc5c50d0a11ca981c1b526054ca600480032651203e2e2846e8f8f1f1c4074861913e2182990d3211021216e47288648f6b1ed442d5335800e000431381dca667239445c533191ca2042997c85d10cd4cb60868198910b1efc44248bb80120004201c62508051ee63dc88ba90bb1ee442e532b8c424c62994c64d08394c9e43488d711054c964368814a64719a4432932191ca2312404c8e7101109fe1e2827e90db1f0c436531f9012239c409531d91ca201a98dc3e107f14c660d781cea62f229c3ecc8d30fb104560888115005d4c56089810f005d04260848107005d0f4e1df83d2a6271c9c09f856aa623018c0f9530f8b821214211846ea61b0e641e9530b906e23e4474530981a60b5236cc76f0ed6089414146d38db217d4369530784a6094411e9090a60b470c12c907aa40709641209202a5031a543499280a607034c35a82d4a603061c0b952ff831205ca0dec1a703794bf63b7876704520db24bdc76f0ece04f41b54915924226cc48a829b12e1248697e897b052e248297ec299055e243297dc05b00be066297cc4cd09ae44fa97bc1a50795) (ReplayFast.packedGroup 6 0xdb2a66c03f273e00baa65d3eb0b9d514e3939452a99321040998719030a142c2ac54c7821604aaa62c5012635530e05280c4a98317cc30186d4a96b08a4a5a54bfa152096495354bd9126228aa5dc7eb109152e6a3c83f0a96f1dcca3254b5859200baa47c131291d52ce09c813b005d523e1c1948ea963019401754af827e05caa56c7690ee21d4aa55c7d5119952a63cf869aa94f1e843948752a94b1bb43c254a38ce6114a35cc6b90f0952863d683d2a93f01140e7549d8c86526e3dc87fca927212445485d290db04f4a4947f590da1fd2a4cc7270b221d4aa37c38328dd525e2c1878d0ba152561e982230ece1dac1b6818928c9524e111946529231dcc1b6548f8e360d5aa46c61d26354cb62e1932ca7af1eac9eb548b919e2112987c0f701e600ba25ad30f084602cc0578569096a00baa44c8751169521e09f9452a90b12b49e354838f72231aa1ec7a10b4a50f2a40c4910d3951fe13f82850cfe08daa3ec61b28f700f41f581bf28f3201442c5373891a4dcaa3bd315063151d60518454a8e71eb4a3054718e6615ba097c12f02c1518ea318522a8df1c6c2c1878d28db228c4678740a8d7042c18b5469891a1a72396c7af28c10b3e3968141059e0dbaa33c09b018151961119338a8c74dec1b75461867e4e223f6c7ed11e904de09b872106ad483e847825f241d517e07f8198a8bb0b24189545b8472099aa2cc05703e1515e2d285dea8ab04fc2b65453884615b2a28c25f26c2513e4648668a89b03e40b7544b81560312a24c1292711511e3ac8356a88b02a499c544380820732a20c0a9283150fe9c285d0a87b123c2ef543ba73e01baa0fc1330e3212642ac54198cf64ce2a09c685267150262a285dca7fb221442a53f981361f129f5c8cf11450f561df83d4a7c300649f153d78b4e177a9e8c8570fe9205e40b87f6a79f03d409553ad916222829cfc05300aa06629c9c041038d4e3e3c685830b9d4e0633d8280a6ef20fc456536b81be1afc16b535b802a008407e427d878a09f299ac1ab27f94bde1f293ce92034f440f842cd87860b3247fc3d926b50a0e0d8828291fb14b4a0448fb87864f8247cc3c527ad23de0d893f882bf067c0af4089849a0222476c793275923ae019933491cf0a74a0f48e58b82506246fc5b928251c96392938091af0f149f548d5855a4e3a469c3b7273d0fce1ec83f2915719449c9440387b6100a44fc1a726ed225630a936a858706b416142218356088210fc1ab043d10861ee84208ba316dc2e8440187b61002202c3db08090c061dd830083bf06a40ef41db8352076a0eec1a903b910761ee841c86070eec18142fd87760bf217dc3bb05f50d4e1dc835284eb0ef413a41bf834e06fa0ddc1a7037507060d381c0858f06b4163484d876e4bda1e5c3b707950fbe1ec83ee87d70f641f544a787be129a203c3db080d128e1ef84a289570f7c25544a587be12922abc5b90aad114e2de84528fdf21343f7484b909a212a41fc84d107d20d64268834905721344154185915606123f5c8ab0fd521d64558874908322ac44a47db91561f6a009c8410025207e420881e900b210440247d590821f523e0c89f0f8121fe44f887e8fa7227c3e9405191a60142468c8d311a121ce46988728d5b237c356488791be221a414c8df1051233e47688ea912723b4449483991da20e2413c8ed104d22c647c88b08f8b23e43e2489191f22242438c8f910e120de47c8836905b23e4416489b919e226a447c8cf111d21f646b887c90d3235c434481d91ae20723e7c8d70f9d2236473888c90f7239c43d481b91ce206a3fcc8e50ff11ece47287b291032394440476592021d9245bc8fb0ec922d647f8764916723f43b248b191ee1d92356c8d50d5917be45985ee915f22c42f747f9915e17ba3fbc8b70bdd1fd645a85ee830b1fdc0c247f38fea06123f7c7f903091f263f981848f8b1fbc0c240518f920142009c7c500251f063e080128f771eec00947b78f6e004a3d9c7b3002550e60cf85b70ba2228c47688eb0e361d02a1bc43108b211121a8c3b906a10d561dc835486af0ee41ab45598b721562288c5bb0a21115e2de845688ab16f422a441b87ba106a20fc3dd083d10661ee841889530f7c25445cf8b6e173a2e5c5b70b9517362db85cca5f3136c97c5421834a50821fcc3e107f119ae2e0866aa7cb0efc9f253f38ee64fca9f8c1b127e14f1e2e193c6a7ff06cc9ff53e787824f9a9fdc3e727f54e760d1939ca78319449e0538d8d7e4e329b0c61926c14da602c9368a68f06d49a3538387724e0a9bac3db26e94e1e2e093868d470f1435153138b3a4c4a140c3c505010a1e1e28286839b06bc0e641c7835e071a0e4c1af039111ce2e28472846306cc1184235836608d2119c1b30465159e2e0856688630f942185309836a4c22236c5c508d911ae2e2846a88e31714238431587860c5218cc3c306310c6e1e1831a897f0f9c25f436f87820dba1b4c3c106d10d9e1e0836683e706c40f941ef836207ba0fac1b103e908de0d9823685a306d416842d5836a0b52263c3e7098d13061f384c083db06c40f6441387c6104a291c5c30a4514862e185208a3f170c28f431387860c4a18bc3c3062d1b6605686d8a61b0f0498642d9836a0b62169c1b505a50b5e0da82d6847306cc11c441187c61042206c3e30819)) (q (ReplayFast.packedGroup 6 0x585616e95f11d45584e03a80772c233d0caf68fbeac1f2c3c0de4f3f847608f4aec8f3e902f194440b93c0ac1b4cc4110560b943a2f6414b8bf0ac1357c47bd55d987820f0c1e282332bb208c2b03c20f2b355816b0286150c263baab02cfd10c363c32b01cb5d052e2d92b00c3c10786034c16c55ff8ab612faafec4f90e2157ee30186d0abf31acc06a84ef27c557de108959aabeb094c0de55f380ae07d2af8c3c107860f1416982d10bfa00840fa55ef80ea0232af6c3c1078a57ae32d8083047157a63fe87b926a15386a708642abcf193c3fc55e5841a4e42af1c7b30ff606faaf0c1f50bfa0b6242fc88510bd527630a949d113d577e2de80a303091ede42e87b6ab97032417295caabbb1ddc0c584eb09f615aaaedc3c3078a18cc03181f4abb317ec00f81f49e3f01dc78f55d5a9720702200c6250801567e34786649e6f01642094f3580f2194420f4f2f80ee024278fc8030fa6024278dc0491db7188498d4e9d80924c6a5c2cf2f1d3a3c6c76d8b851e6a567c1098f1e9e6b3cdc3c0876f078a0efcaea8f350d361a44aebccf9052e31b2aeacf37170a1e043b78f350d361a440368a5eaba718449a6559f87820f0c16f959e99db0ddc67655d180ea0242797cb851e5e0d143b7877d2b9d3cbe78d8edb1e6e2e143c0876f0426049478f8f350d363cbc34886fd1be5573e0928710ab6b1cdc36b55a18696193c9e94f258f9e1ffa78dd5a31e36568479255ad808e56d2792cb8503ee3cd430a95ad1e4a573601e95c9913e2c3e401885707dd2c065818b0106f22c3a160c2c10ff156b6ad784c92b5a3cd2ae1c7fd0f721ffc9ab861504a61a44ae455adab862e140fb81231d3a56b401c95cb81da4d0444f55c98cca179c31f55c78072569aae2c62527b1570e5c281b70429570628993e8ab7f1aac06684a6ab7b1dbc3be8710ab771874adcc4f707f156de01f84f9291956d630e94c4ab4f4ee40df4b8587820f0cacf95a51db62e14ad0c2e505ba3a740918f1e970b0f0cad083bf19ae2e141e295a6ab6700640e655b18a0256ae023931aab4f0a4462f55a1ab4a3b6cad395ab1e5e048c74e95b12b42185479a55b18992136c79295af8c3a0fe2ad0d5a702463a74ad695a51db600e4ad080ed267e20040df95a51db6081c79a55ad87820f0c06380c905a23c6aad5c1292b4f3c7cad28edb040a569aad4c6b327f5569e5c495a1ab420f041e283bf1aae320c1488b9cab4b010430f81ccab470f041e1959cab430f041e182b92b3f3c6cacec6b505a5566e1e183c52b33015c0f655978712234aacac3b90e3622c2ac9c18902d95646ac88cef06f23392ac8c37f0712355aac7c379020a1b8c15c831f05fe234cac6c82d1085562eac5958d1b8e11ec54b558d88fa11dc547558b9532372423c8deca8f300f41f59479037912ee2fe8411097556260d981b1050112ee25d8522ab0f1e9434d46b98d7a1ae2ac2c6e105720c8c17e55838e361d0a973c02f28524b9aac0c6c50d9a4f52abfd339050a089c0f2860caafb04342ee87690a4155ee24987ab0bc155e605194a2aaef1da43bc869aaaeb15d438c878d033e525c1ca946caa3b068c04d951d0ba555ce0a487330ad554363c6950caae30294053802eaadf1e9c2ee4139827604e4a58c0692961515e3d09456aadb04c4ab5c71b06a955a61cf93dcaacf1e342ba85d0aacb1e9c2cf85dcaac70e8c1e955618dc60414180555f850a51fc3b5930caabb160c0b1555b906220eaaacc839116d372e6e58df2aaaf11dc59c555584b2094c83f555384b2094c8375551a14a09448c450d1a3920944868554f833e160447e506782b2056c8334aed95da31542bb8af295db15d42c18aeca60b4c142958de90aea37da982cb330b06378a865d30504a60944865554d87721c6c33788b0aa97045c29155498dbe1c0aaa3c13902d9551606e80d90331550e1e0813d0331550609e836caa7f151498d553d8ece1a7a6e5c4771b9554ee34280b508e154e654d95391be553ee08294faaa7311f46f7553790722112a6ad4d507dd54d654d84791b9554ce09e93e6aa630c7c538552f8d6a1b52a96c1330af64ebaa95c431088554a608286e3030a20cc17f5527816207a414240fb81ea03ec0175525895a147aa8fd51f02860b42a7fc68529fd548e0c7831aaa3f4deca8f82d2aa43196411b551f8d7a15aaa8ec45310e721cc453551b873a4f6aa8cc2b92705545e15c8354aa170414a85551581a60b42a89c1170a4154460868520aa1f0ab41538b74aa1b51b42e7537f8a8a4dfaa85c5bb07721b8c15c82ff2a1320d43b25507813602646585505a8520a12a81c3e707ca15a2a80c0f902e953fe05a8284a9fb16b40c3944ca9f71b8c17f54f988de4f2ca0954f791421742a7ac42b028e15b29e7c06700d604249e7802ea9df108ca7748778fde21daa79c143033153c63d785dea9df1d9c3b5856d29db0624407433386664e24a75c7690ed65372a74c83711d21d02a73c7ed02c550262c79408a9cb167ca0454e39146233c3a254398b0650e2973c22526714b96973869125c9197e32f8744a9c31ee445754df8672536e0f0828104fe1de4a6d54dd83c20a14a6dc18f063153663198063082552561cb9494a9af088ca09c0b5282504be3ea885881cb039409754d58c86534e3dc8850a9a311d434e54cf8456) (ReplayFast.packedGroup 6 0x17ec0f84e938c223fcca4d81bc9d130ea41364e7d80ee0232739c35905ad39b603b864d0839398e327824d27a5397e18281f29cb74ee49b04e578dea552a693c03d0381335603b864d26461072587c0cd05c20b1c69381c085870774159881d1015086672d821905ba048c72f42198c3600f40dd821909de39f435580cd0586397c17b81fb1cad0b0e10c8b0f200a398a10ccb0f1cc6392c744861b007a06ec66a9483058639f4359821909ae3a0c09395c11cbe39b417b81fb0c52013c0df81df10121ff2161c4d1019a0b0a66ace890eee062c20b856d2b5239f42688cd49c970f041df816b26512c3e30d803d1d262c3c0e044218ab64fea10ece512b4608747398e4b08423cec17082e51d51108630d803d09923a8c7ae82ed0841392e739821d1ca2568c7b7861b007a392a79dc61b007a13242104e4b899206ec72d8e4b1cbe03241728f3a9edf3944739861b007a0874ad18e5b1c9603241728f1326823dba805c3cb1ed61c0a802c61b007a1324a5c8f6f87820f0c1df81c1037e08ec0fb83ad0d920d1a789c4c901d939ce10e8e512b463d8c75782e5007239cc80586191fad39ce7b18eaf01920b9401c84c92771087610e8e669caf06fc1628d2790421fea673cf4304e206ea10ed0311ca2568c0dd8191007a186c72d8e4b05ca032410e8e5719ce397c17b81fb037e1fec98e8821058a17a435286ab03be39f4025804f1cda04ac1e083c50a26104c9f185fb004e08e2673cce709ba136c7448e830ea23dba673d5a31cb60b9430d803d084306eca5c8f12843b0324172821d058706ec1e083c3078a336c6738d2718cd087606482e50c3600f426a84dd09b639f47448e830d66087472f82bf8e1e4eda10ec1bb05ee07ec0df87fb263a208442d82c5058617ac2f481db03be0874025804f1cda144c20784bf088e15342ad84211ce5086630d803d200a08f410c81bb07820f1460a8be3057e349e10e861b007a0f640d481d303aa578a10cc3c107860f146938c7704323022829c0cd20a54ca63a883aea0a71aac2545031a062398a826d5df116940c672895a30316396c0b682e11d2609b4810c3c1077e2fbc5f8837715c93a4e12e8e92a0173c4c0dd5005847657527eec64f0cd13e061bc8bf09edf1c3c3694f6b9096238a66ac54f1a212bfe1e083c3077e335466b837715fd3d9e3e388589eb34c740ee4f558c9e19927a8c3f11e8f4d643324f3f87e24ff42534f3b83f6569a789c1f9037d3b7e13882b09d4b13541f84b8584be06f20ddcb852be206ea44ac0770a9e107a0ddcf55201606ec76f8f510c2a3cec7528f6307de216440281bd112a094c7a34ea59e7606ec8058f131dbe3d4430a8ea5086606f47c08f6b0ffe1a4432687bc9e7706ec76f80351cb53c4e5c28f13047657640dd8f3b1e2608f476f4f1383762e147898f3f1dbe3d6401c81bb170a0f0c1e28f811daa015cb0085fd03e93d667a88f671dbe18540de87fd0f723d627b3c1bb170a576c7b34f55970a0f0c1e285fb2be53d1e0dd8b8507820f0c1e28f811eaa08e402b80272bc13cfe0dd8edf170a402c7a395ed04a63cfc7b7864f1e753dbe7a881bb170a576cb108f669e7757c479d4f4783762e14aed8f471ecf57c47b348c9919219927a3c1bb1ea22e1479f8f472c421934af88f6a9e8f094c76f4f3f970a06ec789d5f11edd06ee75281bb1dbe3d4430a8b852bb63cfc80581bd200a1ffc9ab8f130c9e19347a395ed1fb9402e7a882071dbd40167a886251e7e3a940dd8edf0c2a57a40de4ff38c4a1a3c3204f7b812215f49994f3f9d262e14aed8ff31d4a3cfc0dd8edf1ea218543c081950ede1a6c10381bd10061ff43e987b91eb24084219843908e6402c8268077011a024405c81571daa04942ee84949eb318947f74f3f83763b7c7a88615170a3cfc7ac959b03ee06f43ff93571ef53fbe34a86409eb33cfc0dd8edf1ea218549aa8edf1ea218545874f3f83763b7c7a88615170a3d64acd95f703ee3cfc16e95c89eb32e14b0b8ede837706ec752cedf04a63d620ddcea5170a3d4476f86152b3607dc7f781ba9d4b3b7c01e82dd1dbe2e143b783c30efa0f1402b95f703ea3e2475285f10bfa56dc28087110da93fbe76f80351ea21ffc9ab93291d253dee76f8f510c2a3f5c9a6864f0c9a58427a8cf5120a6401476f8619265e2e14acd81f703761ffc9ab86690e6e0f0c1e2805703ea188c0d395db1fde0f6c3fd87f90bfa17c4afb876f0efa57c47bd86ab20621b4436b84e30e214cbe5c295f71f323b7c16e96089ea32e1476f823b047a57647a850058c9e19347a895ed20093b7e5c2960707860f1402b81f51dbe39440198e99006e3bac2f895b0a6533c4c327864d290522ee2249329265e22eab0ec28d0546326276fcb852c0e3b7aa41ce572bda39ca789c611170a1a44332823b04860964aec8e569deb1a4412c86649de318943204edf8f021dbc1e283bf1e1a394478986111de23b7c327824d04ce1a6c3488be71856199414b961f11953bc678686912c3a07dc7868b852bb63bc4aec823b2bda3bd432686110c4a520ab11c7b90c81588630886250d1e520e32094830cc9587e3e995eeac3b566c5c2561585360abc6484f59970a08ecaec823d1ea93a96af896151d4a0b947ac561585d65852b0dc0cb01d9586658781beac2f08ec11e95d91e85))) (q (q (ReplayFast.packedGroup 6 0x3dfe02093189ea70934097d5d1025e0fca788c8dd11653b4e35584a69d23153c59a44e5849a5742260c4e52bc10ffe43283f280f33e6c81984c120960ffc804854f2b723f5426890571f6a414c7bf8e911da64c0c7a980791e213ed63268883110a21a442a841f00060fca7a9ce911da650d40c9877b04bb083c9e940799d223b4cadc8fd50982412c7cd903309a20ffc804854f20ae185c326803d07e6213c429885b11024d5c20f905300f23dfc7a986b501a60b5c1ac8fb50e7a09743344e91ab723f54260904b1f3640cc26883ff2012415c326803b07e6213c42d88951d213e6e260904b20ae56e47ea85c30b820f9c9c68f7f2c3e3b4c01d84dd01920fcc42c87e51f3603aa260c4c1267a40cc2798ff120814cf627384c09753188c5a8c059272d130682b83ff201256e47ea864d16a216fc2e08e9100ee00dcb1485b3029a13045d48ed32bc205ac8198fb50932098499e841e898316fc2e096290b660534adc8fd51d2200dc1ff900900ee415c2e183f310b21f943ea809104c23ed40b58ed3260a03ac81980c7098158a674887510e6e56e47ea803707fe402403b90570c2e19345a88fb504c2578c3349033118a232c42d8857083e12641f956278c9a153c20c55b9ab7240ccb12c4eb2bc556e630e8ff12b724102a08c70f28213fc65a885071fe258862e185c52bb113b627695e0973f012498c43ff973e40cc1ff8ed32c3f13bcaf053ef8c06131a1ffd0571d2200ccb008f5300ea170c2e083e5173e40cc9c68f7f019209341ff8fd5086e412c0ab80910fa24cfc07584c92bc50ffe2e185c1173e40cc2e283ff0862009c711c6b3098d0ffe30b83d92c023d4c3278e91006601d42e185c107ca2e7c819938d1efe03240d58b510bf6180c9f784c7099200849e193bf272e213c42c8ff10f661f941ff80ed057a1fe25cfcb9f1d212d262df85c11692388c2bb8e26ac2f185c47f55cfa86a187c022876d0ef617042e280fd004e10c430186d5068a573ab04d6092c2305ac3a885bf0b8213fc2d95609ac02581e134949eac0317042e28dcb8106196c2184b9f9b963b4c5a88125173d57de3a885b2a03f1ad416b4dcba0ae372c80f93052b763f52a69c69929a54c1601980cb07be13543df93c2a03f2e7c5a84dcb96a216fc2e0814d02ae05548258fb50ea216cc2798b9f973e4102050cdcb1bdd027e04f80a10f652e7e2838b9e9a2f170c2e095de973f3fc42e185c10b8a103420785fb003e10c25a8cb512c023f54748901f0992415cb03843520122f041ec93c310b21f5401b85bf0b8a57dc9824b51a03e2e7c2df85c3209658247698b511a2e2d347cdc1571d21345e80f818d28992d4680f818d289a407c5cf96091da6412c5a88f9b03261dec68b82e905d60b7c7da8f111efe1b3436294430082073c107839f06320b4ab04d04b0b86170407c96091c932ccc2bb8dda9a2f170c2e08d170aee2c225a8ce490b8617045a856099f3616fc2e18d1909f21db42df85c30ef61c44719832d2712369a80fc77f0eda16fc2e185c12c12584482596171c56587caf090330a9e13448048fd50866407ab0fced309ba56bc7ea56178b86412c2b985c10b022d2c0c6816f2bc203dc81984d1291a3f52b08d6011faa58245d48ed32bc240cc26681252081581e3bf876d203d58063bf876d0872407e80f86992c02581ab04c5c31b9d4c1612c8e7c96a338bc2bb8b509c93170c2e085750b062d2a5cfcbc1173d22364468850979b12443504bc18efe1db434d4ba989aa578c8194b9f8b862ea46ef8e490eda5824b08833f07a60e5cab18371074a2e7c1568e492c12584419f876d07a60e5cab18371074a2e7c14a8343066a1e5c11d81970b7e170c2e09617018a3a44094812320823b4c9828033209610d421c85b320ae40247ea84c907e604bc73e4b9f8f2e170c2e28bc1173e2b6c5e684772871584672485c32c22587c1558bb4ac3f170c6c25611ac121e5c3bf81970b8616d42e085c5068a0ce4036961f05360abc64a8d931b4a36ac67a8d2f050a519433786e103a258446ad561f8b86585c14c8a84ac2f1dfc0cb85c30b6a17042e28aa114b22ad45218a69157619bc14294650dc2074453d9611ab0a1c84a8456098b7e170cb048da705560abc5e5806d156d58262e285bf0b86381433785c11c561db42da833506860f4c1cb8d191a9a38cc1b88d790dc21e44aacc7212ab254625d4c5c31752313c748825920ad2ea62e1960905420a941478ba9067e2ed25d4c77f032e170c5d48c95050a083482b82531e2158262e18c34984b0ab415382af16da0cfc61256078b7e170c6ee56018b861714b0085c31bbd580623b8dc2abef02e424a55f3834a1e6c38c85750712565ca458740abe3132426695e11d0157a606a84c6abc3170c2e095e0abc71acc9f755e181aa1302aefc3e72719576e73884151ca9576602c840e8e8b1e343a245a98f4216a42ee4b458aea2d127a8c64d0c2e3d429ebc48d27ad57261a19388ab8306c40d78214aaaf16dc2bf88ed2a97501c38154d3aaae2cbaa41c4eb07f14ff63d28710a6df1e7c9b753d386720c629dcd4d30c814d06309932f8dfa080c3215323809e0772818c83906a940162f584a88fe74cfc3e8405180a21fca7f9c7e501d53dbe46587e301d53d763bc86989e77129c00684049d531c9c2b34ea3846a) (ReplayFast.packedGroup 6 0xff403c861103561b742f685e90d4a3a74a1a81f70e723f2431e88b90c851ce62f48611006e535236ec2c307fa01e432781ab0c2250d40fb86dd1d3a1ce4327824d0f77184439dc037269e0fba36ec1f70c9e06ac30896010f061dfc0cb81930ef617042e285fd0c061acc35a8431003e4e5c39c873b0c4e189436e473b87b2193c0d58611115e1ee49ec47399f924cf41ef94e08dbb3ca499c89008bdf00dc1ec864f049a06ac2f787f926ce1f3c42795d10b0a4f0a161c3fd0df21eec27c82c30da518de327824d00ea00dc30885bf0b6a17042e288ff0c6e0fbc39d87390dba213c42c885326621f549ab8e63043e5744af7959f0cca0ee42be858301321a2c705948929451eeeb0080790f763d347e5824d006e193c37c861111fe18dc39b86a527751eee03c86fd2c0250d43dd82131e811eeea4f823b0c3e01e437c86110356193c3dd8e9d0daa1b4426487370cd22314465885707d63f2499e83df0c791eee0cb96010efe4ce43c181930ef617042e285fd0d4a180c35a8431003e24049cb87bb006e18da3ddc6111f7a4cf479383db04e24cd231bc64f035618441ec83ef109e214c3fc93570c6e19921fec621008a5312000c00900f23b6478b80450002183c30994c51fb50b0ea4f87750eda1d4c1d495ce800301e43dd80072c023d5c0048f1707fa000401b8fdb086640949de81f7041e3ce412080bd0d2a09c416143fd80f2001c76c80091e2e1dfc3b683fd07de3f6c219869908664094b0093bd03ee231c46087d30c423d5c02285bf0b8a4c6411d95ef0172562a463c7bb1fdd0ff642887b910b21f5476c8f17008a1eecb008f570b8217141fe88c70c861be430f949f0daa08ec30195d10862053401380fc87fb21443dc8ed91e2e1eec1fe8643118f07dca1a43fda86a13e482386fd07f922ee0fb81cc8f77170c2e286270c4a412a31ec64f26621fe473186ab069240247b244a18aee38f224ec25f048e3d5a004c07900961ffc9ab82510c2a001cb0080091d42127476c4009ac0206dc133877f0eda1a6c03c804b0ffe4d5c40188570fa6094401a8615001218f48288f572bde02f48128433024a128482384d707e118f62df85c10d224d343338c5718a6193c2ba8f4e89433f6c7a2849d8c9e4d32004c77f0eda1a6c03c8ef509fe10dc025880310ae00d430a843507de00247e4400780f22e7c46380070c2a00d4128804b10061f4c42b849d201e01dc04680bd204a10e41f78fda893b01e430a803504a2012c560864d00ee13fcb15449b90b22014025c0350c2a09449aa4007973e231c003804a8013065c7e380c50d2a1282003c03700f21dfc3b6869b001213d40038f171e363f6a003cef5006e01e43bf876d0d36002427a849b2b6e001a24dcf011e363f22004c03700623bd424e80091ff63f24b1084391fca22ec8094009832e001c27e863d087203143dd9016800f184401b80090006001c2e18fc3267a19343488259269a231442d87f9083e127c24d84ff1c3118f630880010b7e170c27e89df1df2193434882592c424d3477986250c79277e0188eda8c7b141c31e8e308f771a3c250c0bd0b861704558449d9e2e3f6c27e8eda80971dfc3b6869b173e231c0258ef500f21db43bd90371e2e13fcb0894351f720f4c24e8695204a10e47ed81250426411c7ce8711099a0f2437e8da0893b170c2e08db107920ff61098f9c8097231c5cf80790efe1db434d84ff1dea3e441fe869100950ff632686110b7e171412c934d11961f4c73e80b9017a1254809404b8b86170402582592c2209b46228c4f0932314a025c64d00ee0f7430885bf0b86170412c934d2c5e2314465935710b61f4c736841f1cfa024405e814d0b661cdc24e83f113be386424f84a107fa4d9c3dd8623267a012c9cb84391fc5127630885c30932127424d89e90f764d9c02586230c4e18949cb8f292c63083ca1a4f919dea1db42e185c11ff63be43489611286a0f4c7d38db10792084c7c8562f8c9a01dcb14c5bf0b82216442987d52c513d1e1ef86911e8e4f0ab16d6211de558ae2df85c110061ffc3e99629a6ae0244334814d0e6e16ca560c4ff1dea3fec4018857007e2b04a468fc295830f7c9e184cd024a3ffa558cab11582126455c55e98c2a06f277ac4e92bc13aee31386251dba105477948c7973e3aecaf488c71d6600dc03c861307de214c9ab8ed90c9a3bd2463c4392c5118f646288c70f6a1ee4202852b0c7958a603c877f0eda171475f84491db21a643478dc8abd3588475b4e9f8b86171431386251d3e105475b55b9967615dc6f7487790ee114a79dc5eb0bce3cea1fec4a107fa1eca99ec5c30b8a189c3128f27082a3ef282bc5c30b8a3cc420a8fe8a0973ce420a8ff69d3b170c2e095e8973f01e45cf8e9d2066110a820c1291f1940ce30e95aa9d3b578c7668ebb1d8640cc76c844304be187474e8e9aa0673b64308864d112a216c462934c973f40cc7668ebb173e3b627bdc54f20a52e7e03b84c900f2170c2e086110c9a2e7c76184eb0d663acc263803707e20064427885910a6216c3ea9357083e3dec11d825f039e3a6a5cfc64d07ba132403c889510b6213c46293c31d661874820823b04be2e7c74d50418c9a574a819c5010885402635a8ff181a60b5a7bdc0771ef53f5610994429a4f186c6934f9b8c3e3dfa739c6b51ce5)) (q (ReplayFast.packedGroup 6 0x2f0424a4051ac4206b2004d62100a23e8c79489e91de6002447f40519562588479489e91de6015c02885fd0f06065c01c82c705ca0bac31c89df060a084416982f986b20a0a163c4150c45002602885fd0c2a002416382ed0072096c0aa81c110061f8c07442c78b86170406380cb098e2e7a0d6cf2900a217c40a8c20f288501465a88f29198e2d447948051189e2ac2028c8ff16a205447de80510c72336c4ef82090c2a345c5cf8009006a06fc40187e3012e56ec82b415180a218e466d89df04121854ae640978196133c076405196a23ca402b8e290efe065c0c985b50ef606b415b8ac113be0c5c0f981f503ee083c77993390c2a0b74b008fdf07ba2ac40648039037e1fec40188210fc61f4c45d8b9f0d560b1416382f911fe094403b87b3012202340988151012e0142560cb511e52231c5608cc793d23bca560cdb101923ca430a82e50072081c0df87fb100620843f18e390d562e7c45dcf132bc5188e30a82070cc6526c0df44158c462d4456086270c4a10543118f29189e27a445d4c4f85ca0bac31c8cc713bd27a610795a49047008416a46398b8617146274415882a4cf431286271046415c4f484f7282117a610693bc882b18943138e19082a132426a95e3173d105670c86250c4e178c2e185c50bd21054a158f1d1a2e50c45cf45e99c3200ec2f189e90c4a189c41190570e1e0fc442c8805109e20842f486231e5238e4a158f690d6a0b5468480210c7207cc0df820d117538e617a83051ed203241624e298b86171472284151c81386631286271046415c4f48127000d336eb108f29198f084402b8e5e9047331c31286270bc6170c2e08823173e587caf184eb0d663a7c99e84c7018e500a411ccdb198e27a431286270bd2188cb108f29118e084402b8e5f05ea4ef47b488bb019a0b1441187e319be36c6091800699bf00e40764cdb998e178c99e8cdb19be13fca188e9e99bf336c24b852513d2048c2814cdb998e33fa330c85326ae1982663c4c90c4a189caf18b9f099e2ac24f4c6250c4e27a45584c4f9ed2105478e49e9832627a45d4c0e302552e7e2e185c51e5a10547f24ac18c4e1894558c00111fd27a64f48d170c4a58847f281251d3e2e7c56080cb0bc603b499f88552b762ac25cfc4c909aa56bc99e4ac1958200e445d4ac18c4e1894250803311fd27a631386250c46064c3bd8317024a3a7c5d48f2913d200e445d820f27e127a609289e895630fc499e49e99d3e064c3bd83170c4a189c31196211e523da49f881f7041e22ecae584c92bc656bc7f284d52679277e2e185c51f1e105479048ff8b861714aed48c784224fc245dc5c30b8a3aea457c1930ef64c0c09183188e731ce416e82e71ec11ce67c382e11eb51b766fd857f1c1d19a610380788cc718541038fee8c7b00f41f745ed8c2a00f41f78859100a081cafa44a18942000472785ed042650d22f6c1930ef63984b1883190bda395231bce592c0239da2f6cef51d02170c2e084ff2c224c0c7328e5d05b60bdc66f8cdd0932336a276c1ab0c22579a250c00100f21dd43b6818d000e128439b8753286a527c13181f7047655a472c8e972012193c30886911cba198c462931d04263984276820f1ca913b6313827105ee076a250c0070002128427680790efe065c3b685bf0b823a3474b873d1cca187ca4f82632bca4ce472c869b1caa09c43488cc70aea332a276c0790efe065c0c9876d0ef658c418c8e8d1d2e398472a873d1cca527c98182631cba4ce472c869b05ee09c43488c7c89830b541b744a1800e000403c877f0eda1a6c26084a11d1913062e084c11c71128626085bf1c7a12842b980f91c5113063488e96894312845ad42c3a01e153c81b40079c9e0006003807900020b0c2608ec909da13ccb008ea10c2210dc75980370c7913b603c80010586001cb008ea100123a6c2608ec90bda3b3427695af1d6513b630f864f049a3a7c30884ec8bdb193c12686110992138c27b8ec31e8e3aca260c0072c020b0c75080790002184426085ef1d8618dc21b8eb3006e13342f683f08c6f17bc76183df2c023a84327824d0c22132427d8eb32786214c9ab959f086a3afa2f7c4e72bc5130600482c31d36187c00080072c023a8403c8e9f0c22105c2e185c11d9a130476186b32bc6131c27580191d6600dc31b88bb29a9130600082c31d9a149400380790efe1db42df84970982140c21986991d7e1a3c2e48dec8983132c000800905863a6c30f80072c023a84327824d00f23a7c30884c108663acc276c0370bde23fc35295b4898301e43bf876d0b7e1a6439c8ebe8587000400480072c0201e43bf876d0b7e0b0c77086dd1e12130477784ed0cd23c149fa850108661a6477e87398d1e1724712466980f2580477086dd1e121304adb8eee8983193c12680750c220f6401b87391e0a130478084d127864efc427885910a60d2444087d526ae402404886691dc615f48294739806e193c12680750c2216fc2e084d711fe0fbc9df884f10b20d2444087d520120244771857d0b06414c70f84ef1e011b76b008ee10c9e093430884371dde00dc1f7885326ae10d4acf8efc858700040039609058518f61f785ed8c9e093403a80372c510b0e1fe80792c020b0c2f68f45006e18442e185c507de21443dc943503ee5354ae286271e92105478c45ed8586) (q (ReplayFast.packedGroup 6 0x3094a3d8b9e80a3126c47581ad0012184c01d83f110a21ee442a888f10b21f94427888101c601340c989e9198e014468b8bc90df20be40954bc9ab8a14cc5e44cc793d2032417280eb198e17bc6e140519dc6014472e4cc785ca3c042838ed2989f032c0648f7281e303c407580c7019227a447f8f731e021ad416a82eb060a3e4a3aec5590eba1f12480c335025523fe2e185c11c45131e46e8702893723fc02685c30b8224047e486b3098e126c4f48eee8937031c47586150072022424d490191fe01344f48eef011200240d68fcb0a0e1a9e2e18d008937081cad342c78d6a1b420dfc039268606fa0d6c1ad2b76126c6638eef0c2a1a9c4758039058e3f2406580892b4d23fe0008e6a8f0758041248e588e1f56ac00344e584be3a4a24dc04d13d206b4add82071ddd06b63098c4f035a126c2728209198e3ba472980010066055447580cb05d24eca272c04d13d2126c0d68c4f0d4e184c475803b01960fc442c87e5100a22bc7748e5305d2336a24dc6a7198e13940d68c4f0c2623ac01d80cb07e221643f28805115e126a353c125000d139610581ac893703ac2df85c1029a370c27995f6835b1394093800711d600ec30983f110b21f9462780cb0e1e06b424d81f701d6013447f93b707d21e0c3bf819703261dec2e085c5040e370c30f86a70392005400b8263267224042fd952a9b87394c0ab8f08835b313c2728127000e032c475870f093607dc026876d07a606b401d861307e221643f2820713d2394c77484ed19b5139602684e5040e126e3098dc3007a3864730800111d6126c1f84e199b8600f4309804d0e1e049c00388eb07e2216440281bf05ca012c17c8e5c9b87013409484e499b705540774cc793d20132627c613058e01347408001006623ac1f88859100a012c5cf4c2593d22f261038f00973f27a478048af85d606fa353c61f041a0732276c4ed1dc60bb47b044ed85ca0b8c77444e593d23b9a227c20f00dd0136227804d1e6223ac5e488af1e4e184c61284e50d4a500c27686f90daa187c76e82eb02523c82276cbc9115e3c9c30988eb0012500c2728c25173e0fc442887b90d4e3cb40268f310b861704ae284ed1c36127c71044ed83261dec3878f2106320c8469c44e591d622bc79386131792500c47588af1e4e2e7c30983f11792309442c87e50b7e1704075814d09ca13b42d98f3289db1cdc47588af1e4e2e7c30983f1109e214c9ab84e51e6613b43a88f2b1e463ce41c89332984b013479884e509e63cca276c00907b61054b008f1909da3ce2272c8eb115e3c9c5cf861307e221643ea84e497831cdc560c6f90da113962b88e5502ae13924dec54f200a2252272ce551e72110cb0084e51e3122be02695bb1e611bee3bf876d0b7e1714a698b368d4f01341638f30809b01347938ac1089f000472a404d801210543098b9f009a12840038edd034e113cb0f8f2c889f0f6c28384cd07e2213c3da88811e761fe435588af1e3901365cf8613001239041ed84150b7e170c2da85c511d60fc4427885910aa1ed444087e5111e2f047998bc90bde3cb428384a7094a26f46e18ddd080a1a9c38e809f009a03ac29986fb0266067c0c287c5116a228422785d09793170c2e080cb01923cb4aef8f1c97832e7c004861311d60fc442c87e5109e1ed420a85bf0b8617045e08ddb1bba10142bb800d801a03aa5e0cb9f0012184c47583f110b21f942e185c10a0e3cb41f3938d1e3a032472a815701d52e7e01d803d09423b72560c04311d6038c2df85c3031a17045608f331caa05bc0ab8b3116662cdc59a852b0aea56e43648b3c9583187427d931a93bf141c59942f98eda015c10883051cbe0d1c2fe82d307a60c143c1819705f1022617580892b764102044c2e505d60bb44ef80891e4e3e847c68f65042223fe35a88fe8113038c0c9812b0c3a010c044931a9563088cab4408980120b9417685c30b82171427584fb15621ad40448f231f663eac02b8211060a397c28382d50bf6009c2188fa7040e153c5e448ff8efe065c02b88fe81131ad4275861d00121dfc3b685c30112084419c834500da3cb416986d10a0e0e7c34d8a93184a377a558c0e30b8606347bc8f730a0e05bc5588e5c811313ec275800901120c1479685071e66038c2e1818d02de3954558c1571665022635a84fb008600e42e085c505aa0b4c013802106920d6455884310bf601bc72f80b91e663c6472a8f3902ae0222558c4fb09d600242e185c115623cb47998f2b0a0e153c6ed4ab18d6a0b4c1ac82d500421e0c0cb828293bf0b9417582ed0efe065c7cb8f311f623ddc10880570d6a23fe18281ed05a60d6499c48eb899223ac47f95e313be0bb41758ab11f923e3426781291f952ac626495e309b6137426a902b205e3eac15f8f9293bf1324af188ff007218544ef84db09aa40ac0948f93041258624efc4c92bc623fc01c861511d616fc2e18fc9099e3f2c0948f8d041206fc4ef95c31fb5277e37c854a91ff23fc26495e31e0227a479648ff91d6135477789e91e4d23ae30e84c907f122ee430880290431364269902a8c7317f45a8462381a603f2163c4e32bc506b6182834680a300f430a80010096136ca5c4009ac42014477980091fc606b405c88ff04a2012c40187d3000200cc4758e7d1fda10d47ef41adac4200247f185bf0b8a) (ReplayFast.packedGroup 6 0x1d4c99a8c5d06d21cf4182907d261205d4870815515e13d9e0fb860f0c3e42047b38435087246c48d28077006e08448af862722a646ac02783ef109e2164428931d0faa1ee471e937101193d9e30f81f70422457c30e90810be6183c2f891a5088600dc22d868726d209bc8d5804f1ece38f29a1c45f1cb14c4e989869118753d9e7b383eea643189c32053138c3e465a39dc73b2403187c8b8d17104ae09548405171a0e209648cb515388be4da2411c5f30be2480239dc7730ed6208c8b8861f16ce0804835915f0e761cdc3a9861d086a454c8aa803725ef1934b0b473b8d22183c62e873d22b6187421a915322aa193439d517990ae41028b8c823272645c2411c7730ed64bdc30f88230ea61b1c2d8931306961a4460dcbff15e20e1c999434b8be617c402b94591cbe09e41b4917922da0d2c60c863b1835208e30f85f50be617c43b5932126821a444119334a68317cc2f8876b00ae516472f827906d245e48b6933507a60d2c1558c10a643187c989cb730d2217cc2f8805728b2397c13c836922f245b41a58b6281df03bc0088090a5ef17c430f9161a32e41c4a2c826f04f245843278f1d2642574a8b8d19722a21a441008b7290470da418288231cbd436e1558c1e847f0aa4615415f847e45c497b87730ed64c4c34893410ea61b340af86c70c3e16c42d28c4518b62bc462b852d02aa46cc09390daa6834c4c34892f7267b1dac62e933517fe0e241ca8c2b261a2bc299acc5d18320de4999c3d318554c4e10991b6a5ef084c8c7423f847e45c6a5f825704aa430a11fc23f2626080430f9156847f17cc2f89171047e480613c81f1003e08d28b8c5f324024ccc1b4861d0c3e10fc8db917127961a4497b9164a6671dcc3bf876b060a23da1b4c77306d20dac13c807f04694c4e5b986910c3e46da900d18f008248020afc7730ed61d4c36686c70c3e15c42d885a50b3246dc8c7869104ae2bc46298c4518b62ffc62b81330f26039c0af52fb852a30ea97bc34b183148060e3918e847f480412b823f24194806953824324014b9e30994d4961f1aac5874e5b806a396a2a1c5432ac9205e1ee8816a2eb5624973513fa7aa55fa868c5bb2a51415e3b9953ca097194c97b42cd8c120b3210cd5a30431139601a84e49d4b00ec7525041806e0fba76cc7891db1409610395c2a01f186ca3c50058072572a7f7c4792a393f8eaaa90d08cbf1e2c32f4fdf833e55727e3c37f287123deacd88f69f67186c5cf41ad8aee06b25c2c035170922be01c88ae9f4f184ca194f9987824dba7c8c62726813d5e01b83f09e9b185c9994f498c224d7a125c24b2b4121b61ce886c9e8f15eca0f48ed8b6e23b231ec61b0c793c761268f1c9c9f1eb49c441138226393a2f4c4c90bd13cfe08593d29e771874a414f398a7e55f2799c3832ad93cc60cf94969e5b1664a294f2b8b36521a455c3d9278506ae0d588aa909b1e6c4264cdb8906336a794c0e309413c9e27795a89e4717049894f218312031278ec0750c9e087a78cc0451e2705ac07e4ef5819e03f276dc6f52a253b6629695569d7f165c75f4ed38dc20bfa766c5d110e6115275fc4ad1d3d3aee3ce87109d43379454a84791b893a7e09f856a9d3b01842074e91830e05ba25dc021022212ea73dc653086139de2d6859b0989396631584109cab01740cc4e4f83ce0c62722ce4521f20b8486f4e4585da0b8c8ba4e41854e0abc60f4e3d8c4e077271cc1bb03fa07ec7cc42198432399a719d3ed25f607ca714c6b905ad38862e280ab033103c629580f09c3716dc2dd8e329c3312642bd913e85e70ae41794e15874a4e826e1c67d0c19336e2c794ef0bbd331e3b9880e984b026c23d866f08a92f263d785dc973f00f4aea4b4f91ca52c42e094f291d71ea4ae446fb890e512a2f4c4cf09b6578c7e4449b967e11dc5a741ad826606b217cc19f02c106e60d184792acd06b60cf816281e31e4caa440898b5e05ba028c5bf0b82379459a85831bd50136004818d035a0144b12804d1d0e40ac00080e311d602240b78001207a055c2e080f108663a447ff40f18df6405a044c77f0eda171427d843708723ffc82386990112405a026c0512c4a00243bf876d0b8a03c40268e81205e000427d8437087223ac7fd90370d32404c044c4490d1e37fa026c0510c3a56c400480510a0e170c00388eb0196013427d8dce809b001c475805101e20fa40268e8d13d23c2404480331cb64142078c00900a203c426585070ae216fc2e1818d05f22ccc0b780e30a0200040dc8e170a9e172473b84331cf50be628385bf0b8617046ed85771bb903c602896251d02000407188eb02ae00cc0d6804d032603c499f8801025617a40258f008373170c2e0850709963852028c1ad00a2000474381b900a2001cb0f84a10002126c30980091cba3a0472995f10d560334283803d1e7d06e602880072c3e06b40048001009a4c0c182877b0eda1c4474381b90dfa39820dcc5c31bc2141c740405180a223ac24d8613035a01340dc8f770192500c17289e91e0906e60268057093623ac0d680090c2600ec1f888510f72213c99885c10b8a345c35a89e920563c1406581a728060bac1768f971f62084417c83051cbe1be40f682d505a617ecae2826f004e0d6421881b91e9a22ac7ff405191d6126c309804d00a2500c06380cb11fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4e24a2f515d841607fc8ae526da6be0a94153828f147949ae940926d0d2249aa8b6c05f03e541b6836916c8127024c03693d2a8a717cc2f893a528f14f4e04980710ed651849a7d3d3269d46269b5831a8127024c038918928be01cca1c5189a8a601c44738a190d0a23ac094918894332864153828f0542284a8c4c495179216942cf86d291cf462447382a5054e2852a29c5f30126514ca2f80730be251e6a258686a8bf507c0385453a8a64d9c038918914321a149e1958b02524e52a29c21327254cce99982a5051e32425c1cb83054a0a3c1508b7aa87350aca19cbbb051232a2a15c28f05422df2a0fd41f28554cce654828b1b152eb60a4836e97074ccc5d6828b170550c603181f0a8572eec14e8d8a8613017c184541f85420a945d25169a386090c8b450e5a1c61a4487253f5a3821a448e1516da2da090484053d9854e285a9e9c2a7054a2a0a9e1d1b704b241da9dcc827105d41b612c824320d94ece3b59460a2cb46dc1219164a72f552c2e9538d8dc23b62989c189262609fa50cd38d14320a24523538d851a0a7c5c1538595320a34654482b90561d929b7c35b05ad4d7eb0e8a890516291a9a7ca990546362a999c29d0512326298fca99053e2eea8c4d34f11ce286289dc691258544e689d9138a29b4b8434892e2a2771a54349914ca27344ec3489138a2ef1e243814877817a41ea039c0a910ee01ca3e7d1c104024562038cc3b0c3e01c43e74c0fa60a303c18f8c2c8f9f1dac98f9461263e08548c4876b0ef201b499991770d0a07849af93050f9e1524388531f8ed64e2486d516b90ea23825aecb5d052a0ab450d4f0ba63e0772430c80d10c24dd2038d385067e187c0498071270901ce3c0877f18ba04740cc807f00e521de3b9877f0ed60cd447b4073a6de3172038d38d0d224d9c307934d16ce030c14a907f00e218748d1407197c21a1461880b91e163c3c23a87810efe19b401b83ef109e216424793310faa30e478e8e7d000602340cf916b235e01cc03893cb10ee0d7ca2f538da3921dcc3bf876b16ce18ec1008c3d22be0cdc47b4309861207ca5aeca1105362d729b3d38d0d264d9a9c6d1c90d2a46da9c2ce4100da436a9b8c1a521c14dbe1af947ea6bf562c24a935f26cf1a448da535fab1612548db534d96ce0ab4512533d8a7e5442999c06d02bd46268c48691230d436e86d8b6691c72364471882d10960c040bc83caa6270d7c03f947ea60b0c8c1968c04a6031e043bf82d505a60d6c06b8198a5ff167c5e44e419c820abc5124e419c82288a97bd50f146545e68bc829905562d728bccb65052a2f7a38ec6e10e05192e325809b0182114c22a80770c4a1994462885b0ff21c7420f5177943a0abc5f85153a8424e1442650e18f36524c4264c1b808201b40e347cf985a1c161578a3284f32f8414c8c1e82bf057c14d82991445057e5ef82af1435024e0af90e126261dac0af90e101260f4430f8279185646541e4918684f346543b5809307a21dcc8c383c904f230bc3a986c70d9a30b45f882db05d20cbc8bb90e316ca034c03585b101f909e68c383c90d2646d43b583d10be6183c2f8873d238a10e421a91a320fe46bc01b8705042a09e4137829b0d0e121c511427997be09e48b58f1d22f22052382d33d16ca39f40ff82950f96457499888231e3a45aa1a5c1e11e7d024e3b5861f232a095c04993330c3e306c8ca40938f9e0cfc3e781f70126187c34991b5232a095c30e91a30c1e41fc01b834b0422454c8ae91a9009e18a497b806d04ae1c145118a1d0b620e1c4ff52f78d2646d46178299055e10d40ee91af101a46ee3e98e7c869741fc8ca87730efe1dac3a991c502b62bcc97f93012a860d2a3e7c0930c3e465412b861d23461dcc3b5934d0f9e1d4a405c2ad13fd1f3e34991b520fe00dc21a92f7235d024e30f91950c3a468c39b873d238a024c3e783410da6139c27f907f2376438c0aa93048f9f024c0fb861f232a1a4c8da861d2346183c108915322ba46a483f806d0c52013c12b870514460a641c781dd00061f3c40547058c52013c14d81dd22f22032049c61f232a1cf48e282570ed60f4c30f8693236a18748d1860f267a10d483f91af006e39f43ea88592081023e37087048007024c001808ea6ab05242b7534f85460a7c5d6534d96ee0aac1e98c2ea6834cf451182ab14214cf615682af16c94c4e12c82572161480609e836aa3432ddc1568a34a1c3057c30f91c898bb02a413f415f82be438490086910ed60f44615861f234245ec60dcbff0712306c62e51a18c3e082c5b9821517fe0c7c606806d03c228c48cbc29717cd438690090e0a2c30e4c6c750e18ed6057c1e8861f232e46241e48c1e983b2fcc60f8389187d0d2e1a58c1198220e241b98c1c982330441bf8c2e9ecf035c16a434b98022fbc1bc83d317e1057e0af834b042645c47b3507d8bce574a7b3c69518750da602c84108697057c1a5861f06d2095c34a933d18371dcc3b587530b62306a1b4d1710d2a17c45b9820122c245421a5c6950c3e45c48cb8b730402457c9a086c70695057e0af920106d11cee3428e5886d31cec0fb93131ece1a4430f836921c2183c3b9876b0ea6317439e907d22b6187431391a1266b00dc8d8d3b907dd0da630f836921c34cf42d88bff15e20e1c19f8c2a86d317d42f987730ed6) (ReplayFast.packedGroup 6 0x1daca24408f8cf6242c03888eb18762d9c61e863b22ca257c9ea876b27120cd4603868518620f4c18e81c901521de423b8be91866023c5b48c350a562dba047c67b18761e4418e87810efe1494090853b011e066461a88d9262620b48e7c1d12ac12fa65f4857f0b0230fc9d18aeaa2cb06cc0d88c5c96df1dcc3bf876b11ee1f3e3e7820703f247ba5b6c6b30da9242e33d890a96d312bc9e34a3d8ea21b4a485c9fd1875242648589090c1928ce1fd8ecc8fb328cc14587d8946732441468a82945f52045094a2daa5228ba11ec23d22c928ae2a48a23868a4ff226fc4df17c124fea408a22914f04fc0b74071914e01c20f7c10d144d01c603881ef127e2846146828b150525060cf8a04927f01c40f78c1f09bf0a5c512407180e2520426f81ef00e223b633d87d9947e0a8c64844df80e219ec5f0449389261a72144c0e709bd07be0f787d905120a7c038867b147e229ea4080708fb301c4a3981ef0fb20a34a408a168fb319ec5be41ef80e207bc3ec950918711f66038867b28e607bc3258b5d16e25204a65464b91d61b4a0f7c8ed0d9a07ba307c10d0a7654920f7c07129a201c4a40866d00e219ec33c947311d61dac9c4831d066a23b45f085b70be207bc1e983710bea28cc50e8a3d17d61e4c3ec860f13fe4c342d6864b0526287c51081d30572473a307c0710cf61dac9c4947311d628cc3c983d306e20c74798860f0a4a55623eccbeb0b8e1dcc3b5866d0b0615d44ff930d0fb20a4c50f8a2d14423afc38d950b14551f663b9866d16da3afc5b7464b96c22d8c370871b2b2a23a4848460f80e219ec3b5938928e628744758a330f2623b41e98371063a19e4344860f0cda1de4798819f2aea538c45088a3114e556443888cf0fb214ac8488757280e192c1498a2d290a28aa325c93f12822da43258a1097d31e4c29685cb114a237438186e1180d23b6038867b11d61dac9c4831d066a2fa4a3983d306e223b49d1839b290228cc50e94f313fe039ca0b8131144255761498b6293ff27fc56748ed80e219ec475876b27120c7419a8be928e60f4c1b8948114661e4c5f594f30a5a15fcaac88ed03462892aacc8a51146237446787032aaf1d5c84854f394520a4c5b54beba9e62dda5f4c5b70ed619b45f18be917b614b43c983bb0dc21c0c47088d9115222c4a028ae3261a4e8c5ee871b17d5552e03d8234847b094c11e5169aa9645a2263c6e1098d483638c8133236f1d043f68160847b483411e91b6aaab1c6c1a9554b847a483a983c38922a547b68f68b66837f032c0df51ed983e0a445f05157a2ae46d40fc91eca2af081c1009156a0db4c1c836553d8b3a5152617cbeb052e30baa94cc29052e2f92a8ec6e12b294c062dc94e097bf31ec15c8c8896f71e4c2e942fb905a0bea51ec2d52602286e0138021016d0bee41b82fb142b09c41a94a1396f6284c50a829d051228f250aca230522286a509cb7b1422284c1458a1496f72dec14f82a905262f7a5bdd60305460a345bd5513947e0a2450b550f822e0c6aa84c48d28ad2db65bb8b6316c22dc45b6871b0f1a542aa65ca2f05262f923a2d4cb0e89287650e8b5f05262f62519cb7514660a4c5f449ff93fe0a4c57154f3946a0a4c5f554e38f26538a288c1050a21197e1c8865ea9c7160c798839529c553861dd9558a82b50542e8534d83c208524fed34d054227f2153d42b16ce0a545f0428f851e0a9c51f486190c2202aa69c78d0afe173aa62c59f0bb152fe2b6856702864f8aa1fc79b287e2132a3cc7970ba549b63cb85caa32f15142d085dc82bf49b40af8a3122f3465c6154b83a8f22e0c8bc8c2b05222f9aa5cc6252939528e01e83f0a8a70d940cc4071a8a601b4038549781b60662a44c38722a5521e08b8318a90718742214f599eb21feaa29c071276601ca991c03d2c1d01ce9a78072a62f4c5c060480b8c524c8a039ce41187501c6405807300e14d2e3b5934a80e7514c243876b07a64e242f985f100e61a1a9b7d14505ca48d297bc0db26dd208e0ce838f11a501c603892f703f2208c86d8c3aa8f716b4a265479970645e45b952f7a83e4bdaa2fc48f01893c9601a80031e4a06f29a5c3d300e64e229a0d34b083d4bde86d8b72a3a300e40de50878ae21d4a405c071268207e4405882384a64c1c1288823210d202e4058c3aa3431154513c3fb0a41202e9a088e70d0a08fc3b5945f2712202c15082ad144e07e410382050bea1dac50e88eb066a4bdc50f91d107a61e44370839b06e21c048d088e128f222a451784771e6151e647088d90fd620b4ab082fd060228ac172817902fa14fc0b085711791501e79894070e01517e9a082a111ce1a141568a270b7a07e411f876b0cda4c349d18a2123424e2450e871b0f16517a8e8ca1d14421dcc3bf876b143e0b4c15c88f723a1517e1dc88eb066a4bdc50f86e12a1256129a0c8e7047e1dac4fe8b73260e4d044119313271209ec3c0877f023a06629f5c13127b3039ca0b5341849e4bfe129825121652d762a292fe8cbf160c79893eb0cbd27f69ec8b66901727f4150880a93fb27f41538ace91cf28645ae8b7314620a4c5f3423f91ce4d045b9823f14614f4e3c68fc68e771044058827e812750c4031873a80e31dac049946100e14d7e531832314a101c6049806d269e01c2940c2a5054e2a2a049c0930ed6)) (q (ReplayFast.packedGroup 6 0x402428142cd8ef20b3418b90872819420e8418271211d4c366538297152d4c2e65482971b154c1e3c48db8a60b124421f523785920eba901c0df1cad47b61be8d569f8f1e247e35179a292471417292388b5f1dcc3b583a90ea616bc36a514d845202123ccc7990795301603f8c04a1131e541e55087805a0b5a5f5d4b517d63012720c6b505a9357e055846c946328c467c8d5f06fa2ca2675d27b0d2249e2605d3f526260b946054c458962147a610d14d0d2a1a4c97a4c17a6de4702605d2350d2248da602c6550471300e2bb85811ba12fd600b81c328b52fae01382d697cf18ac2064a798be229e25f2c0631cb10b3608982cc96430dcc1c3838916412dbe0d981af04cd2d6e4e68b1f938e14ac4e04b0d865a34fa57ec7950f3237ca578cd851b1a14a46c14ae98a56328a571c52b1b0929e62f9868694d70e1c59e4a67833a0e1c38e94bb02b928d63c986790ee61dac33687790ea61b5435985710a46172c1fd88a51142237443887030dc231cca3a8d2a946328c4586837719d528c61c38373163d28be5178299070e0e2457e4a2f870e0e245ad4a2186de0eba476c6b527750a364768a21051a023c33d89fd93fa4c7a516c015002e02da4acc0db06b60b4202ec05d08210a364768a21011e25641469512945352045c14a2191da2884344808f145223b4a15808e94570ae4a7d4a2191da023ca408a2114534d2ca0f4a21811e23b4a194a1f81522e0a50ec07f033123b6476808f0ed65184508c06d269d27fe6f9852b1bbd23b6036876b28c2023c476876b28c2284404749b38e36542c6d349ad833a039c489499ba78a1b424b7c3e707ca26b49aa899a92db164c2b3495fa616560a4add5490dc229a24acca3f053e2df24a7c3fb0a452526aad8350927f0feca3a49138e3215f409995a092234eb42e949099222244c5338a6b1c821832413c149104d23862c9957291b71e4c2db896f2a3a25b2413c593270d124e0cf813128f24ddc1a8434da4064222150d5532aa109e615c8a78824304844d9829d129d048615082a51291023e3bc808f024209e41a68a2b11d6124c0368a2c892704841a687790ed60d1438885470a4a23ac04784930d6a1b040369423146a28a4b058c1f185e0c7c574449384f219dc33a807106010d36047812111d647b2180c95f12ba1832090cc3d04f25204090808f09bd072633b86790ef22da4086853b22ca1484a06802380461042090c30116ba0c04038877904f219d433b81211872257c4ae852b0c1a2da461a41218ed65184038938903920cd40908b6f16cd0c0661e8301011e09e41a685252af6137c292957b011e51cca798529104e30d21a6c8db069a01b424948db811e0d3426f48278cee19e43bc836926791c760ce83870795137e26f8c1e89270c0413c808f0926284a1a6c30104f2124c180827927ae023c13c947306020f5419a834d0dc230cc18e89ff0e3a45dca848bea8e3b023c18083d5143a039c19a834d274e0dc418e88db104e0bcc510839b0da50d365ed8b610526287a13cc27918750c0661e830114621c741a68a310602023c4709481145923865188301011e2384a40960a91c328c418086770cea01c43bc88e1063a0cb4982956128d6256c57148e1945e28c4180871d00e224fc6178909187e52043c9808f0ee61dac4ac837115d21b8438188e11152421ca104ae997b60a5c50f4959a9a24dc2484ca310ef2042c19c831729021ad4484493f8f2619e46108959180a1b8438188e1115224fc573c1a308f2174a4acc9590cee19d44ad860d0ef2042c19c86b5062d28be5188301011e28ba571c6b50c191c76047948114510c0661e830127461b4a180ca31186651cc3b59389011e0f4c33c866d06020d362968c3886030cd418e834d15de2b8c5678ae715ca1e4c0e986e10e062364416958506022ba40bc839b1db22bca1a6c335063a1c745fe8bd917ea2d7c5f685b70f2650140cf83bd0146074c37088a511423b644188819116255f417e8275069a2fba38ec371066a0c7407386d307361c745f28b711816305c0e982f32772561238ec793280a4f64452813111ba1c746014a3184f2023c3b58be718b6315c6228af1170645e40368a30985f15fc9834b73865a5222578c52d0f264e24a30831d066a2dcc6068bff03a61b8438188e111b222a441694052b0a2bc49868c1897c706741c788d312a73dac8bb49518bfa180c34349098cee19d404780711212254c14b895092a719dc33a808f00e22424a06829712a528a66118be3052e28a251acc2f14692886510955d17b956860b087ed8fda4242493c387124d567e42686df2b2a210aabfc18f018955f61cd8c00895f12bc28f51b78b0a46daa79d4f317c50a9e3c4957c84f3023c13c876b28c2023c153557d833e5562ab6c13106fa4ebaab3c487018955962d68174aac306c40da8314aab30e542c195590b9d54a62dd8f470e32224c45b54cba8c2239a6e1c6811b85521623a8454a82f06943cd8327276714ac2e9896511492da629d8b68811f023c33d8c3aa6c745943065141a28213348975313a28e1a448a24e4189663a7a4b2c8dd2a91023e4b2808f00da39028b2c3e707c6146a86dc37326e12fa60da83e70d7e18324b2d3b3011d258e4b189650c19023e33d808f1875242e9b19278811f436c485808f1872048424793948243) (q (ReplayFast.packedGroup 6 0x15d423a931e904f01b43b59461150601b454b806d0ed65184985883914a62ca433b8675051a2dbc0d28911104e0dc41ce908926e2212429588a9157a3cc450448279962209a488d4d12615209e0d2891112322af4534860d271a57cc5558827156924460d28cf490734c2c33c828d16de1daca30806d0ef2248c41c831d165251ac1658113107f334441f940c907334245458acd07122b1c3c681a5109a2124a9a88a9141a17441ce857127b520ae98586790ed65184036866d01fe0434085899b14b220e450a882b065a0c8ca198ccd1a4634ac69787890b6e068c1dc871b08f214ac36f891090571daca30828d261619e4086810b13362964336806d01fe20e450a818710560dc41d7869d08ea33c464d81a31a6a33d46974d3583461e4c2db8d8f19ea2b9c6ad4cf58f264eca678c29703421e548448847109220c44548cf1199a2f7c7694cf18ba61744295852d0ae251346594cc382160714a98482b8216041c168810d0cf21daca30866d04da06dc50a869d08ea31e44158c9ba60e357466789b3199920ae3b59461021a042c0db8c790cda16dc3c98d8f1056348c69783b90e361b7c78880f0905706dc3b594610cda20aa63cc297034231e46678ccd197a563c6444c7983420a5c63495970712211c9b888290a560bc464382b918f131a614b8d37282e330a50ac66d18d616dc3c981a3116633ec66b8cf119ea228423c852b0ba522ce14b8c6918ca317c23c941690732b1c5668d091362386ca79878d1ac2326c6d58d3507721c6c15c86e3116622dc4188839142a0c0a52cc99b0216043498586790ed65184036866d165254745278a5906e21a7423a8a7b151a2a1c53a8a630f1216dc5734a7b8f2a29ec5528ac914da29f4542c5bd15cd29ee3ca85b7150a14ac55e8a7b14d22b9e38d876494b3061c52c816d01f21b4a52cc28d2a660714036876b28c20434085899b2a3a2ca498594d10cda293c52c8a8d140a2a1c7e38a7494b319b45278679076e256c5528a0b159229b45738a7c92b74d544ad4a4f94c22944527837914b154ce0859531a61619dc08e81f494b329745308a5114b2293c2db87932b3d54765638acd1516342453f8abb14e20694ac7499b851a4c2c3b98c9d0cee0474a8e8263030e07144cd551d821607d264ec26d0386042c083818716de09a41b5822915f30b543048108810b061c0c78085021128be64e8a2f072a2be2818d0311da530163b594e4907f071413348358f021dfc32a8239180a01ec0cc476587721b8419182b90eca20d441f95139da6542e0be8354a80f1dcc35a836b0282019c0174cd185962dbc1ac8beb038609b264eccd1055e32722d7c39f2a661ad42d7516b8346334c2e84d99a8da17424c0c52d0afe54324b5c96b052e2602669c4791b012b9e2de8ae6996307141364a038dc2280a51dca8d072a294251cc7891476547451c4aa7954e32c414b8d98959b334c5664ae78e361e2437082b9116e205e41c8f32880b19b43bc851f0a4614941fd870322d651d2007c3db0b060e5479888a3119e424438b87150eae538c45288dd0f1a03c4a0386250c223bc445c87b50ff2003c20247f78f262b9c263c4c711491f1e9b58e5684eb193431286110fee205c3e3827503bf013c0ef4db988f2327a506ca0d159a54d47984ccf9b720a5c6674d379a6e0a5c6405031a06220ba4afc95f291d20ae3c483bb0dc2355c15c871b06fe3d7c41582f0965b0df41bf8b2ca9e70a5c0d08d0919a631fc646958f198126c61c4837f1ac1247e48f8979052e26c2a5dc7e5118531ae67b829718d54c1e3ca9306a96b026c04c8cae999b34c414b8c7a958f33345634913872a244aa49c3951afd3dae3c481a1065a565c7b59548a91314fc0955479aaae45da65bc29b196d334664e829719a1515e1918d28a86733ec1918d3699af335ca8e8ce295d3149433c86770ef20da4a888ae9052e2b8a6d6cda316d236b265dccc316d232eaa15d0fd24220b948bd541f834a524c0d290e1283e29841bc8a4e92b71e4c0d285d3114a23744ad8702950b1e4c0d285d3115a212c450941f15094cf69898793267a2a34502955914a150861c490e0a83f4384acb8a8186e62a0299eca0121c14c2e99e876b28c24c2a99ec06d0ed6518499e5317852e4dc41b98c8ca1b72a2c86d8a7e83eb085403381f4995701b454d89b58ed651846554923936a248a6dfd3170ba1334e66982971b7d4f6606f84c4a753515c369535f852e0cb41938c5e9b7b0a5c18f8c7e96532ca49af8a8a96532ca4196832714992ca6a988d0895f32ca414d8af8993b36f414d8c9ca647186c991534b88f2373298fc78d1d99283e1d293a89403283c1c4838f1401283e507838714c126d64da829712f9247648e891f2819423e4b98297134d36a63ca879115112b165628a36997f575c157829b18c12b1652f829914a12a165268a5914c2293c37085bb2b29290e5628a8514852ae665f8ab8958b2b1414d82971b5132fe9a582af263d2b1664a82af197d2ae68478ac4950b2a1414c8ab8a7730a5c65341c98a5a4ee414b8ae30392360a9dcc52d15d20724650536f952e4d56295852d152607245484cab9b1a0a5c6554ccd999a0a5c6db534fa67a4c2eb0a930aa69736d414b8ccaa67b2a645418299147d4c7e14d8c96a62706944a0508f948a0a645435087a6d6) (ReplayFast.packedGroup 6 0x1484520893f153d10161b8883504d10fee0868cc312b509e60e282fa84eb01b43b59461165206e498586790cda1de45638aa714922a2c6848a7f14e254d4051879b034a0ae41b990db079614944238849106221d4a7d845503de2aea0dcc00f26160a345b7876b28c201b41cf8cb104da09a40e182290372247c20241b9a616534498581b9051a003c1cf826d0ed651845b78cb10b5e070c134822904ea09e43b98c9d0cf21e4c3a9857122d633bc40c88a511ba19dc33a877907f6236c5748a3490330c8c4c88405a80e50321fdc6790ed651840788d2f1b262ba43fb42798f26068c3b58773073e1d4c2b89461052e4d7ca6885d1114a22b446e884b07f61c7413c8af687f71e4c3b5946118be09e63708ae90e0509d64da81b9801e4c2c1468773073e32c42d78c9d0cf21daca30806d165232ac0dc8aa5150e29145368a5d123a282c3ca89110dc21acc38e8405108e4dbc4b28ab683731daca30806d150606e4036876b28c20a34007930b073e32c42d7931319561e4c59487730ea615c448885d1114a4d5446e8b7314061c0a0dcc06d14a5003e14687791056003c17d81b9067223b4a3541b9851a1daca30882b001e0bec0db8279261619e4036866d03722b1c9838ccf18d6333437083230d3a11d41fd82751aba365c1bf8a8487f733341918ccf260e19b463c89b31ab906e6146876b28c220ac00782fb038a09e498586770cea2dbc33687790346243c28281b907f6206441388db10720c8c41f48db96d214ec9b14839907220fe6918d2d06fe1c6c4c048398f2616dc9c688391ab1209e3c981a30cf21daca3087791a6e4d2ca1989b70dc250346d6852d272d20663c985b70cf21daca30866d0ef225ac67d8cd7281a22845b4916b0afe33ca1fdc505034607143b594610cda1de414b935f29a20fec40c83892b2e57cc9b888430a4a14b446d93c7281a12dc5b48cb490331de4647897f06e650349b8852d19750fee9af829703461de44b58c5f18de50349c68b6918cd06e60d1828d0ed6518417d81c5261619e45b7806d0ef2248ca9a8acd154e541c68489b1281a1e344848b691ac2368438d857f1b31003e13c882b261619e43b5946100da0a343bc8349001e0ce479f946b02260fec1f3892312d6241448f87730cda16dc3c98819135626a44b789b712e21b7c38c81b9077a4eb240cc29712fe25dc2958f6a87f70b2c5b7883e84eb19e4a5a866d0ef20a5c0d09597195e211c42488dd10ea45dc29285210d3a0feca42400f8ed651840078d8904f24ee4007c82704f220ac98586790ed65184146890f129e334c4a781a30f260d2433c876b28c208ec0fb866d0ef226b4677800f064631cc695898d131e026448d8b11072a160c79894e31d9a229445088a307f6237440c8871119e5444abc90910a4a1d5c38a82750dfd003e3b5946119de068c3c9868903ee19b43bc8a090136246c0078b110dc24e344928b250a4a54942908b2707f615d498f400f8f26160c0074a098cf21daca308d80935b253c3b594611b1d253e33c829726be36e40d186790cda1de4656894f0712565c9b888490a4a21d429083fb193e026c22a494f83461e4c336877918be31949c6809b18ce246c29d8af50a42160c519491b8ee619b43bc839d27b604f41b5857126f6253c766490f904e09e498586790ed651844878cef19a6068c3b59461123634bc4cdc6e106462b8c492c793272d246e0d1876b28c2515c67a490f84f24c2c33c82971b7209e4413935f2616243c3b5946112360e245749370923719e4459490f8ed651846c78679269631a2484c66d0ef236f41c4884d26e2212429288752341209e4da827885f720d41334279905609e441382fa920b1de45f2852285f71de4146883504ba099a13cc8270ed65184036866d05f609e45468a8714ea294453187890b6e20e61bf8ae684f301b43b59461104e0bec98586790cda1e5413c8aa5159229b452e8a7d0b7a0e24573427980da1daca30882705f62ca4146930b105620e4a6881a5133616dc3ca86790cee19d43b594610ee619b43bc941f0a4a14b429083fb120a0dc41d7884d108e21244218835105222a443a82670ba228340db81c50ae215d451c890905e251d413c490599624dba41cc06d0ed6518441382fb16524c2c33c866d149e244453d838915010bee5948ac7159a29245458d09136229fc538884d0e360ae442188372a160bea413d30b0cee19d41468b6f00da1dcc3bc8827067251ac1658839073a0d641ad8267038a24743068be90d3a0f94492890f120a15bc23a9575123520e665882c6904f1daca30806d104e2a0a007c00f1d99209e413806d0ed65184594883910564c2c1468a0915922914a688a6d0dc2297433c8aa50f2a19b43bc840526f626b41ce8a0b0e3a211c42488dd10ea1c0ca3a8525144d26b61c487730ef232c41b5891d027a05245b48a0b157e26b45574a09904e01b43b59461165220ac985828d14120dc41ce94d1109a212443a88a9034a19e4336877921c2149429083fb141a3cc45034a0d949651d45544a09851a01b45b7930b105620e43b594611652209c0d2899b0cf219dc33a8cb126aa53440d2879528421dcc3bc8925149629cc554860d0dc22da455984050a5a4dec900933c933719e4336877914c229545268a3701464e3452b853b2a4a148452d869d07f6)))) (q (q (ReplayFast.packedGroup 6 0x2aee19e88fa956f16842ec4ab59cfa4cec7364aab868a0852554c6eb06952a9e33394ab00052a960dd8f0303fa40fa546c6e90a412a2e25e856e950317ec30184c50042104253ec62f0f0929b65408a8b14fa517c53693d70f5e532a545ca810f5e558a543c16504d92a1610993bc950329f4a2f8a8494c356445304a7d8b4e06240b78a8114fa2a1653693d7269d2a062d3848f024a176a53fccbf158929f65e4812707a929c63d385490bb904ee07b80f3078a50a40cc813b261d29b62d38a7126fe15145ae80f9289a1dac3d085db02ea3a440c4813d027e04ec241848f02560a1499c821100ae01bc1fb8a6d075929c61e285bf14e2046453e813b015a066253ec5a714e204942ee876b01ee03cc52e8a73ab1200bca148057050929c62d3817502de29cc2ee854914e20ea43694a7b83f208148ec4a71827604f40c48a71051a4ce2539c5a702de0624a2f813b027e04f4748876b050a4ce402b8a730bb604ac241821100de010c5368a75a796110a539c76b0a7e175c53894d9044e11c4218844094e34f2c11b85f307f2110a536c2272a5529a6711850294c3363c1b98d6c94bb0f941f0844294b717f436a4a5987ca0f8421d44bf8d6612fa52bcacb0546316a1c6cc2d250236ea011c60100450e1660e838519de0e346854385870a458252ac5fd00b929465488dd5055e360a527c06f00a601642384a4d836a041c0858af8949730445f78f81180105e602c806e82ef05e40bb90309493211c4218831106e542c17f4a45822e3b6c9a2898f231129063b987670d3528e6085831a946f013403c4a358a921e9c2f04a338f4a1a82513c0cb2b8d28561a186d4941b193412995d294172b545d78383173521ce2c0857316a920fe439883e9413184c82048e38c36238a257c6ed095d12ee37684ba940718645c249b78e4e54f24dac6ed16d126ce37a9486931f18cca1849238b72532225ad503096920e64c788391bde149c6f0462d924626cc19483311a51024e3168092936734fc1928d8c936337b46f38577167126b64d68209040645624d6d1c103f647ba4d5c1ff041647ba4d4c2030412456a4c8d1d724fa07f48c24839931e14b441c498f9ba6375c2958dce931b016472c4971a55e477c0fe919092df367459285771b3520d641a896f19520a446c5496f852a0aac648496b830e15aa4b2c0810aca052a4adc291055632e24a7c87b0f99246e48d83250662355249fd27904024752439c87305220aac6654923974a2ef41938b92907f20fc5d5491d8c9a193c8fc491b9b6e0ca4698491197562e5c1938bd4921f06940cf8ad492132dfc5d38299178d241606584d52805238e30b86132391236e30a86190c364b52459c1fd293922b67da905290e736d414a8c96907f2f4c14c8b80907314a46ee483596fa2e9414c8bba905755140a548278a9604342914819977a2ee42958bb48fef2ef45d9852d17711ede124920e8e07186430891c08d7f118c9c5467784be513a2d7c6bf27b1131e3db9374896f4f0c12990c304a24f0a22ac3751646307c1c08d56880b21ccabc43fb9be60c9c69e437586ea0e2c1bb8c1286eb2bac1ba8b1a877b4a4495092af256242b42729190869f04cc2bb82f8859b153c4e142798dc20bf213ac3c9134d05763f5815c84cb108c23641ef844604f41ce836c8393088c1cf826483733cc49bb948e82fb33bc14b8c62801f4c2ca34930b0cea0a345b7877902fa0ce4085946b0226003c5fa81b9059a009c80f41b98bee06e2007c17d0ef2042c007828d073e097413641b996de17d40e28beb04cd05f63b5946102fa07246668c6b03724c2c33c81ef051a09d45b7806d123e50346c483230dc219b43bc829703421e546448caf17be0dcc2de83cb29c2211c662883111ba53ec65e84b70e0614949e341c983de05f40dc800f261619e43b59461051a09e4669828d261606e40be81ef001e09e41fd81c906460a3498582790ed6518469441c9851a2dbc98581b902fa07bc13a800f04f20fec33b86750ed651843bc834f021a236c0e48a3506e20ea41de8d231a5a4fac58843bd8f26068c26385d2869f2b8c3c981a30ba6229420283bd013234a43c981a30ba6229445085b70cf21154082834f0f8911563fb8d92869f20c433686e11da622c41a789651ab510164b28c9487f71daca308cee84f3068c13a86790ed6518414b935f04f236e433b867516de1de41fd810d11b61014426937110861494296883722ca147c63b8c852a32503425b8cb487f70fec295852d12ee32cc362940c87f71e4c87085d306e622944b28c8684f34d7c14b81a30cf22dbc3bc896b18ca503423c88b316d20434633852d080a438213accc304f107be0be81b9261619e43b5946100da2b1ca9a8aa72a0e34246c6866d0ef20a5c6de8c8d18fe4c5c15c83730a4a21344238849106221d4a7d845503de33020bec1b9001e4c2c1468b6f0ed651840368b2904ea0fec48f8a87148a29b452e8a7d0f2a1b8415c83730b5e09e40be936f0e0505f6370879511b2238c416883704e23b4c0be83508b5f1b843b59461150e1e5407f810d19863b4c55b940d105a1b1446c8aaf0a521c0a1fdc06d07f61daca308a8287f709d4036876b28c22ca40dc930b051a53440d287930cf219dc33a8b6f0cda1de41fd827912b6236c20283cb26e22124292852d10ea) (ReplayFast.packedGroup 6 0x9cc356c33f025509ce0d380391b3a36d44d78da70d361da49e39525092e36bc356857d0ff21f7407540c19792176c2ee84750f5601b454480c104e60ac2444c88917920d1c095489389b2160c07594bb0c8122265e98bab10ff1eb434d417786460ae40bb487d905a20dca89475f931e02d4031474b8b06067ca8645219126222223fc6cb0d861832217c3c50d061e1200dc475085e006c51a93a88037006c2a2842e8037006c2de85b91b8a11d4217858f0bb5119e2cc94f488c7051c4b6442f8b6e16f400d8dc68833539c3a0401b88c6108c20c84750036118c21794ef0e96164c36b44638b7216dc6f285b90b76376c00d87ab0b72379c29f842f0b7211d4231861d0d2611fc63f8dd088c711d400d87a108c61be42178c7f0d9d118e2dc847518ce28d46f4442f8036118c3d087a708ce1ad421787af0a4a148429c86d28a431da43af85b902f61d542dd8e2f1b4a38b4290900b0b7616e443e8da488cf006c23187af0f421e9c21786b50ed21d6c2dc817b0eaa16ec23a84671c5e369471685db0ae21484238887d863a0c9ca358d4a8a4316e42dd8371071e0de45a5897b1aed11c63a0948b2111119e00d86b308cb1da49e344638b6e118c217c6b300361dac3b38475084603662358465101d006e233842f01b2006c2db85931ba5119e06c8c66885f16dc21780d908c716e46f2442f885e036400d85b708ea108c63c84ad1ba510be217801b01b216dc2dd8e170b7238ac23a842318f213ac21d442f81b216ec2db801b1c2e16e42c98e2a81b3336c06c859f00362fd206cc4750bbd006e23a801b0bbe03642d2801a84cb0c9c5f140d98992036437c86d28037036437c84c90da616e42db85bb003638ac23a85990b7216dc2dd8e2b0e4e132421194bf0d6631e206cc01b09921d6c2dc85b502fe05ec3aa85bb0b6e099471589e713ca386c06c8b4d1a32039c2318371236e38d43938af90d821b1c3a88471297e57e42178e3f08cd11c63938af90d821b1c3a8866b297e062c2178467a6f21e12231c2650b76006c2db80d9169a34640738e1b0b7238ac26485b508c6390c75595f908ce16e42db85bb1c5635349818f5f057235e4234c1490e660daa233c6eb2846042c35a8ff1029231dc9be84670331118e1ca83871c6a369c36086c7142a0f4206cc265003616ec2db84c90b7238ac70d84711c6a04fc68c80d908d2148436b84630712369c2cec34307a114862dd85b70d6a1ac4a11836b1a9a35e41bf82b91ebd11a6264801b04ca16dc2dd85b91c5611c406c837108c61b5c35885b70b76099400d85b91e5638aa231c5bb0b6e11d430e846910fe38c4349903509aa3f6206cc5b90b6e16ec715813f1c3616d423a86b309864f8c36b942301b217cc43f8e3108c61ccc1b5836f2a860e7405a954a88e304fc791859d2bf205ba234c5bb0b6e11d430e887f1c621a4c7ec8ed71f6e57e40b5903509a2413a231c5bb0b6e35e468c8d4d05a60ae47be868f1f05099666d801b0b7216ec23a8c868037006c2dc85b71bca11d429f85e0803709940ca85b508c61abc0c78189099211d42118f2d08d60f8c20484690a821ba43c2851f0e5e157400d843a88d31324369446384ca063c3bc84690a4215043bc8265031e11a429186b308ea119c0c484c91e5a1b3c30e843e84cb21f423a8c8908e221f4132851308ea2e142318c790b324ed25c2c54108e1099623a82648037187498d801b0c1921f6238853f18cd19f6993841a88e311c42dc85b708ea17846f2447f89923f6482284db099a3b5c9fd903488e311d4644847108461062238c47508e21acc3bc91650cfa1a04647860c8833187430f841910fa3f0423f8fd290fb2e145ef90071dee1a3c43e4b8590b6213c433887b170a18f478744198c3e403420c905488e31de4238851f08c63232647c5b719b627124b6c143005d10a6214896c991b061c0c78cc70add3226211880e88cb0624232856e88e3147428d818f0ef211c2643ca351c5932162cf8dfa956f1e8455b4c7f8b3e176a63cc5670ad21dcca764c77829251c2637c5990acd31ae395872f0c1931a6055847098cf16e42db8de498cb16f42dc85b71c1614e46fd4c5f8f3e1a7a23fc68f08fd316e11d8b68983b226c2c4441988323c52608c7a70bb1230601b841b117f21941f7447f8b7a16dc5ef847f10f6219a43fc5bd0b7616dc7028e1b0cf228ca43cc88f117d198e2dc85b70b36169c6f244198b7a16e42db869508fe21e443f885b118210642f38662970b16f42db8b84883716f42dc841a97eb16e46e84bef89d24fea210c4e908412fae0918f8a97d316ec2db84cf0a622f1c5f2c88111152f7e2de85b90c9a1062200c5bd0b7610025eac209115d106e03b841a978f16e42dd80cb09492e16347847e970303540174b7f8b6e16f46e3487d8b7a16dc43e42c58d560b125b9c64d083d2da6024932a951b15045464b558f2e1742593d4430be25162592c1a5287d113e0208057089d2be636086c71b852bde1e186eb0f09018e031863308212ba61b0952095cf19ec3518ae705011ae635c82d28d6f1aec35b87848563094402582070ffe20741584ae7815a08da43ec63d08fe21f44294acd891a1a82357c6b10d5e1e12565c61f0dad2b1e394836e958b54dc1a945cb8f1a15fc38d946d0b952af67cb8f9503311b9637386e50c19)) (q (ReplayFast.packedGroup 6 0x1f5a125c0e903a6140430e83c1078654547ba82e10eee1dbc0c585710bba0aec125873d20850aee1b887770ede1d4a125c5710dae345469086b30ae615ac68e40e9a0860f041e180e92b3a3dd20ebc55b1e4d03a60748f4b0c9e185c1ec81bb1d0600dc126807511923c0c125814d2ba21f2c3e993311006398c78e81d70381092e0748f4b1d062324781824b1f5a01d412680370c9e185c1ec81bb07820efc46c93311cc63c740eb88cd28a1075e0d482bd05761fe40eb87b291b30f041df88c51fba233639b83ae8497092c17093310ff64d82464ce83006e03a47a58617119205344568fad02aa581c76248ad849a06ec1e083bf075e1cdc7ee88ad1189232612681bb2ba21f2c456d33103b309c478e40e98c2e06ec0c883c1032a062c1e1877d078a57ac7fe864d03b23eb445680e9029a3a0c0b6826100ee1f5c0488f030f961f54a1a885b10b2107c1f8854d04263c9c55e851f204e0bdc16d849919b922b601b8e8281d307647d683c5078257ac7fe8617037606440ca818b01d23a0c3eb8f03286a084c55e82f705b62bfa3ebc07704c21934170936128a21fec401885b0fa6107c048854d07063c9c587902681d307647d683c5078257ac7fe8ec501920b8c741826100ee055407441d9878a0f04af583e903b22324119c751088507661e283c12bd63ff40dd81a91d0622b4762864d0c2e07643eb90270d6600dc0c5816f09ce08ca074c0910fa24cfc07442338ea20f041df903f075a1b4c565823b0df23c0c5529025037907661e283c12bd622b476280c91d060dc41f481bb0c523f9c22187511192053411981d903ae2332119c3c5078257ac7fe8077006e193430b83d9037606a400987b310b221bc3e583f11d4a107c73680910992409c2a6844704762a0411948cd8ae20f041e183c5077e31c46408c730b4e1c6c63d81a52a1923261e083bf075d22b67fe87770316392c2b690391e4e409c2a784d11159224e15c92109113170ca52487d8972148a41dc1b908ea0312415c4ad11c120963d58acc8fbf4f4c684435182620d423ebc3d91d4a1aac9e847bd831a062c0c481870bc2176c3b4858f1056147a3b2c61b1ead1d1601f8b8086ab1d5c1aa473f8f5a0f4238fc3a527c91c060548c5d26720664341916c8d4317c42fe86d681830dfc0604231846201ec50e45578ab2155c38f841c8d1716bc72b42c5819a0b1210cc2191ca119a68b2851f03320354ab8464982d609b22f2d25524de135488444c78f4a0cec38843538786043ca4b86eb062d0b06a59816c83ab503434d41d3ab463d8c0e98ce71fae0f043c0876f07860f147e8869b0d22322c63e82b918d9074e16081d303aa3bac13183531f3d075673381d5078a0f04af58fbf1fae1934160823b0cd20b621a9d5a31ec6131c1b88e6703160f14757816d05c60d4a0eac1bb04023f420e9c1bb0f021dbc1e183bf03aa0a4c148829503a634cc5e68a6283ab0f141e095eb1f7e3f5c73396130c9a0b0411d81d505360b6477582631f3e568c7b185e511961f4c32484c71d5d19260198155012117967eb82c104760f141e095eb1f7e1934ae98fd085b318644648a0283ab399c1e283c12bd63efc160823b1fae07547758a03006a46ec40141d5ab463d8c16c82c104c63e7c0ea84c79fae1e043b783bf286a084c7e8869b1f121a441e482db19f107567cf83c5078257ac7df8fd71cce584c32683dd058208ec0dd81a903160f0c1df8eaf02da00cc06481551cfa1f2c3ea87b3119a0754332829916210b667eb86111fa10b06263864905320f041e285e50466180c1e18231004e0b647b18fd71cce09649e58fbf07ba191c0dd81a90f021dbc7e8869b0c4e574c3088c0d18320b0446246499fae1924334c6911fa119261df8fd71cce09643c0876f0d3630aa263c3c51fae1794733825907862f6c1e082330c0608c401382d91ec6131c5ee45e59fae3d0c673824307860f145ed83c117ba568c7b184c785722f621a9c15515e90bc601f8ef502ce4d22139c273228e4b3c26a92ec84e7450426d84cf2591060e0c1877f0eda11d435081970b7e1714062958a8307406c0c18fcf00f2184c1398f09094200ec1f7884f10b21f54429935708864cc40c18fcf04e63c24250803b00f2184cb0082f11e9e3a3482882f39e3a57bc14d8f5485e358047a78e8d049a41420c1c43320063a3403b83dd04e63c2425080332c423fb41398f090942060cb1295bb146e40bc81e81a9009e141c26342738cd23a341798fcf05e2400c8288a030ffe4d5cb008f4f0c9e186413984330cca1a4c80d42f185e23a3403b803504e6069c0de88032c423fb41ed800103061f040278a3685e73a3401a82730c3606f4401885707e21324af1902f09aa0002178c61920a109ce12990508307032c0648f791a2e40ba0bbc78d0e89040603a8100826b050c0704101820217942f18f0b043d04060de80ff0ff6179c998821e81ff3d640de40c186460ae4370871b0f1221f441288d911d20bcc17891770e021d0439f803909b21844060883b1e660d541a9817f026a193c12487650d1603ac3de87de81831c6c3c482b9064621f4474873f0e8215c437088d90e02184441282f322ee136429282f10072038c524817711a61f5c17a86f910620bf476994fb03fa189c0c080ff030604043b2866d0d16192444988890182) (q (ReplayFast.packedGroup 6 0x1cd63d2942e8d771c6c56241178d2606e2049c031078a588402c809329fe2864aec84111cb206240c780a90be217ec2fe862f050250ec00c803f022e088c16b88130e6a1d2421787bd0a8225b446a86bb2a4a1b5a46ac7270d9213123a4c7490f7b0d1c095853b0da91d262a0870d02551cd62fe85f111d638543684117ac4201640188a19015253fc72c8281082218bc056823f11d6045c2178ae907a5045e11f85fd0be21e8c36840938062236c1e2962100b21d7c03180932622504c64088d500de005c00c80431512045ca32823f066a0c34a35411780c6108ca09865b08b23204a6c83c52c4253e43de81170e9209b208bc117156a508ca358129066a147c3d887350f092ad6182936b1c5225b43d883cf265a0e8c0a54a898062236c46a805900de0064a6c93111902024c3af83c52c422a2419a83cf265a51ac1ad901e9513010c1e2823f28ca2ad4221826d02d22a242cc83ae956b045c0cc4a898032005c0b4814a8f7b11643de48d5a9b24c44640803100c6504c049875f0362588402c83e3022e0f1446a8069268a4cb4094807f17ba51aa50cd4ff1cb20a1246dc04102f202a4a2185f12ace0da22b1c7850ac6325a20ec41d15320aa46c548d5878a01a40cc954500fe29ca3a7c223075e09b220ec2ab055a2a0a018c059131e1d3c0378c8b083a2864473803111a909ae54c8295147d00c60208a4700622b341368267190e0e5caf585fb04d62a241b482ad088e2ad220ecb2d10fe2cb4ac3898f0e9e016403780411916284c1368689193609ae11d80410086291c56688db04ce09acaf586470bf62a24332836900ee10744624c9b8e9e284c4c78c8b00b201bc0208a7b023a0d1c640831b19330d6413347358d6e1cd235dd3b10e6a3cdc35d896c992f1adc2624c8b8e9e322c6494c95abd6110a649ca17174a0a5c5be4c8f873a50b2646cc810631322e3a78a1719162cb443f4c8b97760a6c5be4c87808209b41cb826a990318bc37a8f3698fb520441a4c7b866a502a638d34902dd1d3e3a7848718e131e60a2914c98e72b5c9e98b9c98e3512c3a74c45973a03045df4c1988ee2ec23a7c059082218bc72c94810e9e588441a83bf181a1e8c9d087470f0930362fe85f10da12fd629d93c697c716642184b878a921e9c57a87108e9f23ac3a788349503121caec4a7b94f64574540441d90b6111c20e474f89221d3a523cb8703f2291a5c3d085040e41aa3a7d44b0e9e1504aec4b2d8cf226323a7c05907c655fc06280ab014a008caec84110be217ec3a7804307f22cb4017474faafe2aec06280a5015610fc3a7844496f32de45c34b8fa886099a5bccb8f05322de25eec0db005d2f6e14689ae97b31acc36b4bd38b66111243bc87723652f363b49388861b0c34a29495f8f1a160c4af474f8ab610c23a4d4370e921d3c3c24bab8be657ea1e6cae9079a1e125c2c75108892e068cf91b909aa437a5bdc25322e12d563ce86d6969b044455d4b4b8d661312596c6e91889238e3bc876b0e21236e46d88e3234a18448d14b0f8d821b1c3064b0187460f3a57fcaff0d2a44ea57fd2c10d264b5257cc47d27a5295e0608d7c8e0b04ec095438d871a295c940870494c71dcc140464584c6073a138c7511595090e01b83ef10a21ee432086450c4e090c12c8a62848709c48f8400b8486002a138c6fd15ea476a10fd49b0095002e138864f1c7a002c10f4af584265692566cacd0402081c8af4acda39207e48fa4abb8dd2147a4adc95b19260a546cf4a899512081c0fc91e8951346bc10091549013180c4044a47840241fa46ac8d5148e0a4c1488a88948f291c1548c988397083c0e54aa58c26189c8d84a8194f6453c100918694f7081c53d400f8cf6003a531c85110a61ee49ab907d0c8128763b48f5c942b0814a3e49e5841608148e049af81520a12245c0ab0cf2122c407496d821a1ba42a0851e91c3067c2bb85d091b3068c5bd48cd8f3e50ba464c5450bb51ef61e2932d0a7e0204a328a6d0f79206e085916c849f0dc41279170811f023c34d48138dea543a404c22711f116862d087a10bb918fe313932e83b3080434882590c4e18440ec8271102620243dc881b03b618fc1938ede915b116403147d78dd62aea3e3c33f079d1dde098838302c516763d4859c87fb1f1c9a943d9833e15dc5aa94bd0ab10af62f986030dad09ae00b804128b503a60748e82849713ec51e40e9a08603a4781825f006a0af40dd83c1078a07e450187fb10064cc43e981d91e9657ac7978ffc81d303a40e9824b1f5a3a0c8218b6904c63d2c0dd82711e3a4cc4462823b04d6574c81f42bda0863a0c1ec8f030c320af41df83c104963eb40a683af04d640e439b8191032a062c1e1815728a23b14a8a8f7505ba048c55e43d9877e0f041258fad029a0eac1318e831e9622b4308903e857b0efc1258fad07820534994426b87820f14327864d1e9657ac7fe424b83160dc41258ec502da09ac0aa8e8284d70af41b887770ede1d4c1ec824b1d8a0dc41e083c51d06410c019826120420ff4781826b26c257ac4018ffd0fa63cba1fec0e903a613ec78d43d984963b1417195a31ee90af61258ec506e20f040c583bf1d0605b40aa82bb96022c845968b18849703a40e9824b07fa3c0a125c3c1078654547ba80e903a6092c81c843720863a0c7fe8619006a) (ReplayFast.packedGroup 6 0x90c07288db042649543049289059a0f2443b424381ca17dc00e81cd07ca1aa407292dd0c26083c0fb84ab25be1a441214877934e4f949dd46a98d52185c30992f48d5321dc35448db997a039243bc4ab00ee00dc07285f7003a0fbc427885910a64c743ea9357011a4d740e683e303ee083c348829b25ae202c8f746a9895601dc01b80e507c64b641f7884f10b24c743ea808d0d5207dc10792f523e2090c14d880a8d5302e463745cf827a0d9a166c3e1059912ae07285f7003a073407285f7003a4c641078213130612ac1e789a71996427a255c983041e084c131909f2106332c66e443b8b7616e425542cd99ae4a2215dc92712a909d615d88da846723ac4d340e5859a0dc413a8609005a17dc30283e10bfe0f9407282330b520e841d483a7136e16c416b895512c625844d3887705ba10ec9b842338c1217dc1f083e719da1b5a072c2cd04ea18242fb80e50dae0b341f083e5046503961f083e501ca150e2d5844281cb132430485f707c20f9c4a1850301c61b442a18987139e271c1b88931033e0f841f283e70b061e343a5817725964ba496d920d0b9e1aa47da84a911461fa4072498787c224ac7d9898b1312160c96549438c1217dc368859f0b260dc4304802d07c20f941f3894325764b1427f9129130e0b941759229170249524c3c92b1316261c4c485550e95250e26493230c7a3ecc42793310bfe13fc4a18cc105ba0b94884833d228a231c0fe90ea998317fc87c82eb24360cf491a88c703fa47324a1c609005a0f9416b82d506920d6419e894305d644d49e090f29287497c9e091fc859b09d430480250bee0f842ff82cd25124c8c31e81f7109e21644298881100a4d5c6938cc11a56132469186d10a86250c27f911b05ca0bac91092471cbe25c24a1c3e725520f9494c802d255a3dec4a19221268e159a691c3e525320f8469192889a570f9494c83e1251218242fb86d71a471cdc7a692b0998318242fb8d2319821b5a691c3e707c233b62d68bdd81f2140a166c275059a29744c182e705da2f74991863d10a64d5c6768d2309fe07dc17682e7004a17fc72291091cbe43ac0fe91449a4718242fb86d699db00b400e83e50e6e16ac07e91351e9a451a5eec3e124aa048c8944b81867a0b5243bc3e507ce48cc918854f24550b3613a83e107ca21dc16692bb0c7a21644028d2705ce0bb492f8123226921de1f083e7258a18f442c88051a4e0b9c176926f024644f2166c275059a18242fb85ad0b621b5a166cbdd059a0f84965863d10b2201469382e705da49dc091914284eb21dc13a83e5235a0f848cf91c30c2e19341f7885326ae4fd43324275a3220f848cf803b21be048c8c183cf04e921de1f0919f19da0f948d6907b00ee0f848cf8b8107da21643ea808d0172213c42d8d2310ee110c8e1859f1ea239b434484470929348e4dd8b81805a0f8400e83e709924fdc5c080fd02d646fa67dc02d003a3c4a678d08f122d33b601b907a820300d40804ce7861208d266ec30912e5335e1b883c9134e33463d483d0999f1d4428144c78dd6131a666c4ff0885332e18f832d13261f5c4e64cc38ea21b5a65ec5f7003a073264fc61b03792ad69b683f092cf0e8c2ce41df8c52077a235c48507c60f942354309861232f44d34945866a2f341ac83ce9287327c4b3893c86132ad44a189a7128a4e841cd80290c0a385411b94450efe02a4a3f87a327120f1401685ff02960664a308308956b250c55a89a699830f841f285b108852ad6304802d005218146608cc305aa2ad46654cc3998200a4302833319860e64665c237198f0a34a224cc3815200a4660955f004a18142ff83d3079e1dac72f9445156a08da660c5ff16020cd4054956316021dac4638284956b0e6455a430b861607ca4a1c9a7128632f25e6c33502162f3418b4cbd91d632ee30485f70da132be3bc8280933b0f941f3899d18ee270a4a1c9a71976250c657942700521814655823720d9250e48b8cbd0f4651844a14cbf8f464e2265ec7a3285d32ee70a89a699730e9c9f2496792ce27ea65ac7670acd257e1c1895e92cf15dc4fa494392860ab44b34cb387ca0f9c7544cb1a8de3cc2657c7a328c132ae3d1839b07a5327e64f857d0b0627c264fc9390aea24da64ec22304d1326e086851c992f1ba48b24c8b8f564dca643c0e7236d31be012801d00dd25161f283e70e4e31ba486c68507c60f9405a8472920f241c15482911219241e4838297128932061f3896c88d719e42354bdd827e540a4e8c3e307ca19b4337847313a12cb605a9336956b25ec1e9443b88ea10ea523d115223a153c88c48d5a03e4dac06d866a8f7b17c42fe81d4879b14e42d04093867a531a018ca470062024c5968ab50f7a0f14b10805911aa53fc50c941d082202b431783cd16ce2c8650b82a317490f363d694a1079a4e22566cb6516ea0cb45af48d591aa024a523c09311aa1ef40188093165a0164a0e806f10fe01045238acd04b22b1651282a9183d2ad69c0875f26710aee1c782ba9513081c102927291b70aec5908cec8f7b024c3de88d580c6121434e47bd8062024c3a4873500b253fc50c8411031e17c42fe862f285e1e7c3de851f0a761b3a3dec093006253fca0e8059082228649c08223285e1e7c3d6806f008200fc00c85fd031209b41d78e7702dd1d26a6c94ff2bb1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xadc16687970a4e16ec2828b5b1376508c2d585ad0b26264c4e7893113860eec3718f31033e1c64450808d030a22c2166c3e307ca11d423b847d1372357c48b428ba7f22282110c26d04ce0e5c11c41858ce219b43b187590a4e16ec2b883e307ca04cc1ec850b0f8a02544e884730b56275c4ba8185061106b6157829b0612269c475897c811b1e5c23b866f011902460b1808b056e16ec2d2859f0b4e163c4e789bb1262270c7a385290266225c4e69423146a264c24784830776041448b89b90336026c3f7408d916a22a4470408b8482270404682450516022c2d685ab1279022e0468221048a022c0488939035a14ac49d4091811a09142d6828a8117027404b8037059a01dc14584c90b5a24e4295893b07da167442c89a70faa0244151808a851718242fb86d70516149c2d88932851716c449c425b8c1217dc56042458b4e24c20d6c59d134e0e24495408d811a058c29489bb0b3e02340b1852b0a52277437c85ab1975058e12089c0811b0904110808d035a27b40b1859f13b1058e0a6809f048a12aa04fc4c9005a0f8400e809f02c603f48884245871e16944f741ad811a08840d6824504b6269c1c785a5139d096e0a68609005a00749d5825b01fa0a2c19a82d48517236c176892684b7167468442458b3e02320d6c08d0442167c0a6809d1376058e016801d07ce13240d6408d829a0904110802d003a0f9c04689c102c602744dd81ad813e133407e911882c7058c4f0859d134e0e1c4c241638a4e27e42ce89a7070e262204fc3e107ce133c26d9286811b09042b883e507ce023404f89e713c631dc2ca899f13de1c6c799878d070653a204fc08d099208841f183e7013e025c0b181ad0a0e41d417684ff20c106b683c82ed09fe41920b1c0290c0a0f841f381630a0e41e485c8fb304760e2c1228309046a42320b1c0290c0a0f841f190b520ea3ecc122823b0716339c845409f813e05542648609005a0f841f183e507ce06b428384ff11b64364891825b0c362e7c1c382e705aa0b5c4d38163220106b626484ff02aa182401683e107ca0f9c46d912721ba096c7d9838705ce0b5416b89a7220e058e63b833713e5027e26483e307ce0b3403b809d006e0fb4427885b1102107c5b985eb2556132428384a9019613fc889409d87c20f8c1f392870a0e4a0a046c221013e02344fc89d5121a25e42ce89a708d60a644fb408d813e09041108449011a274c486897707ca027448c848b053227aa04ec90d052e25da046c2210482027c2248b5b011a26e44868972811b0a5c04686c907ad02360b18095013a025c3cd819f026615c41f183e505160a640d68891011a505423a846d13710236264857107c2023204bc3e307ce429c28390aa811b04cc019808d0f961f443e687d510b64cfc43d88590aae12041f68097231506b645087e711c206b4225834e82c7058c166879b076e067c09985b905160a643f887c50fd222840d6834f11c201dc225c033011a253c240416387c60f9c285850f251d027e2648241044215c42d5809f02c611264d3859d16b5058e0b189c0830b0e3c3cd819f0ba2228c467863c812f1e6c0cf9415164a0bac04b41638f360edc0cf81330b7213241f183e707ae0b340b18449251e142c2aa87c5030a53da224c75d089253da0b1c2cd07c60f9c0b184510aaa4a3a1ebc38f070e262a0b1c1810f360edc0cf81330b720f841f182cd030a1144a0a8b25231a4a0c1758a14813f04cc1eb83e107c627e44f3890313f61c6425583b7033a0e3c166844b0fd62104491816102c61564228803301964634941809f109e1d92225c38f0f1e18242fb86050bfe23cc3a1826d16f6258a0c2c2cd07c60f9c224844b089a4a3c0c28509116912ae2ce89a6859b0f8c1f283e72516141c94b42418a4a1aa2110c5250d5212ac4dd86090bee088437c87510da10886110831d0c1217dc3a886d10482508c328834306e2269c16689e313ea2654a7d882d1086213441189f10b4624da328c98304421d4430485f70da20904a11831d06e20d0c4d38811102a27bc32894fa902b15c4af9863d11de23d4418884b29f6208c4f385a3126920462b889992be618f44cb88f50b46212c411892c8ca315c4417882d119e210c426863d0b3e27ea31ec7190f1e1d02166c3e507ce31dc2cb83ae848318242fb87510da200b45c04221930612ac2928609005a21dc16a822113da13fc04942218c1200b416b835906920f8c166863d04420904328881112864264175906090230f8c1f2913105d64962328d1f705d643ba120c3e107c6493c175912284430f841f183e52332469c8b1907500ee19441208221102a215c50491a88c7b0f841f385070c7a20441f083e507ce0bac8329127226643c44a1c077006a186c123865107e258344274811a33a41e48b393bf237918f61f083e507ce49748c0909d23f6494c03b82470ca20884408863c90ef260c43b84ff128521de4c1875110ee27ba4a1c3e307ce236c49382eb2426141c90c492787c60f9c8b9850722dd236e1f183e721ee141c87a487787c20f942d6859f0b2610fc49a89e713c611d4aba475d912216ec283850f0eb91aa61f183e7193512ae26486090bee330a166c4ff19f5090e375831481cb090c1f080e511b6083c8f3821324aa4b3425585f7003a0b3498c92cf04c6076490342cd87c2) (ReplayFast.packedGroup 6 0x74a3b4085803a02123aec01d1b851d1600e95808e8700745a74723803a52c209cc01d02711c2e00e91748e0f0074ab846e7803a4c3a07dc01d01f51aa600e93d48d130074a664671803a4f3a336c01d2819198600e88f88ca300743914641803a4de231ec01d2629042600e8108822b007408a402f803a00ba306c01d0c190bfe4238843106220dc17f459f8b3e2322304c9cb138a14ac4df46058afe1d022f0c7690bc11246248843e8bff06bc0d88a7a8bef06ec78682031dc90d561c783548893067c2244275878e09d21c5c141071517ae01e8c9e8ba318545ea45a3841e2c9a2cbc1431515165600d8ebc8ab3006c7e24557803640722aac01b2031153600d8f708a6f006c77d4529803639e2290c01b2045144600d8ff88a17006c808450980363f82263c01b202912d600e8301285112ae0d18dbe8953164c25a44a7847627f2249c3bb21a11246222859b0861122e055880e89031e84a4c447786e60c7c44942438676090a1e8c13f0b2e513218ac3150ed20f42236c131190d11ae0da81b118f511460868a8c889b14b4a6943ed887e2f8c22243e7958e0eaa1f2c52111bd0c0630581af0bf2181c30081b320da2dbc18043558afa18f217fc35505fd0f8e1a186d287c30074a6194b087170b241b743658e0e1c2c3c243498c820fac184c5e70cc10b366f88b370afa379215dc4dd09aa49c20b8c3a102e10a96313861503fa190a090c03b02410a2e0fe900484671b9c31a41ad8076032c090c7bf07e10396021806e811715ec2c285811c6d00b685492a302ae445a014c01d031e02bc05987450255009600e86c30d9644fa00ec1ad003a009415583e0804b00940368946804b009400e828b054a08ca012c12100520094304802d07ce0f9463b82d70a9a15c400e83090516022c4e0899d0b1e271c166926d114a20c451594231325009604580e5051615244e3808b01ca0a2c2a38121004a022c072801d1382270c4dd8499059a0c241f3812924cd0486640828a80532964012c08b01ca0a2c2a489c7003a1a240128495121a24841f0402587c211d400e830901164dc414c837107120e1c1b98025005225fc49e89a1015221b2014ca5d0b6209a44948223125d009615d896927be255a00ec01d139200944b99473134e01b414b8916804b0fb44e4401d8052253401285ff03e617dc00e8121039a29ea090c08b005225341b28349024204a4072436586ca0f841f6890686cb00942ff81f3283a0d244d3829112e50d26475828a80530a2c184808b004a00a4302801d067a508c3eb810b13920d2407284c700de08eca129441015208dc1b28abc86930a2c375833d28461f5c1f083e307ce395c184808b0c1200b42a48547089a509433d89c713760b5c4c18349185e0e2c4e78f931f3111361458aa907c20f1c0368cf0866f1b8c19b444b8572124a224c5812ad90fb639a828a861306b40368308835b0a2c37c891707c20f1c0d6908f0e6a27221f0c23305150c26145894d07c20c24a1287d713260c844c143e18656260a1ecc6eb06310a2e14586090bee1b521ebc08721890e2e4e0849913390d3e72b854a866f126428842f9910256fa145ccbb07c20f942a1425d8f42465a12dc00f0d3509160d2832d19e9058e1c4832d109902761c1941a811b19cc826408b8a4a1aa404e852501160234ab789c6811b091404689c0813b171c5ad816312622704293809d06e20cdc2ce89a7070e262c3648984813b022c29283e107ce096c12e809d0a06038c4e78577033e1e34906425d9382149c36489ba84b7096c3cd823284b72704293808b04b632cc36489da84b7022c29286090bee0f841f386d70a06270c12d8583139d096e07183e507ce31dca818567201204b4389942305f21f9c3f5883711e61d044c589a12a2e2662122cb5b0a4a022c30485f714e216843684241899e4b1a0b1c16313821494045956f0482149c4e34241848226ea0b1c241011a058a120c08b0a4a0f841f38bdc82c7058c53689e6830b132c893409f83e60a12046c9cd0a5226ea045c08d0b8e090458f808a812f05b4048c1870255022e045809f0b5a24c2045c241011a171c0488b5b0c1200b416a808b0bee00740e680290dd6293412e4091812e0614048859d2846269c4c1831f13250616120808d0b8e2d6c04f86c9139e022c04b809f09921b241228395030909164c58337030b17dc00e81cd068a0f8c1f39211247e49142998507019a1aac5f284a6813f0234292809f030a1aa40b141858a4e14ac4f0416393b214b44f6409f811a149464b809d9382149c4dd4097811617dc00e931904c6149404888eb0bee00740e6834500da27a4471958705022452048c08d0b8e14943548b5a811b02342cf824116b60244046859f011614942fb801d2632098c2fb801d039a0d14475806d13d2238c140891e812302342cf80910482279c264809f013a025c01b825b013a14dc44683ec813f02342cf809113f616b449c8241030a2d6a048c5ab011b271c4dd824502c614a44e6814d011602342d289cf066e027a046c60904e1022e0b1834f0a4e023404885bb0a0a022c15b83e107ca2d6c4dd94230b5616b42c98993139e24c44e183bb020a1e3421f8133033e11d4242849111c226e41458916869f02444e3408d8122272404689c6866f0dc40c2c38f0955023604881630116)) (q (ReplayFast.packedGroup 6 0x4aa078d3ef0861023644b812901e2023476e8f0501fe3bbc03c8051ac423bcc04584c90c260fac42787b50dba3c0447f80c72c3e3a6c42887b90242053402887371e2e08041a440ff811a03c4b108ef32c4a3c0428385bf0b8617046ed8ddd112217242198efc811b023403c40a39d6e0b947b4408d809a07f405196210119028e2df85c30b8217146818de51bb62edc1a2833f00da37a46c38ea1048902360788db10146053c35a808b07ea06d43bf877b0c6a183432382b72c4a13dc01c80e30c2a01340fe84150ae216fc0c685b50b8a0a2c0a981711c8e3f94027850d0a1e100c1d385510aa606b474082c302de055c79282d901fe2cdc59781a30d1a0232201c433035a0b0c749901285173fa444696010866411c3db8e93202d05c61ef80f11b62028c0a786b501160fd40da877f0ef618d430686472c4a00e40718615009a07f420a81a702a6127c3fc87fb058606f20a9c5710b7e170c0c68ddd176a15d42bb83450672149c599817105a5053eb12808b09ee00e402684c90b7e170c2e08c4f05163ddcb1088b51ed2376c6ee93750aee3fcc43140a39b62038c02680f1063a022c26485710b8617042e281290a0629a468b80c70042103c38780390c2a07f404584c907d651f4427885905ca1ed498e87e51ed203ac02781df1016100c9ba814f02a6028c2494893ab7237a2410c2010c851e0e804816e8ea740dc36e8ff68e1f3bbc1458f648dbb141c9ba40518b7e170416680510aee15d459e45799f8658047a245279bee170c29385738a56378a293c5bf1be10e9e2e185c11eda577c7fd41ad8b8617047c295df206d03c61098f29011615c42e185c1277a04a4534861f2b65022e1d38129074e049451b81d10ef6064c18c86dd00f206b41018579074e15cc04585bf0b8203c42b887750eda170c003806b0a961b1c36085270ea60bac16f831f12de283c1cd931905a63b8a36ec57301e216fc2e08b151a8a15dc6a341ad80f256bc7c686132bc63e4c1d38573024a001c0d6863782ae39821a4c69106910e9e31b83a72b5e1b7451b81d10ef6064c18c80790ae6065c0c68fcb157a080c09593031e523ddc78286df85ba51f236eca3700f2080457a86372b5e0e9c7e58f052646094c8234637946e01e4100876d0ef61c441a285798ae603c42df85c115b22f142bb8bc28ae715e430e857309a61c3a2bcc57309a2132c2698eb3024a3f2a2b9d5e30ae63f2426e84d71d8604948154573abc618742b995ab1d8515ceaf195bb1041022e078808b0c6e2d22045c5bf0b82022c36e85730af22d6236ec5c10b7e022c5ab857f16a518de07885bf0b8218dc5a28b468c6f16fc2e085830afa387a293c0f10b7e17046898d110aee2c1a078c571031a03c40b74499807222ca1d3c5bf0b8620e2078c0f11e52038c0008e53206615c422187831d2d094674382511e09049e0008e8681e303c42b8818d02dd03c61d3889301c6578407883a90932149a078d5e101c603c40938579074e1b742934127874e03c444985710b7e06343bd85c118a2546c1d183a902de346c6d78127063e0cac6a78bcf069601b46628297157d049eaf080e30da6049c265852780023a02093c0e3024e11e60008e60824f17042df8d1b1af60cf409395151a9e0ae47bb43a781e2224c2e0857f0ae6149c31b8479074e31541d18db2874f0ea41d38c268c6f170c2e08e2f0752312a293cd1d07522fea23cc0f10ae6224c23c83a90b8230da23cc0f10a4e15cc2bf889306e2170423c9371063a0cac5e8806d0c6e1b7c18f8d508dbf17043bf877b29ba0a5c6644479832e11d4062847881e317040788dd0893b069429586df0e0903c644983710ae2064c2df85c3031a1dec46488db01e2312470e951b074605bc6ba8d151b461c840d2879b093a3524470831d11bd23866d185c31c3a34543cd8721034a12746a481930ef62134421883727060adc44b831a81e315c40c6816f11260ea41b883a71846170c6208bf70b7e232446d879b0742305439081a5093a30240c9877b01e2237e804831681e3170c6208bf70f361c840d2849d18120c74426884711ba0cf40788c4691b7310c1d48e26919315d42df8dd2916b3dcc2838f68912f074451b48938ae206340b944998b7e170c2e08c4d18a2126462146dd8b7e170c2e08e351c6e126471344798b8a1b742b985751c0211e455946dd8b82171431b84790db918de556857f15851276371831f057229241e542c38c6e0b0cb00849d1e2e093477042c38586097c44846379d2e394c74082490a9e18da448cef90a9e3c02446cfff0a9e40aa43dc01f00dd21de7bb82e51e091fbe3bc95868d3f14b4a0245f78cda1a7a254ce390bed10f609f84a907ee10f2088c7ef0222147242bd14325f244aa425c4ad0a3921062cd88a6905f3404682852719fd01860308e54905b1a240b748158b5a20463b2816e901f020c32d8234816702cc017480983462602236c71b08d911be4c7846f00c51fc602c80e48fdf146c76d86ed05a90d8e1b183ae8b1b163429c85dc87cb18ac53e433787ca0cda21ec5ad084610f2382c32d12a6565a00ec01d0e091f4600e8b0e8f7b00743de47cd803a54123e2c01d101111fe00e847e8f7f007463541d5803a0752231c01d08c50b0600e82c08f2f00745394765803a52ca372c01d0dc904ee00e813a8ec7) (ReplayFast.packedGroup 6 0x3bba03ac14f00ea0004019812080eb01dc03a85788243004c0c185ef029e3f2406596211f7a28dc02781291f1a01e410181a903a20f7c3d987c10ff620342e881df1dde0bdc30f8f650d6a048436a414f8026054c0c1412f85f21f72051c04d0b7e170c264882e811b3404682808b8a563422028c1231d91013604580510026060c2f782bf0ea202340518197009a01e451b8415025e3c047828eef09aa00ec30983f1109e21443da87b90dba3bcc5a885f102e1013602680a3029e01420cbc0a30116004c0c1875100a2013427d861d0dae1ad40a7caf51dc5028e51b807903fa022c028801303060afc2f7814f014639ac7e48fcb032e17c45a88fdb1f7a280c45d86dc832f053c02680a31eca39ac0458013030601e451b81fd0c2a10543a882c70df2087c32140a3811601440098183057e01e451b81fd0c2a10543a896110bde013412584fb0c3a588437c86d70c861ad445c8f731eee028c3da86dc82a713ecad7414f946e01e40fe81b7011a022c009818300a20afc2f7814f20561354128900e829f0fa451b807903fa185404680390116004c0c187510bde17a41f8900f109e216442887b5100a1ee415286f9029e0b1c2f88b510ea6097c74086dd1ce1053e51b807903fa013472e8a031f0902360a9808b80a2022c04682ed1b61023651b8079011607f40288129029e3eac0468fb11f72133c0cb81a71f41065e00981832c4210e47328fa309ca3ea20b8c2c70df22082045c12f00a204a47828a37029e3c0403c8013030605c427d8eef0c26022c01d84cf07e2213c3da86dd2c5905c6097805102523c14045814f1e0228dc0b884cf01c63ba400981830efe1db42df85c3031a17140b6962d0872394c2838efd0d32055424d8e1682e33c040948f05099e170c2e295d91e023bcc78b8eef0dba185c01d8ab4829f004c2f78182825f2bd4028c051009a3d6c009818303261dec35a8079146e074418c930305a604bc0b88ee70ea20d640fe8f41029e18747c68f9d04924c8a0a7c6b50026060c3b6877b058e1b5c2798710825f01440268f5b0d6a1dec0c98a3703a20c6416a801926063a9c16981b50026060c3b6861f2632053c3a8812f0e2223b20a7c77f0b861dec2e2814f0c1a576431a414f8eea0634a67404d809a0b8c170808b8942022a026c2b700a206b40268f8715ea13b207fc013030613cca08404d835a086c03c80510026060c2f78f9305ca3b9c0cb8193031a013407f8f8f025e2af4267814e825f014473080330026060c2f78f930c3e1d442df85c109e616cc0a680412b764c647c6823b04c63e7426a812f1e8103fe00981830ea203fc2798639159503fe07180fe843706b417282b70026060c57a82bf0bde28dc43b8f01099e053cb1641ad811a054e0a98006834f094c8074153802658440c1408d80023992028ca37063a064c02884a105be0ba4794812b0c3e01e40e8831d0026060c279808d02423d8472e8f7f04c63cf40ec8f848243004c0c184f30c3e1dec0c98319035e1dfc3ba818d0d6a2b2c16a82d30ea200641b6931904561f44b108232811b004c0c18a3d0daa1ad47b0405180a201e41018a3680a328dc028808d05d6001a046c0511d36004c0c1831d02e21d443bd819303a20c64046812109f63bbc01d8f0500f2105437e92e682431db43bd87110da5023618e81710026060c3a885ef0b7e170427985b3000e053417582df1ca63c0477180330d6a1b5c169861d1e2e0d647778ee109aa3d4a028c31d0ef6064c0e8831900a1022e0008e5280a30c7400981832606584439c8ee305b63ba2009c08d0116064c0a980e3002613dc0954013811a048404584c900a201e451b81fd02a640147ad80e3036e18542e085c32bbe3e4c06595c702e21dec0c981d106321ad416983591e820f7c01c81a71f1a528cb10884f10b23e3c98e8805009e202c0de821b0025054e090808d08f10486046877b032628dc0e8831900f201440fe84150116054c003828b0a0213e498181210dfa342416e8f65007a4b9a0a9c08d0ef6064c51b81d1063201e402881fd0c2a022c26488af05d6571c40180c70fc623fc62786b50359014651b8079011a01441a48f290942127c0ab81531f1a080c04584c90ef6064c0e8831900660e9c3ee931d2c42100c7de82c31ec9054e046819302a5127e1a48f29011a064c0a980511cd50d260288eef011602340c9850102a756ec095405182a600ec00384a100f2022c51b84f900a23c120a9c0790c26023404584c907e221443dc83491dce28dc0a98f9109f23c121a4ca3703a202343bd81930632128403c8613011613241f888590fca0fa41d3815708060d2472e44039e52022c2b885c30b82577c281861f011a1dec0c98319035e022c3bf85c3031a171435a82d505a6006401081cf081e18d4306822b2ad2151c16343a781d6031c06480cb11fe39047b94349894201e4309808b09920fc442c87e5011a0324a0180eb05be18da161c2f703bd054e0468ee700f2184c04584c907e221443dc88590fca213c98e841504063e443218f052c423bcc27181df0646054a145c08d01161db43bd95fc848b216c44089bc835b337c06382d5189d05c60b881ad1d4e0b9c75641ad85d60bb47c341719dce3a6c1748ee882a73c04b0d8e9a829f141c36e885f2b7d048604584c91f961b7c7bb40ff8326))) (q (q (ReplayFast.packedGroup 6 0x9dc276933700fe036c3cb8041096d025611d8255051a21fc03884a704760954475828d00e20f1404a80a900d208bc142939327e217ec11b8fe300fe1c3c24d932d219604741ea888887b7007c1ed465f97762efc5c48ad70cbe2ee212ac07104aa1dd2448cba526e22ee23bac23b00e208fc0548301078a1dd444885b102720afa448c095054608ec1d548899032082c150485f8f3a06623bac23b00e208fc04a83ad054702a4034822e847b03fc0f94111a6f60442038c23d047601c4836423d847a233411e947305450f6e00a877486bf2224378860c854708f433d8301012a08ec1af8041041e084c39a87cd0d4650740138021031e0ed41d6945d0d3a50bc23a87ab0dce04ac292809506e2217c1ed82a31b12363469481a3111b1b84191892487b72a0c594888c86bf025411d83b5075a0d7ca3d823b012a0eb41da806b07b62aac3694809834620243ab8ed8911b4dc454b4877818237ba42fca53054633ba038c041041e0a04038931890a351143b59388847b08f411d8f9a905f372c416c599088920866e58542901b0c3420846ef8de61bbc306423d80da2844406821507aa078c11e83d5096e41b418080950476518403587a3045e0ecc9e5849f0e924cda117c301078a08bc1af81090099203619f8a10896f1254ac584b690031efc231856c84971e74180870904961f4211ec0b504ee1254ac5823c8caf195c02847b791124ffa3d9c7910f2637b23b6c7090e1a01421edc30104ee08bc3b6434d8cde4c02127c35f0755025604a824f04764e4a12ad4810539025611d8095069a203c1278b690f8e1f649829332812b08ec12783010f6e1a74a17867b08ea1e1c3b387a50f561eb43cf87b329d60104107806d26321f3435185f3012a0624573836b01a60f6c12a47c19a520c8c6c647b784761f1c03680728f67084c127478580f602da255c76f0f021a6a12ac24f0426095459482a3164636246c780870b0612aa3bfd53f02551dee6e98c0316610f7608d804c87b70c04aa387cc86170f6c1ee928a84b318c41854257851a1a6a12ac25904ae09548524259a12e0964926429d853a2c823bac0210f2d0a7e02c806314310a7614e829f15051db6084828a8ea700f410386250e73184c8d84731823a0132392c6132669093e8b8824f25fd1c3e08f804c8e031d9402646df81a600ba20cc1330e32106236ec61d09d62f6235cd17d0b22460c4ef91808d6f042409546af981e2fb45f883271a111a9e231856a8d3354442a8468d8502057a344c195018919a63df856681df00cc3f187d301dd194630c95c68c8f032c72d464384ce0d7c1364639a4e2055c84e401190b622045b98011094918de54982971b0917be08a851c8bd310b401745d18c9a4d022e4c08100fa064a2e2d18303f24752126ca3f15060a4450b4249849a092485d824724110926124825f2115170e32b84308b83334c54145bf97e22d7c1558bfe8b6b05140174591a0de46140ab90d28af310ac2b4456385ca0bac90d424da0ea46ac12691628aa7031479080e181c21c1a2a8cc3d186a14ac61c45278b0615d459a450f828a05040174405880a3cc2087c10f01c114360328139009a0294373816e89db0f0c085804c89430ceca6d449f878a4cb40358764893702a4026449998d2293a245cbbb142e2ee46348c18885312b42144479845e0514a489338885f135c29844158f4216442ee44038a2e15742af805100024d0a1f2c7a10b4a17721efc58521210e9e086948884fb12d4143405f80be016c026414b8186042c19e9423009a1d0c10d827d027201fc0a5436d80fe01321b2c71b07061d2a1a9c13d073205b21a4c10b179a0efc0549445009a01fc06d872280c31de4317848b082100060008060861b00041f242f9800220b2178c00106c90b0e00086b8857f000463842a58002158a145c0012a850076000801c84fb00041864231800208c2129c0010cd10946000870084970004217421f80020bc210dc00106a5077e0008e288277000409d41b780021ada0d6c0010d5d069e000943a8333000457b419780023bd20c9c001269106360008e3283070004aa2417180021a220a7c001273d049e000827c8243000439240ff80024fb2067c00111ed028e000865080f3000439840758002033a028c0010f0901360008198802704c438d841880133a440954007867e32e2000c009000e000402685bf0b86152c00984f3030501360c98ba9024d000600480ff00a200240948001009a004c0c185ef15ea40ac78284d504a23eca003c009009a004c2df818d00ea0c7409481230686001c6828cef22a63a1c1b8815502da2c1203ac6f90002013400981830eda1dec2f780790e2228dc20a8613024a001c01d89051f26080ca6a4009801201d42838121014601e400981830bde28dc0a78f00824301e400480750a0e00041f48013030612842f48fa710a21ee42f78a3715ea3e447c94009801258847384009ac4201e400480a3029e0484779414f800201340fe947c824301e400480010c2600dc05183f110a21ee47c88af51f1d03b61c78b2480eb01343534001829e39ac00981830bde053c7e4800109fe3acc065803309e613240268193025603b457a933f1dde200403c8a3703fa227a000c00100ea053c7e585bf0b8620e40a78079082a28dc026876d0ef61be4388849915ea) (ReplayFast.packedGroup 6 0x22d65ac837f16391efe01b90768e731dc43bc877d06bd1bbe8c990d502ae41c2270c4e11599199639c86648adf2d1c0438aae83732ee45ce8bbf03722b5a198c7bf0add0c9645a892306620c9458b44df80e2137a28ac6ef11f502565d28bbd17262efc04a8ad6864f1f04193436d80f60db2193cd0919b20c9c67742a58a2a0a9205bc021016e24aa4e1ca01147628121c7c857071d17062e08d888e734d641f7430987de0c2439c47b7abda1eda4e0c6c50d9a18324dfc7ab091a5312126c24d1925250e33d8942937b19ec3e2432f865e2e945c4832d177926ee50b8ba5055e2eea206c063081926e649582d4936f403c91e447796ca2d845af847716c526b65ca8ba7063e2e2a4d5c22f0765269e40c90cb16cd23862808ccc865f23846c6832f19dd138647084e117e110364d9840d1d3a18bc18c49a18d0a02d41434889885a2222023c047087d158e2b191088e7f1cfc24a499f92560b5a4ccc7792a45215e4cc8d8f072a2c8a064c0c9019648c2120d23322860b948df4185a5f2090426c818484834be41208856933b4b347d991c086f32efc5d28379173926661c48a6a932f16ac22245759b1e36242ba8d868c7b56445308d0a86370c6c31e499583fa4aca18dc02706360132215c42b120518163029194905f20bc21f416982d201324c9c4630add262ea408bdb17052546348912c851f1de414741df85ae25440ef492b81ae24aa4c4c7711d7d261e5c98c45177926162f885fd16a90d6e1ad8169075d260e6858ce503722c12148c29116f125fe5b38c3d0c7630ea4bed10d230e0b9490f474f8e9e099a18dc31b028a407a4bcc28318b922ee72086b501b6035c45d82d2852b34245c4863b1a0d0a4614882ab052a31824bbc26704da0e7caf54657901e0e5caf546538ca6195a340c6530d0211fa4bac3a3295d25ce2f994428cd308ec334496f851a51145c145c38b8639ec0cc49698bf60882148ccf9052231b2051c6c70145258e49882d68cb3196432a876c92c324c480f494f807a253a1a4c3c30691256e95190bf02aa44da4abd0c702aa450a0f5c22703d5255639e815b154d254e5df8b9d17720d9456b490992b62422245c4750915232601b88c8929f00d401c905e929b139c2224669901e41b2259c4b30cd1251e0388be125f62d9a49fc9ab127d242e4f2890a928b1aa41424943aa4e1c2a141d59b00ae5664054828283d707ac30647cd8dde1d8a302c60505da0b8487d4605a44a0b9488f41ab83564c9479a42898b0a0a2221ec485087911b61bf846c848f1e34302402586020092080c24702010b0618082c08f8b56243e6472f8be61f12395c0712ba519861808660856b01c415a42b380e20aca2bcc19f271d10a63978428828f051c2bc4479815a11e224dc3c509351a7e3c9869e8b2f1cac2cb40ff83a203fa49ec395190d09461e2825085b3097c16c45cb86fe172a49cc6f51489082e102820b23891adea0086b6899f24e487f84cf24a522261808888927701ec03f81929273133426d9106926f10fc21885930889093612682930552324243dc01710f509d613a95911b1d24d61338931047124ce6c38b232aea363a498c26706b209b2238c78908e11d8eab08762925f0e7c9b58cce8f831f0418f8b0c925b098c510492b81b60132494c037124f39f4a55935c924b0c0438344c1804e0514260492396560ca4588492197362e441938ba2921b2c144868b3a86830d041d744bb85a212ec169491f9c8a246688d919105ca4882253c4a71be1245e6c6852d1b052456599852b1675045608a851e911319b4444490d96362cf40608b12920f2cec6fb93d31ad51f7e6fb8b3b0fbe35aa482c07f0471240e281818314d10e3e5828cef071e342a47fc2751415206e60f8c3d065a2fca3dec6e91d7512aeae081218f3e12acabb87bd02421f423ecc0c300990d7e1af80508f4b1e943de41f19036017c24d81f089eb1f640da836e811f01c43d2808e89c30cbc4708c2c821f138427a810e8b8b26b42e248f9986630e42968c3c91c30cac1988d0883f707ec8bd9151040646520fdc8e1041207ec8f144c5830613120a0c1410e451a66292869887cf0f9c1da48f789da020439148df8782237a47ac98f191923beab984c30ee903fe0dd80fe81172ff40458bf886bb0c341ae452791da4892166c2cd0a4e2cf42bb8dea91c3474c0fe924a91bf143c38748db860205cc0ba803f0ec90e061c08b028433086410e463d878618f4017804d01b60c6a2a9d57f0aa5232601d9058897b12f433548bb8782013245acae115a20c9c56a4711ab761c42459c08108c610c227ec109005e01d40954047808e4c6c27e8440915f2e645d7832717ad227e21f84450b1e372a44bc53b035a1bda28bc51700a1222632e860c90ef01fc11b47d98c1a0b3c3834797891e31fa147c7710f2d01c6147807104761f644738a130f5a095a3ecc28f00e25204a1c428f851e51cc03680710fb10a3e036887700e20a3a43bc07127091e5e32e86ee8eeb1ccc5d644b7836e4f8a253cd671a7621dc682435d8002104a14ece3b14ae354a132c1ad0daa17c437b40958dc20992038c09500e20d7433d944110fe0a721aec071094e025411d8cc686931bbc02842558ee20d7418b409580e20c0411d825500620a3443f8095128a0cd45e6834927960f549c4876911f6)) (q (ReplayFast.packedGroup 6 0x5694720813527ca18b40f5897d05c2247c162831a825f04bc064861d09ee140403084fb09d632fc09ac12b020e042c720806d2b4a1e5c0868191030e1324a408c0d0da207c49c382cd0482082c09a808d135245e2097c0c90c3a13dc28080610f2e13ec275812e847b043430482cd028e0422105c8190ca104be095810b021a041c0c8818700da01a403294812b4a3904316812f0e9a1d1c11e835d03d61ae453d88190ac507ae14a808d24f104d68c2921d24fa442c4c89004825f041c0858e410da21ac405040c989ee1404030806d0f2e04ac0858107030e13ec27586c92b4a4f24720856b019233441b5827504da01c423b812f12b62bb4a15832b185104be105924881934f2403488eb0143061c1da83af06de06cc114810880c3018427d850100ca01a4180881080c3018427d850101420d141a186c3067a29c408e8135025e0c0406493bd059a07ac1c7891083d75204ad189b9015220d2097c11d01420d149de84eb0686018428083b5075e04bc64c80690602154a09ac11d01420d149de834300c204d49de81ea819313ec27595732a3e03220a0c145028107aea40826d00e216fa09ad481076a0ebc09780c501520a42097c3c10c861f62064c4eb0a02577447281350e45028603680a08117022c2a889188143018430e86d1136a13dc27d84eb0a021e5c9de94810c3a1b44358860b058e019403486a70192023440c82cd22f20c6c4ff863b0df637dc6f48b3b014255d2064c2cd0481018627b84fb09d61b242d0806100da4e8c1a389c5021603241e186090a19032607483010a19018603680c900c213dc2d086c909f613ac2809481277a07ac0978347138a042c03280690f6e023440c831b22f2471418289948f6f0d1ca408893048104be0f593bd29021b24064806109ee168436284fb09d6140426489b1048204bc8bc831b0062326a18dc8191bda18ec6f7412f852a02348a492ef238a48e428280cb025e337a120c241052a4bc20f5d3bd29021b24064806109ee168436284eb0a0218743db8347138a042c03280690556182418d83470c1201a44fd948104ce154c41f81eb018612f2155c34729020aac3ee8893836a0c6e1828307063602a441f47dda902302c6f642ab9a3e2e341558cf68f6f13dc27587b717ea326c37886fb06d11ede28084f70d92168406480612902385436289b113f64ef43db80711816315a3dbc295161645140ab90c8819313ec27587270cd6159c2198f2080c313dc2d086c50d9213ec27585010c3a1324a4083f70192385419a833f0f462da444987dd136209048bc89fb17ea326c3b887790de20da402c848700c21edc836897e93630cd44d847dda9020a54684914925de471497880cb19be14ac3ee8881136256fc91c48939126340c2bb8b049127132428084eb09f613dc36486c50b420fdc0648e1516d2520419a83bf023a26c444982c517ea326c37883691c42121c79049b199560b4a449cc0b13610b164fe889281931874a40811d1faa01940368347138a0bd45028a01052a02348a292eb238248d40648cdf27320b12500ca01048245e44ff869113f128161a381b5060a0c1c18d80a9018611044bb898a86370f0c18d4a019362224c60589fd8a563922328c241228646fc97980c90ca127ee038855093f3471c8a582e524751e363c685d2822b009c258811482233b6c08849f783c253fa1f5c61307d5022e5f8808b26e22ff24facb6316ee2d840608b7493e7134c92949c38b6e16ec2de8e04932b07e48f942e1a4924614170921c928325048bd8207249524ee49d80fa928b09dc3c2491ba3c226548c94911a23a464c1729222912f0b244e1400b8402002a0c2c525030912f61808944887b0c0421e4143828612f23d2c4ff14791cbe30087a48cab0c04397427b8caa09ea36fc1b50dbd1d963b4889689eb062427a42658ed209920a5c14b0fad10662be84188723246c488437b93e2056c0ac905a82e71d940b9437587220dd41bd8b1892b73004572858317f900b6016895a93e343f49248157212d1a36146868c81b70b5416980db27b90e061ba8ce307022fc213dc27b2a9526de0f089b283d3549c0f487790ec51ce63b48738928326dc8bd44e9834625020dbc4e9036d27be02281968d0f1a1c68340e580ae03924e1d2fd005d00b64e1802c93db078c38545ef81aa17ba4f5c02514a1279e5298d070536318a4f2cc0d06d10cc6231833093c7089428b4363875e0f041b149e19baa18ec6eb49df877e0f149a749d78b7a55321b1c04d06c6014239dd4130e750b3e33082cf0a2d1cee4eb80630be21cea4e1c15902b6418a149cbbf18e62ee2135c26b055a0a4c65448b582ae056c88f4517896a09fa1bec8b506fa524a0dbc1b70a2d26ee53f8a2f1385107620e89ba93bb33dc1578d1e93b733946778377160924ce4998cee93b333cc9b88d1293af504c031866114aa09fa4eacc79075d274e5298cef055e341a4e8d30326f6140a4e7ca17177611f45dc455d8b5a5402059c55d00a102be05780b2939b0dcc58d49c994720d1a343ca5308fa34120b3c1670099157607f86868a2f2fbc2ae851713911af6a8a93090d7a55024e5c155219914f629e840e939306dc9f449c79062473a4e2c96d268a0d1a1afc76906bd15a609f856886bf1dc43bc835e92cb03744b2492395a22b6c56e833715a5) (q (ReplayFast.packedGroup 6 0x1a40d881f301521c1c3af95992406043a0f9c06d2b3606c40328743064a07cc98885fd0c62052c291432580da566c0d8800926a60c5c49588f708dd0c86882925109aa499a031c06d2726018a0a5c0090e861312031c0c3023e01b4034806500c623ac4c581b12b36237c09a814b063752044b740638186517c0368063077e566c4c54063890e5204036807112fe00242a5811f0252018c53d82a316ea2dac5678b7116c21b84aa740638fb2030c00481b100c605043a18135062f1a2c9a94313862616042bf8af2862731642c28aee84cb099402842e197962b7c5cb8bcf174215ec19b4231a4ae0aec8854075823606cc03a83dd0b6a08c2151c9b30fae152a14ac5f114b50a4639c852281b71ad406d4251860204e2004c30100ca002407c80691029082e3f980ea83db47b4591408d93ea2d7a045c65f16cd020629d810d02550026a40808b011a0c04040818f014a02a40368723079e002408782c9014f2e0c134826d12e608e2004c081031e022c0468301014e029407d812b0a8e02ac29d85450186065400483cf04a1020603695a50102023413641c7a7ce07b2040c3010416071c045810b025613b40328069078613f404088e0841701b49c9808b011a0f3c032830104160a4403683c5127625e2148c06d1451082e046806d00d2071c180808b001204ac08381091c8201c42649481170611e40f684770d92292c4a08bf30642301a0e3c1c700da0234ad2826c83db18b40f6897d28560c944bf41ed852a0e0492541c7a902151c0368069011a0c0403288df024a022c0e383cf00e225fc270910d2496461c1768380811b0a44046414794f6252a087c313062e18c4a2c40f5836a48dc383408d81ea0234045810f054613b4036806501ea022c08782a3028e02341df804d020e01a49c4876b0e1607b4062847516de04249968193072e3854004820b01e202141318a7a854701940c780a502562dbc07d4147821e03d4036808b0012051c1e2877d0ede1e040c8812b06c6150c366939112ed051e06280f516de043c0348065011a022c0048193265a13f40a389d5041710d421541478b5610ac2a1410f81ea01b4046808b023e126c10584ed014a043c9c4876911f6168c4b49458821f01a4046820b09da03d45b78707011a047c1e187d900d200244cb8445028e043a105c08d023e126c03680f50012082c1df870f0fb23884052843f126e195c2f98b8e8417151c29d80090416065405280c301560946a408997087e24dc3d885fb0c061bdc329420b8012022c03680f50a8e023438780c508ea0f04292820b042e098caf684a90a860c6a105c0f500da569413340f580d20234045820b04a20a8c085846b09da03d409542a384a2082c034806501160a8c65f9389018a55fc3b380a5025603ec1d981b30c02181c2fc84f48547082c034808b018632fc15189ab10a10a8e046820b077e01b412888eb0116030c996806503da3e6c53d89a684a3082c1df806d00d20194046808b0012047c387849b0fb238840528cbf27121da43b38251014a11ac47d87071d460e2c1d9425183da10fc49b85f3288629ec3348b6684170234004820b0786042c3ec832a8417082c128806900ca023404580c52afe029409580fb0dbe06cc1f3425180da01a4046800929020b843ec8b830602094408482a30106150c1d8420b80da0234a40811f04150cae4cb83b485c30f041d5429390320b8207ac0f50e0d0a462a28796811b0234064c06d2b4902360468065031606240c3808b00123c8465f848705222dbc13387431276372c09584f3088502367908487031606240c38009060205043a183ab075e2084133408b95ea022c13681290f2e022c00480c904ce0efc08e808d09361f640f5c657087d0236045948100120324133821716de0e5c70a8343066a0efc11d806d00ca04a426481891e4201fc23a8723030630345d588c70442286464d808d094e24340dc89070f9e14ac2b9883b1ac9023614a808d13390326004808b023a048c5b782670192126c14983af078224c40f587d912990a4e1cf875119290326045800904ce2dbc09181290312062c321807f075e1c8c0c18cce81170324a40808b06860cd403693a107a630343b588c7135e251a064c30101160d0c1df800901920314a2580a505262eac49b429381160efc0648009132d032608e8123025200243ec81410766333c3a889650885022e094879700da0474a40820b05260c04195812902460cf4036806900ca0c740c4814108c63c84064847509ce2714038855113160c14045891f070103261e180090a060324481432b80da0474a40820b060201b4162c141026a262a149c009076a04744cb80c305890a1ea6c828713422f9a078c2931711037606e80f0864b0dd41c040f181021594078431b91fe224449088af064a20ec1c842e18c5a2242148c29107650b161d583c1009a0a461808140850757641b486f117e9082e24d8b8283d701a42a981410fb1051e0da83af06b60b2438384ec828b0ed449883ae826b01b409a412f80da04bc09ad59927e20a0c24d85fb10ed04be0978995238904be103820122b50326036806909623b6c3838723265a051403f873b127101860368c7c8013140427d84f700c2002430e84f70a02018427d84eb019204bc034812b060204240a3879702160434083806d2902) (ReplayFast.packedGroup 6 0x8c03681bb03a20efc4c5805d0046062c0b7812900da0f0c1df814d001202e411d88412b7656949db81d3043a150414c84bf2c0a3c947728e991dfe13544d64023821e01b4034805d00460464079807f014a1432011c06d00c24e4c02e80651e42043cabf812b018a01a400480a919720d4c47583d50046152c03881f307fa29ec04640a980da03d2011c0ab0152576447a80230a2612ec070406180ba043c580806100cb019402e8009018603240c9821f02ca236a064c06500ba01a416080c300da00240648301027220442768a3d0ea21a8447593f11315032602e80c3021e01b4a408b01025a04ac08580c9106904b602e80c304a21c3a087c10f018a02a40369481128e019402e812300d20b040369481074620d2087c11d00ba09443ec40a5836206bc0a3407f924a059a02ec05d00fe1a2202ec07f274a01b4a40805d128d025626785e480bb04bc0369481012a01b4096818f00d2019402e812b014a1b7c0879599001203f40158189290220d470a83d5079e4e241cb876904a620e449f8952825b04b4054812f80fe0312096c06d2902251c195807f00c34e9403040a18c3219dc501407fa90201fc1df83c5014201b45c140a180ba01fc0c8800900da028409595bd01d21dbca1a84a90fee1774725826c814301a4004948d15ea01fc0c88781032a1dbc3be83c5077e09b41b18751066d01fe061806900fe017400480a1021a04ba050ca81018601b403f805d014204b4086932d1db654443b49389026904b6061806900fe0174004812d021604be0cb812a825b030c0348009032e01fc06180a1183611d402e812b020e061c03680690012520445d812d11c64f244758b830f8a07c44c2818c825b52040c386d3197e04bc0e340a181860174050810d2a22326c376830102950326036806900ca0c0409640a180fe030c064847504da00240508e150c95028602e800900d2065c095810b1176041c0368065025e238c9e4870b0142566436386c104662dbc133860d045a13f2097c371052a1b4c51e916d0e9a177453d8292825b13f4112897881173aec36b407f801256bc08e87d9018601fc0368475023a0024a40812d066a4e4c0c18301274e4e843a181410b660b34097808a83074e4c1a1833502460174004948112b201c44ae818302822f243a883b2830725fc5f988f9182d04b69c9812c826b0c04162412d823a048c02e9481025a0c040a08455131604d4182809300e225fc3028bf2825b093c18d40f5a902287a067c30d082501fe195848f16de030c08e804d019209b4133807f0e46060c036892b0e8611d40a083af06e21d443a380cf0cb2092c48240cf80ba271408e812300d2019418e80092902033c1928839182e2762067d48104e60614a0782410d2221cc15540a793b607b41c389cc80c74b4434892d280bb033c9d2868900da01744758c7c80bb0174067957f1e423884094806d00c60f5463e406380da018c06780c5014a0494034957f025200242a581f314f606bc78d83e1043612e441688ed0aa50176067957f1e423884036948100ba0256475883480bb01b44a5805d025a018c06780c5014a01a4abf812900da1494004948107c20a7c15183d5287a025408782c901ea029a151d57f290202e42a5848b04361de443e429f80da00c202ec12d290201b403180cf018a0294abf81290a4a002405c8f1b07f217c42f98a790442017449a848b021e50f404a412d80da252c03680cf024a04a4add812d2afe0a7c1ea853f0546002408784c3065e0c82151c06d025256ec096829f287a0f542928094853f033c03183e1001201b4062812500620294abf81290a9607cc151821b0972209c1908769289218b210dcbd3087e25dc4b98430825b00245d940cf80d201940678549025201b40318009025a56ec10d8299ab4a12a210dc3c1078a030c292821b12a616641e282988437030c14f8298825b033c061811f00c604b4180874300d2019403688df0a9204a4add821b090e00244bc8dcb062d04b609681290bfe030c0348065019e01b446f82e100da04b40949599068f569453d412d8602033c061806900ca04a403688df025a0d1c4bc821b8436407ca1143478186047c3a1806d090e033c2a480630012372cadd831788860a7e2d995a50ea209b2096c0cf0a82030c004811f0e8601a4032806d11be013409688eb0a92018c14f82e1a8461f5ca2c85fd133d0a7e06184750a4a2ecc170890f2b760a642b889230b9a228c5c487e9275e11241c38b9a853356941a340cf82520024243848f0a96043406783c3054610349a98e5703620c5c06f88e50e45033e031806d0252121c004848f0a96033c086948100ca01a40619599053229ec0d78f1b053e20d214ccbb9177a2ec456b8b7d17762ecc4a58b930b6e1ecc34f866f11be1b844508b9d2b2a0a645df8e1517490a7e1df8e1528861f643a185f30b6622cc22140cf821a00241e280a906021d0c14f831712f2089439181830a461da43b88779019e26ba1a3cb6f0886099c46f95ea866f25dc221432b801238541f1431393f21a448bc4063862601b4a408063015223ac5c14313825201b4a40831307aa287c031c06301890c964f08bb2862752040368063023e04a4004854b03e60a8c038897f131632fc6198313272629ea189c31316ea2b3c5b88b61033e1b8447e41f380da))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc45287570eb21c5c38a88dd0dfe1cac308869d118a11d424287f91b02189498f408d80524d3cac3869d08ea04840b18d8f011a0c040be86750e5e07d423f8d8283eb362429285cb003e355a046d34f011a058c9a79587071e2a0c591819b02fa19e46c0869d08ea14946c78c910f1a101445288a3082e221c3f493d31aae151c6c182892a5a125c63b8d8682c74d3c1268345095500a60b1934f00520236a348d8880534d3c126800f0052023406c4029a69e0934007802901b352a46c74029849a0ce42e38029279a32440be934f0e6e079c591893327a63cc46ab88a502921ccc443869d090a360420684051db6105c571856d18ee164c24b82891b0500a69e6934f049a003c541817d060211d405f80bd18be363c090808d0f1217040f3833910ae2c8c20c8d8720ae3224211802901b102360898163279a05f469480c11aae1f0454181211b12068c9c68d830e6e4d3ca688cf5011a20ac499813d28f5058e126934f0fde288a090d469269d044e9a781f502fa09349a781a50226003c9e6832d0242086454e838902c61274af98847109221140468a9511ba22a4467844d152212b410d8b2528f211d42928a1d278d086e2c18a071d7e1d9c10d4219a9524d3a090d34f052e0484a548cac82430a5c196838902c6127440495f3109202346508ca5115212b49a781210a4a55dc9e34121854e236457d847520ae3afa089c1a502fa09349a783010fde048414b834500d612ac9fe8cad0a4a151c2a08389194230bc2bf831f2a1a31d438987190e36508c0898ca519061a742618993086a55ca090d34f060208640908a9c84334d3c180817d07121cbcac3869d0cea11d410c8b250afe11fc5484219a69e05f434e84df2b0e11d433a872f0e6e0c0418e831f11c6299423f852528462a442e586b514ee2b2c49841f3863e29920bec17d14a5079e39b81f306e2086c0f3863c83e7137c0f9871b1aae0e740f3821a83e709349e68d8903e62a0c0d18c910f121cdc9a7950d130215c42ba8d83087a360410d86731fde1d9c20b945483e72b8c10c891683cf25ec16482cb09be093418081e703e6225a10dd34f04b6093210cc33901f202020fec5450ce107d6a34930c83cf09340f387691e7d07ce0e1896282e70c040b941f1a94251cc727811d10fe1eb4a1782572b4a0e5c17d41ed9306129a0e9c9871711071e1bd89f12142055488541bba9e213c49ca41b18a3e14743178410834f1e644268dec82db05b43c987951b1105b66f7879b1b1905ae6c4847d1b1505060a091b50c26466a0a0c6150c364b0209ac59f07f104b616c87fd0bce588a050c07714061744326825f027215f40504123808601ba08dc3db00dd030e004824d0012010422780a5137a107204fc5071b9d025e3d5825a81271dcc74f8e7a811f04543b887790cba1ce2045ccb71c4901ee19a841c80bf1e043b7869b0012277a023c045201213fc30f86232a5e007e02f8c8f003e017c0498047279204ac0c7807b00aa238c09e83c10012025c1d08f9b29fa0af4350808b045e07d40d3408b802e01ac04f823480f704f408d4047808e023c02f811d051604f41e087090e1a05b403d836f1482022a03dc07b0269011e02f811d008e0a2a047c6b5068a007c02f80930012029416a408b868a0d0c02f8c8f0259017e09180f901e6007c09e83c100be023c2e480c328461bac16594830115030e1e0813d003e03cc04780c327924f1426040c3878204f4079808f00be01ec15f408f860205c202fc01f027a05ac02f93c926060daa02fc0f701e6007c09e83c100120c043eb84ed00be12d405787852792550200fc01f0012323c1a9808f0185046e45d836e81870a345198072808f0e74ac9401f811e151c09e83c10602046c07980f707ba02bc0a0859b008e0db400f822b20661242023c5410a8e023c07b813d07820f7407984b5060202bc06185cf0d7a1f5c02f86e700fa40cc21f401f9b96007c2f98046828315042a3808f01ee04f41e083dd01e612d418080af27b6030e1ce816b088201f440788ef086211142f995aa811f04f41e08301011e05040478485001204f40b6839901860e740af40c3811e06c42a080c2811f049464785490012023c24a41b1827a10d4092816e828303cc07b8140832b07f42724193a96e235a0c8c35f0a3506360c7812a83172a6c549852b152d05e60048178830f185c33241838f461e7c11f414b80a20bc4a60864081570ea474494350155051e1438b2c828302bc1ee4139806a3c7c03a413595d209ec028412f867e239a096c009047d043e9bd95732a3d03d64cf8a1b05ad028e0e881bb0362028a074c6d30e8e0992070c94f119101be004806e8193014418382c280eb00d40de401f823603dc07981b30192007c03d813b00e9032611b8235096a0a2a062ca9b010e2cea061c749165902ae2d88174815330ec512847d1871029600c802100dd023631b8ca280ff0eec1db8d2880db2ce450382af164501a662b937118550196032906712ad019688d90ad02ae4ab2030c62b0d7d01765f98c3f180e03046094023925a0ed2004c00900ba008c030806d286a048c09280e92b7a12a436985a90fed0186011818b00ba05b4011819100c201b4074812b0012520457a95af0432074c01b81d30376019426d8ecf1daa1a441008aa480cb0f141df890880c3) (ReplayFast.packedGroup 6 0x102c204833101aa14640b380fc857b13fc53682bc861b16f42dc85b71b8a163c6e34125824a08ec27f803b2b5a11647e08fd9006a1d6c2de817f02f61d5430c8bdf19aa0c3443787d5100a3cbc49e81c08637001401d95ad1fb216f42db844308b2371ca348dc90d223f4a092c5bd0b6e01c461c8483186100ee01d95ad1f7501d62dc85b70b12162c26587370dba142a01dd5ad1fb23f4c20087b51172218c40286250c2200ec776825f00ea08245f5403b9fa627a417040058076393400295ad1cd1001609280051d16135c2dd85b7085e223c42a83eb1d1d001609285b90b763a3c309831b1116223c42d888110aa0c8473f84cd07e20014252432180763934359842106490c6e01d8e4d09fe04942dd85b70a6214d426686f91cfe3c9c2cc86d2819b1aac066843a824b3a1401d81251c9900ee74a83211cd200ec18d84c90b7616dc1f9884f10aa22044478bc71cfe138c2988e8486430c6c26484eb1cfe2f1c441886906420c9673a8bdf1d290c86219852886373a3c18d8e8b064239bcad78e6909ba0c5a190c32506363a2c19084d309ba39fc73486b30a264f840ef432586363a2c2948e8509b20c32190c30d0a510c6e294831b087239a218dc03b1d1e14a430984351d2a39d445f8bde862f0bc47d3431587fe2f7a186c5bd0b6e374c2418dc0861314ec64d40dd8b7a16dc4e184ad1bf9022ea09808a8003144c22c840f01ba0002182c2f127350bee42a815718390be6025853685ef106c4328f5685e34db420042e18c2206f49a842d98d221d4a14cc53f278e54443d38a71053228d2084c301096a08940844251860201ac03382508213042402642cf84b60722165c57129e10b162d287a12b761772161c28d2672057a160ccff1a72375c6c18dc11ba237546b186e10f2a0d3202fc05f0e610afe02f85c881d3017c074414b80be052a0c8c05f032103d602f80f48193017c06440cf80be033a15ec05f13dd0ad602f893a8167017c05941b780be06da0b3c05f02cd036602f80d882d3017c0b442ab80be194a090c05f02410a9e02f870e854b017c40642a380be1db214fc05f26590a6602f84028003017c000429380be0c32145c05f05f106b602f81ac832f017c0cb417180be05c20a7c05f029d014602f8050809b017c02642898f5612342c785de850f5494256896a825f04bc1ea4273804e530436a81430861077e27b948c816f017c0ef8027016d09660388be1144a0a6c61d412f80be4e9c1d283e506021ebc3a3812f09ee1874146814a825f09649d383a52a1250f4097425980be1ebc9d3874704e601441439339050202c419f8258850f4e9c1d2839b0b4a29d2139d3a7074a0a32132cc33186a386461b425584aa167419e86eb051a09cc9fe826484f700fc311427380be09542ce82f11482099212ac8eb02160cf4139801f04aa0ed4146885e84e7508c1d683ab0b6209cc0c4878284e7017c360899e84cb002411f8aa902bd005e00b80270471093600b824c84c30e740c94221914220dc110425b841a07140e1824084a70784a6d82250ec5094602f8700849b009c4f1423993da1f12115c10b003903b62c180ec84434d94a474179808605e2100c05f00820c0410081190dce0db4134420186021ada0dec071001208ac0f881bd144a0ab461d41bd83ee00240de8af504560d0c43d8e15175608841339495037a2bd40fb822b1c2a00241a18bab07c607c443d823929fe2d74100422b837a07dc00480a503ea107400793810446407cabb873513910806ac5849522ad06f60fb8346836706cc01782292631065635a86d10cda561a041caf5293e06541318083250906569289205216e4b0c4f492c103b24792096c7c719f1020ea1a83710602084c4f4869d15fe49448f283c90106489c17b82db19c20c5467c408393d250d4109949f008a187c35a8ff104564c0a03bd11f20ba448403b91170d1e020c86a8619006a097c0ca81f7025a06f20cac077222e020c86a824d2222002489087f101ca444c0ca90e88107447c041911700ef4484348861100e2093488884330872445482e864d26ba01dc462885b083e3cec5234083849a44443109443042643f44f490e9040211d434e91210d221844038824d222218840248301264222e446188bd26624c7440f935700163d2487691150106196c3e6800920ba02f415a8a6f063e297a126d11f224209342f690d4849b27a4126424fa6624c74005424da23e43a431391210d220804392905c8497417483882eb212d090611182ce846f15f438c8845119e424211ac0092b1508ae11582290f99064e11183670312064a119c009092908b6033806b005d05660ac8aea843f0e4c1ca800282b713ac5b6415982b24484834815b2295056610f815902aa433a10fd0b302ae4ad210ec21d02b2055c858421d93964aca10dc445088612146e54219863e0ae417741f580e22b145b341e7969a4d1416a40a18c3202820bec61726b9051e05a8146822b006408a40998bfa02620bbc3c7001d03861f480e080b7016c4a24163834a002427441218a8e1d92089c6110611036615284b6813317d4259408d84c22552014c59b12e9003e0048113011a4d3c126800f01b24d3c126808d001e4f340148525150620946c481a3192205b40be809902422c8c0f38d2929a22232090c9a51346160c2bc83950e96)) (q (ReplayFast.packedGroup 6 0x55c2c488991136220442a8045115601d40238ff5000240d2043c087019a3ad2006c087015e3b44002803b006e16f42dc85bb0b6e055c2c48899113a226c3da87e510aa3d5c2f1800d080d0376045808700763b2c0668feb062e4122066c0470036175c03a845900b24d0caec93690a7a0a940d6853918ca1c9c367408b8076022c06e84dd09aa40ec81680cd1fd602bc82440dd8116021c01d8ecb1d8e134476080cd1d6a02bc76840cd80ea000402340af8076184c002803705e20fba045c0870076136c26b8eca80eb033400d858f00ea006c02385bd0b72120c642407580ea006c02385bd0b72120c2d38b4080eb006c023875b0b7a16e40bf817b0eaa01d43a884831c1e24f46864075808e006c2ea80870076001403a8eb90836216c4278a091da101d601d800502aa136c7d7401b8b7216dc6f28047000a1d6c2de817f0eaa16dc09f8571086a164c2cc801b18ee01d40578dfd1c4e06dc6b98487090a0554557874111d220dc1ab8217011502be09f8047086a021c00280af1d723b5c20d864d10b623143958ed0815f01d400d813f0b3200ec2dd85b701ce135426d9029276a25b468c4075815e01d200dc0af00ea1acc09f85990b26011c21a8571015e001401d803700361d843ad87550b6e058406e8e27090e1214557856f1c4a0ab480781b702aa1d0447888d103ae0c5417b86130d2d075e7d282711ded06de0438005007600dc75c83151dad058609f85990eb605fc0bd87550b6e37c449e8d04827f04fc2de8047090a16dc6e3413f8012011c06684230929033601d83e9088502be33180af00760fa42dc85b70886108c6f240af815e16e42db85bd1c16021c0238435114d02be2dc85b70b7a382c01d83e90b36110a043c25f046603340eb804700760fa42db81610d664fa406a828715960a542438485060202bc22180870f4a114422f81b70f520ed44b083b5075e1dd41118ab8810f075c01d83e9088608cc0b086b304be4fa414a8301015e0a1c565813f053211a4043807104da2baa14cd3031db615049da413f846605840eb803b07d2110c2af86b304be4fa414a804708c2146402640af81aa04fc0574295850e03340eb803b07d216f42db8e13088616dc12f80cd0b7a37f4119875b02fe05ec3aa859b168624f468742878466075c01d83e90b32110a057c29f01ee02ba0b0c1d700760fa4221823303ae31dc2cd8075010f08cc2cc857104be03340eb80e3008e00143ad85bd02fe05ec3aa85b7050e05843f387eb106e23cc3a08e131afe121c1ab8ac9042e021c62c859904ce09a456585971e310a1e119859b0b3203342db837d19d20334119859b0b6e16641be83831a41097e0eb88e08467319c066c5bd0b7216ec12f80cd1e4e380c4b6853f278e1da41f294e50da503360eb8287019a1acc9f4853f0466105436940cd83ae0a1c12f80e30b1e31dc5368ea90ace03343b8853f278d0a1e27f84ef196a502212fc483008d08ce374829883af011c12f848303ad03363ad85bd02fe05ec3aa85bb1bf22cfc70480cd1add075e12f823303ae16f42dc85bb052a0a1c0048f3914e22a8470186d3051204bc15e8e06852b29b49ad428794e20a54208425f96fe108c633423383ae011c27784f904be0a1c1198459061108ce02381d709de13e412f828704661194a7241258b1a1da40924287850e2f2402385bd0b76120c24782f99c0e2a8415ec2af1b250a1e2dc85bb0b6e270c2118e2a84bf011c143825f057a108c4e142bd891a011a143c047091a16dc2de8047090a13bc0eb85b91c1655cc6b8842909f24d146a18301057a1ce45208286857b16f42db86cb0d9a343c70880c11c25097e2de85b90b7616dc71584891c05075e21a8046819b0e0c8db40478076148430b82bd04be165400280372736230442785111102011c2a680cd03ad011e2ab8521000a00ec01b939b10b2201415e825f0b2a011c17c41d783ae142a15ec03b07d2111212fc005007600dc2dc85b70a42097c2aa84dd05f60fca12fc03b0a42185c12f850b000a16e427382bd098e136c17b85110ab6374215ec5210aae0af4284825f0a16139c01d86b307d2144caff843e857b001401d80370609097e002803b09aa2f1c4428855115614820b3c85b118a1caa0a9c0711e5d04963b38286808b134c5e3403b8076054c758800502ce01140928fcc808b01142de85b904be120c2c78dc484bf059c2dc85b71bca164c2db815300763ac459b8dd301ce34120b3c663008a00ec2de85b902ce05bc09f825e82cf00ec2dc85b70619054e022803b0b7216dc0a981670ae20af4186c8a71bc90af60a9816f027e16f42dc825f890637120b3c03b008a10e40a9814d000a3b2c019825f1e0e2da411d843302ce400212fc0330866413c800825f02cf106c99d8f2e82a7001421c84330c3a16e42dd85b702a63b2c75c95af2b763cec20d84c91d8e3b044358885111e226c251852f0b0e1a945e04153887210ccad784c909d601d40ab902d200219f45e34045807600142ac8595008a054c2aa812582ae01d62de85b90b6e2cbc59b8cdb1669011602295bb098d01162ca80450aaa2fa428585b10db901160a6859509b2011444c8074808b22045e38f3b0a1500ee01d95ad0ab100ee002803b0b7216ec2db95ad063613fc186845908c2049477681af008a187c15e8de51bba) (q (ReplayFast.packedGroup 6 0xcc30c804303be032c07a80ff009a497c92c92152482141c0da8019058e044408580032ba202e48fc8e7306b20294083959d032a23ac1ec81e11485042e019820a81ff498409c820724f903d606682e50c3a05340e38157243a006416388eb028903be06680330c32070440180ef0c8e18e2067c0cf230103a6348927c81bb00cc79740d982ae0132067c0cd01960a848c2906f0b2245fc019804c819b033c066910501b210e487f40d9a21e416c88680cf019a44140388435220619343dd40cfa0b6036406680cf2209036606c80dd13d206f206ed0ff221a443c82d803701b21a44004844f154a439a06cd0d300e2443410380d9264643fa06cd0d3221a081c82d910b019a441488780a10866440a066c4750199033e886910f086610e4881910b0c9a1cac462885b112a3cec88340cda21a441434a80090d3a416c064c0bd153102ce0388b6700e202cc1568009144902ce05981f1016f01c461d40b3801207d2057c545025502ae0dd958a813f042c480408b8d0a2632044c735001d021e3b886e9019d01f6839905f05ca424a029c05308e501e632a87cc80d301c4136817502b1013612287cb1e5d011e6848b0b0a562c2200cc009008e0064026839f04a9013603481b50d6a011c363874d0e8e00640cc875d0ea21b2404584428033011c36387510e8e1b2435a82d500324c6cace839f039e1d34010804d26f63d9c55d80cf06b2043c981801b0012177403c81851866092404f877b15220f5c5984079a2d22bac00480a503ee021a023c04d0ea21d3435a804705aa043c01380790daa530430e8443286e412c08880e880f3011c026875101122742023c04d0d6a4bdc3a8874d00f201f4366861f098619ac023801b04f602ac2ee88388157130c8658aeb18662fcc0738264810f30cc61c85810155011e043804706220c1c026839f01b902ae9659323237d01f603e8089801201a203ec009010e011c0da8751009a1ad436a908706b20a3c164874d0e8e01f40da834900d6019c2f4407d8ea2013435a86d5210e0e6c03e81f4810f01e435a800900d2021c36a807d0519021e03486b525ee1d4436684c30cd6022435a82d7004e021c221407d809a0e7c804892e80f31bd4023804d268a02249b5404d8012013400c8e730ea201a4221807d00f21ad497b874d0e8e042c153845d145a02bc09480aa815f0c3c093407d80d22e1203cc0090d6a0b5400c804d80d21ad43a88443088a01e42f9804d2b3a0b54087839f06b20e6c01380c90861013603c86cd0d8e01a43a8844508861ad497b804d1e5a120c22c85af069d013603c86cd0be601a43a884430d6a4bdc3a6808b059202bc02380d9062219ac218807d009902be3a88069088601e4366808901171d443a686b505ae23540454089873e0a3203cc0690ea2110c3a687470d6a06d405b808900f21bac0cc82ab0d5219b405987d680f306d435a87470e9a1d440348443016e022422286d500f219b405740798d6a4bdc3a886d509c619ac0348443036a1d1c3a680b70112372c066844500360d2407f80f5092a04bc03c83aa81eb4e0407a40ff8ea201a4221874d016e06d43a38349085a1ad497b82c9029e00ba05bc0690ea2111422186b50e9a1d1c0da959d05aa043c1cf83590736009c8258047029602dc064c45d090a0b0a05bc443004e412c21885fb024101e632a80b680d31ad403482d70032077c3a686b500d21d1c03c80c905ae035c06ed009025502a6970926923d6482c97181d9217901e603c86b500d20b5c013875111aa0372047d18324ee49ec84f80a124bd01e635a861d0e9a06d40ea406980d21ad430e81b50cda52a2034c0790032187498d80ff008e1d4403c80df0592035c010839f16d20e6c1ac861d06e206d436484f7011e2adc0da8441024a41b435780a90aa201a2092c739084a06c2034cc2100d1023e00c82c508661254047814702bd03fe35a92f70ea201e406f866b004e037630e81b50eba39ec092844080f303fc35a861d036a03743ae812500f1037603c86b505aa0d6430e81b501b903fe03c86b505aa0d6430e81b50cda03760238433051d01e635a861d0e9a06d42fb87510d6a0b542208079073e187497b80dd010e19ac12a815a81bb1ad416a839f07360d6430e874d0e8e06d40cc80470692530418783f704fa057a03cc61d0d6a1d443a68747036a037407f830f0c1a011c03c875d024a04fa06ec39f0e9a1d1c06e82930de60a3431a40dd8d6a18743a881b50c1a037409fc42d088103760da86b50e8e18741ac80dd0c1a10b432e875d024b0b1424a40dd91121832066c74d0e8e06d407f830f05562702057c25d092902ae65783188117009c21885c30be609ca044c75d084a0d22043c6b5036a412c73d861d0eb900ee07c88388037006c01d400180021f2203ac001116d014600088b0808f1d343a38050803716c4022804702ca16c4079830100360a2c15f8442808f03dc2d8806702e50116748816f0312094201dc0ab00124e8c11f818304ad006ead680892b5d00360388aea800b06c4207400180ea011c21a801b00022f2404580470b7a120c247848d000a00340928d91153e0abc6ff400d8036011c246848f090600045e485bd0b760be2002c04700361234247848300022f242de85b91b2a38341578aa28003022c002803b0b7216dc06e800d010e) (ReplayFast.packedGroup 6 0xf62bf8b24806b011c01e8035216d011e3df919a8067253c839803321ad00ee1cb83a5121900e601c807117e630f461f9481144a29b40f88c39070a307c40d8809093a57cc6198c35186e2624307403980e22fcc61f9481144a2bac0cd839503e2307c40d88d3108a233c1aa8c370512534461f8c3901da307a016c79d010e028a008c71b0fda0272006c2210af1000ead784fb0a0205d403b8003150a0044136807103ee2bac034821d0dde18648e887ff0ffa4d5c3dc86910c3203443954003ab76002400195af09f629c40068003005a1254abb93fc805b56bc006800309f6304401680092b1628749fe402dab5e00342758283254256bc001850100ee4a94275929f254e1be42648039251a27a4312853310f20b82001d5af0a020034ad78047031a010c016861d2b5e13ac27d803b0992000c037805500ae07ec032877f1031000ead7802d0c3a13ac27d803b00ee13240fb8065009e000c21980530141019603b92b1232200dc95480650e060262029c6fd005a56bc00480c72aca0f3c1368053137e0e32029c0c50aa1013e006813500721a7411a403b8602146c01d8190805b00b400695af008f3cec141402d801200b4006804727561cfa023c02d001a56bc00789e90d460a146028494805b27a402392a7254a4a849469243005a477430886250c7e080c02788b900120f3c98e8a9b1b1a0a5c0ee4047801a56bc34e859f046900b605c92a0801b003421c802d256600b40068439008e10cc0298487090a111cad78301011e27a454292b721624a74a7f83cf1cda01c40af886f04d21f5415a8077116a0372047c04300de07dc050402d8086003421c80470866014c0b98447011e00b404a807104da2bac0ab95ad00ed026617581be812b56bc006843308721214241804700a6121c021844700de023c01683f5216605cc18080710d2209b43e38c5715d6057c2bb8b2d29fe314c3198800811f4ad4857929b0c9a059c7364047801a111cad783010ef21dac22f845b061603243ae843909061a9404c86c5012a27a45428711008e157416692b5215e4a4c94d91e10c2218943268e6d03521fd2023d5af256e42c494e92b3252a478c7368629009e219c42e84070a0a56ecad6808f255e559445a804681434adc858929d256602848ca40c987ea56ba04ac26d051900eea568baa801b0034016ca8513d253fc1e7800e801b56bc1fa95bb008600b421184372b5e0c04006817900de126402a80570ed64fcc3ae8681095e176404a82cd2aca00ec06f4095a55a246c40c400d805a10dcad78301001a019c04a400d80e209b400680690d261a7461d402dab5e13ec220400d82ea00b40064039a54202e4952918f251a490c06482eb007252e206fc97107790326952918f0412490a063d0b1212e41c410486152b5a56bc79d80770496132451390aa80a7016402940b9a4861bf49524095857e03ea047c08f012a492c17582df0a4e465204ac2e305d20bb490f88ed230d023e066807705ce0b6c87188ed21f501ee19c807a811b2a6c6f982af1b1900de3e18037011a025402b80b9018e048c0fb808e818f1f0c01b80950172460c046925524f249ec038890b19d60b642f5925b0ffe22b49ab817d24bd02e602081ca812b025401b82150165025601b87c31efd00de004823b006e460c04a925512164c8a04ac037011a023c0fb80e50b89023634e80c8806f023401b80c8811b427c675927924f6184401b823b018e47f41319247012a02e40469277087210d492a892924bd031e30887c30fc22314127815123a900de93d909f0d3a031c01b9254818f56b4001409580821f0c0e68263248e427c0d7823b00ce08043e38a31044606cc28789bb018e1cdc9f3866701be034c46580cd00061f8c0198155012a03aa01bc617006e08ec9cd885910a61f549ab80ef23fa098c9238ceb02fa03a4333925f24ee10d4934869d017a002410f8a5e81df214c9ab88590faa213c998823b05e503a601b823b2736061c429864f26ae47f433382630e7a491a064c00924d249e434a80c9213d036601f80fc811f10e4219808e819f08c415d89f28197078432a8515038a4d32026c5410f79004613680b2800b1184002400b808209b2001c043019a10e40ef95af1e7613242198003002200cc005807101b1002e79d8043019a002c92e926124c601c406581570d2201343958667123a1cf43229240809b00cc7b7400b819a00cc79d80430c9a013493e80710c221a443958927118a232c05c9331263a1f4c2278f2f23ae071c00581cf04c647fa026c64d0066055c06780e90196316c02640e98e5649ca067c8cb0fa6054a008d0a12136429484e909f214619342a7872b118a216c00896270a0a141c22395d92131000e21995af09923cec21c80cd0542033c01c80d90c32000c0bc81f723a21ffc9ab80e901ea426a074c0cd08723cec30e95af099210cc15080cf0072036430c800302f207dc8e887ff26ae010c0ef80ef05ca0bb407492152482006435a82c703ce536455540e98c320284074935c81b34294932927524fe032c06c400388723cecad784c90866033c02181df0006428484d909d213e42642a785070022231407aca0d2145000e21c8f3b2b5e132421980cf0c320a8406680030c7249745448138800710e479d861d2b5e132421980cf019a0a8407782ed05ca)))) (q (q (ReplayFast.packedGroup 6 0x6c036936721ca125407387a129ca2942019ca991b1637246b4819b017642240988849108621d441b944708a500be00d873700da00bc24a85a5058a00cc2218dcb11aa01f499180c720fe044c840402fa0c6430483b80e70032401484a402788ea562c16283ec802f005c006802b0131005e006800f0076005c4f494fe802f00340158073001e0c0424a87a10b4a0b142218017005e17ec30194c10caa0aac0f083cd0ded005e00d85a500ca029c16281c3004e093400b80b703c208343a282c116960c9c07e80ac805f16940e181c508621204131803d03ca078c4e08273005d00f628b81430cc100ee006802b00e6003c00189e9088a10fc126865529fe2f8a01cc1c3038a078403c402b801a003c33d802b2952003c39a8038805700340079577069600340078735012e05b452095770cf652a4193802b1b122a5c69d84a71a0a37c41c481a10796088c01d88470502271c6ee402b801a003c33d94a90e6a55dc520869d08ea0c9c00b802b03de00ec1c78163008e00f4076891526e100f66778d2913363632015c00d064e0c0431e8013007a00ac0238049006a355a024c0ed164a24342b8809c808f363c6fb857326e100f631e8327007a363c6fb8dd90a5a4dc2015c02b045900f619380471bae00f46c640479012011c67f402b8a7600aa023cd63018234e201dd465044606240c7873b28c500d66778d2901823632008c21b04cd0036a39803528c21e8c3e388eb00e2003412c8c3d016a27dca09805d00d608ba006c03528c21e8c3c387c706e21cb419f88eb06022c041cb804b002227dc36c94130076085c1318013008e00346fa8df71a8235b423e80490895011e34381ec801b004c0cf8301001a35a46b58d2508fa0124446400d86024f4c00680492a71004e5328a9b14a629dc0608a9c802323ac02389e700a601549e9819f0b0654e400880c101c60d940098525017a027c532404b9bda2a5c253829b13ee329a01ad4610f461cb419f87c711d6562c01a8b01072e012c02389e700a601549e98ded152e0a6c6534055940e2ce414d8afa80a735a453b829b1905012eac5833f16021e8c1cb80c90f0e0c040fb826f06661b6401d84a7033e01242e988a5114220c4438804b153a37d46a08dcd1a1635b461283232b0a28ac430404b833e012c69e8cd91a4a2be4532404b8ba62284370888d19fa341c4eb8ce48093149429686711a72358c67f80c11bb100d6396958b28c21e8c3b488eb00e209645f98c39144a30f419981a3180e22344f28698805b1d3c1da4025807e1b7a011c69d15fe00d49608049005a084c222857125860c7401180250e76088c1128227009207dc85b826f00e2466c136804b05620dc43fd87ff078e2c9498e881d26ae0acc10891e529fe189c0ed882f113e124417a83410cce0a744ee402d806a009496090b70e761d24024826f24a2022c4db805323360854158805903ca09dc1e383c9250a00b401180250e76016411187490602127c1d7402d805a0fea029c02304c6494494283c900a604b2024c031004900d601a802304da012401a919b004a00240118445087e099c03095eb12620d849138a7f05ca0b74892925105461e92024c0350046099c01181eb04d900d601a800f067e494402487c680a70ba40419124806b00944c781bd00690096012805325821a7457f8bbb040e06f42d1919a80a7014c012800e80a7014c19f925080a70c741ea802316021c7c1808067079e5184475806b072e1d9c96080c90dfa1b4c95e84f309c64afc35382cc8093008c2d1826323ca4b0c96090b703b24812012c02515ea014c012804924a207fc4f491e480a74ae41378025258218940fb820f23ca202c98e88b905c24b0a012d19b2a76002401190b7004a111421f82671b96158402a81f900a50156961953b04de4ae40048a030ff64c744058053a3ca016c02f40498d3a00d657f8bba804b466c9288205006a4ae403892c1028257a43fe87b915fe3bc2011d2c325821a7404340038c42012498d80230c42510c28095bb16d23f54004818d0006009434e934e80071884add80231faa1404048947b000606344f486c5097a003a001c621058e1b443588002804727a43109443004613ac27d85012b762da47ea8049035e1c7c58087c70c8a1a7400486ad11d602043388085084e02ac054805525ca014a011c4fb2b76176a001c00300460daa064c7df1bdd031e83f86912101000e1d78002818b16b404e40b984461dd205bc72708cd02b606780cc812b362c23d8a8280cb0e7ca5340058a7e0434035809500ca035400285e1278d000e13a800281471cdc369404d868a0132050c39f11ad00169ad819701fa0354002409d800e011204cc2670d19025600380d8811f151c04794650162063405680fa811f19fc341847e80eb1c6c47d940b0db60adc40b8074810f1a4405b4079a9b6089403c407784fe2664140406f866a0f52034ca6d1b11019601385ee80af0e8c2ae801b12ce1b4a003c057000e099c003805701e603dc0328a870211019603495ad00ca3252034c0070c92015a003c0072869019602b839d04d2015c09e80f3060208a40b840578166001e07c8057000e1b4c475805780ce0c0408c813b001d005600a81e880670384019402b8056045202ac5710479014e4ff8dec809f294c0f98a82808f37d454e829b1959) (ReplayFast.packedGroup 6 0x20c45158451152500960108a77078e085c01c8a65009e0094013c1a5033a2a5c5368a06804b0f1c4e982b906e6008454c803b0f322a74421801b106e0d44036402180320f1c4e9841d02ee068415780250042009c019821715520dcc1e3841d1a7a0c7c15c803b1bea006c00b806d019a0d44073883714a2210c12e81a680770ae418f83730d76565a019c3c713a6008401382af0342006420e81770e76504c2508dc91a7a026c18f80331672006c6fa958f007900ce69e82b90262011a010c2af00320f1c4e98073083a05dc11180330942012200cc3c700e610740bb80210032078401d8223006609fc14083710312524201dc177078e107400c81e100420abc0d089d3011a0cb401383732112210c41b804d1bea00ec03b8813042e377ca47849d167229b46f6403b878e274c046832d00420684157804d1bea009c1b9871b08e215c48448843106e01cc0bb841d0032078412689f7056e4dac01d93832aaa2ce46f382170ad2024c140404d878e05dc20e8019002a01ca00cc021055e06841e389d3011a0cb420e81f702ee09bc69e804d004e0dcc15c80c1211237d442388430036005c418883700da561451583510032218410b873b2425013601082af078e274c03981770066012602583891be900861e389d3011a0cb457e807302ee00e4024804b153a0e240108261017201b454a82370e3900861e38177083a01cc024802104b624c2010c3c7011a00e44e9817700e60cb4024804b29ae008454c86d30d6a49ac7b380af0929012e558839f031222ec0c94049878e023401c8a650042274c1968afd083a05dc53b801306e60ae400d801700da033438e813101ce0bfc0178a51020a097454984952b1612ec90b4039878e10740398177060201ec0654021807e038c1e38073083a05dc4e983270072012415787130ee6299411c80d300960f1c04686e1055e2bf40398177076e1c74423884310520144010866f14ee535c547404995fa0f1c046803f01c601cc0bb89d3064e00e41578a6500920adc0699515096a088c0f7827f00da074438e958d04f1012653283c7064e274c03981770092012e503801b04c2004a024cafd078e02340398177033a1c744238829004229dc05c80a1152a244c54e4021870e0674010821880730f1c19389d3011a038c0398177153234f40d08039009200cc8448027108e0ae406088291bea0bbc00d802100d900e654c803f078e01cc0bb801901a6545459c84b510d9009601f83c713a62a64039841d02ee009406984b504721de401c9515006621b41c3806c80730cec1294025878e10740bb802503c2090a012c3c7153205dc03989d3009200cc0138d3d05720094098803880930dc41b981931ad100961e3841d068a0f1c4e98d3d063e48440128039800e2ce2012c3c7153200cc01389d31a7a0c7c07181a1083a05341d7804d1bbe28ac249883301760572010c2b902620e1c18f83c7083a07dc0bb826f011a2bf4370908914ce211c42182ff106220dc08182fd02020d4200cc2b7055e0fec69e8afd078e02340bb830113a64dec1c3871d0066211c01382d305a220c40988a2b0bfa180c2fa802101ae00bc6ef84110521005618081e113ee0ce4a05824d0caa00e400a8025003100ee15b837702620f1c157956b106e210c411803b011a0cb4683403b9a0e0f1c20e8177063e2aa469e4033878e01cc20e82af034205dc111873b007601b401984a11a7a01246f3814901722ac44e982b71bea0c7c3c783cb108e20c4a7d803c80930f1c01d806d006601cc20e82af034205dc18081330092064c1cf89d31bea1e3c38c893d14a20d140474049878e00ec0368133055e10740398177044600cc2508d3d29ae372404d873b03420adc4e9831f008f124c01ec4511bbd00ee0bb83c700e60e7464e4033855e341c57e83c7011a05dc03982230e76107415781a1065a1c7442388451062233c01994db1a7a00ec6fa8729073e036c050403b8dc20cb438283550a4a379c05c82b7022253ec6ef4033878e0534039841d02ee0b3c12d874e802f006c006802b00e6003c16780a7063a01b4137807103ee0d14046801714ca2a0c6d48a770dc20ae40ce83cb026200bc42388491086292417f8a8f106221d441b87590e420604082827906a221840d58456802f00ac006801b00da0c74039800f059e0d14046807f014e066c0138131002e34a415c802f1b0200cc04d8ed3000320c400040338056003400d806d063a01cc00782cf068a023401380171b161e440538d2902620ae40178d810cde1b849808d87020a361425d80330a7e1052019cd81012a362c24a922f0d2248b2017d4ff2826074410b894904f1005e006802b003601b4039800f059e009c0cd831d068a023405382af211234f44238843057220c441b827906a2074410b8016804f355c1578d68803300340078019068a0c0410a81e50fa1006600d800d0056274c039800f00e207dc0468033063a0b3c10880a7049a005c10b826d004e00640174033842a0034015801b00da274c007830103c2079419380cd01ce27045284019801e01cc0e4801b00da006454c8d8b1ad200cc0cd90890262105c421883706ae04dc3898de70b32159c79d8442803301cc136801b00da01c401d9323007a125489c80e702ae29442d58019062500f62d282c500c6055c4a8912e8077)) (q (ReplayFast.packedGroup 5 0x91a001c007273a15c40224001801a006400a8d57000607440098d2900fe2a0c007806d033604c400f8001057233ba00fc00d083a01cc007800303ca089c13b83010fa200344e98019150601b40cd80151aae01cc20e800f0042363c3c5846d13d5000639d941308a236046c2809b0dc604140008302802b008400c800d001e01cc20e94d71b0219bc111873b0006078c0098d2900fe0c044e98015003e01ac228808f00da143c6c28a5101ce2ac43718d8f0f1654a46c380b911de4dec3118c77086a44e200ac00d068a1072001c00d083a0d14006841d00e6274c00c800f29fe360404a86f9002634a40fb826f042a07140e182411aae0ae400a84950006008c012922d2396189c309880725cd00960068013001e10740398215038a070c120959c802b003420e8073042a071400783010caa1b945c34013801a10740078aa9001a006400a80130b8e01a200ac021001a02343c8801900da00946ab83b900420064006841d001e27dc6c0866f03c201cc19c801500ea363a012c00d00e6003c012841c80270034046841d001e01cc009800d00322a0c6c481a3083a003c0f080730036363c0138d570c7a1c6c4c080c514a1009e1118a6303dd004e00980258446537a009c00d00da274c00c8d8900422a0c20e800f00e6355c57c80151b1d0036010800d0026285c012806f139e02cc14d8b7d292a015c0598e1501e10096475800d0166004c0108a1705362df4a4a8e1503a5004e00680b3004223ac13582ad004a525470a8012804b01ec01082ad001a02cc135949514ee0f5438f8b01152e2a745038025042e045c4af40259602281c38f8a9d07aa2a5ca4a8a772826562c9e98a52804300640388c3b1b1600345dd88eb04d652546b48021282600946fa802707aa2c046f6958b19622ce2013cdf31a0e030419a8d3c804b0e9413440218032362c0388c3b004238546fa40218032362c0388c3b001a2eec13594951ad200841bf8d06804300646c58071187600345dd826b292a35a438d821711d637cc54c8025107a20dc01088e9017a015c59c8cb107be37b45ae8dd4804b523c09b8b390052379a010ca990032362c0388c3b001a2eec13594951ad21fac3ed802500ae2ce40cd8cb1004237b424194671b91009600c8d8b00e230ec0068bbb04d652546b48a9908ea02fc0108057167100860988fdf0eee0b2c6f64019878e01cc20e81770602274c00c8021004e0094111873b09422994027804b153a0e24acb8847109220c43f5801f068a023c228806d14a22a4ca9694fb152a0adc05c40258042009c54c8019078e274c20e817714ee0dcc012873b094229940278799108e) (q (ReplayFast.packedGroup 4 0x160b483d10021000e000802b000a029400140058002322c0074003801e000439a802b01660014003862d006e000c40c82a90315000e9888002800f000401580b30d3a11d433d94a90e6a0c044a19527007e0104115818d2832519401882171db606e4154818b1215001634e84750cf652a439a8301174a36346c78d89000a34a44a19527007e08ac0c68b2328ca32c46ab400585ea0ca4988803715c6000eabb951080030034000808d0032004c6948a8313a600146c4816b0346000c292888c800700640068a83000a05ac6c4800100260c9c4e98003011a34a40078037122e2b8c4da80071aae0b4c01a82b91b1e485c00d849500da029c098802e800f00640068001011a00146c4800300260c9c01b8ae3021a245c541816b00e6107400783010446012c39d806710960074499400580020034009832700060064039841d001e0c045368007006e00545788005074d005618081fd0db25392003c00d0032000400780730026274c541808d14da01b4003804b0a8a1b4a003c19b14da0c9c6948d57014e00d415c81311b1e00bc1f28d810a7e026c2498d8480070034000808d0032004c6948073083a003c4e980171b1e03046ab822304b6099a000c01500020084006841d00322a0c034801b1b1e000c45188cf1aae1c6c0628a510c7a) (ReplayFast.packedGroup 3 0x2400081f1000200ac0618001001e19ec01580b329521d3c0078003000200ac059867b04ce04a408d8043063a1cd4412800b06e21a7423a80312aee544400681bd04ee52a4003811d000a028a006c8191121000e000800f0cf600ac059830100061a8c9c0818f0162085c111800d0d3a06f423a837900221cd4412801d065e14944484011991606e2006c00f119a0002001c001001e322c0068002800f00040158007177d00360448000800f363c1548a9c8007000c0078001119a001c29d86d2800f000c2a58001005602cc00788cd0cf6030c072811f0236002c1338277005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33955 : (runProg 6 (evenMask 217) (s33955,get4 s33955 0) p33955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h58 h68 h70 h76 h80 h88 h90 h100 h102 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z6615,(R u1 Z3 1)⟩,⟨(R u24 Z977 24),(R Z4754 u90 90),Z7437,(R u24 Z977 24)⟩,⟨(R Z1786 u36 36),(R Z5339 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2533 113),Z5822,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3697,(R (R Z6915 u70 70) u118 118),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z4848,(R (R Z7685 u116 116) u118 118),(R Z1177 u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5442,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R Z6080 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3886,Z7109,(R u15 Z524 15)⟩,⟨Z1366,(R Z5103 u90 90),Z1366,Z1366⟩,⟨(R u122 Z2182 122),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3093 u58 58),Z6212,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4380 u90 90),Z7232,(R u15 Z735 15)⟩,⟨Z1508,Z5218,Z1508,Z1508⟩,⟨Z2361,(R (R Z5709 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u127 Z3261 127),(R Z6442 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3553,(R Z6646 u118 118),(R u65 Z25 65)⟩,⟨Z1048,Z4787,Z7583,Z1048⟩,⟨Z1897,Z5365,Z1897,Z1897⟩,⟨(R u113 Z2577 113),Z5845,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3758,(R Z6978 u70 70),(R u15 Z318 15)⟩,⟨(R u24 Z1195 24),Z4877,Z7713,(R u24 Z1195 24)⟩,⟨Z2096,(R (R Z5466 u36 36) u100 100),Z2096,Z2096⟩,⟨(R (R Z2910 u88 88) u116 116),Z6112,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u76 Z601 76),Z4040,(R Z7126 u118 118),(R u76 Z601 76)⟩,⟨Z1396,Z5137,Z1396,Z1396⟩,⟨Z2240,(R Z5583 u90 90),Z2240,Z2240⟩,⟨(R u63 Z3140 63),Z6248,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4512,Z7253,(R u15 Z766 15)⟩,⟨Z1536,Z5254,Z1536,Z1536⟩,⟨Z2386,Z5736,Z2386,Z2386⟩,⟨(R u127 Z3293 127),Z6496,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3613,(R Z6680 u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1079 24),Z4806,Z7635,(R u24 Z1079 24)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5397,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R Z2670 u36 36),Z5890,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z375 u4 4),Z3799,(R (R Z7019 u70 70) u116 116),(R Z375 u4 4)⟩,⟨Z1248,Z4895,(R Z7751 u116 116),Z1248⟩,⟨Z2131,Z5497,Z2131,Z2131⟩,⟨(R u122 Z2992 122),Z6147,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4191,(R Z7161 u118 118),(R u79 Z656 79)⟩,⟨Z1438,Z5167,Z1438,Z1438⟩,⟨(R u76 Z2278 76),(R (R Z5616 u36 36) u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3200 u58 58),Z6304,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z889,(R (R Z4568 u36 36) u100 100),(R Z7284 u116 116),Z889⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5286,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5761 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z6539,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z6892 u70 70),(R u65 Z129 65)⟩,⟨Z1096,(R Z4825 u90 90),Z7663,Z1096⟩,⟨Z2010,(R Z5420 u90 90),Z2010,Z2010⟩,⟨(R Z2774 u38 38),(R Z6056 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z455,Z3863,Z7049,Z455⟩,⟨Z1293,Z5071,(R Z7824 u116 116),Z1293⟩,⟨Z2163,(R Z5518 u90 90),Z2163,Z2163⟩,⟨(R u63 Z3025 63),Z6176,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z694,Z4296,Z7191,Z694⟩,⟨Z1482,Z5195,Z1482,Z1482⟩,⟨Z2330,Z5661,Z2330,Z2330⟩,⟨(R u63 Z3244 63),Z6408,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z948,Z4668,Z7349,Z948⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5317 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2505 u80 80),(R (R Z5777 u36 36) u100 100),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3417,Z6575,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R Z6620 u116 116),(R u1 Z7 1)⟩,⟨Z985,Z4762,(R Z7459 u118 118),Z985⟩,⟨Z1808,Z5345,Z1808,Z1808⟩,⟨(R u113 Z2537 113),Z5827,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z268,Z3718,(R Z6935 u70 70),Z268⟩,⟨(R u24 Z1183 24),Z4856,Z7692,(R u24 Z1183 24)⟩,⟨Z2064,Z5450,Z2064,Z2064⟩,⟨Z2859,(R Z6086 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3986,Z7113,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1375,(R Z5109 u90 90),Z1375,Z1375⟩,⟨Z2192,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2192,Z2192⟩,⟨(R u122 Z3101 122),Z6220,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4408 u90 90),(R Z7236 u118 118),(R u79 Z748 79)⟩,⟨Z1513,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1513,Z1513⟩,⟨(R Z2370 u38 38),(R (R Z5713 u36 36) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3265 63),Z6454,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z6655,(R u65 Z30 65)⟩,⟨Z1057,Z4792,Z7592,Z1057⟩,⟨(R u102 Z1905 102),Z5369,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2610 49),Z5851,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3762,(R Z6985 u70 70),(R u79 Z334 79)⟩,⟨(R u24 Z1199 24),Z4882,Z7718,(R u24 Z1199 24)⟩,⟨Z2108,(R (R Z5470 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u49 Z2929 49),Z6126,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),Z4132,Z7132,(R u76 (R u68 Z611 68) 76)⟩,⟨Z1403,Z5145,Z1403,Z1403⟩,⟨Z2245,(R (R Z5598 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u127 Z3154 127),Z6260,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4524,(R Z7262 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1546,Z5262,Z1546,Z1546⟩,⟨Z2390,Z5740,Z2390,Z2390⟩,⟨(R u127 Z3297 127),Z6508,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R Z6691 u116 116),(R u65 Z71 65)⟩,⟨Z1083,Z4811,Z7639,Z1083⟩,⟨Z1978,Z5402,Z1978,Z1978⟩,⟨(R u49 Z2701 49),(R Z5942 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R (R Z7028 u70 70) u116 116),(R u1 Z414 1)⟩,⟨Z1273,Z4900,(R Z7757 u118 118),Z1273⟩,⟨Z2136,Z5502,Z2136,Z2136⟩,⟨(R u122 Z3003 122),Z6152,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4212,(R Z7167 u116 116),(R u79 Z660 79)⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨(R u76 Z2287 76),Z5637,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3213,Z6316,Z3213,Z3213⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z4580 u36 36) u100 100),(R (R Z7290 u116 116) u118 118),(R Z912 u90 90)⟩,⟨(R u24 Z1617 24),Z5298,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2465,(R (R Z5765 u36 36) u100 100),Z2465,Z2465⟩,⟨Z3345,Z6548,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3665,(R (R Z6899 u70 70) u118 118),(R u76 (R u68 Z178 68) 76)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z4832,Z7668,(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2022,(R Z5425 u90 90),Z2022,Z2022⟩,⟨(R Z2778 u38 38),(R Z6063 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z480 u12 12),Z3873,Z7057,(R Z480 u12 12)⟩,⟨Z1300,Z5076,Z7833,Z1300⟩,⟨Z2169,(R Z5528 u90 90),Z2169,Z2169⟩,⟨(R u127 Z3050 127),Z6192,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z707,Z4312,Z7197,Z707⟩,⟨Z1495,Z5200,Z1495,Z1495⟩,⟨Z2343,(R (R Z5669 u36 36) u100 100),Z2343,Z2343⟩,⟨(R u127 Z3249 127),Z6416,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z960,Z4681,(R Z7374 u116 116),Z960⟩,⟨Z1712,Z5325,Z1712,Z1712⟩,⟨(R u49 Z2515 49),(R (R Z5781 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z6584,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z6631,(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z4768,Z7567,(R u68 Z1004 68)⟩,⟨(R Z1814 u100 100),Z5352,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2542 49),Z5833,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3733,(R (R Z6944 u70 70) u118 118),(R Z272 u38 38)⟩,⟨(R u24 Z1187 24),(R (R Z4861 u36 36) u100 100),Z7700,(R u24 Z1187 24)⟩,⟨(R u102 Z2072 102),(R (R Z5454 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u24 Z2872 24),(R (R Z6092 u70 70) u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z551 79),Z3998,Z7118,(R u79 Z551 79)⟩,⟨Z1383,Z5116,Z1383,Z1383⟩,⟨Z2212,(R Z5567 u90 90),Z2212,Z2212⟩,⟨(R Z3122 u116 116),(R Z6224 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z752 79),Z4428,Z7243,(R u79 Z752 79)⟩,⟨Z1517,Z5235,Z1517,Z1517⟩,⟨Z2377,Z5725,Z2377,Z2377⟩,⟨(R u63 Z3269 63),Z6464,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z6662 u116 116),Z35⟩,⟨Z1070,Z4796,Z7618,Z1070⟩,⟨Z1923,(R (R Z5374 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2635 113),Z5857,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3767,(R (R Z6989 u70 70) u116 116),(R u79 Z343 79)⟩,⟨(R u24 Z1204 24),Z4886,(R Z7725 u118 118),(R u24 Z1204 24)⟩,⟨Z2113,Z5486,Z2113,Z2113⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6131,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4152 u36 36) u100 100),Z7137,(R u15 Z621 15)⟩,⟨Z1412,(R (R Z5150 u36 36) u100 100),Z1412,Z1412⟩,⟨(R (R Z2264 u12 12) u36 36),Z5604,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3165 127),Z6276,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4540,(R Z7270 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1550,(R (R Z5269 u36 36) u100 100),Z1550,Z1550⟩,⟨(R u102 Z2394 102),Z5744,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3316,Z6516,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3633,(R Z6696 u118 118),(R Z113 u4 4)⟩,⟨(R u24 Z1088 24),(R Z4815 u90 90),Z7645,(R u24 Z1088 24)⟩,⟨Z1990,Z5408,Z1990,Z1990⟩,⟨(R u49 Z2719 49),(R Z6034 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,(R (R (R Z7034 u70 70) u116 116) u118 118),(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),Z5060,(R Z7763 u116 116),(R Z1282 u90 90)⟩,⟨Z2141,Z5507,Z2141,Z2141⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6159 u116 116),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨Z682,Z4254,Z7177,Z682⟩,⟨Z1468,Z5182,Z1468,Z1468⟩,⟨Z2303,Z5646,Z2303,Z2303⟩,⟨(R u122 Z3222 122),(R Z6338 u116 116),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z917,Z4624,(R Z7329 u116 116),Z917⟩,⟨(R Z1655 u80 80),Z5306,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2478,(R (R Z5769 u36 36) u100 100),Z2478,Z2478⟩,⟨Z3376,(R Z6558 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3680,(R Z6906 u70 70),(R u1 Z195 1)⟩,⟨(R u24 Z1130 24),Z4836,Z7674,(R u24 Z1130 24)⟩,⟨Z2028,Z5431,Z2028,Z2028⟩,⟨(R u63 Z2815 63),(R Z6068 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z485 u12 12),Z3877,Z7076,(R Z485 u12 12)⟩,⟨(R Z1310 u58 58),Z5085,(R Z7843 u116 116),(R Z1310 u58 58)⟩,⟨Z2173,(R Z5534 u90 90),Z2173,Z2173⟩,⟨(R u127 Z3061 127),Z6198,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4328,Z7220,(R Z720 u80 80)⟩,⟨Z1500,Z5204,Z1500,Z1500⟩,⟨Z2348,Z5683,Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6423,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z966,Z4696,(R Z7390 u118 118),Z966⟩,⟨(R Z1736 u36 36),(R Z5329 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2525 113),(R (R Z5785 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R Z6592 u116 116),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z6639,(R u65 Z21 65)⟩,⟨Z1025,Z4781,Z7572,Z1025⟩,⟨(R Z1892 u38 38),Z5360,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2548 49),Z5840,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3742,(R Z6973 u70 70),(R u15 Z308 15)⟩,⟨(R u24 Z1191 24),(R (R Z4865 u36 36) u100 100),Z7707,(R u24 Z1191 24)⟩,⟨Z2084,Z5461,Z2084,Z2084⟩,⟨(R (R Z2906 u116 116) u118 118),Z6102,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4028,Z7122,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1392,Z5127,Z1392,Z1392⟩,⟨Z2230,(R Z5573 u90 90),Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z6236,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4468,Z7248,(R (R u79 Z757 79) u80 80)⟩,⟨Z1529,Z5246,Z1529,Z1529⟩,⟨(R u102 Z2382 102),Z5730,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3273 63),(R Z6482 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,Z6674,(R u1 Z43 1)⟩,⟨Z1075,Z4800,(R Z7627 u116 116),Z1075⟩,⟨(R u102 Z1961 102),(R (R Z5378 u36 36) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2656,Z5867,Z2656,Z2656⟩⟩,⟨⟨Z353,Z3793,(R Z6995 u70 70),Z353⟩,⟨Z1236,Z4891,Z7734,Z1236⟩,⟨Z2122,Z5491,Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6139,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,(R Z7155 u116 116),(R u79 Z645 79)⟩,⟨(R u76 Z1428 76),(R (R Z5154 u36 36) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2269,(R (R Z5610 u36 36) u100 100),Z2269,Z2269⟩,⟨Z3185,(R Z6288 u118 118),Z3185,Z3185⟩⟩,⟨⟨Z875,(R (R Z4560 u36 36) u100 100),Z7278,Z875⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5273 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5749,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6528 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R Z6884 u70 70),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1092 24),(R Z4820 u90 90),Z7652,(R u24 Z1092 24)⟩,⟨Z2004,Z5414,Z2004,Z2004⟩,⟨(R u113 Z2744 113),(R Z6044 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3858,Z7044,(R u65 Z447 65)⟩,⟨Z1287,Z5066,(R Z7789 u118 118),Z1287⟩,⟨Z2149,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2149,Z2149⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z6164 u118 118),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨Z690,Z4270,Z7183,Z690⟩,⟨Z1478,Z5189,Z1478,Z1478⟩,⟨Z2318,Z5656,Z2318,Z2318⟩,⟨(R u63 Z3238 63),Z6402,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z937,Z4652,(R Z7340 u116 116),Z937⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5313 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2501,(R (R Z5773 u36 36) u100 100),Z2501,Z2501⟩,⟨Z3395,(R Z6563 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3689,(R Z6911 u70 70),(R u1 Z213 1)⟩,⟨Z1168,Z4841,(R Z7679 u116 116),Z1168⟩,⟨Z2039,Z5437,Z2039,Z2039⟩,⟨(R u127 Z2840 127),(R Z6075 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z498 76),Z3881,Z7102,(R u76 Z498 76)⟩,⟨Z1344,Z5091,Z1344,Z1344⟩,⟨(R u122 Z2178 122),(R Z5539 u90 90),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3071,Z6204,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z727 15),Z4356,(R Z7225 u118 118),(R u15 Z727 15)⟩,⟨Z1504,(R Z5208 u90 90),Z1504,Z1504⟩,⟨Z2354,Z5694,Z2354,Z2354⟩,⟨(R u127 Z3257 127),Z6436,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u24 Z971 24),Z4716,Z7426,(R u24 Z971 24)⟩,⟨(R Z1762 u100 100),(R Z5334 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2529 113),Z5817,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,Z6603,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z6616,(R u1 Z4 1)⟩,⟨Z979,Z4755,(R Z7442 u118 118),Z979⟩,⟨(R Z1788 u36 36),Z5340,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2534 113),Z5823,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,(R Z6927 u70 70),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R (R Z4849 u36 36) u100 100),Z7688,(R Z1179 u88 88)⟩,⟨(R u102 Z2058 102),(R (R Z5444 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2850 127),(R Z6082 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z529 15),Z3958,Z7110,(R u15 Z529 15)⟩,⟨Z1367,(R Z5104 u90 90),Z1367,Z1367⟩,⟨Z2184,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2184,Z2184⟩,⟨(R Z3094 u58 58),Z6214,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4384 u36 36) u90 90) u100 100),Z7233,(R u15 Z737 15)⟩,⟨Z1510,Z5219,Z1510,Z1510⟩,⟨Z2364,(R (R Z5710 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u127 Z3262 127),(R Z6443 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3560,(R Z6647 u118 118),(R u65 Z26 65)⟩,⟨Z1051,Z4788,Z7584,Z1051⟩,⟨(R u102 Z1899 102),Z5366,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2594,Z5846,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z320 15),Z3759,(R (R Z6979 u70 70) u116 116),(R u15 Z320 15)⟩,⟨(R u24 Z1196 24),Z4878,Z7714,(R u24 Z1196 24)⟩,⟨Z2104,(R (R Z5467 u36 36) u100 100),Z2104,Z2104⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6118,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4044,Z7128,(R u76 (R u68 Z605 68) 76)⟩,⟨Z1398,(R (R Z5138 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2241,Z5587,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z6252,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4513 u36 36) u100 100),(R Z7254 u116 116),(R u15 Z767 15)⟩,⟨Z1540,Z5256,Z1540,Z1540⟩,⟨Z2387,Z5737,Z2387,Z2387⟩,⟨(R u127 Z3294 127),Z6500,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3614,(R Z6682 u118 118),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1080 24),Z4807,Z7636,(R u24 Z1080 24)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5399,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R Z2671 u36 36),Z5911,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u68 Z386 68),Z3800,(R (R Z7020 u70 70) u118 118),(R u68 Z386 68)⟩,⟨Z1256,Z4897,(R Z7752 u118 118),Z1256⟩,⟨Z2133,Z5498,Z2133,Z2133⟩,⟨(R u122 Z2994 122),Z6148,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4192,Z7163,(R u79 Z657 79)⟩,⟨(R u76 Z1439 76),Z5168,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2280,Z5628,Z2280,Z2280⟩,⟨Z3201,Z6310,Z3201,Z3201⟩⟩,⟨⟨Z902,(R (R Z4572 u36 36) u100 100),(R Z7285 u118 118),Z902⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5293,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5762 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z6540,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R Z6894 u70 70),(R u65 Z130 65)⟩,⟨Z1107,Z4827,(R Z7664 u116 116),Z1107⟩,⟨Z2015,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2015,Z2015⟩,⟨Z2775,(R Z6058 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z459,Z3864,(R Z7050 u116 116),Z459⟩,⟨Z1294,Z5073,(R Z7825 u118 118),Z1294⟩,⟨(R u122 Z2165 122),(R Z5521 u90 90),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u63 Z3037 63),Z6184,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z695,Z4298,Z7193,Z695⟩,⟨Z1483,Z5196,Z1483,Z1483⟩,⟨Z2338,(R (R Z5665 u36 36) u100 100),Z2338,Z2338⟩,⟨(R u63 Z3245 63),Z6410,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z949,Z4676,(R Z7350 u116 116),Z949⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5320,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2509 49),(R (R Z5778 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,Z6576,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R Z6622 u118 118),(R u1 Z8 1)⟩,⟨(R u24 Z988 24),Z4764,Z7469,(R u24 Z988 24)⟩,⟨Z1809,Z5348,Z1809,Z1809⟩,⟨(R u113 Z2538 113),Z5828,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3725,(R Z6937 u70 70),(R Z269 u38 38)⟩,⟨(R u24 Z1184 24),Z4857,Z7697,(R u24 Z1184 24)⟩,⟨Z2066,Z5451,Z2066,Z2066⟩,⟨Z2860,(R Z6087 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3988,Z7114,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1376,(R Z5111 u90 90),Z1376,Z1376⟩,⟨Z2193,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2193,Z2193⟩,⟨(R u122 Z3109 122),(R Z6221 u116 116),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4420 u90 90),Z7238,(R u79 Z749 79)⟩,⟨Z1514,(R Z5228 u90 90),Z1514,Z1514⟩,⟨(R Z2372 u38 38),(R (R Z5714 u36 36) u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3266 63),Z6455,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,Z6656,(R u65 Z31 65)⟩,⟨Z1058,Z4793,Z7607,Z1058⟩,⟨(R u102 Z1906 102),Z5370,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2632 113),Z5853,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3763,(R Z6986 u70 70),(R u79 Z335 79)⟩,⟨(R u24 Z1200 24),Z4883,(R Z7721 u118 118),(R u24 Z1200 24)⟩,⟨Z2109,(R (R Z5471 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6127,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4136 u90 90),Z7133,(R (R u76 Z614 76) u80 80)⟩,⟨Z1405,Z5146,Z1405,Z1405⟩,⟨Z2248,Z5600,Z2248,Z2248⟩,⟨(R u127 Z3162 127),Z6264,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4532,(R Z7263 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1547 u90 90),Z5264,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u102 Z2391 102),Z5741,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3298 127),Z6512,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z6692 u116 116),Z88⟩,⟨Z1085,Z4812,(R Z7640 u116 116),Z1085⟩,⟨Z1980,Z5403,Z1980,Z1980⟩,⟨(R u49 Z2705 49),(R Z6030 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,(R (R Z7029 u70 70) u118 118),(R u1 Z415 1)⟩,⟨Z1274,Z4901,Z7759,Z1274⟩,⟨Z2137,Z5503,Z2137,Z2137⟩,⟨(R u122 Z3005 122),Z6155,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z669,(R (R Z4214 u36 36) u100 100),(R Z7168 u118 118),Z669⟩,⟨Z1452,Z5178,Z1452,Z1452⟩,⟨(R Z2289 u100 100),Z5638,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u122 Z3215 122),Z6330,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z913,(R (R Z4582 u36 36) u100 100),Z7325,Z913⟩,⟨Z1629,Z5299,Z1629,Z1629⟩,⟨Z2475,(R (R Z5766 u36 36) u100 100),Z2475,Z2475⟩,⟨Z3372,Z6552,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3666,(R Z6901 u70 70),(R u76 (R u68 Z181 68) 76)⟩,⟨(R (R Z1127 u70 70) u118 118),Z4833,(R Z7670 u116 116),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2024,(R Z5427 u90 90),Z2024,Z2024⟩,⟨(R Z2779 u38 38),(R Z6064 u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z481 u12 12),Z3874,Z7063,(R Z481 u12 12)⟩,⟨Z1302,(R (R Z5078 u36 36) u100 100),(R Z7834 u116 116),Z1302⟩,⟨(R u122 Z2170 122),(R Z5529 u90 90),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3051 127),Z6194,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z716,(R Z4316 u90 90),(R Z7199 u116 116),Z716⟩,⟨Z1496,Z5201,Z1496,Z1496⟩,⟨Z2344,(R (R Z5670 u36 36) u100 100),Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z6418,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z961,Z4684,Z7378,Z961⟩,⟨(R (R Z1733 u36 36) u38 38),Z5326,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2518 49),(R (R Z5782 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,Z6587,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,Z6632,(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4769,Z7569,(R u68 Z1010 68)⟩,⟨(R Z1815 u100 100),(R (R Z5353 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2544 49),Z5834,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3735,(R Z6961 u70 70),(R Z273 u38 38)⟩,⟨(R u24 Z1188 24),(R (R Z4862 u36 36) u100 100),Z7701,(R u24 Z1188 24)⟩,⟨Z2076,Z5457,Z2076,Z2076⟩,⟨(R u24 Z2875 24),(R (R Z6094 u70 70) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z555 79),Z4000,Z7119,(R u79 Z555 79)⟩,⟨Z1388,(R (R Z5117 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2217,(R Z5568 u90 90),Z2217,Z2217⟩,⟨Z3124,(R Z6226 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4432 u36 36) u100 100),Z7244,(R u79 Z753 79)⟩,⟨Z1518,(R (R Z5237 u36 36) u100 100),Z1518,Z1518⟩,⟨(R u102 Z2379 102),Z5726,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3270 63),Z6472,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R Z6664 u116 116),(R u1 Z40 1)⟩,⟨Z1071,Z4797,Z7623,Z1071⟩,⟨(R u102 Z1951 102),(R (R Z5375 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2636 113),Z5858,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3769,(R (R Z6990 u70 70) u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1205 24),Z4888,(R Z7727 u116 116),(R u24 Z1205 24)⟩,⟨Z2115,Z5488,Z2115,Z2115⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6132,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4164,Z7146,(R u15 Z622 15)⟩,⟨Z1425,(R (R Z5151 u36 36) u100 100),Z1425,Z1425⟩,⟨(R (R Z2266 u12 12) u36 36),Z5605,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3166 127),Z6280,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4544,Z7273,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1551 u90 90),(R (R Z5270 u36 36) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2397,Z5746,Z2397,Z2397⟩,⟨Z3317,Z6520,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3635,(R (R Z6702 u116 116) u118 118),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1089 24),(R (R (R Z4816 u36 36) u90 90) u100 100),Z7646,(R u24 Z1089 24)⟩,⟨Z2001,Z5409,Z2001,Z2001⟩,⟨(R u113 Z2738 113),(R Z6036 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,Z7041,(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),Z5061,(R Z7764 u118 118),(R Z1283 u90 90)⟩,⟨Z2143,Z5508,Z2143,Z2143⟩,⟨(R u122 (R Z3014 u90 90) 122),(R Z6160 u116 116),(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨Z684,Z4256,Z7178,Z684⟩,⟨Z1469,Z5183,Z1469,Z1469⟩,⟨Z2304,Z5647,Z2304,Z2304⟩,⟨(R Z3227 u118 118),(R Z6340 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z922,Z4628,Z7332,Z922⟩,⟨(R (R Z1656 u80 80) u88 88),Z5307,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2479,(R (R Z5770 u36 36) u100 100),Z2479,Z2479⟩,⟨Z3378,(R Z6559 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3684,(R Z6907 u70 70),(R u1 Z199 1)⟩,⟨(R u24 Z1136 24),Z4837,(R Z7675 u116 116),(R u24 Z1136 24)⟩,⟨Z2029,Z5432,Z2029,Z2029⟩,⟨(R u63 Z2826 63),(R Z6070 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3878,Z7077,(R u76 Z486 76)⟩,⟨(R Z1311 u58 58),Z5087,(R Z7844 u118 118),(R Z1311 u58 58)⟩,⟨(R u122 Z2174 122),(R Z5535 u90 90),(R u122 Z2174 122),(R u122 Z2174 122)⟩,⟨(R u127 Z3062 127),Z6200,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z4332 u36 36) u100 100),Z7221,(R (R Z721 u70 70) u80 80)⟩,⟨Z1501,Z5205,Z1501,Z1501⟩,⟨Z2349,Z5689,Z2349,Z2349⟩,⟨(R u127 Z3254 127),Z6428,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z967,Z4704,(R Z7392 u116 116),Z967⟩,⟨(R Z1737 u38 38),(R (R (R Z5330 u36 36) u90 90) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2526 113),(R (R Z5786 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,(R Z6594 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z6640,(R u65 Z22 65)⟩,⟨Z1026,Z4784,Z7573,Z1026⟩,⟨(R Z1893 u38 38),Z5361,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2551 49),Z5841,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R Z6974 u70 70),(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),(R (R Z4866 u36 36) u100 100),Z7708,(R u24 Z1192 24)⟩,⟨Z2089,Z5462,Z2089,Z2089⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6104,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z595 76),Z4032,Z7123,(R u76 Z595 76)⟩,⟨Z1393,(R (R Z5128 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2236,(R Z5577 u90 90),Z2236,Z2236⟩,⟨(R u63 Z3128 63),Z6242,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4472,Z7250,(R u15 Z760 15)⟩,⟨Z1530,Z5247,Z1530,Z1530⟩,⟨(R u102 Z2383 102),Z5733,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3274 63),(R Z6484 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,Z6675,(R u1 Z44 1)⟩,⟨Z1076,Z4801,(R Z7628 u118 118),Z1076⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z5379 u36 36) u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2665,Z5869,Z2665,Z2665⟩⟩,⟨⟨(R u24 Z356 24),Z3794,(R (R Z7007 u70 70) u118 118),(R u24 Z356 24)⟩,⟨Z1241,Z4892,Z7743,Z1241⟩,⟨Z2125,Z5493,Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6140,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4184,(R Z7156 u118 118),(R u79 Z646 79)⟩,⟨Z1429,(R (R Z5155 u36 36) u100 100),Z1429,Z1429⟩,⟨(R u76 Z2272 76),(R (R Z5613 u36 36) u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3191,Z6298,Z3191,Z3191⟩⟩,⟨⟨Z886,(R (R Z4564 u36 36) u100 100),(R Z7280 u116 116),Z886⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5274 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5750,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,Z6535,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R Z6889 u70 70),(R u65 Z126 65)⟩,⟨Z1093,(R Z4821 u90 90),Z7655,Z1093⟩,⟨Z2006,Z5415,Z2006,Z2006⟩,⟨(R u113 Z2745 113),(R Z6050 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3859,Z7046,(R u65 Z449 65)⟩,⟨Z1289,Z5067,Z7808,Z1289⟩,⟨Z2151,(R Z5514 u90 90),Z2151,Z2151⟩,⟨Z3018,Z6170,Z3018,Z3018⟩⟩,⟨⟨Z691,Z4272,Z7184,Z691⟩,⟨Z1479,Z5191,Z1479,Z1479⟩,⟨Z2326,Z5657,Z2326,Z2326⟩,⟨(R u63 Z3239 63),Z6404,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z939,Z4656,(R Z7341 u118 118),Z939⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5314,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2502 u80 80),(R (R Z5774 u36 36) u100 100),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3397,(R Z6564 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3690,(R Z6912 u70 70),(R u65 Z232 65)⟩,⟨Z1171,Z4843,(R Z7680 u118 118),Z1171⟩,⟨Z2040,Z5439,Z2040,Z2040⟩,⟨(R u127 Z2841 127),(R Z6076 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z500 76),Z3882,(R Z7104 u116 116),(R u76 Z500 76)⟩,⟨Z1362,(R (R Z5092 u36 36) u100 100),Z1362,Z1362⟩,⟨(R u122 Z2179 122),(R Z5541 u90 90),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3088,Z6207,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z730 15),Z4360,Z7227,(R u15 Z730 15)⟩,⟨Z1505,Z5211,Z1505,Z1505⟩,⟨Z2355,Z5698,Z2355,Z2355⟩,⟨(R u127 Z3258 127),(R Z6438 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z972,Z4720,Z7428,Z972⟩,⟨Z1765,(R Z5335 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2530 113),Z5818,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,Z6608,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R Z6618 u116 116),(R u1 Z5 1)⟩,⟨(R u24 Z981 24),Z4757,Z7446,(R u24 Z981 24)⟩,⟨(R Z1789 u36 36),Z5341,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2535 113),Z5824,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3703,(R (R Z6929 u70 70) u116 116),(R Z244 u70 70)⟩,⟨(R Z1180 u88 88),Z4853,Z7690,(R Z1180 u88 88)⟩,⟨(R u102 Z2059 102),Z5447,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2852 127),(R Z6083 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3980,Z7111,(R u15 Z531 15)⟩,⟨Z1369,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1369,Z1369⟩,⟨Z2189,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2189,Z2189⟩,⟨Z3096,Z6216,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z741 15),(R Z4396 u90 90),Z7234,(R u15 Z741 15)⟩,⟨Z1511,(R Z5222 u90 90),Z1511,Z1511⟩,⟨Z2367,(R (R Z5711 u36 36) u100 100),Z2367,Z2367⟩,⟨(R u127 Z3263 127),(R Z6444 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,(R Z6648 u118 118),(R u65 Z27 65)⟩,⟨Z1052,(R (R Z4789 u36 36) u100 100),(R Z7585 u116 116),Z1052⟩,⟨(R u102 Z1900 102),Z5367,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2597 49),Z5847,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3760,(R (R Z6980 u70 70) u118 118),(R u79 Z328 79)⟩,⟨(R u24 Z1197 24),Z4879,(R Z7715 u116 116),(R u24 Z1197 24)⟩,⟨Z2105,(R (R Z5468 u36 36) u100 100),Z2105,Z2105⟩,⟨Z2912,Z6122,Z2912,Z2912⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4048,Z7130,(R u76 (R u68 Z606 68) 76)⟩,⟨Z1399,Z5141,Z1399,Z1399⟩,⟨Z2242,(R (R Z5588 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3152 127),Z6254,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4515 u36 36) u100 100),(R Z7255 u118 118),(R u15 Z768 15)⟩,⟨Z1541,(R (R Z5258 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u102 Z2388 102),Z5738,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3295 127),Z6503,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z6683 u118 118),(R u65 Z69 65)⟩,⟨Z1081,Z4809,Z7637,Z1081⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5400,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R Z2673 u36 36),Z5918,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3810,(R Z7023 u70 70),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1259,Z4898,Z7754,Z1259⟩,⟨Z2134,Z5499,Z2134,Z2134⟩,⟨(R u122 Z2997 122),Z6150,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4196,(R Z7164 u116 116),(R u79 Z658 79)⟩,⟨(R u76 Z1440 76),Z5173,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u76 Z2281 76),Z5633,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3203 u58 58),Z6312,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z903,(R (R Z4574 u36 36) u100 100),(R Z7287 u116 116),Z903⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5294,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5763 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z6543,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3661,(R Z6895 u70 70),(R u76 (R u68 Z172 68) 76)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4828 u36 36) u100 100),(R Z7665 u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2016,(R Z5423 u90 90),Z2016,Z2016⟩,⟨(R Z2776 u38 38),(R Z6060 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z465,Z3866,(R Z7051 u118 118),Z465⟩,⟨Z1296,(R Z5074 u90 90),(R Z7827 u116 116),Z1296⟩,⟨Z2166,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2166,Z2166⟩,⟨(R u127 Z3045 127),Z6186,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z703,Z4300,Z7195,Z703⟩,⟨Z1490,Z5197,Z1490,Z1490⟩,⟨Z2339,(R (R Z5666 u36 36) u100 100),Z2339,Z2339⟩,⟨(R u63 Z3247 63),Z6412,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z950,Z4678,Z7355,Z950⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5323,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2510 49),(R (R Z5779 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z6580,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R Z6623 u118 118),(R u1 Z9 1)⟩,⟨Z998,Z4766,(R Z7472 u118 118),Z998⟩,⟨(R Z1812 u100 100),Z5349,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2540 113),Z5829,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3726,(R Z6940 u70 70),(R Z270 u38 38)⟩,⟨(R u24 Z1185 24),Z4858,Z7698,(R u24 Z1185 24)⟩,⟨(R u102 Z2070 102),Z5452,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2870,(R Z6088 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3992,(R Z7115 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1381,(R Z5112 u90 90),Z1381,Z1381⟩,⟨Z2197,(R Z5561 u90 90),Z2197,Z2197⟩,⟨(R u122 Z3110 122),(R Z6222 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z750 79),Z4425,Z7239,(R u79 Z750 79)⟩,⟨Z1515,(R Z5231 u90 90),Z1515,Z1515⟩,⟨Z2375,(R (R Z5715 u36 36) u100 100),Z2375,Z2375⟩,⟨(R u63 Z3267 63),Z6456,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z6659,(R u65 Z32 65)⟩,⟨Z1059,Z4794,(R Z7615 u116 116),Z1059⟩,⟨(R u102 Z1907 102),Z5371,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2633 113),Z5855,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3764,(R Z6987 u70 70),(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),Z4884,Z7723,(R u24 Z1201 24)⟩,⟨Z2110,(R (R Z5472 u36 36) u100 100),Z2110,Z2110⟩,⟨(R Z2935 u58 58),Z6128,(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨Z618,Z4140,(R Z7134 u116 116),Z618⟩,⟨Z1407,Z5147,Z1407,Z1407⟩,⟨Z2254,Z5601,Z2254,Z2254⟩,⟨(R u127 Z3163 127),Z6272,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4536,Z7267,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1548 u90 90),Z5265,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u102 Z2392 102),Z5742,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3299 127),Z6514,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R Z6694 u118 118),(R u1 Z103 1)⟩,⟨Z1086,(R Z4813 u90 90),(R Z7641 u118 118),Z1086⟩,⟨Z1981,Z5404,Z1981,Z1981⟩,⟨(R u49 Z2706 49),(R Z6031 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3817,(R (R Z7031 u70 70) u116 116),(R u1 Z426 1)⟩,⟨Z1277,Z4903,(R Z7760 u116 116),Z1277⟩,⟨Z2138,Z5504,Z2138,Z2138⟩,⟨(R u122 Z3008 122),Z6156,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z671,(R (R Z4216 u36 36) u100 100),(R (R Z7170 u116 116) u118 118),Z671⟩,⟨Z1465,Z5179,Z1465,Z1465⟩,⟨Z2295,Z5639,Z2295,Z2295⟩,⟨(R u122 Z3216 122),Z6332,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4584 u36 36) u100 100),Z7327,(R Z914 u90 90)⟩,⟨Z1645,Z5302,Z1645,Z1645⟩,⟨Z2476,(R (R Z5767 u36 36) u100 100),Z2476,Z2476⟩,⟨Z3373,Z6555,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z3668,(R Z6902 u70 70),(R u76 (R u68 Z184 68) 76)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z4834,(R Z7671 u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2025,(R Z5428 u90 90),Z2025,Z2025⟩,⟨Z2806,(R Z6066 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R Z483 u12 12),Z3875,Z7071,(R Z483 u12 12)⟩,⟨Z1305,Z5083,(R Z7835 u118 118),Z1305⟩,⟨Z2171,(R Z5531 u90 90),Z2171,Z2171⟩,⟨(R u127 Z3056 127),Z6195,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4320,(R Z7200 u118 118),(R (R Z718 u70 70) u80 80)⟩,⟨Z1497,Z5202,Z1497,Z1497⟩,⟨Z2345,(R (R Z5671 u36 36) u100 100),Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z6420,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z964,Z4688,(R Z7380 u116 116),Z964⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5327 u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2521 49),(R (R Z5783 u36 36) u100 100),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3458,Z6588,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z6635,(R u65 Z19 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4773,Z7570,(R (R Z1018 u88 88) u116 116)⟩,⟨Z1817,Z5356,Z1817,Z1817⟩,⟨(R u49 Z2545 49),Z5838,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z300,Z3739,(R Z6964 u70 70),Z300⟩,⟨(R u24 Z1189 24),(R (R Z4863 u36 36) u100 100),(R Z7702 u116 116),(R u24 Z1189 24)⟩,⟨(R Z2081 u100 100),Z5458,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u24 Z2878 24),(R (R Z6095 u70 70) u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z556 79),Z4008,Z7120,(R u79 Z556 79)⟩,⟨Z1389,Z5120,Z1389,Z1389⟩,⟨Z2218,(R Z5571 u90 90),Z2218,Z2218⟩,⟨(R u63 Z3125 63),(R Z6227 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4452,(R Z7245 u116 116),(R u79 Z754 79)⟩,⟨Z1519,Z5240,Z1519,Z1519⟩,⟨Z2380,Z5727,Z2380,Z2380⟩,⟨(R u63 Z3271 63),Z6474,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z6667 u118 118),(R u1 Z41 1)⟩,⟨Z1072,Z4798,(R Z7624 u116 116),Z1072⟩,⟨(R u102 Z1952 102),(R (R Z5376 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2645 u116 116),Z5859,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3773,(R Z6992 u70 70),(R u79 Z346 79)⟩,⟨(R u24 Z1208 24),Z4889,(R Z7728 u118 118),(R u24 Z1208 24)⟩,⟨Z2116,Z5489,Z2116,Z2116⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6135,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z630 15),Z4168,Z7147,(R u15 Z630 15)⟩,⟨(R u76 Z1426 76),(R (R Z5152 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5606,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3175,(R Z6282 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4548,(R Z7275 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1552 u90 90),(R (R Z5271 u36 36) u100 100),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2401,Z5747,Z2401,Z2401⟩,⟨Z3318,(R Z6524 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3637,(R (R Z6703 u116 116) u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1090 24),(R Z4818 u90 90),Z7647,(R u24 Z1090 24)⟩,⟨Z2002,Z5411,Z2002,Z2002⟩,⟨(R u113 Z2739 113),(R Z6040 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3837,Z7042,(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),Z5062,(R (R Z7766 u116 116) u118 118),(R Z1285 u90 90)⟩,⟨Z2145,(R Z5509 u90 90),Z2145,Z2145⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z6162 u118 118),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨Z688,(R Z4260 u90 90),Z7180,Z688⟩,⟨Z1470,Z5184,Z1470,Z1470⟩,⟨Z2312,Z5648,Z2312,Z2312⟩,⟨(R u63 Z3235 63),(R Z6342 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z934,Z4636,Z7338,Z934⟩,⟨(R (R Z1657 u80 80) u88 88),Z5308,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2491,(R (R Z5771 u36 36) u100 100),Z2491,Z2491⟩,⟨Z3380,(R Z6560 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3686,(R Z6908 u70 70),(R u1 Z200 1)⟩,⟨Z1155,Z4838,(R Z7676 u118 118),Z1155⟩,⟨Z2030,(R (R Z5433 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u127 Z2834 127),(R Z6071 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z489 76),Z3879,Z7098,(R u76 Z489 76)⟩,⟨Z1341,(R Z5088 u90 90),(R (R Z7846 u116 116) u118 118),Z1341⟩,⟨Z2175,(R Z5536 u90 90),Z2175,Z2175⟩,⟨(R u127 Z3063 127),Z6202,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4340,Z7222,(R (R Z723 u70 70) u80 80)⟩,⟨Z1502,Z5206,Z1502,Z1502⟩,⟨Z2351,Z5692,Z2351,Z2351⟩,⟨(R u127 Z3255 127),Z6430,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z969,Z4708,(R (R Z7395 u116 116) u118 118),Z969⟩,⟨(R u102 Z1755 102),(R Z5332 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2527 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3464,(R Z6595 u118 118),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R Z6643 u116 116),(R u65 Z23 65)⟩,⟨Z1037,(R Z4785 u90 90),Z7574,Z1037⟩,⟨(R Z1894 u38 38),Z5362,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z5842,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u15 Z314 15),Z3749,(R Z6976 u70 70),(R u15 Z314 15)⟩,⟨(R u24 Z1193 24),(R (R Z4867 u36 36) u100 100),(R Z7709 u116 116),(R u24 Z1193 24)⟩,⟨Z2090,Z5463,Z2090,Z2090⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6106,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4034,Z7124,(R u76 (R u68 Z599 68) 76)⟩,⟨Z1394,Z5134,Z1394,Z1394⟩,⟨Z2237,(R Z5580 u90 90),Z2237,Z2237⟩,⟨(R u63 Z3136 63),Z6244,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4476 u36 36) u100 100),Z7251,(R u15 Z761 15)⟩,⟨Z1534,(R (R Z5248 u36 36) u100 100),Z1534,Z1534⟩,⟨Z2384,Z5734,Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R Z6488 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z6676,(R u1 Z45 1)⟩,⟨(R u24 Z1077 24),Z4802,Z7633,(R u24 Z1077 24)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R Z5380 u36 36) u100 100),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R Z2668 u36 36),Z5870,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u24 Z369 24),Z3795,(R Z7017 u70 70),(R u24 Z369 24)⟩,⟨Z1242,Z4893,Z7749,Z1242⟩,⟨Z2128,Z5495,Z2128,Z2128⟩,⟨(R u113 Z2956 113),Z6143,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,Z7158,(R u79 Z647 79)⟩,⟨(R u76 Z1430 76),(R (R Z5156 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2274,(R (R Z5614 u36 36) u100 100),Z2274,Z2274⟩,⟨Z3197,Z6300,Z3197,Z3197⟩⟩,⟨⟨Z887,(R (R Z4565 u36 36) u100 100),(R Z7281 u118 118),Z887⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5275 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5751,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,Z6536,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z6890 u70 70),(R u65 Z127 65)⟩,⟨Z1094,(R Z4822 u90 90),Z7661,Z1094⟩,⟨Z2007,Z5416,Z2007,Z2007⟩,⟨(R Z2750 u118 118),(R Z6052 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,Z7047,(R u65 Z450 65)⟩,⟨Z1290,Z5068,(R Z7809 u116 116),Z1290⟩,⟨Z2154,(R Z5515 u90 90),Z2154,Z2154⟩,⟨(R u63 Z3019 63),Z6172,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z692,(R (R Z4274 u36 36) u100 100),(R Z7185 u116 116),Z692⟩,⟨Z1480,Z5193,Z1480,Z1480⟩,⟨Z2327,Z5659,Z2327,Z2327⟩,⟨(R u63 Z3240 63),Z6406,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z940,Z4660,Z7346,Z940⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5315,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2503 u80 80),(R (R Z5775 u36 36) u100 100),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3412,Z6570,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3691,(R Z6913 u70 70),(R u65 Z233 65)⟩,⟨Z1174,Z4845,(R Z7682 u116 116),Z1174⟩,⟨Z2050,Z5440,Z2050,Z2050⟩,⟨(R u127 Z2846 127),(R Z6078 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3883,Z7107,(R Z510 u90 90)⟩,⟨Z1363,Z5101,Z1363,Z1363⟩,⟨Z2180,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2180,Z2180⟩,⟨Z3091,Z6208,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z731 15),Z4364,Z7229,(R u15 Z731 15)⟩,⟨Z1506,(R (R Z5212 u36 36) u100 100),Z1506,Z1506⟩,⟨Z2358,Z5702,Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z6439 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z974,Z4751,Z7429,Z974⟩,⟨Z1783,(R Z5336 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2531 113),Z5819,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,Z6610,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R Z6619 u116 116),(R u1 Z6 1)⟩,⟨(R u24 Z983 24),(R (R Z4758 u36 36) u100 100),Z7448,(R u24 Z983 24)⟩,⟨Z1791,(R (R Z5342 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2536 113),Z5825,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z261,Z3710,(R (R Z6930 u70 70) u118 118),Z261⟩,⟨Z1181,Z4855,Z7691,Z1181⟩,⟨(R u102 Z2060 102),Z5448,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2855,(R Z6084 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3984,Z7112,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1371,(R Z5108 u90 90),Z1371,Z1371⟩,⟨Z2191,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2191,Z2191⟩,⟨(R u122 Z3100 122),Z6219,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4404 u90 90),(R Z7235 u116 116),(R u79 Z747 79)⟩,⟨Z1512,(R Z5224 u90 90),Z1512,Z1512⟩,⟨(R Z2369 u38 38),(R (R Z5712 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3264,Z6452,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,Z6654,(R u65 Z28 65)⟩,⟨Z1053,Z4791,Z7590,Z1053⟩,⟨(R u102 Z1901 102),Z5368,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2598 49),Z5849,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3761,(R Z6983 u70 70),(R u79 Z331 79)⟩,⟨(R u24 Z1198 24),Z4881,(R Z7716 u118 118),(R u24 Z1198 24)⟩,⟨Z2107,(R (R Z5469 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u49 Z2926 49),Z6124,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 Z607 76),Z4128,Z7131,(R u76 Z607 76)⟩,⟨Z1401,Z5143,Z1401,Z1401⟩,⟨Z2243,Z5591,Z2243,Z2243⟩,⟨(R u127 Z3153 127),Z6256,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4516 u36 36) u100 100),Z7257,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1542,Z5261,Z1542,Z1542⟩,⟨(R u102 Z2389 102),Z5739,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3296 127),Z6504,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R Z6684 u118 118),(R u65 Z70 65)⟩,⟨Z1082,Z4810,Z7638,Z1082⟩,⟨Z1977,Z5401,Z1977,Z1977⟩,⟨Z2700,Z5930,Z2700,Z2700⟩⟩,⟨⟨Z406,Z3811,(R Z7027 u70 70),Z406⟩,⟨Z1260,Z4899,Z7755,Z1260⟩,⟨Z2135,Z5500,Z2135,Z2135⟩,⟨(R u122 Z3002 122),Z6151,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4200 u90 90),(R Z7165 u118 118),(R u79 Z659 79)⟩,⟨(R Z1442 u90 90),Z5174,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u76 Z2284 76),Z5634,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u122 Z3210 122),Z6314,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4576 u36 36) u100 100),(R Z7288 u118 118),(R Z911 u90 90)⟩,⟨Z1606,Z5295,Z1606,Z1606⟩,⟨Z2454,(R (R Z5764 u36 36) u100 100),Z2454,Z2454⟩,⟨Z3328,Z6544,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3663,(R Z6896 u70 70),(R u76 (R u68 Z175 68) 76)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z4831,Z7667,(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2019,(R Z5424 u90 90),Z2019,Z2019⟩,⟨(R Z2777 u38 38),(R Z6062 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z478,Z3868,Z7056,Z478⟩,⟨Z1299,Z5075,(R Z7828 u118 118),Z1299⟩,⟨(R u122 Z2168 122),(R Z5525 u90 90),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3049 127),Z6188,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z704,Z4304,Z7196,Z704⟩,⟨Z1494,(R (R Z5198 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2342,(R (R Z5668 u36 36) u100 100),Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z6414,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z951,Z4680,Z7357,Z951⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5324,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),(R (R Z5780 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,Z6582,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3506,(R Z6624 u118 118),(R u1 Z10 1)⟩,⟨(R u68 Z999 68),Z4767,(R Z7481 u118 118),(R u68 Z999 68)⟩,⟨(R Z1813 u100 100),Z5350,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2541,Z5831,Z2541,Z2541⟩⟩,⟨⟨(R Z271 u38 38),Z3729,(R Z6941 u70 70),(R Z271 u38 38)⟩,⟨(R u24 Z1186 24),(R (R Z4860 u36 36) u100 100),Z7699,(R u24 Z1186 24)⟩,⟨(R u102 Z2071 102),Z5453,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2871,(R (R Z6091 u70 70) u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z550 79),(R Z3996 u90 90),(R Z7116 u118 118),(R u79 Z550 79)⟩,⟨Z1382,(R Z5114 u90 90),Z1382,Z1382⟩,⟨Z2198,(R Z5562 u90 90),Z2198,Z2198⟩,⟨(R u122 Z3113 122),(R Z6223 u116 116),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R u79 Z751 79),Z4427,Z7241,(R u79 Z751 79)⟩,⟨Z1516,(R Z5232 u90 90),Z1516,Z1516⟩,⟨(R u102 Z2376 102),(R (R Z5716 u36 36) u100 100),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3268 63),Z6460,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z6660,(R u65 Z34 65)⟩,⟨Z1063,Z4795,(R Z7616 u118 118),Z1063⟩,⟨Z1911,Z5372,Z1911,Z1911⟩,⟨(R u113 Z2634 113),Z5856,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3765,(R Z6988 u70 70),(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),Z4885,(R Z7724 u116 116),(R u24 Z1202 24)⟩,⟨Z2112,Z5484,Z2112,Z2112⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6130,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z619 15),Z4144,(R Z7135 u118 118),(R u15 Z619 15)⟩,⟨Z1409,(R (R Z5149 u36 36) u100 100),Z1409,Z1409⟩,⟨(R Z2263 u36 36),Z5602,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3164 127),Z6274,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4539,(R Z7269 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1549 u90 90),Z5267,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2393,Z5743,Z2393,Z2393⟩,⟨(R u127 Z3300 127),Z6515,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R Z6695 u118 118),(R u1 Z104 1)⟩,⟨(R u24 Z1087 24),(R Z4814 u90 90),Z7643,(R u24 Z1087 24)⟩,⟨Z1983,Z5405,Z1983,Z1983⟩,⟨(R u49 Z2707 49),(R Z6032 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R (R Z7032 u70 70) u118 118),(R u65 Z434 65)⟩,⟨Z1280,Z5057,(R Z7761 u118 118),Z1280⟩,⟨Z2140,Z5505,Z2140,Z2140⟩,⟨(R u122 Z3012 122),(R Z6158 u116 116),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z678,Z4244,Z7176,Z678⟩,⟨Z1466,Z5180,Z1466,Z1466⟩,⟨Z2300,Z5643,Z2300,Z2300⟩,⟨Z3219,Z6336,Z3219,Z3219⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4588 u36 36) u100 100),Z7328,(R Z915 u90 90)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5303,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2477,(R (R Z5768 u36 36) u100 100),Z2477,Z2477⟩,⟨Z3375,Z6556,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3670,(R Z6905 u70 70),(R (R u68 Z190 68) u100 100)⟩,⟨Z1129,Z4835,Z7673,Z1129⟩,⟨Z2027,(R Z5430 u90 90),Z2027,Z2027⟩,⟨(R u63 Z2814 63),(R Z6067 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z484,Z3876,Z7073,Z484⟩,⟨Z1309,Z5084,(R Z7837 u116 116),Z1309⟩,⟨(R u122 Z2172 122),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3057 127),Z6196,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4324,Z7218,(R (R Z719 u70 70) u80 80)⟩,⟨Z1499,Z5203,Z1499,Z1499⟩,⟨Z2347,Z5681,Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z6422,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z965,Z4692,(R Z7389 u116 116),Z965⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5328 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2524 49),(R (R Z5784 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z6590 u116 116),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,Z6636,(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4774 u36 36) u100 100),Z7571,Z1023⟩,⟨Z1871,Z5359,Z1871,Z1871⟩,⟨(R u49 Z2547 49),Z5839,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3741,(R Z6971 u70 70),(R u15 Z305 15)⟩,⟨(R u24 Z1190 24),(R (R Z4864 u36 36) u100 100),Z7706,(R u24 Z1190 24)⟩,⟨Z2083,Z5460,Z2083,Z2083⟩,⟨Z2880,(R (R Z6096 u70 70) u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4012 u36 36) u100 100),Z7121,(R u79 Z557 79)⟩,⟨Z1390,Z5125,Z1390,Z1390⟩,⟨Z2229,(R Z5572 u90 90),Z2229,Z2229⟩,⟨(R u63 Z3126 63),(R Z6228 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4456,(R Z7246 u118 118),(R u79 Z755 79)⟩,⟨Z1528,Z5243,Z1528,Z1528⟩,⟨Z2381,Z5728,Z2381,Z2381⟩,⟨(R u63 Z3272 63),Z6476,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z6668 u118 118),(R u1 Z42 1)⟩,⟨Z1074,(R Z4799 u90 90),(R Z7625 u118 118),Z1074⟩,⟨(R u102 Z1955 102),(R (R Z5377 u36 36) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2652,Z5865,Z2652,Z2652⟩⟩,⟨⟨Z349,Z3774,(R Z6994 u70 70),Z349⟩,⟨Z1235,Z4890,(R (R Z7730 u116 116) u118 118),Z1235⟩,⟨Z2121,Z5490,Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6136,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4172,Z7154,(R u15 Z634 15)⟩,⟨Z1427,(R (R Z5153 u36 36) u100 100),Z1427,Z1427⟩,⟨(R (R Z2268 u12 12) u36 36),Z5607,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3177,(R Z6286 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z864,Z4552,(R Z7276 u118 118),Z864⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5272 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5748,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R Z6527 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3639,(R (R Z6704 u116 116) u118 118),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1091 24),(R Z4819 u90 90),Z7648,(R u24 Z1091 24)⟩,⟨Z2003,Z5412,Z2003,Z2003⟩,⟨(R u113 Z2743 113),(R Z6042 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,Z7043,(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),(R (R Z5063 u36 36) u100 100),(R Z7788 u116 116),(R Z1286 u90 90)⟩,⟨Z2147,(R Z5510 u90 90),Z2147,Z2147⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z6163 u118 118),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨Z689,Z4268,Z7181,Z689⟩,⟨Z1471,Z5186,Z1471,Z1471⟩,⟨Z2317,(R (R Z5653 u36 36) u100 100),Z2317,Z2317⟩,⟨(R u63 Z3237 63),(R Z6344 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z936,Z4648,Z7339,Z936⟩,⟨Z1659,Z5312,Z1659,Z1659⟩,⟨Z2497,(R (R Z5772 u36 36) u100 100),Z2497,Z2497⟩,⟨Z3392,(R Z6562 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3688,(R Z6910 u70 70),(R u1 Z201 1)⟩,⟨Z1167,(R (R Z4839 u36 36) u100 100),Z7678,Z1167⟩,⟨Z2038,Z5436,Z2038,Z2038⟩,⟨(R u127 Z2837 127),(R Z6072 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3880,Z7101,(R u76 Z496 76)⟩,⟨Z1343,Z5089,Z1343,Z1343⟩,⟨(R u122 Z2176 122),(R Z5538 u90 90),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3068,Z6203,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z726 15),Z4348,(R Z7224 u116 116),(R u15 Z726 15)⟩,⟨Z1503,Z5207,Z1503,Z1503⟩,⟨Z2352,Z5693,Z2352,Z2352⟩,⟨(R u127 Z3256 127),Z6432,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z970,Z4712,Z7425,Z970⟩,⟨(R u102 Z1756 102),(R Z5333 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2528 113),(R (R Z5788 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R Z6596 u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R Z6644 u116 116),(R u65 Z24 65)⟩,⟨Z1046,Z4786,(R Z7575 u116 116),Z1046⟩,⟨(R Z1896 u38 38),(R (R Z5363 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z5843,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u15 Z315 15),Z3756,(R Z6977 u70 70),(R u15 Z315 15)⟩,⟨(R u24 Z1194 24),Z4876,Z7712,(R u24 Z1194 24)⟩,⟨Z2095,(R (R Z5465 u36 36) u100 100),Z2095,Z2095⟩,⟨(R (R Z2909 u88 88) u118 118),Z6108,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4036,(R Z7125 u116 116),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1395,Z5135,Z1395,Z1395⟩,⟨Z2238,(R Z5581 u90 90),Z2238,Z2238⟩,⟨(R u63 Z3138 63),Z6246,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4492,Z7252,(R u15 Z762 15)⟩,⟨Z1535,Z5252,Z1535,Z1535⟩,⟨(R u102 Z2385 102),Z5735,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3292 127),Z6494,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R Z6678 u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1078 24),(R (R Z4803 u36 36) u100 100),Z7634,(R u24 Z1078 24)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R Z5381 u36 36) u100 100),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨Z2669,Z5883,Z2669,Z2669⟩⟩,⟨⟨(R u24 Z373 24),Z3797,(R Z7018 u70 70),(R u24 Z373 24)⟩,⟨Z1247,Z4894,Z7750,Z1247⟩,⟨Z2130,Z5496,Z2130,Z2130⟩,⟨(R u113 Z2958 113),Z6144,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4189,Z7159,(R u79 Z648 79)⟩,⟨(R u76 Z1437 76),Z5166,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u76 Z2275 76),(R (R Z5615 u36 36) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3199 u58 58),Z6302,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z888,(R (R Z4566 u36 36) u100 100),Z7283,Z888⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5276 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5752,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,Z6538,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R Z6891 u70 70),(R u65 Z128 65)⟩,⟨Z1095,(R Z4823 u90 90),Z7662,Z1095⟩,⟨Z2009,(R Z5418 u90 90),Z2009,Z2009⟩,⟨Z2768,(R Z6054 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),Z3861,Z7048,(R u65 Z452 65)⟩,⟨Z1291,Z5069,(R Z7810 u118 118),Z1291⟩,⟨(R Z2159 u58 58),(R Z5516 u90 90),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3024 63),Z6174,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z693,(R (R Z4276 u36 36) u100 100),(R Z7186 u118 118),Z693⟩,⟨Z1481,(R Z5194 u90 90),Z1481,Z1481⟩,⟨Z2328,Z5660,Z2328,Z2328⟩,⟨(R u63 Z3242 63),Z6407,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z941,Z4661,Z7348,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5316,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2504 u80 80),(R (R Z5776 u36 36) u100 100),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3415,Z6572,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3694,(R (R Z6914 u70 70) u116 116),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),Z4847,(R Z7683 u118 118),(R Z1176 u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5441,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R Z6079 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z512,Z3885,Z7108,Z512⟩,⟨Z1364,(R Z5102 u90 90),Z1364,Z1364⟩,⟨(R u122 Z2181 122),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3092 u58 58),Z6210,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u15 Z734 15),Z4368,Z7230,(R u15 Z734 15)⟩,⟨Z1507,Z5215,Z1507,Z1507⟩,⟨Z2360,Z5704,Z2360,Z2360⟩,⟨(R u127 Z3260 127),(R Z6440 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u24 Z975 24),Z4752,Z7430,(R u24 Z975 24)⟩,⟨Z1785,(R Z5337 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2532 113),Z5820,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,Z6612,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33955 ok33955)
