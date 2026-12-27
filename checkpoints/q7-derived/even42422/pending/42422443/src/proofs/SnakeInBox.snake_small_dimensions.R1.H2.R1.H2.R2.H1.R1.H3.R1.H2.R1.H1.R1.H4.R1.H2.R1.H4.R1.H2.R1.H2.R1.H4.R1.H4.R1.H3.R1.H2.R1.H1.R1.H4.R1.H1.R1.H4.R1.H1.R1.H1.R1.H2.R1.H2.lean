import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s30099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 1044950569250865232) (lf 57349)) (node (lf 10773348927598900822020) (lf 102264782405656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436432397) (lf 122604942229516) (lf 5436432397) (lf 5436432397)) (node (lf 7449927759) (lf 882782500026875916) (lf 7449927759) (lf 7449927759))) (node (node (lf 84122371432581) (lf 3375481) (lf 84122371432581) (lf 84122371432581)) (node (lf 11409866894) (lf 8265105201110486532124) (lf 11409866894) (lf 11409866894)) (node (lf 64327135158341) (lf 97863783407666) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 990882084149657636) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1204243) (lf 16644333688) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 138553095848026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 122610311200848) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419804) (lf 9002893911361545863218) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378253) (lf 6862891436130552741904) (lf 1946378253) (lf 1946378253)) (node (lf 35738221912093) (lf 963883575726997582) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564517) (lf 7748515291257270468616) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 111057922768956) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3195219) (lf 1099005860212736104) (lf 1204363)) (node (lf 15503515783) (lf 1080947480969347096) (lf 15503515783) (lf 15503515783)) (node (lf 7315628045) (lf 1098955282677751820) (lf 7315628045) (lf 7315628045)) (node (lf 62129722695761) (lf 1098955282677628940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 117659287601196) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430036119) (lf 122608700391484) (lf 14430036119) (lf 14430036119)) (node (lf 9150697582724241866934) (lf 1098969576328626214) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704687645) (lf 1116999922186387510) (lf 5704687645) (lf 5704687645)) (node (lf 35737953558581) (lf 1080958476085788716) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 1099000919389798492) (lf 778327) (lf 778327)) (node (lf 974943) (lf 990889781804892210) (lf 974943) (lf 974943))) (node (node (lf 270359) (lf 131951059927056) (lf 270359) (lf 270359)) (node (lf 565315) (lf 1080981565829988436) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 990866692060708872) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 8117459212916736180292) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8265123213309972791320) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 90167201751076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 9002812838871671652388) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049477) (lf 1080971122617221136) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825639475) (lf 12214337590) (lf 3825639475) (lf 3825639475)) (node (lf 104575551798932480008470554) (lf 122608700489796) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956283625) (lf 882798990016872490) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 12282159239) (lf 12282159239)) (node (lf 1116994424628740248) (lf 8043744285419708792884) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942181) (lf 8117197971152999383048) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 8117450199120411656248) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 9297996761853464100880) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 9298167939321234718810) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098150) (lf 747674511205515276) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244337) (lf 945863681135755332) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 810733699129049116) (lf 7315234829) (lf 7315234829)) (node (lf 63227757748243) (lf 122606955495466) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867061) (lf 90167201726500) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171591) (lf 1135014318951071772) (lf 1171591) (lf 1171591)) (node (lf 7852236853) (lf 16107044928) (lf 7852236853) (lf 7852236853)) (node (lf 53332555817045) (lf 122608834936902) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 828760191998033970) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635278472) (lf 1080987066810892384) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 137451504287914) (lf 8265105217603160948794) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892515) (lf 801715505831755784) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 1098979471933669432) (lf 3187075) (lf 3187075))) (node (node (lf 15100813469) (lf 8265123208911926280208) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 1004413776705437704) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 8117396131735627300876) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 990900776921169990) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155655) (lf 3391821) (lf 120953527566416) (lf 155655)) (node (lf 125906229436549) (lf 123155503644696) (lf 125906229436549) (lf 125906229436549)) (node (lf 7315628107) (lf 891789698409218060) (lf 7315628107) (lf 7315628107)) (node (lf 16175194319) (lf 8560181039900245147660) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 130853293572238) (lf 8265123215508996046876) (lf 130853293572238) (lf 130853293572238)) (node (lf 6241820741) (lf 1004410481391730744) (lf 6241820741) (lf 6241820741)) (node (lf 1135043461982748852) (lf 8117513238520078680100) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570453523) (lf 878301994438541356) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 136355548954736) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 134148203995216) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 8117459203021131530290) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4093878285) (lf 8264843985735028801552) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810909) (lf 8043744299713359953998) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241445) (lf 9002902895471056437256) (lf 15638241445) (lf 15638241445)) (node (lf 3195157) (lf 7248412732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520700901422022666) (lf 8043708241229526974488) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535523139655) (lf 1004403882979688484) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584161873) (lf 990868891083964428) (lf 7584161873) (lf 7584161873))) (node (node (lf 1155085) (lf 878287698908119056) (lf 1155085) (lf 1155085)) (node (lf 133602810945683) (lf 136350985551916) (lf 133602810945683) (lf 133602810945683)) (node (lf 15101255833) (lf 122609640030268) (lf 15101255833) (lf 15101255833)) (node (lf 70926621122665) (lf 882796793678037030) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981059645284696068) (lf 1008913531397734458) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 66524816023607) (lf 9150666019036560490540) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 1099005860212703327) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 882806686598266936) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 7600833256674315042832) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 1135026961187029076) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 6272631652368769122316) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 7748542345840383574084) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 7315234859) (lf 98966515908636) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192783) (lf 1099000915631702052) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 828752496758816804) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907278172292) (lf 927848735823216664) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325524299827) (lf 136351656640566) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 1044942872669577284) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 7305793452179133595690) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1253401) (lf 123158389325908) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 843811) (lf 738665109706276872) (lf 843811) (lf 843811)) (node (lf 8658034753) (lf 909828285167910968) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830105) (lf 1134986279256588304) (lf 2214830105) (lf 2214830105)) (node (lf 15503909063) (lf 630578720997998600) (lf 15503909063) (lf 15503909063)) (node (lf 16712016103) (lf 8560054939110678544396) (lf 16712016103) (lf 16712016103)) (node (lf 3277107) (lf 9003002007648207601732) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 9150422815860589019164) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 1004403883919212594) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582258228) (lf 7748515306650433257508) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1140957193) (lf 13087703092) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573477) (lf 131955220676686) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241869909) (lf 122609103142986) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 891810587452342322) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 1117024662070427760) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026805) (lf 1080977167783411776) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 9002812823478508863496) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 945863679390810172) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 9298167898639304491024) (lf 303139) (lf 303139)) (node (lf 58829174300683) (lf 1004423672310235144) (lf 58829174300683) (lf 58829174300683)) (node (lf 1126030764498567338) (lf 909804095509331980) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473729) (lf 1044946171204337738) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 134148204101712) (lf 1106053)) (node (lf 1026919682161262724) (lf 8855211858086892765208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7315529797) (lf 122604942393356) (lf 7315529797) (lf 7315529797)) (node (lf 16040911055) (lf 8117477196528920117260) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (node (lf 7583834129) (lf 9298239962830412316700) (lf 7583834129) (lf 7583834129)) (node (lf 1761367) (lf 122607895183416) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 9003001990056021557284) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 878304194132918326) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418967) (lf 7600896322462261133356) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553499295962) (lf 1044957723190165586) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105000128732) (lf 8560199075189475590194) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 121506572230797) (lf 94567664025616) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899516968988) (lf 9298122896727891165262) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1099005867796758692) (lf 9002920909869565952008) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375385) (lf 120953527566396) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 12550774955) (lf 981868287690965016) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465358) (lf 891802892548751396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175186152) (lf 765702100633337892) (lf 16175186152) (lf 16175186152))) (node (node (lf 3020136461) (lf 107212047908880) (lf 3020136461) (lf 3020136461)) (node (lf 6863008549520194945170) (lf 12080119860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040033) (lf 14966161468) (lf 2040033) (lf 2040033)) (node (lf 13872496543863466164280) (lf 909818391442309158) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838675991) (lf 131954482479168) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119897) (lf 98961684168756) (lf 66524279119897) (lf 66524279119897)) (node (lf 12986944728738600452128) (lf 6051162634893771505672) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056415) (lf 945857082320977976) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 810727103401459728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 8855419057754612645974) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7453223273088327909388) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 9002920942854914785348) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 33538124898317) (lf 10469670940) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223377) (lf 122606687060006) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 828752498637864996) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 1116999920173121560) (lf 5301723147) (lf 5301723147)) (node (lf 33538930286629) (lf 131953878499386) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855819) (lf 122608700719172) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712016057) (lf 8117450191423830261802) (lf 16712016057) (lf 16712016057))) (node (node (lf 3825475609) (lf 981902379597906006) (lf 3825475609) (lf 3825475609)) (node (lf 67623924949035) (lf 8265069186607118663734) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 9002749773083725561864) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 945857082321141816) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214797329) (lf 9150512881256066826256) (lf 2214797329) (lf 2214797329)) (node (lf 13356277897) (lf 1004393985495842824) (lf 13356277897) (lf 13356277897)) (node (lf 1117024664621465828) (lf 7305712370893166362636) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 909835981749305414) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119165653132) (lf 1116978477548437532) (lf 95119165653132) (lf 95119165653132)) (node (lf 133605092909203) (lf 882803389875388466) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 9002893903664964468772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907356971112272592904) (lf 1597504) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 134152768102578) (lf 16107044948) (lf 134152768102578) (lf 134152768102578)) (node (lf 6241869853) (lf 1044946171204460618) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 1098976173398392882) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 6641512492847125954576) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 1008923970718318656) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 882780298319200264) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1098986069003108412) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 702645109048705048) (lf 1351843) (lf 1351843)) (node (lf 1053962173398212802) (lf 1098953083654234120) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930605) (lf 76973062193164) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 8560235117180634153034) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1098993765584830546) (lf 1597573)) (node (lf 1324114368157466630) (lf 819738699360550936) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7315529741) (lf 1044912086343999500) (lf 7315529741) (lf 7315529741)) (node (lf 62129856946281) (lf 945832893065330700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 102266124582956) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134471) (lf 122607895412792) (lf 14430134471) (lf 14430134471)) (node (lf 16577880247) (lf 801732000385220646) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704687635) (lf 963877534855512118) (lf 5704687635) (lf 5704687635)) (node (lf 1107986675685277846) (lf 1135001672419377196) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138553499295900) (lf 1044956066809110620) (lf 138553499295900) (lf 138553499295900)) (node (lf 1056863) (lf 1044932977064804402) (lf 1056863) (lf 1056863))) (node (node (lf 120957017759898) (lf 9664200720) (lf 120957017759898) (lf 120957017759898)) (node (lf 4362575929) (lf 9298167932724164952142) (lf 4362575929) (lf 4362575929)) (node (lf 7047274567) (lf 74774039101448) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 134148204101692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (node (lf 129205167038635) (lf 8265105198911463276568) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717199) (lf 122606553006116) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 801730897652367396) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049483) (lf 981891930814890000) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929061901273685835922) (lf 123157382692916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983000) (lf 909834881834975295) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130805) (lf 7231925411090868355114) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282175639) (lf 963883583041880142) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 8265069185507607035956) (lf 136901614297241) (lf 136901614297241)) (node (lf 17248821469) (lf 7231754255613330292744) (lf 17248821469) (lf 17248821469)) (node (lf 1153058960071049438) (lf 1098979471933276216) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1826977) (lf 837748699823554576) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 9150593984532266614870) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 738667311950757900) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 107759387934788) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 136349911810076) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 122606687223846) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 909817289648865316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187983) (lf 927848736091652124) (lf 1187983) (lf 1187983)) (node (lf 64325255864357) (lf 688192) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675162) (lf 108858027147334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 93465736773674) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393367) (lf 1135024766928781398) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 1008908577555349562) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 9002776794681489833992) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 1098979471933440056) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830161) (lf 1134986279256752144) (lf 6509830161) (lf 6509830161)) (node (lf 1613961) (lf 882780300131205128) (lf 1613961) (lf 1613961)) (node (lf 7315742795) (lf 828739301277106188) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 990900775847329862) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188963496839159812) (lf 3228021) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11476983951) (lf 1008892084881096732) (lf 11476983951) (lf 11476983951)) (node (lf 1089990970752647314) (lf 122607492530226) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028021) (lf 8117477209723059650596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 720655664502898824) (lf 14631329882) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 1099000918181838922) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558077) (lf 7748515314347014651954) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627467) (lf 8264825971336519286800) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 1135030259721961536) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 74774038937608) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1098987168514752572) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 9297861658262689251352) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1004392886252634124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 882782498147827724) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 9003002010946742485066) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 115455969345616) (lf 90117)) (node (lf 88255274414894044026257412) (lf 10201071640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241738821) (lf 882782497342480396) (lf 6241738821) (lf 6241738821)) (node (lf 13503521126143666995278) (lf 9002893890470824935436) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9731907717) (lf 3424633) (lf 9731907717) (lf 9731907717)) (node (lf 15973302438) (lf 8855401011470265925660) (lf 15973302438) (lf 15973302438)) (node (lf 5704933445) (lf 122607492759602) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982863540) (lf 1044925280483409956) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 221203) (lf 16644595832) (lf 221203) (lf 221203)) (node (lf 93696104730989123407757334) (lf 131956428636256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820701) (lf 127550328922192) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658288700) (lf 7453376416366379712562) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878299) (lf 702640711002193936) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311917) (lf 981897974504915022) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778560549) (lf 8117450172732132589576) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 115454224498748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3277139) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 1116976278525181976) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249052440094292082700) (lf 1099000914021089292) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7584194665) (lf 8560235083095773691916) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 133602945179827) (lf 119858310889516) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 122608834625596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 7453367402570055188518) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069306884) (lf 1135014320695902262) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 31339772813337) (lf 8855401020266358947884) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 127550597431359) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 1044932977333436466) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 136349106503696) (lf 270351) (lf 270351)) (node (lf 581699) (lf 1117010363385823316) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1044909887589253128) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 891820485607211076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 8855419023669752184856) (lf 3020251173) (lf 3020251173)) (node (lf 6510223439) (lf 90167202013220) (lf 6510223439) (lf 6510223439)) (node (lf 7986896947) (lf 828752495416639524) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 13087473688) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864371) (lf 12214501430) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 945863680263340100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 93463857561642) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642887) (lf 117658683621460) (lf 14429642887) (lf 14429642887)) (node (lf 1116994424628740248) (lf 8265105214304626065460) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 876647) (lf 8559919828922833928200) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 882806689282687032) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 927820693310537744) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 9298240000213807661152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361844068098148) (lf 765688906493804556) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162419) (lf 9002956971651933814852) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 8855247889082935050268) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222141603906) (lf 1004411579963850794) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528305913909) (lf 1098968476816998436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706439) (lf 11544059948) (lf 13892706439) (lf 13892706439)) (node (lf 7852171301) (lf 16643981376) (lf 7852171301) (lf 7852171301)) (node (lf 6510321755) (lf 1098987168514957382) (lf 6510321755) (lf 6510321755)) (node (lf 16980598971) (lf 828760193340211250) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1269787) (lf 1269787)) (node (lf 137451504287898) (lf 9298167921729048674362) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990891) (lf 7748434226463977652232) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 891820483057057852) (lf 3195139) (lf 3195139))) (node (node (lf 10805780625) (lf 8855419019271705673744) (lf 10805780625) (lf 10805780625)) (node (lf 6107553867) (lf 74773166686216) (lf 6107553867) (lf 6107553867)) (node (lf 16846250187) (lf 8560117989505461846028) (lf 16846250187) (lf 16846250187)) (node (lf 3326269) (lf 1044943972449714246) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 1098999263142838352) (lf 155659)) (node (lf 810742502000967812) (lf 131951596797976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6241738765) (lf 1004411577950584844) (lf 6241738765) (lf 6241738765)) (node (lf 1974511) (lf 891789699281633292) (lf 1974511) (lf 1974511))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 4362444817) (lf 9298140883638609985564) (lf 4362444817) (lf 4362444817)) (node (lf 7852499029) (lf 1004411580903374904) (lf 7852499029) (lf 7852499029)) (node (lf 2023543) (lf 945846088949710884) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 138554572243056) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 134155384815696) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 891810590002561074) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6241361933) (lf 8855139796094808195088) (lf 6241361933) (lf 6241361933)) (node (lf 68723570745373) (lf 8265105228598277226574) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 909801896888844296) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 134148203872316) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 10994736881380184383522) (lf 8265069170114444247064) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 61028331806791) (lf 122606552842276) (lf 61028331806791) (lf 61028331806791)) (node (lf 111225898279995991999184976) (lf 1044912086612508684) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140957195) (lf 13087408144) (lf 1140957195) (lf 1140957195)) (node (lf 102816619585683) (lf 138550008840236) (lf 102816619585683) (lf 102816619585683)) (node (lf 2040023) (lf 127550328922172) (lf 2040023) (lf 2040023)) (node (lf 66528306077753) (lf 9002893904764476096550) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981059645553131524) (lf 1080971125435793466) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 66524279136281) (lf 9298239971626505338924) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 1099005867393450088) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 891813885987225656) (lf 2105567) (lf 2105567))) (node (node (lf 516123) (lf 8264916043329066860560) (lf 516123) (lf 516123)) (node (lf 1630403) (lf 1080987063388209236) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 6789140486433576091660) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 8117477227315245695044) (lf 3260709) (lf 3260709)))) (node (node (node (lf 882795696314450053) (lf 3514795) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 33538124898341) (lf 102265050841116) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412305) (lf 1004396186532397094) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 7748461263454904713252) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907479523460) (lf 963859940656201752) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3557187621) (lf 12482773050) (lf 3557187621) (lf 3557187621)) (node (lf 121510733439131) (lf 1044957722250641476) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712114361) (lf 7453367404769078444074) (lf 16712114361) (lf 16712114361))) (node (node (lf 1677910025) (lf 131954482479188) (lf 1677910025) (lf 1677910025)) (node (lf 33539064487979) (lf 1080963973643763766) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 7231862342004387381256) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 8117477220718175928376) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830097) (lf 927820693713305616) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1004379691844468744) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145189) (lf 765688909715030028) (lf 16175145189) (lf 16175145189)) (node (lf 3309875) (lf 1044942872938086468) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 85767544635420) (lf 95119232770189) (lf 95119232770189)) (node (lf 102158438020456222074355730) (lf 97860763222066) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 8117450188125295378468) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361882121) (lf 13087719478) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 136353267253326) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718605909) (lf 1004418179181199434) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 97861904072754) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 1135039060579942512) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026797) (lf 117653516222528) (lf 35738222026797) (lf 35738222026797)) (node (lf 1597603) (lf 7231952413996934955016) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 990899676335603772) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 9150666003643397701648) (lf 319523) (lf 319523)) (node (lf 58829979607051) (lf 1044909887320743944) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584194667) (lf 76971183144972) (lf 7584194667) (lf 7584194667)) (node (lf 3506497) (lf 111057922818122) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 990907373990936658) (lf 1138821)) (node (lf 8412526040113556504708) (lf 810731500105793560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436383245) (lf 1004418175020449804) (lf 5436383245) (lf 5436383245)) (node (lf 1958119) (lf 8560199054298754662412) (lf 1958119) (lf 1958119))) (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 167133283975184) (lf 9298275991627431346204) (lf 167133283975184) (lf 167133283975184)) (node (lf 12617996332616565440534) (lf 1004418177973239864) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986667575) (lf 1044925280752042020) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 107214598045750) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 8855274919476792344620) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160135155868) (lf 115455969452114) (lf 123160135155868) (lf 123160135155868)) (node (lf 140754468896988) (lf 909824988512075826) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 121506840682637) (lf 98965710602256) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 8265123242996786741326) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 945830694042075144) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 1098999263142838332) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 1008889885857841176) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 1004411579561197604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181843694) (lf 8560054952304818077732) (lf 17181843694) (lf 17181843694))) (node (node (lf 80999653353768227677749252) (lf 927848735286345744) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929061901273753084066) (lf 12080283700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843353) (lf 134155384815676) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259417144) (lf 1044926379995037734) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838921751) (lf 136352529055808) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023577) (lf 1080962874132135988) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 6567671468958578475016) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 990893079265771576) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 8264952072126085890064) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 9150566962934502342742) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 738667310071709708) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 945863679390908484) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 119857237147676) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965201) (lf 1004410480183771174) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 9002839860469435924516) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 13087506460) (lf 5301723143) (lf 5301723143)) (node (lf 4094107701) (lf 136351925076026) (lf 4094107701) (lf 4094107701)) (node (lf 120410684874907) (lf 1098986069003329604) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360888) (lf 8560172049193664806954) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3825410057) (lf 1008923975214694486) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 8043744286519220420662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 7231889363602151653384) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 990893079265935416) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346521) (lf 963849490866536464) (lf 4362346521) (lf 4362346521)) (node (lf 1908935) (lf 1004403881100640264) (lf 1908935) (lf 1908935)) (node (lf 1925227) (lf 801717704855011340) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 7748542346939895201862) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188959098322862084) (lf 3457393) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611226252) (lf 7896134290838605381660) (lf 11611226252) (lf 11611226252)) (node (lf 1089990970954113218) (lf 1004410480989077554) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641320629) (lf 891802891542118436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296319140) (lf 16643981396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605853) (lf 1044957722653294666) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 7305793456577180106802) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 684626312492679184) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 1080981565829988416) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 74772159889416) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 108857020432444) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 7895909108658213191704) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 1098953083654496264) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194605) (lf 1098955282677465100) (lf 7584194605) (lf 7584194605)) (node (lf 3195205) (lf 9002956974950468698186) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1044956067077619804) (lf 1138823)) (node (lf 10847144912192639614982) (lf 8855256894083166552088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7315628101) (lf 1044957718492545036) (lf 7315628101) (lf 7315628101)) (node (lf 62129856946257) (lf 990868890010124300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 11543248940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650899) (lf 1099000916973879352) (lf 16577650899) (lf 16577650899)) (node (lf 16577781975) (lf 828753598149492774) (lf 16577781975) (lf 16577781975))) (node (node (lf 3557007385) (lf 981891933365026870) (lf 3557007385) (lf 3557007385)) (node (lf 1107986675685179542) (lf 8265069181109560524844) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1826911) (lf 1044957723861254236) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 97863783284786) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084556) (lf 113259361976336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362575905) (lf 9150666037728258162766) (lf 4362575905) (lf 4362575905)) (node (lf 7047274535) (lf 1098953083654373384) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 7453376426261984362564) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3473755) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 8855401009271242670104) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998051014) (lf 1004418176631062564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986913395) (lf 7453286336677250744356) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321394720901) (lf 1008895936393117712) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 909834883244310596) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 801734199408476202) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429659287) (lf 981897981551394894) (lf 14429659287) (lf 14429659287)) (node (lf 136901614280857) (lf 8855364995867386429492) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101304993) (lf 7305541231908302716936) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 7453367412465659838520) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 837748701165731856) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 9298167937122211463254) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 747674507984289804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 1098986069003206724) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 138548935098396) (lf 7315234853) (lf 7315234853)) (node (lf 50033618231379) (lf 1004418176765280294) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 90165322678308) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 107212853379100) (lf 13892722831) (lf 13892722831)) (node (lf 7852204085) (lf 14362001472) (lf 7852204085) (lf 7852204085)) (node (lf 9224371956933029609626) (lf 122608834707526) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 1098971775352045610) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805780617) (lf 1008926176385433690) (lf 10805780617) (lf 10805780617)) (node (lf 138001260109995) (lf 1080966172667019322) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 801715504489578504) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 9002956965054864048184) (lf 17248952545) (lf 17248952545))) (node (node (lf 6510092321) (lf 8043744265628499492880) (lf 6510092321) (lf 6510092321)) (node (lf 15637979273) (lf 1004410478170505224) (lf 15637979273) (lf 15637979273)) (node (lf 7315742763) (lf 7231952416195958210572) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 1044943972181082182) (lf 3440955) (lf 3440955)))) (node (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040419495) (lf 1080949679992766492) (lf 16040419495) (lf 16040419495)) (node (lf 8929206034056095482002) (lf 1004418177570586674) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205941) (lf 8560199067492894195748) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 79724123619464) (lf 15033983072) (lf 79724123619464) (lf 79724123619464)) (node (lf 30239992635415) (lf 131955757547606) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 115455096930384) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366109) (lf 8117450195821876772914) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 8855121781696298680336) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977645) (lf 1117024657037197376) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693637) (lf 1098953083654209544) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 111056043720764) (lf 3227913) (lf 3227913))) (node (node (lf 10773132750418740527108) (lf 94568200896536) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436432453) (lf 1004393985764278284) (lf 5436432453) (lf 5436432453)) (node (lf 7584211051) (lf 7748515293456293724172) (lf 7584211051) (lf 7584211051)) (node (lf 3342661) (lf 9003056054142271029322) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 1098993765584617552) (lf 155653)) (node (lf 99517413499013) (lf 113259898847256) (lf 99517413499013) (lf 99517413499013)) (node (lf 7315480645) (lf 882782499154460684) (lf 7315480645) (lf 7315480645)) (node (lf 16175194347) (lf 891789697402585100) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (node (lf 15973302414) (lf 9150548916650155622428) (lf 15973302414) (lf 15973302414)) (node (lf 7852433491) (lf 1099000916571226162) (lf 7852433491) (lf 7852433491)) (node (lf 1117027414004498612) (lf 90167201890340) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 417811) (lf 16913031292) (lf 417811) (lf 417811)) (node (lf 101717107957927) (lf 136354475212896) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 7248535632) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 891810588123512882) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214830093) (lf 702640712344371216) (lf 2214830093) (lf 2214830093)) (node (lf 68723839311901) (lf 1008919572671791182) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 882780301003620360) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 120952453726268) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3342675) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 927825091759816728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285802479628) (lf 1004393987374891044) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584194641) (lf 9002956940865608237068) (lf 7584194641) (lf 7584194641))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 102816485367955) (lf 123156845821996) (lf 102816485367955) (lf 102816485367955)) (node (lf 1843415) (lf 122609103093820) (lf 1843415) (lf 1843415)) (node (lf 66528440393833) (lf 882796791798988838) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981046451145162756) (lf 927848738104918074) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 66524279136309) (lf 8265123224305089069100) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 127550597431391) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 9003056040948131495986) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 138548129792016) (lf 778273) (lf 778273)) (node (lf 614467) (lf 1135024762163740756) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 9003056017858387312648) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 9002902928456405270596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 4094009387) (lf 8855446045267516456984) (lf 4094009387) (lf 4094009387)) (node (lf 7583965263) (lf 122606553235492) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 7231952429390097743908) (lf 7718199347) (lf 7718199347))) (node (node (lf 774698310208405636) (lf 878301993096364056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 1004418178778546244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283577) (lf 1044928579018129450) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 117660831105108) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475160) (lf 8265123228703135580212) (lf 136351858475160) (lf 136351858475160)) (node (lf 942183) (lf 630578721870413832) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 9002893914660080746552) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826959) (lf 1080943082922835984) (lf 1826959) (lf 1826959)) (node (lf 14430101703) (lf 122606687084582) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803303) (lf 7231889365801174908940) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195187) (lf 8560280149878373056580) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 8264979100320919928860) (lf 59927477723173) (lf 59927477723173)) (node (lf 102157552558725185994768402) (lf 122606955888682) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329169461) (lf 7453367401470543560740) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1695887) (lf 11543273516) (lf 1695887) (lf 1695887)) (node (lf 101716973740197) (lf 16912449600) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057755) (lf 1099000917913403462) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 9002839868166017318962) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 1117015865977405536) (lf 3959660571) (lf 3959660571)) (node (lf 137451504222362) (lf 9298239979323086733370) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925315) (lf 8117369107938839773192) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 909834881834975292) (lf 3219847) (lf 3219847))) (node (node (lf 15100813465) (lf 8855446040869469945872) (lf 15100813465) (lf 15100813465)) (node (lf 7181295691) (lf 122604673957896) (lf 7181295691) (lf 7181295691)) (node (lf 16846250155) (lf 828739304498331660) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 945866977925791818) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3359055) (lf 127550597431376) (lf 548875)) (node (lf 1026919682631049378) (lf 136349643374616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7315480589) (lf 1004413776973873164) (lf 7315480589) (lf 7315480589)) (node (lf 16040943823) (lf 909804095912099852) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 7583834157) (lf 8855446047466539712540) (lf 7583834157) (lf 7583834157)) (node (lf 7852433477) (lf 1004413779926663224) (lf 7852433477) (lf 7852433477)) (node (lf 8121147479) (lf 9002956954059747770404) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 138555109113976) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 1004423677276291154) (lf 139103053766813) (lf 139103053766813)) (node (lf 140754468946164) (lf 9002902918560800620594) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 6241624093) (lf 9150287701274697891856) (lf 6241624093) (lf 6241624093)) (node (lf 95509714830349899919687708) (lf 8855401038958056620110) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16443547813) (lf 8560199052099731406856) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 115455969345596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 8855364980474223640600) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523106831) (lf 882795693293994020) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753663541480) (lf 9003056020057410568204) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1946296333) (lf 774708755769425936) (lf 1946296333) (lf 1946296333)) (node (lf 133603213631667) (lf 100067638165556) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761433) (lf 7248273468) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515496) (lf 891803991053746214) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981059645553180676) (lf 1135014320964337722) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 35737953542169) (lf 8855256909476329340980) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843297) (lf 134148204101727) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 909828284765143096) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 8855211853688846254096) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 1135030259721961556) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 738667308729532428) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 8560199085085080240196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 10469507100) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434513) (lf 1004400584578973734) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 8117396144929766834212) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 963877532842246168) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 12482936890) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139083) (lf 107759387836479) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 882798990822244394) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3825410071) (lf 138551552344148) (lf 3825410071) (lf 3825410071)) (node (lf 33539064487963) (lf 1116992771199598646) (lf 33539064487963) (lf 33539064487963)) (node (lf 942115) (lf 738665111048454152) (lf 942115) (lf 942115)) (node (lf 8657969217) (lf 909828287046959160) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346525) (lf 7896134284241535614992) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 738665112055087112) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 801717703512834060) (lf 16712016101) (lf 16712016101)) (node (lf 3326259) (lf 9003056050843736145988) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 1008892084880932892) (lf 95119165653132) (lf 95119165653132)) (node (lf 133605361377491) (lf 97862910705714) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676543674628493180980) (lf 8560172045895129923620) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5435957261) (lf 13087752250) (lf 5435957261) (lf 5435957261)) (node (lf 101167217918116) (lf 14630469716) (lf 101167217918116) (lf 101167217918116)) (node (lf 51133398294557) (lf 990902975072010314) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 1044932977064640562) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 5756068777307456864272) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 131948912214080) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 828737103596027912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 1044942872669356092) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 9298239956233342550032) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 74774039224328) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194661) (lf 945832893065166860) (lf 7584194661) (lf 7584194661)) (node (lf 3522881) (lf 1098989367538090058) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 9003002015344788996178) (lf 1204357)) (node (lf 1368103) (lf 810731501447970840) (lf 1368103) (lf 1368103)) (node (lf 7315628113) (lf 990868890211549196) (lf 7315628113) (lf 7315628113)) (node (lf 1958095) (lf 909804097791148044) (lf 1958095) (lf 1958095))) (node (node (lf 5033517067) (lf 3441021) (lf 5033517067) (lf 5033517067)) (node (lf 1369155863667114000) (lf 98967589650476) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 12618104422856248672278) (lf 1004423675531460664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 1098968476817391652) (lf 16712130743) (lf 16712130743))) (node (node (lf 945853788618670227) (lf 927848737836482614) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 828762948696850582) (lf 927836086473326636) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1135030266232520860) (lf 122609640243282) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 945853783786258482) (lf 1056887) (lf 1056887))) (node (node (lf 87971467575436) (lf 100065222246416) (lf 87971467575436) (lf 87971467575436)) (node (lf 516155) (lf 8855446074954330406990) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 990866690986868744) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 127550597431356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 15772000427) (lf 1080947480969510936) (lf 15772000427) (lf 15772000427)) (node (lf 131405532717255) (lf 1004413778584485924) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 765702103854563364) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 86321394720907) (lf 107212048072720) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 117659824472116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950489) (lf 891820484734795844) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710125199416) (lf 91266713518118) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268893331) (lf 113255335444515) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 927840484922605620) (lf 101717107974297) (lf 101717107974297)) (node (lf 106390194929471084095471648) (lf 6789032397843495747592) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 1044936275599523896) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 8855247882485865283600) (lf 1319063) (lf 1319063)) (node (lf 15369543813) (lf 9298140915524447191126) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 8117306059743079727116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 990899676335702084) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 123155772080156) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192721) (lf 1004411579695415334) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 882795691481989156) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 878301993364799516) (lf 9731956875) (lf 9731956875)) (node (lf 64325524332597) (lf 138550948364346) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675210) (lf 1099000917779185732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 882798992701292586) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 1008923977362178134) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550600218) (lf 8265105215404137693238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 765686708812726280) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 1044936275599687736) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830169) (lf 1008885487811330064) (lf 6509830169) (lf 6509830169)) (node (lf 1630345) (lf 74773166522376) (lf 1630345) (lf 1630345)) (node (lf 7449976939) (lf 8560090967907697573900) (lf 7449976939) (lf 7449976939)) (node (lf 3522871) (lf 8560199086184591867974) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 95119165653132) (lf 8265069172313467502620) (lf 95119165653132) (lf 95119165653132)) (node (lf 981902380672499858) (lf 1004411580500721714) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664576181) (lf 891802893421166628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88520417976457) (lf 1597524) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152566751396) (lf 16912449620) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510321749) (lf 111057922941002) (lf 6510321749) (lf 6510321749)) (node (lf 68727732084797) (lf 7453367409167124955186) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550627475) (lf 7600743184681767469072) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 1080983764853276736) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258181) (lf 990866690986704904) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 1044943972181000252) (lf 3383707) (lf 3383707))) (node (node (lf 1400995) (lf 8264843990133075312664) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 1099000913752653832) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389500973) (lf 7305793435686459179020) (lf 8389500973) (lf 8389500973)) (node (lf 3227973) (lf 8560280153176907939914) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 9003056064037875679324) (lf 1204359)) (node (lf 12282290311) (lf 9150404799263056248856) (lf 12282290311) (lf 12282290311)) (node (lf 6241689613) (lf 76973062479884) (lf 6241689613) (lf 6241689613)) (node (lf 7584211049) (lf 1044912086343876620) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 113261241024556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134423) (lf 107756703440956) (lf 14430134423) (lf 14430134423)) (node (lf 16577781943) (lf 882796790993616934) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704491033) (lf 1008913531129298998) (lf 5704491033) (lf 5704491033)) (node (lf 1107986125593821334) (lf 8855364991469339918380) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794719) (lf 120953527591004) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 1098976173398556722) (lf 1007727) (lf 1007727))) (node (node (lf 120956816408716) (lf 9664364560) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362543137) (lf 981902372551442516) (lf 4362543137) (lf 4362543137)) (node (lf 7449927751) (lf 9002956938666584981512) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 891820483728162884) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 15772115115) (lf 9150548914451132366872) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998050958) (lf 1004423674189283364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 801730898994544676) (lf 8255348851) (lf 8255348851))) (node (node (lf 95117487743109) (lf 1008913528579162128) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538930286643) (lf 136351522422836) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 1004413780731969604) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456441) (lf 828755793951522858) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 1008919579315667022) (lf 12282159251) (lf 12282159251)) (node (lf 101717040857240) (lf 1008905279020630068) (lf 101717040857240) (lf 101717040857240)) (node (lf 1153045214564941984) (lf 7453115184498247565320) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 882806687403638840) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 8264979093723850162192) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 8855446081551400173658) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621357445551800420) (lf 7231871351402665394188) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260715) (lf 8117513256112264724548) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 6641602571436743295004) (lf 4094009357) (lf 4094009357)) (node (lf 63227757764691) (lf 122606687453222) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306159701) (lf 990882084149493796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1171595) (lf 963877533110681628) (lf 1171595) (lf 1171595)) (node (lf 4094074917) (lf 14630469696) (lf 4094074917) (lf 4094074917)) (node (lf 9224371956382669815962) (lf 1004418178912763974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 1044928579286925354) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458905) (lf 1080983770423492698) (lf 12416458905) (lf 12416458905)) (node (lf 138001260044443) (lf 1116994970222854202) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 7231925392399170682888) (lf 1990887) (lf 1990887)) (node (lf 1157563659344281824) (lf 990893080339775544) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10805813401) (lf 8265105194513416765456) (lf 10805813401) (lf 10805813401)) (node (lf 1908873) (lf 891787499385962504) (lf 1908873) (lf 1908873)) (node (lf 7181262891) (lf 7453313345080875483148) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 108858899562566) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9731907719) (lf 3309941) (lf 9731907719) (lf 9731907719)) (node (lf 16040419471) (lf 1134992876326518812) (lf 16040419471) (lf 16040419471)) (node (lf 64327672045651) (lf 1004423675128807474) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461493) (lf 909817291930681380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87970662170764) (lf 16107462768) (lf 87970662170764) (lf 87970662170764)) (node (lf 93694038668630720082395158) (lf 131956025983066) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321693) (lf 122609640030288) (lf 6510321693) (lf 6510321693)) (node (lf 68727329366077) (lf 8560172053591711318066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 85771570872336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 1135039055815114816) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693605) (lf 7453367386077380771848) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 990902974870536252) (lf 3260681) (lf 3260681))) (node (node (lf 10773348927599370608674) (lf 98966247473176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6241787979) (lf 1004400582834143244) (lf 6241787979) (lf 6241787979)) (node (lf 7584211047) (lf 8117450174931155845132) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 1098989367538319434) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 1044956066809086032) (lf 90119)) (node (lf 125906229502117) (lf 10201235480) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033730061) (lf 1004410478438940684) (lf 5033730061) (lf 5033730061)) (node (lf 16175194343) (lf 8117459182130410602508) (lf 16175194343) (lf 16175194343))) (node (node (lf 684626317392527492) (lf 3506553) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15973269646) (lf 9298122869240100470812) (lf 15973269646) (lf 15973269646)) (node (lf 64327672045637) (lf 122607895019576) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980596) (lf 1098968476817162276) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 679955) (lf 878300894926897196) (lf 679955) (lf 679955)) (node (lf 101717107957911) (lf 138553498501216) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 14966161488) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 7748524321546269409330) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4093911069) (lf 7895909104260166680592) (lf 4093911069) (lf 4093911069)) (node (lf 68723570810925) (lf 1080977167783460942) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241477) (lf 9002893888271801679880) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 127550328799292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7896134288639582126104) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1004400584444756004) (lf 1695823) (lf 1695823)) (node (lf 8657969257) (lf 8560280119092047478796) (lf 8657969257) (lf 8657969257))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 131952938975276) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711950551) (lf 6375997500) (lf 16711950551) (lf 16711950551)) (node (lf 66528440393785) (lf 7748515307749944885286) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182981059645553180690) (lf 963877535123947578) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 35737953558553) (lf 8855446056262632734764) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 127558314983528) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 1098976173398786098) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 6641602564839673528336) (lf 221207) (lf 221207)) (node (lf 680003) (lf 1008926169741606996) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1098953083654602760) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 909834882237677636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 94568469331996) (lf 3020251149) (lf 3020251149)) (node (lf 5436465169) (lf 1098968476817285156) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 7453313358275015016484) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523466) (lf 107212584779800) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094074931) (lf 131953610063926) (lf 4094074931) (lf 4094074931)) (node (lf 121510733439179) (lf 990899676537126980) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114409) (lf 93465736609834) (lf 16712114409) (lf 16712114409))) (node (node (lf 7896026202252887867526) (lf 123156241842260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136351858458776) (lf 8855419039062914973748) (lf 136351858458776) (lf 136351858458776)) (node (lf 843843) (lf 9002641686692668473352) (lf 843843) (lf 843843)) (node (lf 8658034785) (lf 891813886658396216) (lf 8658034785) (lf 8658034785))) (node (node (lf 999887088542466190) (lf 1116971880478670864) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15503843527) (lf 122608834625599) (lf 15503843527) (lf 15503843527)) (node (lf 16175145191) (lf 765688907835981836) (lf 16175145191) (lf 16175145191)) (node (lf 3227955) (lf 990899677409542212) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 8855274910680699322396) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 1099000916034355242) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389300) (lf 882795692287361060) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 13087637548) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 123159127523406) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555816989) (lf 111057050402890) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 882803388063383602) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 1135030264486920288) (lf 6107144219) (lf 6107144219)) (node (lf 1126002723126591642) (lf 9298276008120105762874) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990851) (lf 801715507710803976) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 107757508788284) (lf 3252619) (lf 3252619))) (node (node (lf 15100813457) (lf 9150593946049359642640) (lf 15100813457) (lf 15100813457)) (node (lf 7181393995) (lf 1004418174752014344) (lf 7181393995) (lf 7181393995)) (node (lf 15772246187) (lf 882782497342455820) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 990902974870585418) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 1099005860212703312) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 138548666662936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241787973) (lf 76972189941772) (lf 6241787973) (lf 6241787973)) (node (lf 1958123) (lf 7748542315054057996300) (lf 1958123) (lf 1958123))) (node (node (lf 2885804043) (lf 3375485) (lf 2885804043) (lf 2885804043)) (node (lf 7583670289) (lf 9298167905236374257692) (lf 7583670289) (lf 7583670289)) (node (lf 12544308438262509879364) (lf 101161445752888) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147447) (lf 990882085223497764) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1080971125033140276) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8855247897879028072492) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 1044950569250971730) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754468946140) (lf 909824986633027634) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 85837127663781805736280076) (lf 9297861653864642740240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 95509714816837451367415836) (lf 9150548944137946316878) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15369543845) (lf 909801898767892488) (lf 15369543845) (lf 15369543845)) (node (lf 3326229) (lf 1098993765584617532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 73733) (lf 3473751) (lf 73733) (lf 73733)) (node (lf 90068884532266470469812234) (lf 963853888913047576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 1004410480049553444) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541480) (lf 1098955282677858316) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3020038157) (lf 89619861864464) (lf 3020038157) (lf 3020038157)) (node (lf 133602945163411) (lf 102266661453876) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711868569) (lf 7248535612) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 909818389563260966) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 131952334995520) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023605) (lf 8855274923874838855732) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695248) (lf 134155384815724) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056431) (lf 101160438956088) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 810727102059282448) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 8265123247394833252438) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 7305649320498383061004) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 909834884116725828) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 113260167282716) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096337) (lf 1004403883113906214) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 8560118002699601379364) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 1080971123154092056) (lf 5301739535) (lf 5301739535)) (node (lf 7852171315) (lf 123157785346106) (lf 7852171315) (lf 7852171315)) (node (lf 121510733373595) (lf 107759388057668) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018041) (lf 7748515309948968140842) (lf 17249018041) (lf 17249018041))) (node (node (lf 2214797321) (lf 981902377450422358) (lf 2214797321) (lf 2214797321)) (node (lf 67624059232307) (lf 927841584434233398) (lf 67624059232307) (lf 67624059232307)) (node (lf 106994141370981130044981282) (lf 738665112927502344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 9002920936257845018680) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830173) (lf 8043708236831480463376) (lf 6509830173) (lf 6509830173)) (node (lf 1630405) (lf 1004392885984198664) (lf 1630405) (lf 1630405)) (node (lf 16712081641) (lf 7231925394598193938444) (lf 16712081641) (lf 16712081641)) (node (lf 3359031) (lf 1098986069003436100) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3211631) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611226276) (lf 1080949679992602652) (lf 11611226276) (lf 11611226276)) (node (lf 120410953375891) (lf 122607492366386) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187076642734132) (lf 882795694166409252) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5435957257) (lf 1335360) (lf 5435957257) (lf 5435957257)) (node (lf 1098979476296319140) (lf 15033172052) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389369947) (lf 1004423676739420234) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 97863783120946) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 83572547584016) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 981902372551442496) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 828737105475076104) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 107759387836476) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 85772107743256) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 122604674187272) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389533805) (lf 1044912086343712780) (lf 8389533805) (lf 8389533805)) (node (lf 3547567) (lf 8117513259410799607882) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 9003056058540317540434) (lf 1335429)) (node (lf 1324087979878400006) (lf 8855247886883911794712) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 6241787917) (lf 1004423672578670604) (lf 6241787917) (lf 6241787917)) (node (lf 1974385) (lf 9002920912068589207564) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 101162318291000) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 7231925408891845099558) (lf 16577880279) (lf 16577880279))) (node (node (lf 3556974611) (lf 107214598209590) (lf 3556974611) (lf 3556974611)) (node (lf 1107986675685277862) (lf 1080958476085624876) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138553297944732) (lf 1099000918718709842) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056879) (lf 990889780731052082) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489084556) (lf 102264245534736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516151) (lf 9150593980134220103758) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1044909887320621064) (lf 7986815079) (lf 7986815079)) (node (lf 3375389) (lf 1099005860212703292) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431499) (lf 8043744270026546003992) (lf 102815948431499) (lf 102815948431499)) (node (lf 113813078204559) (lf 90166329475108) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181843688) (lf 6789203550022498926628) (lf 17181843688) (lf 17181843688))) (node (node (lf 95117487743115) (lf 963877532305375248) (lf 95117487743115) (lf 95117487743115)) (node (lf 8929061900174174208146) (lf 119858847760436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2039961) (lf 1004411581708681284) (lf 2039961) (lf 2039961)) (node (lf 136905775554793) (lf 9002956955159259398182) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893319) (lf 113262784577614) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297269) (lf 8043708256622689763380) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450596896) (lf 630578718649188360) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1958111) (lf 101162318004280) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 7896026197850478526480) (lf 1319055) (lf 1319055)) (node (lf 125357547602052) (lf 8855446079352376918102) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 8560027917512914272268) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 1044942872669454404) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 4094009381) (lf 131951865233436) (lf 4094009381) (lf 4094009381)) (node (lf 12396716473473078771728) (lf 1004413778718703654) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16309182643) (lf 891802890870947876) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 878304192388087836) (lf 9731956871) (lf 9731956871)) (node (lf 3825639461) (lf 13825065024) (lf 3825639461) (lf 3825639461)) (node (lf 8191345281055680184474) (lf 1004413780866187334) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 1044928579018293290) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 1080981571400237142) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124557991190806554) (lf 8265123229802647207990) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 765686710691774472) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 101162318168120) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 1080943082922999824) (lf 4362346513) (lf 4362346513)) (node (lf 1908933) (lf 122604673794056) (lf 1908933) (lf 1908933)) (node (lf 8255283307) (lf 801717706734059532) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 945864778902536262) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188963496839159814) (lf 3178869) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11611177100) (lf 981870486714220572) (lf 11611177100) (lf 11611177100)) (node (lf 1089988771729391762) (lf 97862910869554) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028069) (lf 909817290051633188) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 720655664502898824) (lf 14362894422) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134152768102564) (lf 119861129461846) (lf 134152768102564) (lf 134152768102564)) (node (lf 68725987057749) (lf 122609103372362) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558125) (lf 882803388868755506) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111123) (lf 684626313834856464) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 1080987063388209216) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 1044909887320457224) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 108858899480636) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 8855139800492854706200) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 738667311078342668) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016824881924623630630956) (lf 7453367388276404027404) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 990902975944425546) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 1098999263142969436) (lf 1597575)) (node (lf 15503646887) (lf 83568521379864) (lf 15503646887) (lf 15503646887)) (node (lf 7315431437) (lf 122604942622732) (lf 7315431437) (lf 7315431437)) (node (lf 70926084186217) (lf 76973062357004) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 11543412780) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650887) (lf 107758515421244) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 91266713354278) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704687641) (lf 1080971125167358006) (lf 5704687641) (lf 5704687641)) (node (lf 1515577) (lf 9298086849239174463532) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 122610311331932) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 945853785531105330) (lf 1007711) (lf 1007711))) (node (node (lf 120957017759884) (lf 123154966773776) (lf 120957017759884) (lf 120957017759884)) (node (lf 96718788228421268288241696) (lf 1008923970718318676) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798663) (lf 8560280116893024223240) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 7748524331441874059332) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 9298122867041077215256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071978770998018190) (lf 1044925280483532836) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 8117369123332002562084) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293082253) (lf 1080953530431176720) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638579237) (lf 138550545711156) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626072694811) (lf 107758515519556) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130745) (lf 828755797172748330) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429642899) (lf 1080977173353726030) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475188) (lf 1080962874132299828) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 630578719991365640) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 7748515317645549535288) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 9150422809263519252496) (lf 1826971) (lf 1826971)) (node (lf 12027736546106338197510) (lf 9150593986731289870426) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311524) (lf 747674509326467084) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211569) (lf 8560235113882099269700) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 7315365933) (lf 8855211860285916020764) (lf 7315365933) (lf 7315365933)) (node (lf 63228026216531) (lf 1099000915765919782) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 1044925280483246116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 1080971123422527516) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299813) (lf 15033172032) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810525) (lf 108858899685446) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 1098971775352274986) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416393353) (lf 1135026965952036954) (lf 12416393353) (lf 12416393353)) (node (lf 102816283967642) (lf 8043744288718243676218) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892547) (lf 7453286321284087955464) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 1044936275868319800) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 8855401004873196158992) (lf 10805813393) (lf 10805813393)) (node (lf 127556637982856) (lf 1004411577682149384) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943819) (lf 828739302619283468) (lf 16040943819) (lf 16040943819)) (node (lf 3178813) (lf 1098987168514834502) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (node (lf 16040386703) (lf 8043744272225569259548) (lf 16040386703) (lf 16040386703)) (node (lf 6241820755) (lf 97863783145522) (lf 6241820755) (lf 6241820755)) (node (lf 1135043461982863588) (lf 945846087204864036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662170760) (lf 16107724912) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730989123407855654) (lf 136354072559706) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 120952655151184) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 882803390747803698) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 1135043453861691456) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564549) (lf 882780299124572168) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1044946171204288572) (lf 3293449) (lf 3293449))) (node (node (lf 10773348923200854310916) (lf 100065759117336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7315529803) (lf 1004403881369075724) (lf 7315529803) (lf 7315529803)) (node (lf 7584211023) (lf 8560172032700990390284) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 990907372917112912) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p30099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44fe0f180fea27b05c40ca513b8cd644e61d991378ff221f2755c10522113a9e7538eaaa26b1e3443e427f8e7209fc0e3513380d216cc1e6513183ee1b8c36e82b8a25f038406e802887670e841d9512d8032155c065512b8d2a44a609c8318a24f14743a7853288ef0ebc23b4ea7890a1234753512581b2411a891c1f1008243bc2a880caa24307c42d490ad002208927dec4851f793efe24684851f7d447e3a38521223a116c41a8837113a224c420882b0a66068424a479b8fde1e6a88ec16b0db6116c261511b8dc60d82744ce891cd211fc73545378a3a14da88cc6070c0a15b288bc1cf09f214743a38533222b1ab4889c845110722144415111a222280c19489fea2230ccc1958ac0a21f230c19988f096eb2db45b9845b16e944362d485d09c2f101420f8e16a183163c860510b8f861fc280acfc909064052884c3a1007604a486183b288ef195c23b4ac995922832883c16f0172065275bc7530e193aae75b84831d55441668b848319a93e3e7c784831ee111de08984769bdb37b42418de6a2070eb42f3856c803f157c00f8224a20306cc0dd8160a1ff010402e8086a1fb12b42394ac995c60c9c56450fb8372070c0b050f980920eda87bd0eb21dd43d600e8086a1e714a429284b8a1e30ae4014823b02f20d92877c05d044943b6293852908e543ae2d885ad0e7143a61188360853707bc14d50e783ba0582872c6e306c53a2624484831d1141fe3a9907ea1c70ebc23b50e18b3201542df807521bf21843bfc83f0efd3e967d28fb108523eea86ec6e306c9436e2f380a7047d372e0ef80bf01f9370e6e58dc3049237c26e5c25f048a372a816c25d205943662ba85bea1af0a0c86ac6130c1e15b2868c1ed011608ba867d0cf21a237f42028e28a1a3433c86884031c01434e2ba83b2a1a31024867ce151c22106c6fb50cd8816101c7e350cb83da025411747f9907e1fe2864c58f00920842863d05102511e3641f878ca18b011410550c38ff61e3e3f2878ea18301240654a238b66288a85fc0d901f942f63a1839ea17714743a584550a6942e63e18786a16f425c3a887388d9b0eac29585290799083e0f3820e8d7b1af43668738845b025411647c391161f0a85ac1e32167036c07c4811902216042be8fce902339bc2bc8e708eeb1dd47dc857f20211dd62bc857b1f751dce28e8829105a1dd43b98841102214d40d18432a163044c23d4301872e0c02857c7790fe542b62c480caa1570eac03180e5079942261d5852b21123162854c3051445429e0149035055e0c62852c589214709ac850c0450195427e04e83f2a13b05cc0b783f2a13714a481b802902da071a84cc8430f33224c3cc50978dbe1b742b6420f81b203fa065c1f1041d031e06380130195425604e83f4944707cc511508da12a3ee48468fa6a12b425420384051c3d42567f5841f1c19008e2f183f507e2008c372856ca12735fc6cc84051b154246370850d0e1d423e0b384c4a11b10342028df8887b14ac072843ca11702741fb508980d20f32843c50d0e2142168428fb9083a387a842c41b084237e2841ce1b2012107c7da40fb81b203ea840c7eb1093212c424507f8c0a1ce20cfc65702260ad20cec19d0366067a83ec2cf091a0414095507b8aee080283cc5a100ae0f0283bc1ff20eb01cc839c7a70ef322343bc50718c1618ca837c14900e941b60bf8516a0d705fc25d90698de2145a833c6e30e71419637d848b0cd9418e0f4803704ce080a3fac7f510d321fc434506185be417e37e866c8ed71dac43d866ca0bb1a7c0a28318a0b7159c2aa83b6a0b31214083812aa0af16041718202a0ab073c0d885330f3a22744205053825641463d5878b90e21e2a827c6b70d821ce2826c1550d66412e3ca884b110d41263048632a08f182c14347cf872e04bc34783030d661f3c44e888090cf1b8426c485f8b1208323dfc3ad0f7d18de2d4830b00ca0892318c6310e5218da3dfc5e7014e0fd23b3c6eb06c11d96311857104be1bf414987bf0f821d943b3886710be17dc2a1c5430b79200e2c38e928f63411c3d8443d8c2a10f2389c52b0c2a1102388c7110e4a1c4a3dbc52b08791dc63b887b68ffb20fc40147618ec21ff2823c88b10b5202e43a880aa0830ea482047b991161ee2822c5db0bb23b2a411c76b1045410e2cc83be90bb1d9442e47c98ed61f223ffc7650ffd1ece44687b2a083162c1db503f91161ec281ec7c70f7721fc3dd421383e2084a81dc59b0b7d40e6423878590ea1e1281bc13f028600a281ac141027a00a209bc137026a00a25a6c6e102e61362511c069044928763eb889d111d1a2611982848d071a242aa8682864b0c94197832115910c9657183251581286650e8a2306620c9450c4a23943a2d341918a22943b0cbc190832d143940ce12d82590486372a816c261048e3b1a815c6290c4a3d7a771c41b1b290b660da81bb03350b560b7817307ed0b0e1618f4d083e3cea161c40d080e3d0a15ec2c3057a3b8c1648f58857b0b5415e8f1c85873bac79782c31f1507fe0f481fe857f40b481582d91cc60afc778502da05a0b5415e82d11c8140c6392902f82e20d8a16cc2c305b238e2815d02b205b40b416482df1c6d40b672982c51dc940ae7218ee1059a3ce2814c6250c523e52813c047076d40960178035007234c2811c1db073d) (ReplayFast.packedGroup 6 0x1e7c40a51ef82ee071a8f6c7250e52136c8f5c1bd0f6d46268c4818ea317059436c918b031d1e4e3c9879ca17b014c2cd90bca3d306f426d514f81ca453a8f3c5bf23cb21743f951af83c246ba8f1d0cd010d47860de80fe833705cc285819a81ab035407e51df8aa6158c34251dd8eb641c28edce1b1f0a098c74051d9894a11ca8ebc837108547562c68684a347468c1d951d38ea641c28e8c72f2319473e41488410a6d437611890dca13702ec84d51b182ca46c20b7c16d02de00a28d8c3792361203e41b880ea39b05c486e51cb8e4e1cb438751c98d2e1ce28e3c6e706c619463288738a38b16fc8e1c85d0f4d46d60b891b48dd71bac1b251c18dc2142438751bf8f4a080a8dec231231a06f486e51bb82ca0db40c7519386f2464a8dcc4ff0e820f028dbc2310e4a1ca41b281bd231946d6118918d23671cbc1b251b18db20d528d7c75b0a7946b60ed874f0a6d46ae382887b0fcd46a642b882d092d45fe3aa917ea34f03340d49172a2a314dc8a88154a34b0a04143860f047d468e3d787faa34307040b0519f8db60f8c262519d846a17a28aec39f22ba05528cdd0350635466637684dca32f02f405b8028a32b146426d519382ca13fc0e788430f3202b40c751678bfe459a8c8c0d701fd463e06c918d84620a128c5c70523131e6c44c518782d613126e5c0d91b95461609c831aa307021489f5181878e15b287ed0fd078145fe0f0850f0a7945f60b984daa2f706a48bcc5ff086145de0de80f8a16b021485a5175878a1c4a8b9c355044e0a128b8c7eb109214da8b7c0d9050945b60208210a13342640c7516b81b245628b4d0810781459e0678430a2cb063c84c83c0a2c71d7c3f8516183ce14f28afc04121a545763ca87eaa2b7059c36b845b098545663058284a29f1854142511f90461fda88ec6d70985443e422882d092943f638290f790f6210a878c7f90f41434e2c48210a19b016402d81c6a17b1db43d0508f83622162844c609087d421600d8086a10715fc89d507f8c1218b2105c041041541f63a084ff22ad41ee30985d0a0cb182c14150618226195c15b505783ee43c282ac3af21f9410e28e9054a04707cc8a74ac98d1a447a453c1f321ed22960189076914707cc89745338e8e14ca450c57920c9227e2c090608f9f0cac3e7489da10a420a449c51f2239224620690cc911b00cc869488b8dbe41fa442d10f12050ede1d683b690ff44445644393872642f22eec529211108b62ee822c90eb147c847484b8746410a41fc03920ad20f60f4907a80470eb40114535807641f20fdc1e903f508ae0f6822a845f07b411743c18a3a14d21ddc3a307750c0e1d183c084370e5c18141eb83d6086a10cc1eb0431085e0f5821685ff0e5c17f42fd872e0bf2100c1e9040107f60f481fc845307b4114420383d2080a14ec1ef05391fbe1c99022873f0e4c1cf4467874e119a1dec3a307790efe1d183be87870e8c1e14463874e118a235c3a708d511961d384648983147c26044c58a3e1312218c52308611e7e3f7879e8fdb1fbc3f647d58fde1f520d8c84b0361209e42588268fcb212c41e479590961e52007c7e5001d1f8e3f287e28f5f1f943d747818fca1e023e6c7e50f991db641f876c90e721d4439481390ea204a416c885105921ee4498890906f224c41b4809912620223ecc8930fb1215644e88548edf22743b74835913a20d2414c89d1051203644e880c8faf22743eb487190e221ea3f0c8710fc1206e43f881a8f8321fc3e0478390fe1e0a301c88d0c0520664468818909f222c427475f91161d7a40fc88b103d1c8e45187229137229c391486f913e1c8a42cc8a50e45215e450872290ab226c391460390de180a2a7c8550a9d214e429854e90a321442a7484f909e153a3d1c8590a9d1e8642b854e83631e840d8479f8f4606c23cec79f03611dbe3ce81b0801f1dbc007476d8eda003a3b4c769001d1d8e3b1800e8ebf1d7c0074357872a0d5a1a9c39506a50d561ca83548987147c26144958a421252249c5210925125e29084968867148c2194469874e11a28abc51d0a6514be28e852e8a631474298512783b6449a433c52710cd43be0f990eea04f0ea481350f9875243e2881c1f5220542a62d990a8a18b07c486250bb83b242ea865c5dd219542761d6909ca13f0eb484f50b18cae42c2845c3ad2115418e2be906290bf07c442f5095875a425283cc3a320f1416e023905a9007163c4014b4d8a1a2d32108c1f10421082e0f8820a841b07c410644418a5611028aac3ad204d135629384d4a2670ea41db43f9875a0fe21f9c3ad07e50fc61d683f0887714ac21d443f8a5610fa239c3af08e508960f98224847f07d411f42b183ee0ac215ac1f7056911ee1d7847a88eb0ebc23a44a38a52128a15cc1f705710ace0fb82b2856f07dc15b43cd87560f321fac3ad07e90fde1d683f688f30ebc23c44dd8a4e137226cc52709b1135e29384d689b7149c26d42d5875a0b5229ec5250a7944ae1d59132a1db0ce489550db875e43b22b5c1f521b5007e2b5801ea19307c4864419f83ee067a31bc1f30c6d454e082829b217204aa8a8c8450f2722143c9514f844a16b4142514d8502038406c8086a29700ec1d951498076041c8a3c12b228b430c1d947d38fa620c642588308fa322143e851438c1618ba8a0c23106bd)) (q (ReplayFast.packedGroup 6 0x4ce46888c1b1a56349c9958cf30e621cac2938d1b0e1611f425e86fb17514ce6293852908ea436c99bc5552511306e9958cf31a4e103493c8c1a8ed71dac3fb4197815206e40df85270316065c25e847f14ed4cd605493338a4a06e40df852725fd4cae293852b2656427c60d53318a4a149c288532f8a4e14ac05385e707f14cb632682b6a657349c20f93231995290e5218a409453149c2958a2908b62892994c0eb085225d2521c44914854c9e083914502494c9693c870ca647149c29583f307e2004c2a991328e2f1c5c1e040d381a2034c3af53218a52149c8bb531f825244d689a866ca63b1934343531b8a4a14a42958a271472112451d53198e6e1cac31a5317a50601e298ac10522124c4e0a490f2a62312342418c2318264c3e32590daa5ff065428952e78c8204141d987f10ff61fdc3e1878f25cd45de1d790b097f7302c8958bfaa18f29f42728a76a1731bb40bd8364a0d3147427b865f0a66444c35750678ea6419a831d0b90539369608890e29b3f06cc8bb4d8980ae08626a8c6e109a906061eb8043009200ac0098d510302353c20c8d4c8303121431f810705c616040c08da320c61e943d687ab103e1e34438846920b2228433684bb02fe41a46cf41818b020b8c242863f020e06046c48da11b4a1e943d687ab103e1e34438846920b241ac3364da583d2096441f4d8985c607a4242863f020e062c82c87870f16207c3d58469107e12ec25e824d1b1e355c0c2c5e707ed06062c082e3090a18fc0839063218e4bfc3d687ab08ce11a43c6887102624164450866d0cd606140c086f30d5605543c88835081a13126a8c043009200ac6d38da51aa2099c6cd83cf1b124c362b892bb238607fa985c14909714c260ae8159038d4c1e28881730a314c162888519260705cc26e5301a3f6086a836c6f120d94bfe17188250f5e20f297ec59900aa0efa97dc2e120be062443e878d20b14be61828224a5ef166c90252f58b3216fa979c3050569431e8639062a5e31cb439392ef8cfa1c32976c0a5014e0d92913c69f244d4bae01e8202846f08dc0bc835ea5ab0424162829d25aa080a3dac21905261f043da52e980420322973c87125cb0a7429a92e386f219b2970c74925bf0e7c96886aea5bb1bcc37b885590aa4b6e44086b2a5b3008406252d78b021904100829b25ab1f0c3d2400b80160a72969c6cb0d094b463f6888890d721c4435526f8c8a49ba967c29d0f9a1e8a3efc7c30fbd4b362a985630cfd4b2e082803b025242e414d47718ee21fea964c75f0f0d4b1e81f8218a58b054c88452c380360312960c0150042030a922c0532489417e242863f20bd4afe1cc8ae0a57b1e943d687a70ec21dfc42e859900aa16f4039844d077d4aee2cc86210b794ae62cc92b78c5216f2001c34b00054ad62cc85bca56741cc92552b18c96438a957d0af07654ab601e91a303fd4aae01983b3215e01ca954c03d25391e863fe87a0a54f196c178482f902620ba952c4c708e5495e92b8aac9d57123475552a380aa01d2950c03902a6491294fc85d24c54a768d182008bd717ac427529b80aa054c03a529180760ecc94887f2a5274a4c41e529984de031294bc55b0b26425421383bea52b21742de52938b321e9c948c85d251f188c2de42cd80620b3441e528da38616f2945c5db109d4a2600a9132a50f1e9410051c58aee471441e5285a0e601d2941d07303fd4a063ff8762a4ff1db43d6526b80720b5c0a9926aa4fb006c06143bb8b320eea93dc4c7211549e62c59026a4ef192c33f52758226195c15c52738b0e409a938c8690bed000e0018005045e40f414e50d18696176c868526f86960a723c1c7830f510d063658340a4db161434247d38fa648fa935c12920a220f2934c59924cf01541815265807204a48288200a4c7166486c52618c8a0424233525f8b16496a92ec8710f55496e0219132a4b31904335510f8912120c8879126a4af27f41938ab0a4ab0104929c58d042149461bf8392a49f0e5436c8854a49b07d40f9828288e311c4251465588b60f8c2748fee8ca3195432847058db21c12344c029225e1a22925c03903f546061f69180a4931c9c399862ea48f1a340988496a48b01d48398200a3ff1d048ff4081810201ec014435382ca1b641a952438d3a0c72920c4e307c6110c7f3523f8d2604cc10d523d89fe063a91dc1310d1a125291cc507231548de3d787a2a46b160c1d9518b86f2462a3eac537245a1f544265233a06a00a41508318a4630a941b1522f8136032284cd09922ad48661959218a45b0cac097868f043548ae130825b1b6d48a674982591c5506863469223110e2124418853703421252913c1450945489636b90fca4471a343575219825e4862910c16d0329487e86788911f56107c7fb4111822204340e3521d89f613f42718a8aa43713ec27e84f514f948663a3915183aa45424f3d21913ce110c4e8521988a2111c5cb521782e2071a90ac50b0a79484e0b88364a4231854072843ea3e304cc8f8520f8fb21f9a8c3c6db230d48360b890e4a41705c486e520984620d92903c0e1043a0a1a902c05303d547d630a91f4a4071b5c38252019026211a8ffd15723fb43dc38151fb8faa226a87ec74121f947e68978286a3ef0ebc1d684d6a3eb039414351f382e206628f8c69306011e4e3c98154902b) (ReplayFast.packedGroup 6 0xbac92a449780a2336c08bc577256e470c10040d18e6e07141428cdb265e33841ff8cd680a3164c2cd859900a22f7c02f859b0b3201445ef80d10576164c62a8117267249542ee8ce4822f0b2c16b854718164d6a048d35d194501462cc859b144a339463a933d006603445e285970a7e151428d848d059e0ecc3f887fb103e1e3c3c0854726423374048810700a102462cd8599144a339406882cf0a8e4c8466e8c75267a00cc29f848d07661fc440f8545022e11a40a785990b3631d499e8a2519ca0344170848d022e02445e2814b0a36165c2a280330a7e0ecc3f8881f059e151c9908cdd08ce125c419879f105a1fcc42e8595097e215c354934d0c3e170a2a3c5290a562852048c0330a7e0ecc3f885470a92013c3af808f01224d049978c60944b16642cd8a250d9631d499e8033178a165c29f85450a4a14a428d930f097233740a48483020e0ecc518c7f10ff6207c3c7878100a3119c234812502ce01e403a81cb00a2013c3ce8496944b16642cd935b00da43ec0a985990b3646a46728c75267a00cc5e2853f0a8e152429285270a564c3c8798cdd0d46120c08383b31466289451887f10ff61fcc069878f0f02217409280750b86059c27380510e96410a63ac0d10b32166c63a935b235233942c582d721f24ce28d4c2db01a131d61e780d1057616642cd91a919ca1b2c2c586850c9a31d41638ca2a35303442cc85dd85c2328a0a6c5250a521b2c25c40d18b32166c068933d07b22f7c2cc859b029a3394068933d079e0ea45e285970b2a14fc2a28737038a14a428d8527005e177499c82010f4a1eb43d587a90f86207c3c688710f8246a466e90b108ea436c63a81010042158c14e8349050a336c31480ef047e090414951a9820e1214233812908d219ac33681310d521b5c8d452c5a1921494294852708ea007494ec225066a2f1e19b84b8966b063437f8d268bbb03449a3933c829b034499e85990b36053429f86cb261e497c8798cdd17be0524083802f0bba04a43c587ab04024ce444dc2eb21911776068933d24be226a068c5990b36034417fc48d090633949878cdc81a300ec2cc859b029a2f142cb853f0a8a151c2a485930a52146c29582ff19ca1b2c1d987f10ff6207c3c785dd22561b341ea804d17be4c54626932105ce3374083846908ce4424095875f02ce04c424b814f166a03443ce45dd807614fc0a685990b360bfc67286cb07661fc43e185450b2631542ee931518ea193417382b5003a08922eec2f9060a31d4082829a85ff00ec94e93390b32166c0a685970b2a14fc2a2859322761aa417f8c550d9a0f542ee804d17be03bc95542ff80760ecc3fb88710cda44ec18f8bc50a52146c295912b178e215c3e8922d18ea0bfc1728305155948b601d83b30fe21f0c082829b245a44225e3c52b0a5244ac37a8ca2978b14a42958bc722562f1294ec53f2539497692e82009817017497c4a1598ea44ac626414d8b3616649ad853f18164c840a68bdf26c2054c87d8cdd020e4b1499e889b24d62854174933891370f3c44d52c5820e120c9624cdd8a5214ac62d912b19b94d8639587350b6e1b4c0a681518a4a14a487d84b8829b302c990859b0b324d6c29f854507aa33749b09363029a339435583d922764cf20a6cc0b264216641ea8cdd26c64d842cd935b0a7e0f6499e91a3264216641ea8cdd26c64d840838bc70b2e14fc2a285470a92146c1d991090fe21fec0a8814d103e1e3c23484670256125c0b388330f3e034c59a82e904024ce259ac52b16694d962c682e922d94d8e2cc859b0906121499e925f19c94d8601d83d92679302e2cd859926b64d8c62a81c30e6a0c642c990ef0b3616649ad8bdf02a64d849b1872b0e6a16dc87986d3140e226e2cc930f19ba166c5ef8737038a1cac0dc85b709064cf493c8cdb181603e49a6862d11354d8e2cd853f0b2614a4293852b22561b341ea8c4d17a20f3c00e810502a64cf4884848308ea316a9b0c1c30e6a0c642cc859b0b2643ec1ea90ef18a92f7e294852b17be44ac5e8535f8da612e29aec5290a5644ac628535b8a5214ac645912b189d4a1e0f492cf109e00149434bfb8a5214ac5fd535984324d5e81f8776a67314a42959338a6ab1e04402535384ae328259bc30505650f9e293852b07ce0f9459b52b78aee4ada9a8c70d0a294a2e0f685712515226e31080eb13c5102e9a7840a8f371e6c44d534fa65e1cdc0e28284a69b14a4295859b0b324d0a9a5c05311494d2601b857704b207fa9a3c58f21f1278e294852713c54b8e1b892e281db02a40e285290372149c67480fd01da278a99fc59b267d278e4eb89e308b6277a9a2c57703fd4d0e670912b18b94ce62cd8599266b30948958c3288174cd420549cf885203ac4e7440ba672102c20b8ce8a68314a4295859b0b32315c8958cd6902b2054218533f80a6086299ec5290a56166c2cc933b98a644ac65b4ce58a5214ac62f912b19c94ce6677840d1a3d4bae2c192eaa657149c295909e9a5749e49994d278c7e44d482c4d1b88ea436c00e855d0d99273e29485270a56273422d89ce99e7052460d4ccb83aa1d1c8ab91130d651e76416879c98371a8c879447da65633cc693847d080a332a25ec553047d017e02f86cc88fb1cc439585250a4e306c25e847c9a231cc439585250a4e12f6386851088fb))) (q (q (ReplayFast.packedGroup 6 0x15d41d987f108be315c2028c5c87cf04641f58c53007615d41d987f710e20f9c62d82cd0c7e1a948848cf30cd51a961708c5088bf02441d18051265e312c9458c5c87d70f9c62d82cd02320244352925f17a23164017932318ae0fac2b88c5c87d701541d180510a52149c2958429126a2e045c192fd08be20143ff800f07d62142352c3e718b6046404883a300a214ac62f85730c7e31649918c57085224d41ec8bd10d4a4bf42e987a08d4b00bc048805507ce316c31f8573059a04641d180510a4e14ac49a92fd170620143ff800f10a202241f583f918ad0f9e08c8091038614a439a85270a5616dc1d7845921620c741f38c5307b2316498790db08ea04942b18021063e0fe462b842917022d3c34981330fa612521f3c5290a4e0ebc8588c4d059a0464292857500764c3c86d8c5f0c720b3c89d91090d464c2a166c5290a4e041c0828c5b22ee313208cc119059a0f9c35282dd19424c3c2418ca88d4b0f9c98782cd007215dc02885250a561a9424182010f4e21742de8cfd0d9b113c2228ae68d4b0b3401c8577023208043d3885d00a216f4660862119a1117629285290d96057c25c43e7859a00e408c809100a214a4293852b07ce314c66a82e3090a33141d790b108ea436c63981010042157431c856307f232f422e8bdb21de0be496b43e7859a15dc0fc81e9023202441d180510a52149c295848d220a317c1d790b108ea436c6428101004200742ae86390ac60b2c1fc8cf907ce0a6c17c822488bb15dc0f483a300aa08043d287610ebe213c1f492fc87cf1f242a782f507cd0b3608c85b708ba0b343528c2f091a3122352c5250a52149c3528827091a44143668c5e904f1494294852718a63314366c47521b6005400e855d0aaa4a7410846a5838614a439a85270d9a314c3528cc48d9b070c29487350a4e12348828c5f0d4b0ebc85890db024a0c642ae90ee859b117408c80910e6e070c0df8735261e331461d8c5b0aea00ec0f8858d0d4a0b3400fc04100ba007a166cc9317ce43ec16646a5a61e16341758211008a34542eec41f2621117608c8091037206fc2418485185e314c66a858d029a1174175847b04221934650804518e60b1c6038195091f0624524445d88ba15c4668447b8b1a0bac969445d97b600bc87d8c89059b43cc0a986a321c105362c681f108b21cdc0e181bf0e6a010402e84bf003f4d940658319022a007c34441198232155486d858b1a221a9208cd25b012214a429390f9029a409c08c928908e9046608c8be7090a34ac5fa4119a04a4c8c1d881c5037204645fc8c35187603e44e78c388233015426f83a300a207a42bb82cd254643843bb87810ef21d8443187a725fa0c0c2de82010d1a1d1417182dd05ae0464357875f110e209c247845d109e0fa465242cd8aee01440a4811f04021e9c42e8c1b0b7d053616686a508f611fc61d8be719fa00c402a85dd00ea05240a9814d192517763bb876125fa10a49918cea88f71a940288c3d17d234042bb803108f61ddc3c0876110c64bf422285bc88f72fa402a847b0bba01d2352c6a51a42121468646a5891611fc68b42cd875214a4293852b21624c3c23a90db0042158c1fc82cd091631245fa8c8519f2342c2bb8031059610a42a38200859b30f46908be91a0233bc63e8429059a151e97e84978ffa1eb223dcc9517d20bfe017929a824b1cac29285290e6a43ec9af40919066289404885750a8e01242b7913281a30b8459a40918b6e20cc51280d1092e024409282ff0a8d049662a8bdf0e56149429487350a4e336c98c812526b643ec0a984b926361b4c9878cdd08b6290c5144125a1920bac672848519ba436c2ae92c4812320cc51293470a8e0e840688bdf111a1fcc42e80510a4a14a40488bc5097102461d080d117be22343fd878f08f600bc0a49109024a0aec3528ce505c20242352c833144a1634108804517f606240484497906628940688bdf0d4a33741d3849719ca16345188c750022012436685470aba22343f9885d181643cc34282eb21f531d64198a25092e33942c68a310d4a33741d380d117be44cc2a3888d0fe6217460590f321f6318e1758210981701445e2c6a321b128c63528cdd0906302a24bc6a519ba1214352849719b91a9629485271a35125e1d5849708f603445ef802f178a146c1d38c630d461a948798149079e151c518888c98c703445ef80510b7e21843fc888d18170f3c2a34a258a5214ac99a483381a22f7c0288833142b00c42bb928f04b6218c3d79344906714a429593428a8f14a4295933a88f7041c082847b19ba195c2a345dd829205322a4c305067d00262bb82d724d6002495040d187aa336c1ea80d10e6e1cac2db86350c52328c2a48c33097e4afc9ad45498a920aec1ea8ca30c5201442bb8257251a07f22a4c3d51946034492a8c3300720b74028811688f714a42938101020e11ec66e40d187aa034224bc5290a4e18fc3208cdd2162151a068c0d1186633941718039092d0346672857301a21544028804122da032c15d85dd26b60b942a38641020a0f646518cb7074200ec24685490fe20eca2a4c1ef0f86213c14e834b18c64cbc2a48cd68bbb0aec6728573063e1aac178932119ba0e9c31f84850cd621dc02885dd18c64a2c67045dda65e09ac66b8ce1081a2fea2a4c5d919c1034602f80d0897f) (ReplayFast.packedGroup 6 0x1aa4742517380663106029933f26ae01ca313c6a92086154c73082451c6a28c431390b10e5e0a346d2817115ca0d8c1c382e71561189e3548e61048a38d42a99043013609f45188c4318820c7c2db85570e5e1cdc2fc85911d2a011c06480c502e2077c8588363242e0a343138297060e40dc5728ac115b61bd434991fb23e1438601f80c48d531cbc394858d0e1a438431486a922b744ec55346a9a1c218a439787290b1a1c3435490f9154d1aa6314858d0b1e15bc7b78f990076123435483b31d3e1fcc87dc59b2529438639787290b1a1c3487090fb04be431a87dd0fb21c144ee2fa8b0aa1f7163c7b38405083e154c6f58f7b0c2a4252870c72f0e52163438690e11f1243e687c90b10e5e0a346d2817115ca0d8c1c382e5156143e68348b0b06ee2b42834c28d15ca0ddc56546a98b1e3dbc01d856f0b1a3e6424683b30fee21c43f887c3195e32b42fc821520d233ac7778641059e041435450e18e5e1ca42c6870d218e3e22868c03b091a190484150c78e5e2aac8638a9921a20d8c1728a9506fe2a6a868caab218e2a640b88d1aa18f0dbc54d46a9a1060a7414d866d0d521a3c91686d923f542c6585838315c1429e3208105053941a62aa872f04f634341b2830505ca043c15a505f8fe2414e81f933ea087410c12f825d1b71410e6d682611cc136961468d2795ca0e2c5264d21820a152268dcaab148e0e1454d4d15a3ca318a688cdeb04c23e225e8c72f25da0d8c0bd861517a13436397827b06c133ce5958b1306de2c5a675c5550aa20c1497c801d057133862428d2699bb191496a4cdba61e3692344d24d0d1132562b390a68a63138429840d188fe034263ec2e120bd31d639e906898cb15e497d4c638ae24a3a62ec4e52449316e16b92a098b348ac91444e7839e48f20c7c4e7031d209e01c882698af15d48a54c5584a64342629c16b233d3146276915a8a6714742994c4f80624d1234bd2791a2111c634b847086a70de41a94c4d83c248520cdc1e10335312e0e791b8911b0e84446422d83da08b241fc1e9107d1fbe3a787ee988b01048564c3d81b642225a6c527169930960d981bd01f9306e3118aa6906712144194c13898e0fda606c4e1224d168e2d185a50e71302e32682e70d090c06347830097f708c485c4be98a1646ba5f2c09b012e0a12219c3c1240210ca5efc17309b12f462ef83f8978b166c10c4a6b8ca20ada530c52b01b6071a466c1f3075616cc84b48cb919623342b64a1f943e106c2028f7c943f3dac2048f64942714742908bb893e327c45098b310236287a509c121023a284a4f8c9f114c2047c5354b838bce029c28683f6969f3a04171900a966b18342b64a438e1a19f433a90d50e7217a42b685b1051128d6326867e9463026c11f4a298a4e47ba512c1e701f9285614f836303760c524f1c163037a45ca0c7c167031d14c644991d70a61063e0e7818e939f07348dd4935a66e11d2419c03905c6349a2a4c64105350b363a381d5239e48ea08cc2e3059e309a076c8830d5d007e00f80ed023233420cbc64d0d01053601c90530401046600f80ed1982007c07685270a56102c60383ff213e32f2076c14d01221cdc39585250a5616dc0cb8055023200bc07685710c5a0b3495d862110c22e1c5d5877f089601ca166c051059903b60cb858b24be05349878d07023202440e281b9204e03e42a4842926461cdc39585250b6e303467580eb13aa112431a80ec8a930144292852b25fa2e144e5876101d6115442d8bf90aee16f2166ca151871065e987925f17ce162c8998047179634ac9918be9032e2f820a6d30f038a14940dc852b0b6e04640a6925f113643ec98c82cd0a922f9c5f280ff0c52278c5c3844b175515260a98c93192207140dc80ff0c5203bc4f142cd838a06e451a80ff143e0a444bb414d8232007c98782cd01223314083814d17b600bc2a48c8902a64a6c3be878b02520b4c65045498d4a011460381b9037e32840ca818914a10f9e8638a78803f152418f883307ce15d498782cd03e61cdc0e181bf0e6a28942c681190076041c49a83b30ff61e3c00f8bd7139e2f2a512c54907ce02442ba840b17f2300460f803d05a24a4a4e7c2d3139d24d601980910aea0464957929a8a930f9c2a4840b17fd152649a803d07ce15d416686cb02320ecc3fd87af04020aec16593490a922ff249ac3e7012215d42058bf917fe12fc08c803b17960ecc3fd87f30f02217449a49cf831204aa49ac0510b7e1a8c98992a290670f9c987840b18251f4e414888087cf024498783e7023200ec3e9482785ae08023e9c57507661fcc42e92b919f90f9e41387d307ce01442ba803b02320ecc3f9885d0b7e1a8c3fd87af059a311410082d7059632642a48c82904f0aec3e983e70aea046401d83b30ff61ebc1008c448fa70f9c2ba858d023200ec08383b30fe21f0c3e982bb05d2428c6418cb124de31923e9c04524a51a962c68c628cd71634175845f808a08421f5c3eb184e0b7463743eb85960b1c61543e78aea014408c9290859b024408c82cd07d6314c2ba803b07661fec3c083e718be117c31c866b22120aec35286a30d0a163461282d7189e11749518bd08d4b0fac62985750232024401d83b3253e1fca335c11901220fac629803b0aea0ecc3f9885d029243cc351926288bf04641f58c530076)) (q (ReplayFast.packedGroup 6 0x346c6258841108620343cc818f09ce2a8c0d4816308620f848ca47e98c2a2a742248a9b03b603643a680a90aae15542a9872f0e6e077c05a80bb212a17bc27d83c11086202421283e3154605cc26e81c7021a40dc871479b8a3a1e6c273462b89660d1a10dc21b0576348c2ab862b148e1c8e0908a9e8c5703640ef80b50176190c19e84b7067d086e54a821b154a348c55383e515562a6c3a6831f0e46291c68d81cd073e1fa443988e50c5640a41ee820e8c572a6c3a685f90bde18aa472c6230c523e22391cd2303ce03642ab80b50176190c25884b30689190e39b9035242e071c8d2816d043a00a210dcaa7152a0f945558615153a348c06c8a9b0e9a0c7c2ab872f0e6e076c22482fd03be02d405d821b042a13ec8d283c1242e05c44229035206e0d8c3e88a9715420a5c8f843e58e5e1ca497742fd948e2a6c5558d1b0e46312a10dcaa70c2a2a742248a951a46036454d831f0412155c2a9872f0e6e1ca40ef80b50176425410d8137242e28c4521922d1429086e54a8615153a2a6c18f80a90aae154c39787370e5227ec10d8345227640d490b8a31148648b210dc615153a112454d81db152a1d3418f88e50ade1cbc39485f90cf60cdc3868a97155604bc2f784fb078221144218847109a1f4440488730fda086c17e84250c560e4c2cb864307ca0dbc94352c584ae096c12c8df084ff1cbc39b87290e66437c13f4d23a0d2348c55352bfa25642ac14052bb95c20ca45634bc5a07e2f128aec74922b94ade4d0899b255f11244cf502ba0563d5c3118f54a5572b5c2248adea5432ba42218b02a53f282c1998ae0a53b01941124da994162b841938ac6848f36a4123515d83a6457294dc09d018941a6834828d051e2662949cb7708862da2948cae116061fbc3a781db0fd621241e084f515e139ae7358e7d1cde100c747528f8d960d1a86fc06521bd091e71a82471b712f4606e8bd08f63166c99f87b10b7936a613082491b514a363478c74a4df0754347812f0e8e49ba944c6a715c141a683489a0a4df14dc42287d1110649ba620c02f188149be18082cf0d5d49ae3118fb8a42b16848e7d35900e546e639e86610d5d423e347812f211d46a602e805b063945c63a381d50a6d44ee2218e46a1bf0c2c1125081a1be189484050dfa39e3a4a840c6231d053d7e02a92aa9d8b0c9c54d4d4b805e352a723c1d30d4d36ae1998a9a9b4b070409b8bd181360a0258cc59b0b7928560ed86a69007449c391d0810fdd1a9e3a791710fdd189e86f80728413082431388030d4e1c8c8d4825f1b491c8e124825f04c21ca42a9872f0e6616342c486d31e6a37bc7628a3104f61c8c57090c5247a0ca450a8ac68e47097c5e846a78412189c7af8aa70e52200c2a9872f0d4e1c8c2c285870e1a17bc58c83991c8a185420f84051b56425472347238d4e200c3918e4e8d4f1ca43978e5f0b0a1c343534f5f8e521cbc2c6870d19e71a9c5534803900616142c68e5f04be3d7c58b858d0b0a397c2c58e6d0e5e1ca46798b2b0e1e19f458791b9242a0df452f8b83227533ce39786f106fe0e146798b0f14be05c417383629ebf3d7c401526381b203da89dc4051cf53d7e2c685852275200e39787290e1a3d7c401522b8d1e1aca735d22b1cd61024732522b880a106c73c513b8c4a3a0a7afc25f154e097c353480390063d7c72f50c782f61372834c28b15c13d7e2c3919e9b4b189472d4d2393220a4454d48038e5e1ca4386880297a318947c348038b12163c2a9880304c2097c1248def1eda3b148628a3105ca2f442028f7e900716242c78553218e3db42028f7f0c2a425420f8dee8d4f17bc55546278412189c89d88030d4e39441cc87290e5e1c342ab85531a4609148218e351462185413e8da515c1348e728872387322a6a353c5891ebe0e6439987290da640846918d250e5e1c342fc861515ae2b945718ae10df21bd43538723088a41a289dc5850b1a3a4a87cc68f10a93a6e06c828090071cbc394870d0412189c2ab85531006091487c90431c6a28c430a827d216236961228e352086026c3978737051a0a3c6d281710f7e266456b83631cfa02ec0ef83e3038e2b7481b847709b9200e10486271d363a544018e6f091a2a7a834c8730c553a6e39787290e1a431a313cf950b123982104c2090c46189c2c691a88c4f082460d872f0e521c34311913a8413189c104858d1cc239441cc91cf15c1082691587290c4e16dc39986d3041239847288e9507321aac5714209a4c61cbc394870d2162163c2db87330e521b4c397870d0aae1cdc146828f20d23694572899915c605c490981df070e036413d83630476071c558810b04120a7c014813700b6444474d8f4322e635ba931c5b70e661ca43698f991e6e1aac91ecb09051a2b8a915c627245639847288399239e2c5a915c5b70e661ca42c686d324562a6c55383990c523d5a916ca9b15560dbc54c522b9f323cdc3558aa89bd337a42028de6a4530314064922581b2077c07f52158e5e484c52f837d162d47be2038df0a3cb026c06251b9961e46e458951cf8c523a128ddd2c902551aa67e78ffd080e38ba313c6a90c4e188c8d451b986d22c5a8d4c72f0e52456c553870d04be162c8cfce550822396a313c6a90e5e1ca4730919f0c522a9c12286271c6a1c342c58e6f0c2a0fec3df8e7ca33f) (ReplayFast.packedGroup 6 0xb3456f437786020a3457287291d7a0ddc18082cd051a2b7c30786150be2077c06c80fd189a2b5c84a8add088a0f8c7f543778e5e0c04146828f1d7a27240c7860b125e22c486a89c3070e0ddc4d789131371270e180828d051e27242f8861513863afe2228f889d7b0c041468ddd949a047456c437b82624572166c60b059a282c305830106f648f2498c93104be091475f49319d7a092479b47d58c960bd21bdc2cd0c164a7c1bd935d0c2a1f5430583010e5e1ca449890b103aa4a226e1d02d1b851f562218ae886f70b34305861506024a7c5748abb15c20dec89d42cd86020b34305923c859b0c041668643851a280a166c3010a5a185432182cd06020a349ac80e70c2a1f52489c2a7205d1f560ea9317108a220c3a58ad7158244443ea8ddc859b0c041468a030e960c04146935d0a5a147430a872f0bf21ccc0ea89130546190c98b88411e6a0c7c18b879520ba09ec0dd8adb06ce1a341668acb249e1164572922b8cea196279ac1d50a5a0c0430a8643262e210c43d884511060a34397872915b248ac57289318cea1c32489c301051a182c0c7907b068e0834558833112260c0412f82571ca1244e79a86231e6d231e463832b122524be49888bf051624ba498c28d051e22ba458c8b112620a2c46048b1851a0a3c458535d8c160c040c793590e2a435447f935b851a23c29acc60b1a45243625c8733028a243491383ab21aa07cc0fb831c921b183c3098733075e243486a81f30639130e19a84c2a63713dc98d4da5865e3692762c1cd070a0e4c9688ec4a6af143c387526f8a46314c36d926ea6ab0cb455e47df8fbe0e3a9a6d0a10196010407d5349838203fa9a1c1c101f94d060b892a7853e0d8a948c1f303ee0c5a447c88f0e0549be41b886ea4571d2c32f84f71d8a1ac438d86230e0147c60189075189d2cd63088b34a3df0a9c1b14ec58e7a197c3574dab9f0247bc7b74d0d85d61c32620c32123e12f1639787290e192a8e5e287768fab1f54620922a921b07dc1d786570ad9242e485890d0ad92a760c880c88f2b0a8c18c43018602182c69186a781b2460a261c2a322510c063058aa70c16348c18089fb096212941078aa900da36ac3a28a9b153e2a840e981310d1a05543c887951052221c24a848524450c063058d2301b2063c4fd8aa526822a7c18086a709862a5a353c60b154e185454e84491536074c3a6818f2682348c06c872f0e523b1409786a722a2047c036811d152a291c33981df01ee02ec065870d05ea0a9c91644c38e521ccc08f8a950ce60cdc15186d306320f740da80fe86032a943058aa715361d3454f89fb0c2a2a7422481d324e221143e8888315520c040c78841106a4d0469180d90972130c1ea9290860327ec6d58345152e04bc347926f06021abc54a8297254d130e3998145244e116432b846d063a2a8c68684e115321b6c0b584c2a5b720a496d471583ea07cc74d46b58c961a12358c6b50e2a1ac29a0c8e311ce435299ec68d0d654ce63a09338a6770dbc36c865f0e054ce627d852e8cc3198c3308af4a66f13740dd84a2a66b077c0644e478666391a98dc37f100540ce2e58630848f40cc12353198a1a45f2076c0ed11294c5e3a38536831f182c0c75315853e4172988c14506394c2e0998494a5f72f448d24a7ba5f629ec53152fb8236047459f4a7b823e29ea91fc05524d24d5403951fb872e1a4c8fd923ea5df116c24a52d789fe0e1440152d587c63f92969c32924554b2614f90e4a58f0a7c87281bb06394b160978300a5230a3489f80ff13f6077c523811d153d4a1e03987790ec545a63a791690fdd1f560ea87d4a4e31d2c29b52198a12136a8f8c37d1429473e31392b4a3131a3c19586b2831f15640c7505780624c5a826c74f22a1412e08781c6a0731a3c097904c9bbb112490c42c3858637946ed84051bb936961be88029b1305ec0ba84789a3700c4627805520e9312e0aa904b0d5d290e0a2831a91cb00f41004873a58e1e92391c72f0e521c3a273d2710f510bf681c80f0841316846c4418f831e082496282fd154d0d4e0e6838507250bf669180d9031e0bf45128aa485fb0bf44fd81e3010a498a17ec0d901fa2a6c0ed8615153a11143a681b503be291c27e83c1108221343eb87ed148e2a6c0ed874b06a60e7c27382fc86a72a6c399831f1d8a0cb454b8a9506320f9414b829f15560d4c54c44e786fa0f9454a418f9a46139c0c782090486096c12b87228fd3059c8c492028e47079c06c86150aa61cbc39b8ec714621c8c57490951f020f8c57e817b09ba0d8c0e3849d08ed1c8e1078f8907ba40a2273c18f0412139c30a824304b6095c2b78ec704f6026c74f872315d22c0c064803f088635e4948805318b51c8e7c48643851a4aaa273cd23031e0364104824304b6095c2ab81df016a02ec32180bb03be036407385570aaa154c39787371d8e09ec5188e9f242e05c41b1810b20ae0134033805b1eee35e42d08031239d086e394853c831f348c553818f043645fc391421b954e086c5558615153a17bc2228f8915360e647ab418f8c2a2a7454d8aa50892063c2738723948e0f943918a9489cf03642ab81df016a02ec3218a970aae154439787370e520f94386870f152a19dc0c883211552071c937929d1b4a27ea0c7c615153a2a9422480a90e5e17e455587e9148e)))) (q (q (q (ReplayFast.packedGroup 6 0x20f2261c6990985244e373891294871b8498c44718d3e290a09fc13f08e120562918814949f07bc96748d1a11a3854208841907fe37da2d6c5ad110b221420884191bb522166ef841f1e7916b67ab8f4308263792161cf5b11a2343404287330b5a0b0c43f83172706221413f42c39eb60f644688a4f05860eb49ba4a4f91a23d6c0418d0d0b5a09fc442808504d64532486c3ff1e752216394872f0e1e16b47ad83dd0c620f541ec88d11a1a020c03e808504de09dc04d80f301ea02fc1769111075e0eb490f8a6f219e12942848a4e8b5b3d6c1ee863111a2343404281f30b5a183c5e2867d0cea24342b68b79110a40ac4a588cf023a237a686c3dd2371234630588d092430f7431848d18c2a3d6c04287231a1a1cbc394873307b20f749cb870d0cf20d14490938b271e4b1c0da81c1028a2de428488d1149f4e7412082bb26ea293c9cf939b2742234a9cfc41107fe18949d18fa8949f293c8018fb927323a12527ca4f273d4e8e4ab895d08b6252a527ca4f274323c41b688eca73f3a7c7308f6f1f2a166c01e8116a73b177c1f85397a72e12c413f424d9d2609347154e159c2a10042098fae9c2b38041fd8e14921b19e439787370e52243445353978e5e1ca49cb86790e194e6e72d8f671f064e6624191a2a72f1cbc3948f5b010a0d14486870ca32b465486a539589e213f45d352a1890a37ea85fc1e7217d405e24190169d1b123474651398afe00ec24691390cdd1b3636692a0921b19f433a890ca7171cbc394873327161c329c9c1e72165293e52b8445149d4e2e9c58344a71f0b9c9c753918bc209ca9c7c345262212e29b4d36915c14e362bb805520e94e2e173831ca7132a6c5548329152d4e1e54d89fb06662aa29c2c58920f54e0e397872905d21c32686c72f0e5234329c0c58126c50dae1b58b169eb703ec3058f5aa6fb3d6c13f929f8b9e18c27adc3e51eb64a7c8518e9aa53f1ca43978bc50cf209fc38780bf07ca19d494f4f5b978a19e413f80bd07ca44cc83d892121463d6a94fd37d075e0eb494f51a3a5d6160c01e91a2a6f34de41a2537f8da20f7a884c107090644229bec26f03ea43529bdc2f726f30c1417a53778aee40829bac71516cd3d6e7ad83dea6e7424c1fd84111b1d4dc62bd85751d254dbe2bb857d0b063f2a758c3fb1d614db674284051ced48ae2cd91c49eb718542d681f30e5e1ccc1d592bf1446435424c82a324553cfe79f848d09063d6a79fcf45090a3cfa6b1c63f0c82358a6c0cd81091a120c6ce4d819b0e12146c04e8d89063a329b5c4a309714ba600a92e89ce318fc3364e699cd21214738536995a20db452b5367a5762c2276ec60d211629ba126c24d1db94d8e0299075806241d4100511183ee4442841c03b091a420a9b0c63f0ccd4a2632b9288a6bf15ec4084ead80aa014c756529f841e20c494f52d18cfa1642589c72f0e521c341f286751669297e70f8f8904a23b62468c737118f044423a436b9626297c1b58a66918b23444628333118d487e25c91650a2546e6394873316c719e43694b1387020db45894a6596c60dbc1c28a6496c72d8c1b68a8ea32b08c4153911aa19f08c41374b678e5e1ca438683e50cea4352549c1772329248613d826e91a324844684a6995260dbc1c28a6895272a4c1b68b669307260c92849c989f60f024dcc98113910b360ec82cc9123197c27b91fe883b433c90f8891084210747d742cd815a0b324c1d2d1237107ae830922680af015c0f549819302260c1bc89b886ef0ddc8d8535d878a128a796cf291e6e10147965359807e030a9a4c09b04dd2ea628384f10a062ea29a1c4e924dd26061b7838513014cde314862520414c5e0ec9316a5b73b841658e42a55721ec3805111a22200a294fc4dd0a250bf617e83c0a5271cbc59783e522314a2608984788e17142438545f1853e17c41b15283836614f24e2c7490e8a271293ed28300e926de34689b6a447026c06151e1802249f28b2c72f0e664cda499cf5905c23cba462c8c706522312490c933064e248289dc29f046d444639b810b20952de6397872926ad2d663a4839e94db29b45ac837916f1431e44192d2a05f17bc80f502d8b560f3279acf890c463e1a62ec5ef18b93b962f790fc96b72d6c31486231b312d6e6cb86251b4529be06d8712943b28745998b5b06e229ba5bbc7470e922dda75ed2db2475318e2cc8c629bbb01544524b7d806241d40fd4b7b83be02fc07b4b7581ae05040354b73858e3b925b6cb7d14de0de45ad4b699e720b3c7704b2f8cea3ada54ec1b52691298e9559292943b2874531836d165d28761be836914cd270e2ef83f4935f026404b81c692631144221899a84ff09fc9ac492f81322a7213fc6a704fd22c69a383de906306cc8f04643853e43942f8c1bb06310e1e2528ada86f706d49a14377943a1c12166c4fd22c909fe305827f141609fc321830084ff182c9ac837b059a079c06c83770c260c04107917f01fa48f494f8083019202645e8809b04fe24c21bdc60b060248f418083770c160b349ac83870666129410790b115f601b41bd43878c16183c30a872f0bf22dec5be873d16d2148c0f380d916da129407e929f0cbe2dcc84a868d2446221c4408831249e48ec5ad8459218e2dd2166c377059a182c581437786ee0e1c180828d22fe37721c3c301051a) (ReplayFast.packedGroup 6 0x15b21dbc3b708ae2ef468c8b91177a115c40b8bc922aa30625e4c3b708ae2ef420b8d18977b2ef4207841507ae333a5dec3d7076e2e569e28cc69723103c6644b8f8bde34725a2c5210a3a148c2588b8a9427036c21f43b7876e05a45098b4516af148c290851d171612c42848b81171e197c5c84b4582d2115c50984c724222cfe1e783d507a62fac6648d0f00662c962bf8d2c94270edc0b4851f0a4214745d78bed096212cc5d984a1946e197c5da917f023a29fa1dbc16909420edc1f883f70142147c28e84a509560f148448ba70a2614445df843f177a198c229921f05862d124f3c733086a128a411c32b20ba2d5a1dbc3b70822131c68983b702d215fc9df481b882630721dbc4a100ee205c1fa8013076e42546028419199d128625084c707da206c25285230a3a2e1240dc4a5095605a4291851d172e197c5cc8b4d14ea12b42ddc11d1455128625084571a4a0f5c6678169094a147c28e848d174d128622b8817094216ec81383d7083230622ddc4a50a3e14742888513082210642f98453243e301405f8b248943178c28f851d094a2ef475b851088af05a428d85b7167e188420885bb10462f241ff84191976301404e88191986115c509849f0942178c2ef87390a720f14291851b0a3a2e54255888b170a279c32f8b988943128404e851b212a422c21b84cf038e064c06380c319a609040228bd9103630b2509ccbb013a20646618c09212a10d4290851d182a2e7c5db8a130c5a197c3a98bba982b148429c862d090a2e82604c5230a4214742ad85df18120fb41e68b8b0a164782604c51f0a4214745d793cb1761206624c84c71826158c23944578c42039c291851d188e208440c845697930f3c2dd48238b760f3c59f8411198e105459f45bb967e10442dd93c9167e16ec40b8801882a10648998047182916ee0b48b3f0822205c2dd8cb508322f222ddcb3f0c420ffc0b484110ae6205c1d18599077620043b087ff1046216c2dd841918122f246238cc2981315cc5e48cbb180a131c93d9289223e174c638865d03de21425e4d25b204e4d1c5e44bf7808e02740614bed8a3e14845ce4bc9979230245fb849727812f7620b8c1c967f2cfc40b8bcda68e409c92d8c43186230740758bec967f333c0b48573167e12046968ce3006620845f687ff07760f5466f4b3f967e0fec67a4b3f881e344c68e84c7277120763058738902f327c2c7856f02d2207440b8c3e9427148c290851d1716284c3048b3e902f1884291851d07b22f745e680ef102e115a5eec62104b6206c5ee81fd05be2f525eec7a50ec20eec1e78bdc9037148c28e80ef1036313a61fc58f0a461474621862907b22fb4077881b107a0b7c6574c318a420f641e78bed19be00c491f4817902e1d841dd83cf1861207664f8587103a30642c384191a49207664f858f0b0e30fc692855302d220740bf841507fe3464678927b1a1e32ac37e8832903b327c023858f0b0e30fc69281690a461474312825b1a52030c0738457103a1ebc41f4d29813a0ffc6784c9f82d234a49e38ccf083230142a983ff197649ec6618c47103e21dc64f53cb8a7218b29e4c415198d4f1e6948cc7278710546674497892e0eea694cd2927854f162088d1ca78710442078d1ca7830b8c41e4d29882605a42b78d29277f00ec6964d2989be154c20883fb1a514ee6246911ea763131c1fd8cf0a23f147c290851d173a12945d34d2d89020ecc88f8ce29a53347460e8cf524f6344a671c51f0a4218fc2314cd3807e422c21b809d099e071c07a80c2993f31f464f4c478c7e147c290810708d5308604e802882d330840b48cd298430f5c1ec8bf31a520f3c9dc8ce3100a311c02a87812266011c61080eb2761311e2b7858f188e4ebc69653bd812e02743db43bb8a4614841dd53bba23e147c290810708c94ee629083d9079e2fcc9348ce2a76f01541de53b58f5e313a40dc45710361ea20b4c4111a59024e3dc8093045e05a43af429b8c8a0a6a9d9c58303fd4ec60168072a0ef00c406480c30482039c83b53af900a1d843d7885b189e17cc95a40498092163c10953ad8e960f029d5c6fd0af217da8b4c1db22d14b6634a873894bb08541434185814e06124d3c75b0c1214f40db843e8163005496c40af815e269c058897e815f02b40578a5ca743182c82393a105054ea632882b2a74f1efc9d283f48c9f194c3278738a74b037414253a181ba08fa9cfc5a904494e6e32486470e7147f636b84eb0e012d865dd836f16c119963a084f70cca1b648fe852e80f317242e6909680ef0f14908400180f2000403b53978afe14d43209134a71f16bc39c538ba49a00a4897805d050d405e7df9016a7072b8c4d1829116114dd609c8160a6e300e41009051a0a2048a98cc64b08e5405e80b8fcca59f193415c52c78bc60fc2962c3d3087d49fe39787250c5d49962e385cb212d487e8bf844f13c1486639787250c65473e09c8346a373007c23e4b3f8eae18d2096c5830906041c9324127825a00140934b31967e2cc414889b083f749fc0fd508d80aa188c2b891ce9eb70dbc5254a91949a2b941bc8aca94db0dbc5484a6594ca29b270ac48d234520ce2c0883298fb15e463e4c65806a3192564c4e11591376e2c1937096ef1d145bb4d0d8dc24862597c6dd165d1e5634c879496f30cac962483d8062)) (q (ReplayFast.packedGroup 6 0x2eac4b0845313aa036c1e283df087e01f40418c308dd30ebc1d683ab0dd1146e03b80270a3e14745d3446b8a3e01dc28e846b004e2e9a235c3c708d62fac24c8c0888d70f1c23581bd08721344396849b09b111ae1e3846b0e5e0f1421f446b8a3605a41e3846b07960fb41d68817167e15b240bc077004e14744a3446b8c9613640dd89e727350f1e03b802716ad01de252807709be009c0b4865b0e421c7c28f87190a422e742848ba5078e2e842f78701112a12cc2588883145e2e8c357833316d50f1e0b486090a42009c252851f173a01dc284851b2736182462384b10cfd01de252802717da458401380770a42274a03bc53d036647dc01381b702d2146c290845312862e8430489a7188e4e6c8c087b6804f05a428f852100ee205c235917f004e29fc2849161130e114c5418609188e0f1a013c077102e05a440d872f129e14f40d981e5146e47dc26c864b21c6009c59f8b34946f147c290811d146d253e40d881708d601dc28f85210a1225444a78b1302422d024f9c4b31175254e21f83cf172922ee28f852116de0ccc51b481b88d6205c1e391c108d605a42c685850b164b4440b80770a3e14845a084b3023e28da1e3c169102e146c40d853d036e1edc21f83c72736440c8a7481b88d6205c03b851f0a42142457b446b8a4211ac03b88170a3e2ed46268a87096628fa235c169147a1a8c40d867f0c8e192c3248639146a1a0c15d881700ee196c390871f0a3e1c6429088bb189a254c2808a430c122a0c2f787011a26320444a81090966220c23589f30d5e209419587cd0535290e28d873892a705a451e86a3103619fc32386490a36254c39c4a3b8832104c66749db86523b124a9c8170c12206c0b48a3d0d4619fc3258077096604742908a3b12a617bc1eb8bcc917705a451e86a3103619fc2b1881700ee147c29088bb2266004c0238043079e0fdc9c9843b13b618242298bb0917701dc0b48a3d0d46206c33f86470c92158c28d88bb0c121ce245dc51f0a422ec42f78ccf08260fec60e908b19e9206e40b807702d2147c29085530b16161483f88bb189a2ed45d885ef12c2333c845881a917705a42c2907f00ee148445d8a87150617bc3148d249177205c2598a43117605a42c2907f00ee14845408a3f823a28fa540c1690b162584263811d12a714844a98a3a9487205c03b851f0a4204742598a3691772cfc0b44817947a1a8c03b81690a3e148428e8baf1176205c5218a8115f22d0e33f8b3f8b162e5257cc6490c962f7a521c5210a3a2eec28d8505148618249cd8c470cfd290e290851d17762e3c5db481780ee148428e88bb1776147c5d78169102e162c2c2907f176e25842f784c7185927760bd8bd908ee327a40bc169117628f4351867f0c96192426f851f0a3a148403b8baf0a3614649818a4322aa44cc021881713ba114c5db86092735290e28f851d0a4201dc5d781690c961924981864711762eec59f8609176e254e2f78c2c9177147c28e852100ee2ebc0b4851b0dc232d42868a4312c2254c3db843b01b622ec9cd90e3002a4b0489988d092a7148428e851f175e1434540895312aa2c4c57c4a438a42147403b851f175e05a465a850d1502290c2c5858d0b0a4b4457cc1211685290e28f851d0a4201dc5d783ed02d232d42868a810dc2254c4aa811d024228e45a18675162615b4521915515f22edc2e3862c9487147c28e8521175e146c52185a30b5e18b421f8bb701b6306265ac51f0a3a14845d786e10e1d2f765ee8d1c995705ec64fc6ed06c52be6290851d08a642d44ee4a3d947a01dc57c4c718a364e6a57cc5210a3a2be2542c5010e0528f603b84b30a3e14842588bb3147a313408e8a84988f161431644d18382146c39c83c50946134421d4bcd82d2162c5e68d24988706d40ca4bc98ab215a433f4b9597922e5261fc99f08a62c0a618c3ef075a40dc014846f13cd290e28d8bc9148530b66898483199d2f2620793c2967f146c521c739099a2e52308c5850cfd0f2e30883cb087d25860b4858b12c233d41fd8cce92c30ffc2088cba917706f421b84dc902f077c85944a1a3560e7a1dbc3c70c2210fa0b4c5230a3e14741db84a102d210f45c9446d88761c4c39984578382128a0b4c3b708ae05a4521846d167e10ec389872f037a1372236ca43076e2f2421d83b714862f2453783af0942205c28e8609185a11b459a896108a622ea616c5210a3a30b45db4bc99792115c0b483d3079e332424393b11a3130b6290851d14de306622989dc982b1b8426e4c0988761c4c39791e897d7135426b872f23d5290e5e484a102d2148c290851d1716290c5cc865f09562e5a5ecc17b2331290e25083b7179214742918a4314ea14845c584ad0a3a148c2dd4bc989420edc40b8bc90a46147c28e8b85128e2e9c4a483c5172245942368b34979312845abc5210a3a2e7a250c4b1094a05a428f852109662d5c5d984a117d92ef63aa8bbc96af0edc5ab8bc917b232ec2078cec97b30fec1fe8cc697930edc22b881717b12d5e25283b708ae205c0b48b57091a2f245ecd02707ae30642008cf097930edc65d83ff199d2d5e0b48b57076e14845ec83cf17912f6621d8a6f0c12274c2298ba09793115c0b483d3167e4ec46644bbd8a124a0c6864b9188761edc24c83cb037a1b9426e46e9a2ca10ea372c6e50dd2) (ReplayFast.packedGroup 6 0x2d7e2c192ac9337114c222899a96af348c13f8a3c96ab2aec558829113252d4e5718ad306de2c325a8c23104d902d60b781df038e03f405a903496972a9454d8a4725ae2aaa536c67b0b21299e5b68a6d14ce0e145b24a6d86da29b25a2cb451cde0fec73e4b4588220ffc7324a21a3ea270c510444b95d2112c5814b33880a3d22510c7bf0505286e50d8a21064e0c8c5994b43865a4c6a5a0c96f14060a445054b3fa6de376c73785711cd92cf633886770ad92cb65a4845113692c4e589862924d52c4e7db86251f95288650b832114412bde8fa87be95270a4456c4a87a0523cd250dcb2d14360cb45a54a8584820312541c41107fe3eb2540ca930a2929fe5f280c494f728d41764a75888e2b9a539c7530c6929765f280c8932b2664194899494874d2413b41838306040c095400b8696002c1174a4197ca4e2a51fc583255128f606c82869477173c8a14a398ea6450a417c68d026211342ff80cf086220bc24a4a3782724a72093d145024d28ce34f9310945f131c944446180aa0e9c3b0875f08c249a24f3c9e7083e106477b45bb8b1a032a016c02d0b7528ae2f184cd07ed289e0c2914f07e527ce11280610509279e20c840d0842279c00a80212266154c4f984591455279e51389e7083210342108a2f13e7279c9a38035083227cc1e78e3d1e2a3c140f48267189e0e9c08380551a361e94055875e945f4d1c8718499145e3c5c4f083d71e2128be2b890e3092228bc4f08a331c7d28be2b88e3b145e3c0a519cf09145f4ebc9344a2793ce4d1c2b185552266004c5134a2b9e2e3c3c6098f14944f106420689f31c7a3c3c1338c4f07ea0f3c3d284271e0a1d8497e49f387ae3c624f3c41907b235824f0c4c708f1274e16582dd1de1261e7c9848d1ed51bb637692a68fd30a7c87644f389e61fa20f5c1eb20b925e64d2829115c9258693c819492a7158c23c429985323b824a7c529239120ee3ad86329027194415c43e587ca46520d1c3e30db605ac62984c51076068c40984308f3f0e5c097879e928f113c62e494383760d8a45dc4e307c6131244cc69906360c741518346898b0f048eb84c490e71b9c8f742cd88a20b32433c5510aba1a1a411c4c908e5206e40d8e2f1c061044710481da512489a14dc417082a3802084c1090535206e40d8413083e404240dcfcf08323eea3c1c72d06c51c662088718816715ec2ba857f204100de01b82030f0602ca40bc55b0aa61742400c75b10391d6609e904b0e431a5418c471fa23218ba38cc3b1113a104c2078e2883af074c0eb89788e033404380932b182e106468f470199de347c1ff8d008dd31cdc0e28a5c8c9307b4045875e8b7703a4846451b889e2c6a268c58124ba39c2235c44f2759115e0838485087318fc234417782ee045221ac577189e470c97a43cb90e607fa1e3ca7b141506be2708c0d23ae224a0d2c17303c2142c0cc419b906e20aa0b4c6130e7101de0e79098804f148c0b480270a3e01dc29084a5171105a60d783c700ee009c0b481a522fe31340b98af90e4a136c33f8553212a066a0d2c077004e148c29081a4878f01dc01384a7168906be03b80270a46148428581a5894a12cc5398b81023a289a09dc50910cd01de28e8523004e01dc09d8a74828700fc610413b8a4214742918b8b095a16ec5c24077834a148c28e80270a3e2e4c0a1850d1732137c09d8521171605a432d87210e3e1c6425584ad0cfe2e5c51a8a2b0ac619243259303212a01dc380889511061abc18f832b20ba2d4203bc41900ed069601385230a3e14745c981430a1a04ec2908b8b02d244cc00984ab0cfe158c324864b07ea4c0a0a1cb950276409c0ce413b92c205a42c58553004e425409d81690b1628ea09dcc1d00ef1044602402782d2009c361813b00ee1d4c33f85850c6101de0b480270d86050c03b87090eb901de5ca802700ee47b40b4858b22aa20045ee41438276009c0b487590eaa14e45a1407780ee06940a184a513e501de0138143034a147c28e8521175e0c7c3948727078a12b403b8a412512208a0d2c143004e1ca40b4865b0e42147c0d281af0e32148428e83c7175e0f14256843f1482036c62580ef13c10f1e0a18521004e1d6c28f84a5176218943aa86a302d2196c1e5868305ce325a0a1c0270286147c290851d175e1d645d94143894a009c0b4851f0a3a1b0c5df413b804e1ca439381690cb619343258143078e1d643aa813b07971c9c390851f034a1c642908bb516de2ecc1e592df0a42147c5b7831f11760ca48948b528797147c290838506de29fc8188b5e878f14740a1851f004e1c9c39481690c96148409d8bae8287009c392872902d2192c0a184d9037a254a0a1c02702d21c2438f81a50e32148428e8143078e14641e586c30eb90f2e5dd8b9f0cb61d5c5dc868316e2244c5b08a8511321fb45ac8333065228e42618b54878f14e40134143804e05a432587290e4e04ee1e2807788ae10fa013c169078e0f2c3258027078a11b2013c077004e147c28e8ba707de05a41e5864b0ad2159c23583c700ee009c28e8c710c1210d421c89e7175604fc0da8143027640dc2298a3313aa020c07c909b232e146453c937d02362cf21e5c3c700ee009c28e851b0dd2251c40b8b3517220fb42b6869b09a20f2a40bc51d00ee009c0b489470a360f1c2c5858520fe))) (q (q (ReplayFast.packedGroup 6 0xeb45ec895d176a490449f44e389c6140438e88e0834723d448185670aae0ea41d681a30abe19fc3cb89228abf240c0d183af075a01dc346868f0abe2f644a8871b0d160eac45c88fb26b6221c4848919094606ec86e488792061d1422788f509ea14bc420880d07560ebc9138c0d116e2f7c478893903b60f8c8bd88ba8abf0eac1d78927244e24420d1c077075a0ebc0d18bd911d9068e9ad88e71192068c47d89030e8a113c47a85650a5e2114441855f11e223d42b28903110e23647c8865b07321aba443c513241623122b2c4f509d2256a2afc6250c4617cc0d188c912061d1403b85670aae15942af88cb0cb61ab444388490a5e24a448588f10522274c45e48cb8c4a188c2f981a31192240c3a288f500ee159c2ab85650abe232c33186ad110e2124297892912161b8c8db870c9197240c3a285670aae15942af87110a2623c446286e32416242c483852f26822114863890883472324481874511ea159c2ab83ad075e19fc4658bd9174a144446a8967089e14bc422888311b2188c3598943034523661d483af18b9235632f902e9197159c2ab867f12061d1447a807707520eb4494892d09f6197c2f78ffd1f9e407c42c85110daa31c2464c8b90ace155c33f88f512060ea41d689050f2f197c2f78ffd0f2e3f3a45cc8b9118b01dc47648b98eaa1b8c9ab86e3117200941d48019075a23444e980c291731d5401283a900320eb438788d10a1e032245ac2c30c6522ce7c483fb1f0101de03b88f491532dbc87b912690b313ec1fd840518424ce2354c6a91c2e3ec42068e028f2f0fec8084077875e1e5c481865f0ace155c03b867f075230647c7480f8db2076c5ca479780ee241238ec4df17562e92389c4a512b1138e28385031299068e1d483ad02c7287c7c08f6f08063e4203bc713034621d426f8bdd02c62f3448184e3015223c43a4836d00ee23ea271c4e3034630945ee44e389c61c4e1d781a30cab2d3446945f9901e22f422188b289c723c41b684e3004a068c00c83af169a030c45583a9075e02b46f644e383462f740b18bcd1206252445a8747059a0db4478442b87520eb41d78fab09063fba0d1c8f903461d54012801907560eb48bf842b0a7a45840db81e501861c4c27188db11b222a427483e3088e3f9a271c4f109c622d449b80ad088e386a271c4f10ace155c2b2855f0e3a04744658655119110ae2fc84e309be068c8bf88f90db6147c1ca890307560eb41d78bb511e21d243cb88df127e1c741f18c5312ae4e8c3f2868d1fa63f9421588588f2f47740d1471d91e20db40e689030e920eac1d79227095223141cf87eb0fca314c08e88c88bf3138c8e9894a89c7137c47c890307560eb43a2871d09c61e5c2fc85ff087624da271c90307560ebc2714797872a49bc5da89368e3b240c3a284df034645fc47c86db0a3e0e541d583ad075e1c7446a879710b249bc3f288d9112611b446e479787560eb42fc85ff0876236238ec8f10e3a0a44455471d87560eb4537836d039a137c47c89030e3a02a44e787970f3220d43f38c5311262d6419489388e3b42fc0d1d1d30345187622d930a89c71a3434789168347138c0d18bb50c39068e47889650e3a068c4ae8291117125461d583af0d1a1a3c4a844e391e22f7c30e89650e3a23e40d1c95509c6110c0d14955872a240c4aa934312911c7638e85ff12c625740ed844302d622ea30ec965072a240c49b893d127e24ec28e8ac9089e138436d89390a5e1a3c422884910b2220c478861d25a5325e1ee80fe98e30eb41d784dd260e135232ac3ad075e195262ed0131f8e120480f4c518aea315c2cc90f0989b077c05f926292470eac1d7868d12451fbe1bf832f0fdd312e14f82ec988f0ae41ac835b241125561d583af0d1a1a3c4aa493987560ebc48a92271271248e347892298630eac1d788f7244e23aa46ac3ab075e1a3434788d4985b449c478495192a2489c48d4c21a556210a60ec74f0e86259a60cc36f11e123962c188e4982f0cdc8864c1586960a7481e90ca981b0a444784c0983d215f42ec923704052fb65f688fe92870e644784317853e0c5c18a872d12852fb62f7890480af168402b4beb8e5a1c32078c0a901e1248e491922712b12f7e1d583ad14dd2f761d683af182913fe27f81cf0e8231448eb9156975f0eac1d68bae979b142443a49d38aae00648c790cf058608424b4c2e313a50c36186822492ab2474913895492cb2f344b2874b12d12f363a2874712c52efe1d6894112be49044b34bbba0123ed45dcc4051fcd235646a922711b921d61d683af1aa1203e22884471279202e8bc880f10e9201e3ab91428e2f201c405880d108e1c5c2184bb78a1640225dac61507560eb421d4bb3837606d40cc4bb18b9e0f7a5d7c60908752eae0b991f6974b1404274895e97470394389494583ba0662390c29f0e41245e48b922712891c7e371870e8b8b15442ae85c50e3d223e36b8c510e7a197c41a888e974305b40cc4b9da70e2d2a5ccca2323e9278e1b786d913c52e5e0ee9216972b0dbc4484b93a362483c1a94b9185222b7a5c7ce6105c63e625c5cb8b05be274a5c5c2c705c239021bbc37906ed2e26327847896e3120c8024b6f86de1c125b6c4e309fa13d453b4b6b89fe073c87e4b6589f613d457a4323865a0c8c5604b61a5ae25f2198c3311561) (ReplayFast.packedGroup 6 0x303a405c0271a091f4e0138ce68f6b009c67d479b804e34223cbc02719b11e4e00c852f225d1dce1cb908e85fb076417e472187624dca38fcedd14251c7629091fa8e371d0c99d47138666457236ac64b19b506863a381a08cab1a6464a46458a064e52321c74925a518768a792be8bf3279c6e745bf81b61eda2b3c1310f2515963aa91c08abf1d043cd429986d20c8414c4557804e329a29bc4091b0514c6322800319b914be29781f303ea1c5483288bf115e14c414688ac8a6307c40fa826e8a5f23bc14888fd03e607d4832450588121084706419b8336224a06bc3e3101503561678e38810307dc0fa911a80f700640f180d700f602048cb80d481af006407d913f01ae465a1f2c01907c9139630a89c289c716a487744c5a67a1f4c92344958d721b0c39c449380aa16843da446d8b3615dc2df444985c620fc01c9050886300ec993442f836e06f40cc442b9ac635a43228d9c875f13b428284f917810eb66f5818b1f090eae0e784fd08a202b417e43a989ba135c3708518835b2bc4549899c834f11341488ad68347114c2228974803306b447388f1034e0a4445583a9034e23c43a68019096e0eb40d18bdf118623d447988f7089204c48a8811d00da313446943a9803212c447d41af8afe0eca0d6d35b034f069c47f41a98d2618720d1c1a3096e00620d1c8c3003212c40d781a9035a0ea45ef81a3075e0be41d588f111e6074c47f8c3111da23ec47a84490a62047432a88f8875723c460e81ad0752068c5f688ed11f624145b288a8875300641d483ab176106b60d481a3063e0064478832d09622f7c47981ad11da23ec474869508564a7c47f442b8e9e074c2248537108621ec1ee874f03a600641d483af05de23d4482836f09ee1b648ff87050c463efa1d6c4ab00310bbe3a88b62835f23c40d6c32711d506a600c81a311e206a43ab88ab052223fa0d4c8f1003212c425583af11da23dc47a88fb023a06bc3a788d311f22eac5a684df120a22a451d8bec834723c419381a9003206b4478832703520ebc1d68bd912362ed448a81a3034e247c2ff81d3089249c4420880d07c610c20d6c4b1123906a6478832d11d223c40e98019063e0a7c39081bb0d2a190c1d783ad17b223e448286d7035223ec2729141225a239c17783830cb647fa0d4c4b10031068e4788327034623aa0d3d29f0031068e47881d3176a0c7c00c86950346190c47989050e864a7c1d583af244e006447b83ad17b223e434a8643120a23fc2ff86d7035a06a400c84b111f623d42728449098a116c21787730925068e478832d11d1059e34a831a80ef1d048ab402588b612540d3911c803301dc48185670aae0ea41d583ad075e23d400c8baf034619fc0128bd9125a249432f8fa50906059a012c8f50ace155c0d1867f0856240c1d683af004a11b424684831fe511b61d483ad075e3ea47d8865f12be116c3894025834623d400c80250ace155c33f8baf12060ea41fd83ff08da197c7e7442b91ea068c27185670aae19fc00c8025175e01dc48183a9075a0ebc2af8bd90a222efc297865f07f63f220d1c019004a2ebc03b83ad075e1d4c21581a30abe2f6428985f903be450c06c8c968abf24a42218924885700941d4855f08560fec1ff8fc68857157c21588f48abf23d426f84f509d2068c43a895a8a5f0ea41d683af1f563fbc2408ff8804b009447a83a9075a0ebc7d384831fc911b64af83e31281009601281a3a3ba0062012c8f5004a137c2b2887509c5009603b83ad075e00945ec892903460ebc1d68bd9169a1b84293801911ea01dc46b8eb70cb61d4c481860b22861ce42db868b222d068e4818077075e0eb40128bd912521d1c47a85670aae0ea433f8c71125a1b5432f88591f75009600c8baf003201dc48185670aae00943a3852f108a220c0d18925127611b4289851111e21b8c260865b0d0a4d0448a850f8d1e0ca435744c18dc63ada236c9030e8e23d42b38557075211b433f89410cbe1b5c42c8fc888db01dc49280190ea61c7a0d1c3e311f100964ad83e31279006647a807712060eb41d781a312562f644ae802512ca258c00c93a309d20ea41d583ad075e11b449f844307c63e9c2979113098100660d1802512c60ebc1d6807712562f644ae83ab0032255c236893f08864b52260c3ab075e489c48f868f095a233c195848d0d5d00661d783ad075200647d48fb307fe3f0200cc90311ea068c03b892b075e0eb45ec895d09d20064012896309821a340b885670aae059c342867f2592247c099910f11e1130634683af075a2f644ae865f0cc625ac48786e32682247c30e8829108230b20b3c3ad075e3fcc1fd9004804b00641d783ad00ee068c4958bd911ea240c2b38557075200949d1917f0cfe25ac32f9019200a10447e140258346009438e893e804b068c1d783ad00ee24ac5ec895d07c61c6c00c88f503460ebc1d6807712562f644ae84e91206159c2ab83a91fde3ea42878fe50cfe25ac208865f1ff9006647a81a3075e0eb403b892b17b22574274890311be059c2af8963003224fc1f184a52746255c2608839105a12cc91d88ce8033068c1d783ad00ee24ac5ec8bdf11be00941d48019075a0ebc06188c1015a1c749d18dfb1c1e0fec70c471d87560eb41d7846c8e3712949d1455f83460ebc1d6807712562f642968513075e)) (q (ReplayFast.packedGroup 6 0x6e40df82eb11360654603848f19410ad615a845d8e621cac22e420d8e621cac106845d808a1a9422e420d841a2fbc20f8bca841b083460f85dd080e33da2eec2b50a4e14ac352847b0026158c1fc420d8bba083423e80511a2a2232354d10d0639170e395873108bb1c341fe93310e010fae2bf893a856b0ff43808527037206fc0ca85250e561cc49a842158aba1a12106c1c50e6e0a1c2c487370e561b44319910c823341cc08c405f8d46479c1d94049841a085422e804900be2f5c16e8bce80bf0ad410a91b908fa1aa410a804900be08341f582bb0a4a14a416e8ca90d9612e449f81490b1604642e18ca08d5311f410a80910092017c10683eb0a4a14a46138c3b005e1b2c25c8c0b0292162c03a8c2f0b871e0424187fb11190ad610a8049041a0fac3648585056a302c61342b5842a161410686c907d60aec16e893e842b012410a8c4905ba32ca10ac04905c20b8c61541198062014c03a405f88b24c3c08c404987d6017c024930f26423212024c05f07d60124642858d07d60aec864821118e601145fe841f1905012602f82bb0e6206fc293852b042a0d940248589219208440098015008a0adc9968563184633541fc840719f1012639881bf042a0d9402f82bb0b8602a415a827300910ad601a86a908fa0ad468b8c6717ea335488283a7020e07b4045809122c62232354c20d057612fc8648cd5083e34ba2e1c05f041a0aec29585c3097e43248b68c230aa634bc84a89268b871cc40df821506ca017c15d85c300921aa493c82728d530ff438086971845170e23e8051041a0aec15a8d171846319c5fa8cd5220a0e9c022888d0b8634bc3f88c5f207e4a2c902863905f20aca15ac2bb0b1a0ad210ac05f042a1ba435447a39a562f6a374c6e923711aa699782bb219224a210ac215265e017c15d90c90d52083415d864d120d0ad64a0932c80bf0b8448f8c01042a31840f6805e842b0aec109c26b2189017e2938529042a45dc10982e1123e300465481070c7e0e9c23e857300a20ad43d1805f17ae00bc048800f012a4cac652405f8a4e14a410a917704260b8465484850c7e0e9c23e82bb219245b4650855118a2017c651491f85c20aec8648ca1083e32c215ac5db196108561f582e118dd084e15d85890422004448f804522be432449c82e119522f5c6508c0119460e9c08384850afe01541d987f119621924630932f081a3292106c20d0426326c1708c86842724dc10683eb18d2193415d87350386248c8dc821506360ad400a82b30b1a084c39881bf06ca4cbc1358c8d193210345ff43eb858e0a5c15d82cf07d624f46594943954601d249ec3fd0e02163429281b9037e149c108804525fd08360dc831f128a24f415d894322be070c39a8161041a0c644a4420d928a24f44a1858905761cdc0e2820d042200548c6932c92931b1c50c432193fe0c84501494585b625124a1c2db05a6250c8dc8cb292870b6c4a1894585a632ca4a1c93d05820b4c15d8215063e31bc2c6873503860c6c32682b512830054108493f8d0a1934637493d863e24da49dc2cf1d5524e601d802f17b524de49b82d705ba321a49bcc2905a630aa48fc5290a56169c1e64531869614c2093c03b024d04662938529023245dc48f492d8c7e190461d9321184d24ae1679396924f249c66a492999aa34bc493c40519f1249601c91c49247070c0dc86c721e60f740b041db8c7218fc32090db18f502d60ed868d0169247e68b82e31875046608c8c8505963122048c05300aa024248ec0112585246e31f8641198a4c8463943fd92360ff420a840919d10ff667b83fd1a0d246e293852b213e246c20a84211821246e60f84171a0d246618d831d066a0ada44ac7530c651f9646988e8804b225c3f28895105a0092349c6932615245e1b78802922b120c2428f6f24f23e62488c03f23c5243e27d91688cf719ec339856c921719042bc86fd0bb619b443b87b90f86002a233c1070906119a0cbc5850d92065a484d1cf0639241e364926c920b161434349038b9a17242b646ed82f61bb247fc8dd0e1d23f60ee91010329035606a8e6281c7038c01448fb82e614344a2489183b2224247cc23925e215b21b3c36704f2071a460c0c10172230247bc44d255d189e02a80ef0c4e4ae247ac7a1077d11a608384688ac315842d485a700d600a2479c6e10e1923c684a8bd891df1cfc2f7920291db1ccc39486d28b870b94675821083f707a40fd45c18b5207cc2c286c1209e4e6c2f2856c8a7f170c29f85c08b5716ac9c7419b833606a205ac32f1305006600c80b491d7006459e45c580321712474c01923f1239e00c8b66828700640a146e580321b92470c019271505be00c816e80f3006403c48df8032466a46ec01924c9236e00c911091b3006494948d780322cd2344c0190d11235600c923291a7006486a48cf8032465a451c0191145232e00c90d69193006485b48c58032425a461c019206904de00c81369183006481b4029803200a22b6c0190ad922fe3df8a27273a4e9245ec0190106290407e48b98262413245bc1050c82293a32aca330689141620a85048ad315a432a48af807a4eca411c6531045209e2bb882683af076c0eb48018a4a2002456c027197d22ae0138be29153009c6814893804e33fa443c02718ed21d60138c8e90b3009c61b4839804e) (q (ReplayFast.packedGroup 6 0x11b646d836287b70364143872f0136469474f80e708da3dbc1ed88311af20d8c3268f99171e4e02236c09b144222ca147c15101b2002412d825704863b1c12c8df1013609041478f6f008e0f6c0a6428f9f1209ec06c92c507f61efc7c041518012096c12b82431d8e09646f8824102a23e24147809b07f628847c0415184f63e240a8828f91ca3dba0a8c09b07f6103c0638f811f22179c2b582d514562e0c0a883630b82161451a400984b6095c1208f9500123a7c48880d9050e09fc351828f207e216c236428fa67e08246bc83d51eed04263d8828f22e50026488825b04ae090c763827904b237c404d8241021200247b78047029b4cd407f4009821235e413c8f9501363e2441880ff03be0fec20792e91f023e442f3856b145649ec0a883631f1a19342418a3f00120aec9798f36821309ec13c8f950aee026c297803f00ba238407a810102223e340848f6f019205fc0b78961171e24540a64109890628fc08482d71e6d2446318825704b63e547c4862904863b1c12c8df10482479401f89111af1248e1718f38923f0b8c7c5491ba4221b32488c0ef1341241e44c834491cb011c8f248c98482398412488c91c611ec62ba87b0919300fc8f248c782ae056c02448a785b6398a44dc47d0189222e0b7804890c321844458971024225b2445c11d023e25fa430c9771362046c4c2485190a236e42b88db690a315dc2be8e2a909706f40e0811490270a9423e80288f471b9426a47598e4e1ccc31946598e5e196446947398ba6214239bc5e307f10d761ae823e89b71b9426d473585ca09da398c17500511cae09e81148e0306dc8d041e383c6036402440d592d20352374c4851b3508ee19a90e682f308ec0bc91b305091b263c9828888cf18fc23345bb9af23ddc02a82ff0eee1e043bc876110c61e9c42588271cc216ec2ba8ebf256916ee9a38f6e822f15cc81d41099cc204241658eef060a045a084c03b07661fc43e1811705f20c140848eee86b30d6402441519f322e3c0a8451b808216ea1a0c4450a35045e2718f9521de164c0af83d91ede00ec3648341022e3e221a0c2bb06822e3a08bc1171cc11b261ec8f6f02be43bc2a884bf22da3e6415d82e51dde0d1432086a321051af62bf914a8d2f0b3c6904535891a14d486181ae86cf039484440a381460122194c2e31c290c961928aad157a0ca4558401f803e0d9a328c01f23c5193e00f89108b83007c2e045ab803e16aa24ac01f0929177600f93a88b87007c5c445a3803e2e5a00cc01f003114ae00f93088a53007c4094169803e05a2293c01f0eb1149600f88c6891f007c535447d803e26ba205c01f0c9d0ff600f939a8403007c96c41db803e168a0e3c01f20cd071600f86508223007c08841c3803e471a0dfc01f219906e600f888a824b007c8754119803e229a048c01f0d79017e00f88c880a3007c39c4049838e007e02f801f08220fec9a78cf6803f017c02481190d46007c67e930f26420244685401f82321a8c00f83dd08fa014402f90d910c21fe42418c568233017c00f83dd08fa15d42e1405f80be0f6400f40378312098c01b40f988aa2b9a02fccc100be32f41ff8cd080bf33049958cd10832301a00fc01f00bd02460ed908280bf102c0488bca803f03e402f831f003e0f5c092401f81f2017c00f8031063e012408c88e50f5a1dfc0dc81c302924a8c0df41c38e56149439a852b21e61b4c2e786cd1a1506e6024801f02a3123451f41198a4e14941fe87010a221bc407c805f003e00c4024852919aa246c2c082010f5a1eac3bf88710cce1a8c35584b908fa05241e992a3196d03e600f805f063e248c0a98118803f007c5e7805f063e0ff438081c5038606e4295815102a6058424783cf0d2e4c8c6198bf901f230d49948c38891f1a8c0248c2f0d9211f43638c49125a420a0a8c05f063e054202fc05f07fa4ccc380405f80be02461fe87010d2e2f6c048801f179e01245eb848f0f5a095c975448f807a1fe491a4091891a120c5fa930f17cd017e00f805f091e177423e805107fa1c0434b80490a4a14a404889390dd212e435191c48dd330bc02483fd0e02149429485270972144435186cb0de244e4624409188fa024400f8049029224e4364928510791b260248c2f0aea442461d930f264231241f58c268bbb30e41fe87010d2e33042c186d10b874c4c024910919fa4c3c9908d0b07d631e2247d32b07fa1c0434b801f0092123c5f08cbd186a160c2e1847d00a2024441e90750f4e114c94a45c3891e4cac5f0801f186a01241e98cd700aa03bc5be82571949123e39b872b0a4a14ac24786350d99123e1fe87010d2e007c1e983fb17b630bc65b8055009203bc9a98b7c88bb1e9c42e92b4856b15542e841bf8092339466a8583037d017e5e9801f18520ad4644805f056a32244918c9b091a012451f405f88fa017c09242b580920ff438083d7079e1a5c23e8c8b19222ffc106c0eb271906fe01892448233012423e91b9023220f200fc5c3003e11f40df8922803f06fc02f83fd0e02007c6958c88803f08340a9801f012200bc4a1420d837e017c1fe87a30e01017e0dc81c302c2014498785250a5200ec2ba820d17ce120c02f84b8841b00ec0dc81c302c201442928529012212e435190d910c21dfc3fc8075111a054c2418c92837f0ad422e820d0092) (ReplayFast.packedGroup 6 0x26be20884191bcd0c9e54d89fb064e2a5a266c4cd0a21181e30286070cf623b24c2c641074a30224c1c8c300520124087831c92ff0d1415c82ec92ef282456f8327158925d656c8327158522ce14f88b289eb13f427a8a5092e70ff433f47838d361e0a389c1310e2525c66bd8d7121a2356a4b5c52f11d61c324b3c7530c5a1cbc99249658cbe2b624b1c4e11515258618d831d05ca0d1a4afc3ff1c25093e12782671b91257646181370689256e5028aeb06662b5a4acc5510aba19fa4abceb51d623aa24aac7211b09254620883ff1ec9253e75284051d5d25361298dc484ab095413482531b8d09566f582551d85252e1fa88d09293190474349459b72100473e462f9d0a36cc2068e768b8b1d5c2e292490c5e1b4c302867a928736dc12a8e3292831a7c0a2831b05ca28ca49fc3f107e6154c00980ca927b27f4501832f14190d660a2835920b924ee1fe81c505e922d63a988b49273070431b8286926f0f74380492d82362af2494c07d2321249e2c490a0922b1d1435949118afe160c9af8e9491e3054c09640c988fa03220a3c01b028d239631186a091b71a3c4ed48c98aee4dc200fc29f003d054600d815084031d4410048b3866a44a2439c1250449216e246901482a300440a847b1929e1a6c2b64783879216d2367c1d512e51b1630e83de8d7716ac85546a1a0221aac8064699808a47922f8c483091a38922e0c11121c511a634e86990ad910a63a8852f0d7605a447543f98bc6014211ec23d0ad90f6e2a98a3087531aec3628050870712342458fc6828f00840a342618d7e1b3c028425f826e078a12dc52f118a0e02105c1dd0329063e89a812a82130ea479b400980120904860818f218a082c42f8108831f00241208261188a162412d825f031e430483485cf0b8e419482381c1070610a4380887f08d2226488183f88707090412d82610012097c0c79069215a411c0de81b7032a004c86082eb0b76095c51083f884c30904004825b04be063c8349065208e182c0de809f04c2010447080cb2286154c392923127410986120800904be4304084418f8a5e0364143818f11a6032c0098041234a367c439425f8012090402290a104b6063c14380d9070509761ef84990971042612d825d0b820f6c12f82611f2a04247b745c19af2098469b456b8f7e234212fcdef0212379a12ec25f04ba35147158dc102123802236c3810e5a0bba1edcdbb04c23a7a12dc0090482096c23685892242217c86090a120d217041ed856b1b8511a61cc846914050f6e0bf800904821624065802b10be0aec89082f92142430462282eb05ca0f6c35082611ede3e6429a8eee8b8300242368589048242846e190c110be448412d90690b8215ae90c90710e4e17c42b588d08b830024236825b20d209042c480cb0056217c15d912105f2428486082eb05ca16ec12b86a104c23dbc7cc85c11ddd1a866f38df31b9a1706690848d0b7b442c0d745bb8a5e1d4c46e870c88db096c318906887b7097c12e8d451c0238bc1ed8dd688d3097c12e81531a890c362d8830c885310a412f825d1bc90e0e0c78a7e84b70024120838304b510a66ec82611e6d0fe66d582611bd10ea62dd8f9484ff0ea4289425b8012090413f80d904b6002412080fb144a0f549a6921120661b3468843db806614d213fc3db008a036429790c1269a43142a9818f17ca45bc51883f9224603d447088c304fd0fe6297883107be01a451188d5053e1e0a1edc04501b24d342a88553031e437c5f2916f14620f6c0d9883102ea22f21edc0d9266a012212dc0090482096c1c1c58926990e0633c828d8ea21c3212dc63104ba097c06c825b1c3e289407d83d51235096e06c80090a5e0904022825b224603d49a68553031e2f94470916f118628c413fc1750091096e0048241218209041ef85b304b645bc30e84ab04fd096e9128241001201149174249844a05bc461804882a30074470414d8e5a1c9436940bb895a0d12004c14d04b605441208009008e182c5f292288013002405d83808487064c0c88048817709240a6860b0c661d4c0a88be504b60024120825f1a9e3a1407792290176090a124c14d0c1618cc3a9800904ae0e02122c4b70d41053612d81510012090483480d9051a011c1228e6104920534718424582a2011c06c825b00120904122825f1c6a053604d814c851b0a340048381a33e3982146c28d02a2097c00482451c6a39bc12d8d4f1d0a0fec2078e7d1d1e179c3df908b24f6484425d8e8b07a639bc2418033167e3a4c1d987f10fe6207c42e84690a8a16f2146c28d0012097c12d9069041e3a148408a63051f0f4c908425b9242054401f852f0482096c5e883db02a2096c5e8838084b70a3c12f8151007e0024297824100ba41a406c80f507aa48441c1809b00523a1473a811104b639f42148ae907ba42021c1c28f04be09140048e34851f24840a880091cc20924718809b007e14bc120828f07060f6e06c80f500fa4bec143802902ea1cbc2364383801223240a84381807e2a12147c151007e14bc0048e61049238c404d805d005209e472d824120d203d408883d52422096c1ff8e5884b7026c2f3856b11e20fe212cd379068d095e69383810706296a121c9a5070626620a8d043001314bc12082570486096c12c8df11d8e00240a880d9051e0a1c0c783db11a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216c064807d0bc603d4079807b0a5e233c08582f504de00fc05b895d00920f54514871f143e05d405f823502c603f43998a3c82c7087c0b1867525a215b20b1c6ef0eba14e447981628ddf09ec49d86ef16691966483916f061a19624bfc4431639032642d807d0bc603cc07a803f068a01ec0648b5692c314bc46780b7007e2354150873305da09ac8b740c983e60c2c064451b85e2146c17647838f06231244cc6e500a10c6e2f1803f010e017402d8b590635216e2f1803f010e016402e805b14d6216c5998b8906360a04135823105ee0bb4326897e90b7178c01f808700ba016c1a28b3310b62584173859111312e268238d229667178c01f8b5890b7178c01f8b328473216c24582388bcb2acc503811b14a10d7608786c3140a0ff451e849521de17942a88b89047d0d66502826106ba0a120f5c35903d52e661fc83f09173495c45c4b979826158c4f0410f95423a6a085c10f0216012259ec3f907ed178e1ec8b3c8123177c2f18091102d2e561948fde967b0f544908b3c96df1d443694aa396de2a8a1fcc5df07f1008e4e1802297131b8c3434b75898e11d24fecc3f08a2113c4d048b9956a2ae44fe88b9156124f65a4844316750cc649e83310bc30ccc9aa433186622b8a100c20106790ea62f285e107512a3620c83ff1c212266043805d00b614bc1a288991519241e4838ac886bb17941ae4b6f891a122480e4b679f0a062470d4b63a42215aa5acc73314892d366558184967b234459e8d2324221efc1394023804601425a1cb9924212cf690887bf04e61c4e502916e86d70dac3894b35861a09ec0284b298a1a0672548c23515212c8e34a88d4962f029c1394ac594162b145704a11a4221efa389cb17165228443898b22966729ac39a808711c21ccc8d442b58aba0ad2567c36f159d2ba65748ad9142a2bba574cacd15b20dbc57a4ae795b22bd41c28a50951b234c522c73514d6238247bca8d023a29123eac0410fa9112e4908d2281f34adc22592b711ee03e256ac8d7087d2b264698286958b0ccc5844ac3a40e1a22551cfcd09163f12519ca3309712a8602e80d920452a4610f856c94d7005487a4a638b66187248cc2dd05963bb201bc2dd006d242e09c891885930b24485402589d60092218c4830861293e0048b7c8e8713f43a14535807614d2477c4ef11dd143e3a4850e87cb02041f248e9a49a23a2473c52f11cd24ae246892a919714bc465429580120a52149c00905251b9e3738a628d3309ac34c4179839e41f206ec0dd02f108ee09c823a832f0b9c0cb444d889a459a51dc009115d22ee263855307ee00842aa8478911f14bc2b6454d888622ea230c54d08c1024e0f680928927002424944ed89da223a332c3730cc9235694888d492eb14bc46c492980124e1a492c2bb1d4e3a2480b859b1249193e0c981910c9d21ae90d874314f11f5687f914c8e6b004c84247178e2e104459947179e9a0fec7ab47158e2a29aa26dc335230911fe7c5848d1ecd0dee79e848d1eb101ee8ee807a83c7193451d40fda352260a03dd29f01fa136c09c807b0eb244a40af81e284bf1c5c21140fd8eb218c42e39033124220c426d807b01fa293c05e80b7055a0d1c297916b12ea182c903868904d6097c2b642ad86324a44461425f8faa1caa03dd29f00f5020e43585f680f7020c0fb80fd00f60054010810f04bd08e623f84891f85020e07e81f70106136c11c82a1119e02f405b88c306f61d6410e831a8473136c041863101fa07dc05e85c70b96084439a82ad0ada08e413747158e2a103c20a8f428e6b136c1bd863107a607ac25c437b81fa020c0fb84db060a18c41bd83470542233c1e98b7486f7136c182830901fa02dc0fb80bd01ea03cc494898281071cd40fb84db01fa0dec07d87590c620c6c02e916b04662a4404188d495272bcc56c8333140d2a468af82768e6b03f439a834691bf2b7c5828333141122d67248b5f1e791fd694888de8eaf1fd42fb47159eae3cf420d8f5289b7474c94f80d909b6460c43f44db8c624494271883101fa293c3058975144630f49d385a90e2a02fc3ab903307ae146426d8a6b243a22d2542c4051e9529fe79b8f2f08223ca2535cf5d1e8210447a94a63854e0d82527c92101f525d607e823522d5245e4ba8a0682ef131c0bb42d182c60b4473548f3922e23ca136c7bf04d9245e548838506da2b52479ca5b1eb629323a1c5030a0e2eb2250c6d90e861282471c71111e6144a45acb0714aa2b7c1c28162880f101c69e84051a89101e20f84071b1d216e80a885b1f791d5e353929f0689181e08885c286031d0461083c081fb0c0407e80850e02460a07ec00901fa002430393870c0e03648ee916b0602002431885b7116a2a6c4fd8aab15522a945a584fb03be245c6658a990d1a1d5a45ac631224a138c8ee8009244a2d2a3abc359154118d60a98d948c0f0c0400485cf0c0e00242588a9b13f62aac54a8a9f16862a92303c7570c6a238c30347b18f620142180c6a723ba0c0445a929f068d0c06892929f03e60c7c00483451696077c49480d9244a020c00c40fd86022252064c0fd003203220f1c83103c529063a9870e9477192c08a4a258a5e231250fc0a507e528662e5856c92ab2554849872107fe35f2502c0090601276e1fe926c93a73e246f5841f1ecd26c624684851ed1) (ReplayFast.packedGroup 6 0x3c7230ec8cb0aba18723b8c77125ed29e60de81b7032929d63c9828494e342e411b83f694d73e1c6b98e5b086a3dca4f4c9e908a62f0a071c0df01c514a6085852894d3490c1a2490992120cfa52ecfb7200212048074a459ece2d7c72d4a338e4a4a0a3c1c72f0f05066e5568aaf156a2adc274819a9453007497c4a1f8a06140452d4a1d8a02140c2748a8a8d5311a4354430b96da0c2a4dec7271379286e5838acf15bd194e85c928906c20d7c3298d8893ff13a42818a8893e728cc1a249ef951e13ac54449c38f561f841c849bd8e5a1ccc3d849b3866a00624caca231745112e4ca844a8bcb1794596499585ba0b847434983853e22cc396836092ef2c7c58a836f162125d65578a4906da2ac225ec015004212f406544dd8dca13722f8c5f12542380a4b7c02f19c1258e79e84811ea1258652680ad1331252616d82c11de1201e40388fc927717d43364923918a1c32319c75312ea18ca011c0230e02411a403c0c10172028e09b90e6813f027c051466f838619ba096ce5b1ece04b47c144138826120c8014023a3ba248c40380229263438c79f4925934a26641b789969247173c01149138472245a431cf671ef610147c44023804621fc23884b88047008c318460590c64ad212bc999133e2d844d240238b5a095c2e385cb07a61d6429787150e62027425c80231182128c60984c70c0a22542884023813a1d6428c87532092008a12bd2190b96171c0048a7f1536247c3a9825715560dfc1b78a951532244c90991030e61247e502863284af095c5a5490da42642e49634905921a241420d8a84921b3d0c7ae84031e991ab644086ac90c74ed44314907818202e43fa49059e82102479d48ed87fa1842474c60b158522f63a39115262d22e602290d28eaf15ec3ab83b2913b182c47443218642495a44ccb0515be0cbc55c485b926229d44cf47d58dfa3382273c4e703fd1cc638b8f43121a3cf2087ca69021d1cae5af8f288797014c1e54719932a268a377caa51322291c5558a990dd7464c0bc46db83b615b235fc5872219185630a80e505111a064b789a306662662337c6eb0ad9097e1f180cf04bd19a62d489f28cb3042c15c464f8cde150433443238b124432190c3230641017e36086b700be0ff448246459246390a316c10b056d17ce2f9915a8bcb114c22789b28bc7235c21d45b1831236e21d7c3af09ee258a2a6c4131edd043e0878b5d06f22dfa293d13b0e620d7a28dc2cb1dd512fe2418e7e8897247c72d429b913a1c6414d436b93d20dbc4de429b85363f1c20c8dfc86bb18b483f89c286b33a347344327888a114c4e5431d8a72226428b430b8c8a29e2168c6db0a990ac6227844516710a6673b840d1d0907ae4a48e3c82eb11dc11c41639cfe120474340d597160352088c189031a37f2087ca6914e103d630a902c81e7061421e407d8376310a02dc43d225500661ee805b0bc614bc03e810f02c6233c05b8019096203cc07a803f022207ac29381750bc6058c05f807b0562495c50d89770646113c50189ff188227ba0f5c6bf13060cf2088c5e30a5e058c46780f301ea04440ba84be8223178c0b186cb022205d61358e9a8223178c2978163119e03cc07a811082c7281451e414d8dca1362088c10b05e9016e49080190bc600fc043805b021e04440b3814d03d62d541918b40829b0064088852f0bc600fc52288ed0c26183c33d4111803212ac1ec810f0222178c01f808723c21afc2f1803f010e016c19e831d08ee1b2c490864f047206b2088c019089612ac1ec85e3007e021c08791e11242178c088826b0fa904462f186cb0d460bd43278477124a06b2087c0190bc600fc02e8087096203cc07a807b03e601b408780bf119e044408583d909560f540b18527154243bc908826b04f61efc2a8855d0b620bb40a684950d0e1c1c38a86cd05a222e20a6c2ed029a1b4c15f875115662a0411c41638bc600fc02e808701ea03cc0f988cf021602fc3658163067a2a8413582f482c7044419b830b1452144c11c85e4821f178c01f805d010e03cc07a807b0032002450288bd17ca044408583d9021e149c193851b06ba3cfc8158b20821f178c01f805d010e03d4079810b022228145f286cb06b21cac19e912305e900661ec829900fa178c00c816306860cc42978175119e0ac4109810e8563178c05f80f301ea01ec085902b15762b8452b837d25b505d614c807b0012006419885e301e603d40b18343218a2d5c5028aa121de22f45f285510ab61574085823f02ea4394340902b057e2c3a14cc01902c60d0c19881eb8bc600fc043805d00b22e24535892116aa0a0411882b120562b1c570829915a1058e00c816303d601f42f1852f119e03cc07a80b7007e230c0248175017e01ec1a383312056287453f41eb803207aa18dc81d097107ae1a3831a82c700640b185e3063603cc07a807d00f628141ea8009007e01b41988b570a5e45bc45e8be5043e09240f5813d009205d4815836a82c700641a340c9940a0a1200cc85b00fa032400c8162897f042c17641638bc603cc07a803f0a5e043c04d80290216146c13582ec8033032442d807d0bc6258442d807d0bc600fc079852f0032281452e40c981920d1207ec03b228d032642d85e3019202dc07980f500fa00fc297895d119e044408580fd097e081c135865881fb)) (q (ReplayFast.packedGroup 6 0x11cc3518b1d04be11244198d9a889300c410187ab10e24d8458f8fde84bf3a1c4b78d4c83d702fc07c844b015214bc120817f092212ac46084a3251211e417a8101157a097c2248e831cee3a146a681eb1ce638f42dc83a50bb249a40f787a0889311246cb8d8b1ac2366c6cc85b900722612224c031089246fa12fc0f9136a2cec5a38b49142e074412f44498f861d843a288eb201e3f6c78c84490d2e41e43e748eb806216e49348fdf1fba3f444c28f048d6f2f145394561a10e2ebc2a9908b0ade416c9a38bc50862259c2b090550a5e030405c81370e2202fc8bf80f9089605240bf82430f2604040d69371165915861e7843a8863474c2b080c10862161405c852f0d8e205c83d85d1221a1b6c1ee8bb313862c440cc45a58e4e2faa218c5a50ac2474c05f8079210e205c84582b502922f141eb917f095a0f4c239843b01f21dd40bf81ad171a10c42428fba8b4b15845e291d30b4a09bc2c4845f05062f0453f45a58ac2421c05f91d322fe09ac0c28079087a03e42258b5507a60bdc17a831b068915862b0858904ed158613b83dd00fa29e48e986b703ba439c2d1910724421b442e8910d056a16942b0890b040a0cfa35bd1d30d6e2ec42d3825b0ba11ade8e9852f21a6005435b8b290b4e1744462828c8d6f474c5b486b7033a1c1c384852f00a2076c9c888ea96532ca403cc7510a5e01e43864b2980fa2ca48e9917f0ba20ad42d2847926d52ec603e8b2923a645fc5df9289176217442d2936a977f474c5df910d178316a412d4bbf833a01f48e98bb905e22efc53485d0977f1b441784bb98e121c1c33c8bb583b617425d8c52f00f20e0236dc7090e0e0ff436d4baf818244ca5d6d34704ed2eae90c8eb6962b422c1394a2985ba2c524e1c1bd02da1582273c57d09cd1cde8a7828501421cda42bc399138520de6b38d5b0dfa35a2303c5550aa228a497944c98992181a1f1c3e30899116e0a48018831f1904082818e83571a3436b845b247620ac416883710ae06ac88e4ba58d4e006407d40ff8d4e006407f422f8bb608ba204cfb91f4e10247da45dd88362ee2184c051061217725d1c03124f92e6e16790a6951b48b45464a478012291a52fc1bd14bd17ce2f98cf2947b0b0c9bd8a3c971b3ecc5c5d003080a3f9253bc4ef175229da58acb151ca9127624e85c0971306247004b87874601549434b7f9a66279c6b34b6d8d8e2da615a926c94c709ec5314b67a6da399a587cb7716121d2c5824407880e2c3a158c2b112212d8698c81148cc3198432f8abe96bb06144ca4b599e7a120c7a8481d903a4172488d0071b2a3f649c68e8090232444408419b83362aca593c1f300d200a24decfdd1b323a149c6900c814b02941fa42158aa208524bfc9bd094512f613584bc928702cc4a18fcd0af23f2a4a1c5710ae63f3a127c767049d24f63908536844308842b6476b8afe1daa316c5a3033205b4316833505710ac6158893c8497176c125424f8dce15b2126c24d1286093c1264341868225fc59346cf8a3638f41638e5a81ef233c07b41d783ae1b3a4dbc68f136d2d5e4d085ef1349297e0e0811501c526be2d783cc84ab095452f454d935e15324a6c94d1c0115362a68df09673387c0c48f8881173b540458e009647359c20d8d648a6f361429b8d7c961f36146be840d1a712b26063819311351b3e0ec86ce951b2a6c555890f15491aee35d828691b72a6c54b8a471556236c554445d88ba07fa53dc4b70d0527be15088e893ab49dc08a496b92b249dc26e43af92d60eba136d09504d9272e4e589d5088e2e124e5c44308a2272a425d21101f11b2617b864516a910d653d82f685130a2442586c883f70e9c0fd42c59fb236547408435200d092e12582c493734784587496b89fa26e2486c7bf121923e620a8a8c91eb0cdc59148b78a5e2b22164c253059109260f9824890270e8c47a45fd83ee204a040c08111f114c616788b6858b0b1429843e78ea225aa1d7c3e7075e27ba2fdc5fb0bfa213a32bc1130cae2ce21d6c3ad16cd2d2e05880c7239a0ae2079c0f30c290bfe01782ff091a42bc0d749ad9696113c22889ac969726ac2298b2696731e4c469828492c722d44b18f58914f481c10e87330fe9191632282d705a6229a322c64505ba0b847294b3580fe00a2435ca1f10d529fe8868a7e8c3b18741ef4ab78cbe4e0a395c72b1c8525264a48b6893d7381c7138db5086a35024dcc507156d26064dc898113820db44c741819a7e06046c9452797ca0a1421780c284471b9c29382230ad927464e88453088e2e6a4e8c9eb088a27424e6c9cd08a6111c5c649cd93be11144e643ad831a0eb2599c0d516a92cb673f84851d0d2c864bc8b0a963f10d48074b1d9b2639fc7eb84352001298e531833e93db0054979855d25f127a64f4844f08a227b258ac2e31ee12c460db8286961f14bc960814295b7057c00c4085810a0062567c75522c1275e077934a864f0c9c4eb8447170d2ade2788bc094ff41ec141451b85ba146a09fc8cb027e1e4c140474794fe3e2c1678eea8d5f1d1c3574aad94b202b44d14aa1a0be2232114c34b04512a66258834687cb0f948de4a8fa29e06145d14a8b88ee0bd2544d307041614624ffc0b9018200a2185cb6d13fe0c2a542c69315b52a061b48a4a94c711a4484461d94c6187253fc2c705c2) (ReplayFast.packedGroup 6 0x41b473843c38afa209440f87af10ee17d4101424b8afa092a1a0c34100f6110a1c7c7a50f561d8443883c30a8a2282193c60f04cb0c9c20283ff1f6e0e3c19383ff24f2011c80783d920b60f3c1328d971fb60154018857d03d217641d28c5b1eaa241c3d287b90ec21ea476b8095045e1d7c1a48101020a221478c8491057241e41828eb28f53241c3d488690f561f8417182651b2e3f6c02a857d1f0e1bf49d5890902fe0e441488a4e9213026c83b426584ca3e1a483c009107d23c60618a43018d17d62fa8e7091db0414320931e871f0c9c1ff8405071e3eda475c327080a0ffc7db48338b1a0ba498e45c38a1a4a222e0c2e1020a190460a438f864e0ffc9a38e82864f3fa4541860f064e49e47fd85790b8205fc7bf82e10dfa4d1c82d8e7b0072099441982031fe21eac3f0838f06920f3c2e188730c6227a2439c1a523b11d9e0c9849d0485170e03d80bf14de25dc2228b2a8b832a0c30784151fea49e47fd8579064e011c1ec83cf268e416c28c85171b1a3f5473d84a50a7612ec02a85bf1fe2170404b90768b7f0b8c2bc863f090a115c412881f0f5e21dc49d883e864f2a0c19385c30b7e01ec40e81e70d99170e93c8bc4864f0ffc5419279178a011c539832703d645fc4394327a4f23fec02392c101864ef407c8bbd0eaa170c19384851fe1183e307841912bd183e3078e1c8e1707d446945dd88221772337c7550e1501de27b8076863b0c7428c405f8b0a017a32bc6c711d9104e20f84128c1314bc33741f783ee195a21dc76714e1102e0fa8a9081bf18243ad843b087e269c06f840b167a126c952470b8dc21c2a0eac0a905f901de0ea8076813f08fc49c809e91c7104420783fb1fed237e0f3881c85b30b645728abf06fa296a460c1a5144d22be0048a9e910b040408390e320010f4624283d090e703149de80f890bf0f5c318445d807a15dc004845c909700fc94d482f8aee00c402991f1268a1e9c22990fa904f015494092688c1f10347f44061a3c201840328242862f192c24e41678c1e059a111c76704460c5a40ec0d901fd110e40e89ab088626a240ec44708a22c6a3e7c04505ed1ef62428fde8f433f042428fce8ea31a9c1a3473b91be113c56247378afe19b2393d32d0c891c5e112855d0cb111a697884688a9b15344e946d38dfa046235ec3d316c51a7e8e890e88c5319e403c846c8c2b19e4306c75111c5181624686bc8bd30024452458385ae23c2224c82702a61122268c58910be305c8904449a0e600021e8c02f05c613421e4d2f5256a4bf4934882f25450f1600480ef11490e2651d90530f490a4e79383c51c821124792800905263c3478e803926190a4e1c482931e3a03bc1e88d6887130e247804293878a39042248f2500120f2478088af0f521f0414986291e390f261e483d91ad10f261e28e4108923c940048d1b079111261ee8d6908920f1472080090b060f4c78e8f0d01de37722b4c5770c0915862bb80551745149634a8b6e88930f5c78043c588920f12251c399133112060f88207040a08cc2b48a908893112417843c5878a43247804471898e0612224cf1d1e4e1044780844907ae3c92224cadb1ad200bc7938571078a3c0478e862707930f3c78643c59e4e0e262088f1c8637002460d42d985b20e241c28ab085b329241bf8a4c85a31d4c69142bf8e4e24220ebc6d906f22daa08ccc5506961ef43f0838e81e72cf401085c2803b07ac08c81d7110a03cc08c801d03d61c54398850d0e0e422c84f91df0c1a12520ebc11903ae07ac2d6428987fa47520ebc0b903d604647a187170e2a1434513416b8c62212a079cdcb051245fc21885a516de12e40b58753210e046400e81eb03ae03ca15ec94905c22dca079c3df05a2128c0cf80f30bca0dec59840f3857e0af487f80f301f10b4629781bb036a23040ca41d7878a12640eb4289a2fe10c42d28b6f097205ac3a99087023200740f5905d103a4a241e283d5189a075e07c8f511e7a3d642408933166105ae5e2870d210e1c4408c81eb0e622e0c39b4119803a046419041678dbe467208cc01d066210c429787510d2a1b4c33b81190e0e231410f8695120e0b640b3411988621d4434a86d30ce219dc29788d300a10076224801d05e21c1c384843108da07ac8bf84b920ba05ac511811907bd05ae8bf8449086211b425c801d05e21c1c38482ed040a081c29788e700a21ec424d823505110076224850d086211b40f5917f02d607e496882f70cea1c2438384b90ac2007429788e70f6208d413a85e90c2a427a00ec873003a482c15c416b889214349448431057607ac0bf816b03ae0ba459f8e451c9614948a441d7886207ac5e28a731e7e16b405f81ac82d711242869289086211b40f5852f22fe21fc46f8a93053e0a8434f8207040a0ba42d2901709720c6c23883c9028a4d7459389231b9602e439d81d710361aac57f8ad315d605ac168469f85ee1c24383856189721a7c47380508a4b39142418e4a8893067405c80c1239610c423681eb0a4a007446a84488a4b06740608723086211b40f58715158621fa224c87f0e29038e071917483d707ac5d6858b175d07ae9a381eb04ed097e29281dd097107ae38884df268e16948438bc5076210c4120917f0de205fc05f8baf20b615bc2a9908b0ac2259c1e783d9087603e422581eb0972))) (q (q (ReplayFast.packedGroup 6 0x35c43b589710c0a0fac0c187f10ff61fdc3f981c90dee1f0c3c788710d2e04bc2db90388007003c56d82bb0006023c32085790dfa060c06d93471a72062413480350232122c6a98d8308e2101a06dc2bb011e003c32086fd0306000c56d810302fe06349a380db1b05060e01d848d035d036e0688d530c1e17046be84c701b5040e04786fd0006003c56d82bb0a6a4d1c08181831aa6183c0d8c34b0fbd060e02282e504d61a6405980d1125e0d8c0c9903101b21cbc2644103801e2b6c1728d8309160b246a987ab0a6d023e56d82eb268e023a068c04504d648ba047cd870822366a001cadb05ca0bac215810301a236740018d47083e4d1c6c3400395b60bac5f88bf3001e041417282bb063e06c414e87cd104a49840018d5921461eac2c78d91080a361a001c105053a1f1c3dd87cb0f1a094c2ed8003045e04a40958183011e07242b341b1801e2b6c1758349069602cc6ac40d185d62b6c081800f057615e437e803501a1040e9a38d8081a31bf42bc82eb15b60b94215800f05760b24336887710fa1f0c3fc8b9b0c0a0d2406893471a71034656d80b3268e354a01ac0350312063a059c3db2145003e56d82e505d60aec059800f01a220dc1eb82931aba00ec2468b7f227206bc49386a30a9610ac1208757080a0d5430b81ed1abd034605983d70362034408182e51de60bac149800f1dce02cc2c485f9214a3ae42ed8009045a4eac3128ef6845b219481f82191d2e1b4488641b185ca003c06885f901a20b9415d82eb05263b9c007807b0c2e1c1477c8603016616ec37e8103214a3ae42ed93ab10da1dfc7798055005e3bdc07783ff00e2276477a811d082a02744c78efb118206c4288421980aa168410c40d185ca0bac149800f01660aec18f80d1045a0f4c6358c6d091a00bc2bc83b30fe21d842db8ee900aa0ef493386010a8a167c84192dd035d08b617282eb05261234017800f0af20ecc3f8881f01a2119c3b080b305761bf489c81af0d46152c2a2810324ce3c1c20f8dd1124e09043ab84050836185c7818f0903db205c93d410387a602ca068c49105ca0bac149848d005e003c2bc83b30fee21c406881030dfa31f40c6841105760b941758293091a06bc31c800f1e2e3c5495284051e1d0346017800f016616dc17282eb05260aec18f80d102070b94324800e81a315e424680fd0206049c1d987fb0f1e41643f186fd227206bc346923b0a9618f441588290fb2220448a86b30eae1d2412983570719003e05985b705ca0bac1498adb05760c7c7778d6718fe320401783d707a61b4477f8f0b0afe12341d980550fe21d8406883030922003c02289230721034624685450b3e167484181af0e7a1bd442a400f85ca0c7c15d82eb052602cc2db8eef15b6359c01783d71dfe0f4c7858055215a09040688f21091a15fc1d987fb0fe21d843dc83a10da216241c8817f1246429475d81ed0c76003c08081071e3e2dd4116463b811202540618f1300f64a5c2e84391891a00bc2bf83b30ff61e3c82c80fd024e3c7c080814908ea12e40d28a5081a312342bf83b30ff61f8c3f887610dfe06340689139035e049c1c885450c761d2475e8302845b08b478947058c061bf4242863f18ca020c6e785db0d323ae2301c25304d23ae434c8dce86ab2c8c6ae40b385ca02cc1aa8603268e3bec20a8ef68c93104477546038836104478b43559e363c849a3840f1dfd02ce17280b306aa4d1c77f435581660b94175829315b64d1c77e87651dcd06c626383ff1de902ce17282eb05261234059803b07622b6c15d83df0c0a1fc43fd87f7103e1e3c43881b106aa12640aa805b0c063c8c6b38aa11d31180e149848d076223ac30184111ac1180e1d884111542253a1aacf1f08223c520d8c1071ce210e4835905882ab2dd40108818825f123432087370de6496439e87c30d2e1a3c1f5812f0a6a07245cd816511420e842ca8d77036205541aa879112164a2a2cac53507d607243e18b9b02ca1a5c320810503de00ec1d081b106aa176c427804f0f3e16543b9404f809e023c3af41b18d1e0e5c097810503de00ec1d087db0fba1f6444181b110de462406985950c321754301437782ca1c148c58377112e192402781b08ecb3bdc6ae80ef0ec91f7e3ef8b9a92931f0c5cd48a1891a228249dc93b031a0624714493b9be2062c7c849239dde06246eb490b8b2a493a484c64122a522264d88f8e8f3f1e7c44491888da715e42bf8f6e89a73e8c76486d31be90b566fc81891ecd05b60b684d312a60b52483c189006a0414320834b20c604aa45dc5c11f5d22862bf81050c824b92043c085010d1dae6bd8d710a6a356a0d7c76b035d121e2b986ff090e1ea21edc26b07b5221603d85bb137e26ec32f89c0907f06743888189131d1f8631193aa80171ee43e18641001503fe2638a2681b7427c04e80450186144c06d81e701fd020e2bc80830cd91eae13585e7169a28c23d4c66d226e2232307cd7104a6354a2facd671b4e14d46c245bf807200bc6a6424d835a2adc590404380864d1c6db4043864e387420a8e270086388c125c8bb2266004c00a8b9680870c9c1268e2d2082010c6a1858b0afa0f3c704805518b6378c3658def181637541258a111b91093601c8e1d082a389c2be81f9064e0b8c2df848509760614126883f0f5a1eac3c6887120b2) (ReplayFast.packedGroup 6 0x190401781050f0e21dc09592e30cda05fc5cd838b01a21f1c76a87bb045100d6007808f0c82013c001802f020a07bc17582bb268e250c01a8093031203f47e5808b120e04ac76a87870ec202347d183a300aa166497e91bb109e109c1f487bf1f5d02360278189000600bc15d800f020a04ac3c48779011e242417c8a231f723aa4075805300e5022e01a82bb001e000c027808f268e0bac4a180fd07061e840458fa302222342045c2bb1286024c07e83830f42022c2428fcb199e33340c4802f020a07bc1d18055104e1db43b187690f961ffc3c5869717364bf40918fb90d2604cc1a6842d029e1e72045c08b011a11c47d740fd81260624082848d01f9024e320802f020a38ac700848d090e03f41d98183030e1fc437c918b129100d6027808f0dfa0bac9a38943001e0aec0498155031209a401a8119081a24ac7df8aa31da611c47d641558dfa19040c18dfe8127013c04786fd05d64d1c4a1800f0c82000c15d809302aa060c6e2894d0696176c00587df10ca4eac31082d482ab1bf40178105031209a46328035023224ac2458ecf1da205542068eca82ab19040f784c70222134c0aa849116ea11cc010856307ed05562cc83a3104e49a404487ff0e720fda088c49902a9024e049804f031209a40018adb0c4603a4318812914ae313455340db90ca4eaa049c04f011e0bac9a38943001e190400181ef05760c7c049848b091a17c46fe84711bee0e942ec80db10a621a400487e081b716642cd8df51b7a016e24c805a81271bf4320802f020a07bc0c788ed0cda1ea4088814b10ee21e46028c030f8621a434b8b9b069e0dd40498dfb08e237dc1d285d92756213c30f85fb0b2e166c9804093903e19040f783a70872498425d81851bee17649d5884f0c3e17ec2cd871c811f0bac06d82eb012640440478ffd268e0fec7e7408f85d6024c808804f001e0b943d58edf069605dc80f840f1f9e0f5c860843b011d05de17580932022000c077804f001e0b943d58edf069602745158361011e0f4c368899701bf01ec40b938514260fd2047c2eb0126404400180ef266e023a049cadb05ca037c2c486d1012601ec35385d1221a2a74534409385d6003c0f78105000600bc04980df07a605dc1eb8589009e0b940f885bb0b8e206c851824f124905de1eb8009134226445ab8625040a206c2188fdf018602245c340dfa68e024c17580df0392188c094c6311341037e17580df025201ec3538713017e05dc0e4cfcd0822403a0bbc62314ae04be505811d15e104a617287ab0d3209ac132810380f60c6a06fc2eb01b74d1c40d409380060bac07780e91c42024c1e98045215a039c9a3800301de003c08282eb05763eec3ba84051fda0274061817f086203f4244848320164014263927b07e6144406f80908127000c07782eb201e000c175934701ce1a64077804f001e0b9476d862301ce1a6402280ef06963eec31884051fda0274062843b15a1023e4cb807b15a1013e047804f05d63e647b884111f15023e175804f1f320f3c047857107ae3e5a047c2eb009e3de400182eb009e00bc1eb8f970c4e3e2a027d347009e02a42a6404f8006023c027809307ae3e52049c02f0ae60f3c7c486271eed013e0478cad195e003c3208003005e041415d8f6f0da60e84246804f1f2a1ea4446853507d6420c39e87f1029e052c3e18b9b0a0e0dda027c08f1ede37c46578003001e0aec2db90a51d8e12341d08641005e04140f7853507d6181484181af029e1fc439e87c3009e1a5c5cd81650f3d023e04780db0126040c9a3800f07d63d9a081c5570006003c15d811d07ae04bc7b340938c4a000c07782bb001e000c06d808f0aae024c08e812f07ae023c2c4817681270aec007800301b6023c20a810307a64d1c0bf85790c8200bc08281ef07d632746f381c91ec6011449385db074601541ff824100e23d943bb877d0ef602743e18093109e1e2c43480c30d2e2e6c348859d025217dc03d86a7103a0d442af853b11ed040e20883d71ed5023e9a38579001e190417581ed091612342428987011e3da42ed8f6d1bce000c00781ef1ece040c4a841ed81b605fc0078003057607b46f38f6d008a3d9c3108951013a030c03d8af083db155c09741c99bce0344760412f8af2190401781af0c0a420c37b86f30fe216543f94103813a131c40c83f31ec6109c02a85991025036e0e480db0bb6040c2bc800f0c82000c017810503de2b6c15d88b103da33840c7848b268e3db40978f6a83db2b6c0078003005e036c2ed81c91162040c2bc8641020a07bc37d83cf1eda3d9c7b5862103da1214097cf69093205547b2805b025e3a720f6c003005e003c08282bb22a604ac17c87891446217458c8e9c83930f5c2c4810302ef000c17282eb03e2379c02286d107a63d9c07786251ec6124c1ff8e9d1eca443431b809d00f616ec06188c1082a3dac030851102ee00a2097c3a5012a42f2081c535001d036e0078535000600bc00781050576023c09587870f862e6c1a493471bce02cc760408f85d6122c2429347130e379c7608f6921461a64068855501b21d9a001c00f15b60bac0018da71af2023c6ab834b17361f2c3fc8605268e3612047cadb000635e417282eb011e4d1c2fa408f82fe06240688d4480074d1c1758adb000635ec2bc800f0c822f5417282bb063e)) (q (ReplayFast.packedGroup 6 0x244a0b6c0030d2a23d40aac21d0fe9053e2588518826704ac0018628825707c4103826b0006081405b86a710fe230c3ca812591a645ba091c26b040a081c00181f1053e088a08ccf5320160b1435590068207182c0e185cb0b8e08f430440ff8cea19f42b640fd83ba222a079c6790ce219dc205833c81bf12cc00c40db94ce114c4c040d7895a11da069c00321910256325847a8127000c30382108123218c16e8b66811f17747f58403201101ce03982f4811b179c1fa408b89e2035a044c23106be06f434f408394864d6413b407380060bc2038c3271f95016e34786ae809f24ec52340358e0e1c24092402f89324ac2007c0091d0e40446cd900f1fbe188c2b4400d83163682005ca7b068d000e01a83d7011e000c007804f00e600bc1bc8b9b0f8a1ecc006800b006a162402d807b07a61b448868fa304323aa2017c00d001600d40178083011500be0018055077200340058035005e01c40a483d71f7203bc3688089242a3aa2044c073006a1624047804f000600bc007810505d60aec886807b243202243e5878d0256197c4c689c7068a0dbc9a0888481130034005808f009e003c5cd834b01262d8c76a4071811e013c001802f001e041415d81230f0e1e243e18779173601c41a5800b006a000c07480ef1db2429470f407381060224006800b00e6002401a808f009e003c5c4805b214a249c76a80b70b823ebc048914f07e90226006800b00e600d4047804f0006003c56d82bb0112429470080e901f62c844be84311a4501ce006800b006a023c0278003001e0bac15d807b00b602248528e0101d220fc2dd89d9131e1e8403988d081170f4c7d140899daa0d2c3ef824104a2249c4a6405b82fe2e2402290a5124e030c76a8241013a22ea006c08f009e000c017800f057612342bf92e68017003c0478641009e0aec37e80830306003c027808f001a21dc3e18b9b069a1a5c1cb887d0f1a1d8415d80350b12016c30b800b000600bc08281ef01120f4c36885d1221a164c04586251bf20b547568f9d1d4a103409183bf07460bec0a780d31029022e85286251d99022600688770576003c027808f006a162402d86170016000c2bc802f012a19040f785fb074e0f4c045400d8576003c027808f006a162402d86170016000c2bc86fd005e02542db8641020a07bc18f8c7d0cda199c24686a30e8a4d1c2e88817221a164c2d3808b115a022400685d50c3617fc75688131f3902262bc834f0bae14c2006c08b0af219040f7808d0a921f242a785d9001a01540f7808d0a921f2c3fe876d077e499c04484270d1a0fd465c8854811b0e5c87c408b87460e94006c08b1d91002e37e85790c82094c1a585db1736002c3e388770f76199c11786a3001a17442c9853080b7023c027800f0576016c12985db0016036a02dc2bb001e023c02786fd0c82020c0c1805a81070f5c01a405b8106016a045cfa11f3611c47cf4083806a429435e405b8576003c001802f009e023c04a82eb1da2016c6e28c65081a3b3c76584c700e6144c28b8539178a16940794073898e00d436882eb00fa29e40b6852b00920d1429d825f0a22250421885bb09a1016e15d800f000600bc027808f012a3b4437e80350c8204140f789270482016c2428ecf07a61b4403980b91d9a0ffc07f8eca80e73b2402a83a3005e3b340778073124e090402287770ef61d7c43480892756030c06f904480b715e4336808310ee174c822881f020500d6007808f0c82013c001802f057600d402d85790dfa4d1c04a808b030603f4046818f0cda05fc43b80d10f86207c7688b9b06ea188c04185d3208a040e845809d182612ec22b8ece81fb1bf42bc864104a60d2c2ed8b9b00161f1c43288770f7617dc333822f0b720034298408d811a04740bf808f009e016c37e808b006a011417586230166030c04c80970a56282c35b8a0e816701ec3538a0a811b023404793470576000c0078641009e016c37e808b030600bc04a82eb01663b4407e862314ae1adc52d40fd811a4d1c04782bb0006003c320804f00b61bf40458183006a03f405f8623025203bc76640fd811a4d1c04784850576003c320804f00b61bf404581831d9e00d402280fd0382040c56440fd806a01143b38555019502ce37e82530361023602d803505ca034434c80b304d601ec90685f28117023404540958dfa15e4245818d031d0236027808f00b61bf400786410576060a045d347009e023c02d8035001e0aec0458b9b0f8e1eec37e80090fbe05fc0688ed30bb608aa045d347006a013c0078349069602cc769405ba68e023c007805b01162e6c3e587f90c09022e007808f0c82013c15d818306f214d202dc2eb128600d4007808f0c8207bc7e5809317361f2c3e4808b07061e84046805b013a04446098fa30ba616641d1854e80b7000c017800f020a07bc7d783a50eda014c02a8ea900b63e8a046c2eb0f42023c1c1800f01262e6c3e587fd0006003404480fd023206440468fa30b324bf429885d307d249ec7d7408d85ca044424c8faf104602541b1808c823303443298a4a81fb01140bf811d01a2030c32986a71401022e047800f006a024c5cd87c310ee1f1c3e087cb0f1a0bac4a180450c82013c001802f020a0aec045812b0cda02240bf83850186039c58982948127013c0078349069602360598ed48117) (ReplayFast.packedGroup 6 0x9bc33e86750a5e032c07e82350441032e33e86790cea062a054d14f117d027e13c8248807b032c01e809f003a0cf41a3828d08621b8c36e8711178a1adc0c3852f22fe034405c80c10322064c461804901ca03e40548283166e1d1c5aa40a98d3202a2068c1eb01a1027e0f58711178a027c068ca7904e62e0c3db856a813f027c5e2871108621adc01e818722fe03040c8852b01a2084c07180e5050603e4049874681c700f40c384310d6e2d52068c18708621adc01e917f01532d544fe844a813f421c2d28bc50e22077488384310d6e00f40c3852f22fe2dbc403809f244209dc02088e0813f14bc403806d09be02a40c883d5118e033404f8a8f01f1027e5aa938312662ddc197889905fa266201ec52f007a027c065801d03ba0bdc40391072442081459a40cb81a21adc06540d18b76032e0c38d22813f2eac01e8003030e09dc691403d830e032c01e80d100e61c440c980e30ea6061c5e285a509821adc0e281b90862027c5a540e380e61c442e1819303220344001803d030e45fc5e285a51a4607ac218826f10224b440718127051a1b8c0868658824f00f406880730e2206440c9818722fe000c691826f03d610c496880e3102202e42d28bc50b8614bc4ae8243021b09e44fe82410a5e08d42b685930b6a06b41ea8ea706b236042df83ca81c71574154825b03620d12068c18705ee2f1434c828505ee4d1c03987110b8614340c38699178a00f48bf81c1012e2b2421886b708da0a0c513899501f206b49c18a5d06f6239495d403d807a034403982a10f2503460c380cb818218cc691403d81c61f3c29780d101c6049c8bf810d007a051417b80730972032c2c4831105dd049e00e80c1021b04e407e40e380e60c1c01e40d1828200f61218710804f38743118e1e800b009c1e980050f2d009e0028797004e0f3c4564027821a00f442c88a9004e1ed424c8477110e0b2c51f848911260444093403d81c60434002803d115203443cb80270f6a192c24c92a5024f1f4c202880a81a3043445480d110ea155c449857502a60b4c244818d024d0436455800507aa1e5a068c03d0cd60432013c48327762232002c027000a043445687b501a2154c40584050fa6106c93d889281a300143da8027115a034408681e71126202c202824f02861f4a0f3c41b1015050e01e864b021a131c952927b10e6144424d870907f1034601e80050f6a192c01388ad077204341ef86c724ee202c20287d30836027444984c701a24a92002c027115a120c00287f10ec2050a002c51f0a42079c2328463000a15041d941e790421ffc0a1c3bb04520f74454410d845a20e2071c8ad004f00f492f88ab0b16009c9a383d7079e216445487970aee0eec02a880518b61ebc43a883d0d96302c36740d189361c2459e403d8f3600f4068848d115903463cd822d1072409c9a3858710b222a429183d9079e22ac3cb8547278100f6405879b007a22b406887b519c6207c43b863f268e216444f855681a308bc1168839007a22b402385230a3e148428e824b226615640688b85174e2e7c23780e281a300f4456822f045a20e4291852101a212945c040d1a0b612940e490e30406132c08681e714c100f6117879b101608b441c80d110b200f43da823d028610143e9927b0ac64b044f0423d880a1f4c089c4c7213e044438f403d807a338c1e182df0aad0346117822d1072202c3cd8113115600cc0688b250f6903460a18045080a03443e9809d24f6030c2ef916e828705fc2ab86fd1256221c5178250822708b441c81f1045e1e6c405823d0f6a093c0bf8193032206fc2ab86fd1256221c089814304a310143e9424f880a1f4c11fc085137108f6671881f10ee31f42ab422f9016224c117841b115908be449880b0f3608b441c85230a42011c9a3913310b2161c17188a907b20f3c4558797278201541c7422d9016107c45683d707b24d1c45488ab10b20f3c11584970f2d08ae1338c4e845322ac2918521276d088e00481fe8433188c22e420388e6438c28592c083eb161436385d083df35bc6b684191a6907b602a83c482db05b434141c9926a11ca0e1c327201906ee8068e830afa00e48288202836314bc3c98233026e01220c7c0d9035902062618983010222ca0c5c40b068903664578ad901b2237c57740d98a5a0364353801916f6062c5288a0703a601ec578874d089e13f49d68843109a21ec3f6839f1526245c1968ab30c2a2bd42f788ef03ae2bb43768acc831729441be8ae706da2acc1f28acc830f021491241778e7e48e20b6cb690ea6276a006c00d1a89053e0dd81570ca104ce7c28f7d07fe3e42062c4b7026603141358683086a162c0a781e50a3221ac11888f31f223dac2088f84829f03141358683086a15541768133029e005401f9375188d053e3539222826703141358a7b05da193425b861104d60bb415d81f50182026c05183d900da04dc0ee86a7029202a411884b3095a01fc1ea84770c6200a407e92111742033407c84df025a2c3c50d82fd1249031653d84b701360314966823e818b1a9c34c809b018e2474176835b03ba47cc062803f26ea2564112870102c20c5c2598af7260904ae14b865b00e5049605f812b024a04cc0a74125825602dc1358205040e07c40b681770dce04920bbc6a703e205dc0398673024905de1749275268e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ed2101cb0315c24da440142018b161a12076c73d01da1c0a0f1ca11048d06ee21a8682835b4b6c16b82c11c710686303910c83071dc4446416d815a291a0a2c2a300e504f6170818281ef08742404065837a1e4c0f1820280bf01949cf830f027a05140d080f7035a017c0b686370b52174435f82b50b1224c41798ab2835b01942d48225028a477425c40f78b9e017c03285a9044a0c3c03981f3036a0704032816907ba16a4112813d01ee05b45aa405f87ae01949cf805f0b0a1b1c305910c80bf06b40dd830f0c6e0bb402f41bb8b0a1b0409e81690382443447491590026011411a828f129506b618980510b5207cc2c288c50cad06862d48a3682db16a40328225061e0aec31b82bd00be182c5b6405f8b5207cc02f816c8337027c142416ba13a07840d2909f032900e601d80391a95051e13b816880eb00e49598074823300fc2fe40438832010a085c04707b203ea079c4d714661352035c7250a79011e1ec800f80d60f5c318800f268e011c82086c880d74d1c353807b001e011c82083d700d6007417b80f320560f1a079c3310a4a0c82035c169041e01ec1e7891b017e090400783d7008e410410783cf048a146408c400f801e083c00780f300d6042c28c406b801e011c03590410d4e1b840a38bc50401051e023800f00d61b8482080d30d4e0b0c1308a3d068903ce02390410e2203cc0239041001e034c1eb83cf00f6039c43592110d9a2d3c48840f38216003a035c00f079e0f5c023904101a601ac0798147103a077c38f816b0e220eba0b5c2bb00f6039c3668910828f144c00e851081e7237c007406b801e1a9c54c80472082003c06983d7079e01ac00e8513061603ca035c00f00d6042e05f816880d70f3c007871f008e410403d83d702161b34069851500d5042e0c383ae81e71c7c03d86cd00d72d3c1254029864e406a007c0d3063e011c82083d7079e03cc116817f003a409c2b78555001e052425b84ad0966077444d824104de01ac1218029020218c44fe85bf089606ec08588c90491042e22c847700e62af45598ab9156a19840d0406b83ba14bc0cc842f02e605bc0b8862d00d609ec90380d500e6066a007c0f3008e41041eb83cf021612ac258800e8053228c014400f8d46034c1168047028e226c1208631003a05ac535844b035a2c845aa800f0dfa2a2c2429002828f034c116801d032605a4120816b0d460914162410b87ae18c4069822d003a03cc297831f008e41041e78345068e096403982a1053e00a40db81e100d627f44ff8009151900a6297847d0052038403540f381a608b400e80472082409c2a8855521be2ecc07981c1036a12740ac852f02162a64982872f050d042e0e081b5093a0564085807317b20a7c28884a50962051c4ae424fa44e2f1a125c0e700f61c7c158424988963a1c7428e5b0faa39fa085c2f700e6042c18382b8848b2d94583850115dd08061008346847b2c34582890f15c508be3808286845b011c478422988ee01ca093c1270cd1068e0d18a2d088e25ea110c00321a5084e15782a9067d080e154807283fb000c13b41e7895a09120d8c165059905a60b480d9036205a43538019244a047452341c580122a6a0d8c1690d4e00244fd41ab80122aa20b4cd23001205a448f875b0886348c0c6c28f0c6105a60c683dd1a46247c3ad82d124321d6494f818d0b6e002454d8aa915562a948d68845109a220c3f686430fde2a5c54a8169116608ec377418d8c62348a0b4ca9b155227ec5ce8aa51c8e4d0491641078c820b3c84140238c6214bc00e831f00320f5c01185cf10fe0cc40b4818d040e081410e88e902de04f41508106831b0c7c2e7833102d221fc00c83d7009627bc17641698b9e24a2098c13125dd059e383870900a1050e16b82db1d2105061538072824f087447a410d855627fa083c9d500e5013e13b819d009d03ce04e8af72531012e060804a811f023c20440e392ea038c52683711595038e1be8a8081a3400c7428f571f72160c6cc40cba0820054958409f8a5e234a048c1071191007600e81871a460b448384005800a06aa034c0050edd0176471808e807b025c06440358cea19f446b401d806a01a400e803d00ba038a01ec1870a5e00d413b80c100d20074521813704de10c40f58b3f048245fc378817f0a1a2e0c121870107aa18c43988a8f01f202445b3886310ae07f201ac069003a077401e852f0b1a201c883925500824d9433a88fb241a289c46988e102ce488425e8ba10ada00d44654069813e000c01e858d00d21c1c384852f08be09cc53c80d101961a1460591df14c60ff2068c55d006a22da04fc03d00d21c1c384850d0a5e09dc52180c10322027c06885510ab6157421481690fca2574605869b16c10346218806904ee0644060826f148600f43838709030e14bc8bf80cb12ba090c9058a39046a1e4c13e89fd03c615b433e83090d9e2d52065c3a907cd027e0348277032603041378a43007a061c01a8061013d01a601e80cb01c6043402e834701c600f4065810d00ba03cc137405d84ee0304137843103d62cfc068872314e609040c3852f22fe05240ee8137085e066407e8173009a01740348185088239ac07c8ba3212504362c6845f0339038e391842f050d034605c8b170839032e01e86750cfa10bc45b800304ee030401e8bb3085e) (ReplayFast.packedGroup 6 0xc7c562806d14ae1a540aa811904ee09cc102823311e9046606080b911e90336044801f02322b440c380cd00922b8405989a1003e282c0e88af107261f9c43d871b05250466036817114ad03362588ac481130124570836f15a201b452b8089236a433c15282050f25020602480b31342007c50581d115e20cac94681a5160501b600f812e8093007c5058af11616007413e401f95e2007c52b84b31606012457e84e1016626840ec81dd15c201b458586d7096e03c4299880f1122197c4228ad121620dfc441913d154e2aec2878123158d01b600f822280932b8405989a1003e295c2598b0303ba0074585817313fa06543a08af109ee14bc1458aa717f6441c0608ad1026e0dbc0249169019a0c7c03690e6803f02cc4d0817f02f2007c568816509662c0c58793690599007e0408afb02f203c43468af1016626840e5801f1576198c570837d065e4b8200fc08115f62bc40d48b0b003e2c0c27f825f15f9007e0d48b0b01022bec0bc80f10d1a2bc40f28ae11d8a0e1418f936709da04e4459811915fa1cb40bd801e835300241f28aa682f3020457d8af1096a2c0c27c817904b22aec3f48ae1158e449c0048845154e20b40d48bfb15f905e6578817902422aea0bccad1096a2c0c05989a106761bac3148b0a810312a45788b0309f2020455d84af01e23694570408182f22c2c5788b0309f205fc0048aa7095e02049b383e5040502060bc8b0b16062b840048aa70e9e05fc05989a101022b449b481b082f32c0c0bc884d0fda099418f835315c1099658180b3134209640e586eb15a22aec5789315158e12bc07893672519097e0048bfb154d09660908af0849308c44c14223803a295a059caf1016605a45d280bf04f9084e31183891d690556008801b02a904561508114835708c429441978ad609c20bbd30703561442099c58516da2ee40fa40fd8c56034e0b480fd0006034c0bb810f8d7a09ca07ec1690b96171c8e983d707a60d9c07e826f021e08d4136410f8eb2182c03d852f10d60c7442d8bba81fb0f4c1b3800b07ae01ec297816904de08d4124827720e246dc90c860b12721b448e980c104da03f4823889d00ca084c15f40fd863e09e412c8243095a45f412f823913962ba2005d1d30da203f4001800a81fb474c368800b0a5e05a413782350492192c13b91d30c160f742c2893904820aec111810f01822ebc2178af921160f4c4bf8265029203f40268e6b00ea24f2087c31f02d2474c368860b1272065c03d827704de088c1ee80890cb616dc14e82a7021e3e147c884111ed62fdc09942a7a3a6486a14eca6510d63e146ba80ef133d088e297823504920a5c28c410f9302043c53281d904450a5e06080650485088e11186b0852b15f49bb428d85ee0aca130cba904c107d6363895903e9024e0018093002227b2056d01706b248ac7534099839602b404c424590c625447c083fb1edd061e146801d051a061c1228295052e14045f48b20852f0a34122829517d2063a14ac29515ea13a458042958a0213bc5764187830e0a32149c4b101e10a361468a1f14a2141c57a428d89ea0a342818aef051a13c4281856515d90a3652884e914a613d42b28a5485070a4452641d5863e201c0114123866a048c62540cd819a075453c427d823a295a134c8170d5109968d7937f097108f602383de8447444c299420b8a5e17120f3c6ab1d0d020604088b2836b0044453414f836a053a0ebc0310445073e2c586b4839b090c31641c7a2de149a002c4eb000906ae5e4896a82af14bc23441518b0a1b6a07bc00301ed046614f83148207453c5ae91f481e303c4070d38301c2237c58240f181c2477458240e182322c2422780e114b203c4586810315a6046458486d906f2073c086411981c229640818ad302ca03c458683790e8201ec16689a2820703c407081cd00f6040c4d140f181e24e0c08c81511552038435383e504c90546078923c8233038452c8af309f22b4c0788b09039e11ac421879902322ab44e78ae282332bcc0708a590d4e047450640f181c2296457980f102422af2078c1ab01e22b8c0708a590e9e01ec4d1890111b229cc08c8ad306da06c208cc8d9165e071c04085c703cd020634e808081e3038452c8a0d023a2bca070c16901c203c2086c4fb1dc903c66e5938281c309a400e8b0d120201ec0eb89a315c6076411e8841108e1f5c3c2860b01c2243c01181dd01e22af4192920702322b4c044810d227904663328af281e30774480880700da05440ab811915a61b644f191a701e2082a08cc089023244f2070cae3161a24045a9837f011246d455e82a501c227fc53c426984d211444d1426980f6113c584423d8e8227220ebc07b1346076400e8b0d0e82114427d83c1109a1fb4296831f15c608f49288b5302d22af404482310c16000c5a882a5018229d2081c16901ce4e0c480823122b206f490491b7020649fa0e6d38311be2c2458685ef161229645718b0d160a0a444d186a7141a0e140e6844f128e243c0eb8aff0bc221fc3768ad284cb28344968a5884c3287453b8a7c82e305c414f914084b7235c50942538ab60fe426e42519c3239fc58e8267200505de45c8630813317bc0bb4097810a4d6439a80970132231a125c99715960a4456842498b8e2862123c44f201108966b78d6b043b10446b6420f8b12)) (q (ReplayFast.packedGroup 6 0xc1a182f9012a3884246803b1ba6024c6df81831c3a0f4c70286050fe240fc02b403b824a388424680330d46052469f81531bbe04bc001834305f200ec2de8696812b04bc22d8d3f02a6377c00180330d4604942c68095181638646f58dd309060b1c559411587a63812013c631004e007a083c0130036021a019c45b028e00cc710813d022a38740928605020e1fcc6e9885d022e024c6df4115827a000c0198e210da2045455e413d827a34fa019cd3f006604f60a98dde806704940058e1d0aea34fc01986cb00062af408f83b30fe6217470e80270a7d0496092812f822636ca092d3471bf104561708dea822707e40a3410b8062120c7c140f381e649dc25392b081cf06b416982dd058e38da068c3df096e0062048d0071d023ffc1d68090816f160414a40898da203f203ccdb31d0a10847404001848202145d280bf016e00046cc883100f235341358d731aaa176c0448d93021600c44aa812f14560d9447986f101a2366c6cc803b09061d5c0058b5a81a318fc09e4089810a00045d280791a9a02249a38030811302143908113025d01e60428001174a090403c8089017b011c01840898652366a03cc001010a01ec0058b5b003d00060448079174a042c12080bd0002002c03d83d30da2205c3ba803101ce061c068927b16ce37745ca40d181ce3a046ee8fd88003022403c810b00620904005877500020f4c0a981e4817b022403c810b048202f40058031010a03442bd896302a6000205ec0890da20224005852f00f22e940428831153a06bc085803100661a9c0738345068e0aec08a88cf009a293c7428e871cfe058c2f781728003039c00090570f023a1c3fd86048113042c0d7807921022cfc12080e720ae054c815808502160f7c01881af00f2420459f824101ce4d2c05e90a9174a02fc1378a87046223cc04480e2817b084c7594079835e2e9403c8a87017e02f4353812500061a941a38a990c1a0b62092ca87017e40ac09283990d4e27c203ccba5021602f42c48211174a02f4110858904d607c40428831016e02fc03d81250e621c547978a2b06ca23cc5dc8079102e0ad41e9825b07e9079601880e71e8e0dec7af41d19ec23d142028f4e835f01ec00f419b8f26222a091c5710a86139a074c623003d00c601883d303a100c6091803115b635fa018c1d10062048c00181af117237e4074899300163eec1708f66824700c40d78f3d024637e40cd8d7f01d2128c7b3419b806201040cd90d303a1066e0188123242205a4103856b0335075e119894a82473cf40b4826b1ece0e6416981231562081c0cdc1d1003224dc140819b0986138a091cf3d02d23d9c169839904d614bc0918a0315621c04403820722b20a140cd801f0e521cbc3738b13041e0e0447940319cce3e740eb8f3d006200646bf80551f7215f462d403180622484018801f07ba2c4a0ebcadb1afe3ee47ce8e670afa075c3d3885d18c63edc0058fbb0f4a40fc1048ea50f860794368834505f20c1434b8ef683cb2b6c018cd7f1f723e74733857d03ae1eb43bf8055006241ba0e8c63103c906be03d801f1626074473381af0afa3ee20d7c1d11cce1a9c00c8d7f01ce17a402a81ae83a305a404280fb017a01ec0e88f3d04420796589801e83a301ec092801f11722c4a0dcc00b05ed06be1e98f9c8353113490090ba832b065420c84171eb906566f284151bc105ee73c8e8f081a36d20bcd00f090a40020bbc7bd1fad05ce31f81ae82e308b413b415588a64d8a099c003068d04664bf84b880d706f40db806b09b103b652f8ad480170f4c908811901da04cc00540ed801603b42c286c723a605da08cc00b01da0f4c08c817102aa144484f8431127e078c1a04171801603b428c91d302650466005813301da04640aa91d30a31055600587bf0d8e1434966909504e605a208cc00b02661efc08c80ed0d8e196c2db85110a260fc484f84310372095434580f1154a22f44c840f9803a144a005c0ed02320f5c363815500160a6c14792cd01f1002e1eb829b02d205c4076852f07ba0f5c0ea800b0e2905c608c80ed0c16478496083d307ae4844344804504de1efc42d808e82ab14bc0aa88dd14810556076811907a60f5c36388170536484407cc0f9212a023a076c52f0d8e16140aa80ed0eaa14f40db88ff221a41ec14341558a7241c40994119823201ec0998acf01d904be7718d988247054c6bf41198d4e01ec1e983d70d8e1614886907b102e04cc509829b212a04641a382e713e5046602e807b0d4e1c5439d840881db1b1c2c281f50cfe1d6c30583fc80ef1efc03b405f81da01cc5e2889501da017c2c48b330b9a1d4202fc5530b1209dc07687110b4a161c02f939f1686018413686a706421cc202fc5550aa607cc18c912900be240c19840ed978a03b42c385890aaa10c4675828d112a09dc9bd82b720c24b0435385cd06623cfc0c740ed8b12433a066c701050902ce2a6908b048902262d9852f00e608d407f40818a560d1203bc0f9011d01b608093708093374c4f38f1a803f2bc40248abb003e047c505404982d2012400f8a0b15e201b452b8089019a2b1c03b80f10cbe1a3c040832b15fa061c36b80ec80ef007c066808915c236a4024801f14162bc405989a103a20e4c3f5884900ee12c458140cd8112012400f8af1019a2c0c27b8ae11006) (ReplayFast.packedGroup 6 0xac0048d3b261a34c2015c8510056189c6d7402b8c421bc40048c4f2386048a014c851204a36e47058e2b1a8a37c416e92bd1079001e8208013268e162c92d83cf008e10640038009030602ec0c48a47080209d4908808d1b1d001e0158419268e03ac01481970aee098c4528007006d00ae20c93470b16496c1e783d7008e010c6d18c591d263f8c07582dd00aa2df2014c0eb2082004c93c8083001a0f5c1e7802d03c616c405d8a4704ea105c0c28e8f0a121c24014835d089e00aa05dc00d079e45fc0f58a79041e42241a0408381020ec493c862f128a10640f28db081032d145b3407780ee39341698e5c80ef0b7416b8f3280a302ec005867900a212e419a815f00ee288c11e40778006007405f826f0176032c958805124f219d433e91d300ee06f445b407795ee007413f91f500ed014633a867d013e1594001917f017e09bc0c28a430106032c06c87550cf219f405d800b00a2474c00f875524f208f458986bb0e0e0172028c30d00a22894371821f02fa09e40404083810602fa05dc01d026e000c05f826f017e04dc33a867d0e1602ec3838709046a065205dc0bf026e49e417386790cea19f400591d301761c9437082030952062c32a4203a39619f433a870b017e49e48e9820300ee102c08140bb8cf219d433e870f0eaa01dc8fa840b0175080e1018050826f12b494740ed803e04dc2f7803116ce0ca480840178a5e03b2000c001002d066e297819a829b14bc0a64171800205c212ac00121c101de000807684a714bc13440ff8a5e03fa125c001049508b6000822c815f0004057414f8002053a01ac52f0069068e00081a28107000404140db8002036a051c52f014504a60008128849b0004126406180020182123c0011641088e000884a82a314bc0a8421b8002272a109c001136d08460008b56841f00044d6420d80022742105c0011399082600085e4840714bc3c141fb8002095a0fac00112c107ce000871883e314bc40341df800224720eac0011249070e000836a8377000442d41af80021a020cec00113f9065629787b082f7000434c416f800221820b1c00123c904de000899a824b00045a0411980022d5208bc00112f1041629786e481f714bc0b740b1800202c2079c0011389036600091e08197000496040c78a5e04da061c001018502fe00080c6812300044c84085800225f203ec001133101ee000899680f300044ce406f8002277a035c00113c9013e000899e809300044d2402b8002262a014c9890003237c04280fb0056077c05f8001010a00a2015c00100f6007c22788df0d4e282452a811d01b100a654e8831001229841a0400d808e4d1c13b800c802f25ec08e898a801b162c00680170a3212c429c8028802f162c00b84b1008e1a0c9a381bb03fa003400b85390b1612c4014ca0512e5005e00690410056005c0099347008e002c2c583cf0762144498380290d461ae436184ab0d96032c129804f057619cc105867b0092164c2f186cd024a070c8e28298809f00a425580cb0d86003498385112082005c009858b0d0e219c1fe84e509b901261fa88d7022d00a60069041002e011c1e78a8900fa0462006c047033a011c005858b24b601ac01484b1096e1b2c079800d035d00a603586830576162c51a9277208200ac9a380470016496c1e783b1005204948ed8079012201244888d951ffe02ac082806f03f500a6035868305762564966858b24ee410400b8013268e011c005925b079e00a40f18a1107ee0fd413a814d037a367c0279089135900a60bd802911f23f84714820d1b41013e03584b112b2162c51a92cd24ee41040158017002a004c9a3804700160f3c0d981bd0a7a1ca421f83f50f4605ec014817d0aee0d240b188f9009d058e8ed8f85009233747ff41198b1649dc966811881e7162c023925b02c60674035d041002e005400983cf0b1621ac13084b101e649dc966895907ea01ac0a6843f0366086a0b1c163032a18d420c81531b4106be0d789f500f600ec228896c801b1d0c9a380090a32065400686a3079e07520f2c3ff081a04920eac2c5083227aa0d7c9f913ee27d42f78246801b00348048e8f1c52406c0758448832b06547a94183830635c46b984111af1060e6bc8d73008e060a0d6c631003d065e20c83d91af203ac0048d1b079e3dda0c1c4191a6d058692d816082e70cbc07841639bc2054c6a0413d893e26ba097c48d103500060008168822f133424a402d805a011c6d6402d879e0f5c1ec8d49022a395c0168e60822b04541ec812e822b3e546bb813d1cbe15f408b8f8703da045209ed347025f3e5408bcf8708223db208ac3cf1ee9010e7ca804700863e1a087c72701cd02562468b70807718c4005803a81272004069403b82d2474c120807b0c1600ec8388be5236e011c04980c311e6011423f8a44812700ec31881690eb2486440080d3008e41c48db83dd23a614bc04981d515d1024e31881690a5e0dec1ee81d4807700ec318405791b62a7a01dc16907ae043a019c00b0c61009e013921102d200cc09283b1032d009e1e980268067009c01981250076088400983b114422342019c1250076002c710848d044200440198093273e374c17c8641059e4b2a01dc03b0016388201dc03b07ba34fa01dc1251bbe0bfc08a4033825e00cc3518149024a116c69f81531bbe))) (q (q (ReplayFast.packedGroup 6 0x32c05f849f097205242958029020243740874029848200a40188b5f148a22d473f82d3221100a60188b59097e0b5c0968399156100860b487090e0e02340509091002e008413b84e50051008601083ef014e4bb499681bb04e6009c52380af167202a436740178e12028484887070cfa19d400b80bf013a00d40ed9103013d00d638480a12122005c11f80d9013a49e438383df0b56139407f816707da04f200bc6750cfa1c240509091098e02340a3934705d203e40dd803507da059c0a880ff0b5e0f7c020801681f34d1c018802701522ce4801848314a102a69a3841f0061028607c808d8a12028404640a5830a02a2050c0a10a12061413940a18a1206148bf80bf013a027a046c0a107e60394052400d801a0232098c00d123500060068000803f003400f412b801a092a093c00d078d049600681a28247003419140db801a036a090c00d048d047600682108233003453f410d801a0832084c00d04150406006820881e7003456240e9801a0672070c00d01c103760068124819b003440b40c7801a4e12060c00d01e502ee0068a66815b0034886406f801a01ba035c00d00d5028605080a5830a0322051c0450201027e05682728127099c0f485990ae208ac2b485eb0f49019600681a080c3008c1374033801a0462011c26b008a008c2c68033003a02e45d78833010a1a94929914f026e2564966867f212a191c03282ad204643bc03080a310fe2412019c023008a030c01980930046011492988e717c9024e419823711e500ce0228101268e0912011c00d0066008c0be4033801a008c019826b008a12dc0498207000601cc09b8a7f006e02945e28613013e050415188f3144643bc07440a580e607dc53a8285026a06dc0b081048127008c044c00d031e0464090803b801a05d2011c085003a00cc01184b3034a00ea021c4051fd900ee00693470032049409980bb01fa1cc40a98d9a804702e4022803b018e4d1c019826b001a12b4018801d031e091c8a7847f012a008c06b8073012500ee9a380330086162401d4043801a09ac0228043064612e41e9813e808700cc9a3803b8062006412e8095006d00ce006826b010a453c01d804301760224259934702d604cc01981d08113010c0068045268e030c08080dd01b60912021c26b008a00745e280cb14e900ee006826b229e1b3201bc00d031d00a60428288801b00a4006885f11a100ce0d7844712b500a60c68028801f0fd405280a1001d00a60b487bf001a09ca007c8c7020d003631883dd001a18c4007804d0051003e019800d0c62003c01486310016063401d91d30966146410d807301ae08e2019c00d011218c2011c4b30b46243421789dd0a21003694f80330c162f940b48043001a0304011400d801a05a430591dd006e09ac0664037a3a6146402191d301e221ac0b4860b23a61c040a1918d05ee00da011c0a30045010e8ee81090c6249cc8e98043007504263058be502d20304051800da3ba003425c4101813a030a012c0251ad6011c0f74025843a35ba002c73d0d1a04c4002802523fa20a430c86ac81fb0274513408b819e022a07bd34702e103b610392d080bf161402f401b803606d2070c08501c1034e227810c8117111404540bb810a0932002c73d0009012e025804d0c61012e0ac8003057601340ee817f029201cc06b81690212063c80b804b06b20404464404d896e0134001801d001612cc0ee800902d2051c883807307ae030413780d3018e08d415a8247039a039484a80ec809b057c0b484b303ba0524256833f02720f5c1e9921101fa0cfc00e800b0eba0ad408c818f0176438c02588b90b124e1489e848f04a5012e6c080091022012c1ac819b009a2e8a05dc00b002a0884366844a815b030c022826e80b745c442288830fa20cac5bc812b00b5024e0568118810b4a7c0c780f7010a000c25b8093024902b61b9824a81274a7c08f8118810b03dc36586d101264a7c3518169010a2b6c05d82bb066e433c13b826f00e600e493a84ab031e048c056819300c209e438b4085a53e007c042811d02324a7c08d8126823b4a7c00f808501ee0cec092929f0239024e07b8189253e0cdc08c83390125062607b84b7067a03dc084816882fb049400f8085023b04740c74109808e07f207bd29f01ee12dc092801f003240ac0a98b5a81d30454074810882eb021400f40bb896e02ea093c4b7024903de25b80f701774a7c05d40f782d206e40938233046a09ac0ba80f714460f5c908894a82eb47d40b481b9024e08d4135823307ae252a093c1690372081c1028273026e05d404f8be5024d05d60b481b9040e081494f813704e618a42e48673028201cc1eb81f705464a74255818f0246222414b88f2826f0a04465806583820192091c175031d041604a803081d72e4402740858506021205dc1190127049408f818e811b2a1c00f4087a002188c80140839d06079c7244043844a03bc0fd400d894a06340064037955e2ae455f8ab3101e2ac2016c03f010d00a600585cb0b8e1b440148089005a12e424d807325120414049402d811200a400584a5045100a636880fd0c1600a2015c95708220ffc75140298da20d141e9883b049d00360dd803a800f162c02383d7079e496c9a3800710a200346db8e0903da350a006c04707ae0f3c2c5925b268e001c0149025001a) (ReplayFast.packedGroup 6 0x14003802706660382013c01f030e03a40028169052245a400b81d4800f03740038033003a046c01d4007803a001c07480dd003e0214078816901d6001400f8e47052200ec1b683e500f5008e01980d5033e00a200ac291003d00460138020800305a400084b107ae0f4c066921103ae04642c482708003015401b804709621294259800f000e010401f8023002a4ac40088001008605a4118802c808705a411880ba80030004085402d950e2c4c06d8483010d0046007804700aa0f7c258800700822564252802300220f3421e81a501f9008e0038055094a008c02084b10d06011c01f800f07be2564855809b057600240b18231018607840d286d501fa10f4122808103aa00b40d3801e8083129402a8023006e011c02080428047003c02383df004601140ef80b102f603d453a4041808e01540078943006e12c425284b300120104010834700e611dc11c805902d214e429d937b04f209ec0d54055806e011c25884a50966003c00583d3242216dc02a816880b30d646c089d71d4d0156011881100420c7c0218125023e00cc039847706b2360407781ed021a042406084c48087112c0828229006501062c8861c807f003c00589590d8900d6002803501d2285401ec0eb003d00d6002803d006a03ca01ec00502e600f40194035852206ba001c0030065006e01983350986004c00d8233046a055c8c288d5006a102c1da80ec807b003c18f8009047607c49c4403580be02b2013d2cf0061001600f807d004e2b7c0038ae5030e00d40028add08a617bc5db400595b2009c56f84b31406001c57280e1003e197c0028386806b009c56f800715ca071400f80e10e8a01f452681cb03ea17bc04c8acb04622fec56e86d709e6022c16c8ad7087a040c14f843a804f061c0138a4d003a00f401a80a4807b00d456e801f00fa42ec420880d007d00d6572801f00fa11540ec81c501c217bc5fd8acb0db225941804027807a2b2c0b2803506e20e540bf801f00fa42ec420845503b2071412080e10e8a07d40208ad7019e17fc0d48433004e0eac034802307c208b402a814b00ea0202020c03d1596007c03e90bb108605fc0fa804115ba00d41b880e311e62024422882d08aa038421e83e107da109421185ed0762010c560805b140644242568a84808703940e28043076e223c076805f23e9010e33a8144808300f4565801f00fa42ec4208835101a461c1f0803f87c610f456b403d838a00fc0094035838a007c03e81d9002600fc565803d038a004c01a803f8462071201ec01d00322b9201acacb003e01f43a581b1149900c617680e7006500be039803280530d6416e88888043191417b803280331b6406940178462004e0308272800f001c8bf84b30026049c229816e8027001c8bf803709621d5400980310042025420991df004e02fc0118241097e005c29e805d036604ec84540178a12005c00c40218026008401488d1002e0a6a014c00b001e45fc065802f04790086009917f006e19bc01080cb094a11d2010c12f0061004e2588021002612940e44013808e009c0079347204a0f5c1e780370de2004c2c58b2d02f205dc01a86e907460154014822b0126099c3d28461015647c201ac3a3004e09448018d93200a19740494013808e009c0079347204a0f5c1e780370de244cc0098b2d02f205dc0c080b707460154014840d0456024c13387a50f5a1e9c8f887610efe21740558461079100a680883d12005004e8998013096200840238027268e001c8bf91df04020fdc32682990a3605c40574021800e1d54284866f0a7a08542c581cf0366053200cc0b305ba00b2003c16922fe001c01080f7003100863aa870d0dbe15940c28b1480331d54003870d0dba09042b282bb22fe2344065802308f20204016808110220aec03982f722620c144d9802112aa055400f4007800e15940508019005100b60189399171500a6005800f07be129421e8028803345fc07b40078aca1d5429e81b7000e1c4438791cb0cfa002c512800f076e2e6400c9347204e09da00cc05d04820f7c14d808f127a01c44668023168a20bc01040078eaa14f40db80c922fe02fc2b282bb030a003c388800b000e009c0b688d1268e0f3c48885051379001e05f80070839003e00780df01d1003e56d801907b216b41ea83d907ba034401683d5242200641ec83dd01e2009c01888d1083e003c3508017259900b61ec829b00332b6c1ec8019006200f4011803507aa0f740168f551eae08647a3402d87aa0064908803d004600d404b80b9007e053c1ec83dd167e0904018804109ca1efc84f800f05ae468c021802d0a1a131c25b92cd0129010e01f81c68083025c0bf803f011e06440c9802d05ae06fc0cd814900d900f601f825502c600f200cc097008200fc00c807f02b603ec0cc4041807e053c01684b301d100b601f8107005a030c02c8242806b00d40059081003d00d605e8e870c0a1fdc438848d07ba3a1401a86fd05c2193c56d8082806b00d40b482410652396a01ac3b1006e123440d90110046088c021402ba05606b2000ca87030600dc07780008053005c38387090b560f341e7806300ce234412180d88043255c015894e802f1c2405090910016008493c823f07be002c38480a1212200840519279167e021400b91df212a027426384cf011a139421b81672122)) (q (ReplayFast.packedGroup 4 0x433c042831f000e001400a800f03fa004c028822703aa00442598034801300044b482cb00160024311800c80230014090803b172604aa007c00100e5003600089188013000416e8eee800300040238112800305a4004800b000200cc00b812b000a0da40064009805a0044000802903f220440198009001e00e416e81ff03061e94171903f1d42014c10b82f90046009a016c001006607e416e8115171e0096311801e802307e4010800100120092000c011005a0b9c00280070002035c1e98040805b00b4008c007001e07e4008833505ce0574025816904ee004c867803d04f2036438b403d800e0044173800f066a002415d924b0f4a40fc0fc90cf24ea00fc01b401182d207e417b864d0086001c022803d04ee433c0658010808b07e417b821f04ee004c11a80ff0189010e003800f0e0200240fc88b7045e0a0453692d10e66031426d827711fa015a020c131020a007c1488078807f3a9c80b933f1b01009e004800b16be009a01ec00f03e2001a010c00b004100b600581f905ed0096007803305ae009416e8f29022a07e4395811f090612242b08f3100ee3cb40888f2a80530214032402783f228a2003c0070962009a003c00900520244003804901ba0014078833303a6005c08e81d50256061c2504029802a0012013c03d01ba) (q (ReplayFast.packedGroup 3 0x1c004800d0012001400a8399073a07cc094801b0052045c259807b0032013a004c007005600140048003001e12cc00e8015006e048498d804e801f002401380028013003c004801d09660014256803701c2008c0908015002e01bc03580b5000a005409080e10966004c01a8213073631d40e14009804e0024007c00f004a0042004c4b304ee08b425680370002002400f80cb2561000601780d700010026004803280530924019402785760222000c00106b1008e0009080803f00047444013866a00ca008c0011c9d003e0008e50801b05cc002400980a21462000c1f9001200040184009803e0024019816903f2) (ReplayFast.packedGroup 1 0x169000a0f740038001000a02140018123018e08ba001c005004200060028001009a001a000c027000a0f5c0058003000e000401b4005810a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30099 : (runProg 6 (evenMask 217) (s30099,get4 s30099 0) p30099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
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
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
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
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h24 h38 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s30099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R Z7820 u104 104),(R u1 Z3 1)⟩,⟨(R Z888 u20 20),(R (R Z4925 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z1928 38),(R Z6060 u94 94),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2823 63),(R Z6999 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z178,Z3858,Z178,Z178⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5179,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2144,(R Z6443 u118 118),Z2144,Z2144⟩,⟨Z3013,(R Z7274 u104 104),Z3013,Z3013⟩⟩,⟨⟨Z406,(R (R Z4246 u20 20) u84 84),Z406,Z406⟩,⟨Z1364,(R (R Z5306 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u38 Z2365 38),(R Z6640 u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3198,Z7596,Z3198,Z3198⟩⟩,⟨⟨(R u10 Z676 10),Z4756,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1514,(R Z5817 u106 106),Z1514,Z1514⟩,⟨(R u49 Z2550 49),Z6842,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R (R Z7710 u94 94) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,(R Z7852 u118 118),(R u65 Z28 65)⟩,⟨(R u87 Z962 87),(R Z5009 u96 96),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u38 Z1944 38),Z6099,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2871,(R Z7021 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1264,(R (R Z5202 u20 20) u84 84),Z1264,Z1264⟩,⟨(R u108 Z2224 108),(R Z6496 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3068,(R Z7352 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u10 Z478 10),Z4464,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1395,(R Z5400 u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6700,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7628 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4781 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5840 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6879 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z7737,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5047,Z1076,Z1076⟩,⟨Z2029,(R Z6225 u118 118),Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z7226,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z290,Z4040,Z290,Z290⟩,⟨(R u10 Z1291 10),(R (R (R Z5236 u20 20) u84 84) u96 96),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨Z2317,(R Z6544 u104 104),Z2317,Z2317⟩,⟨Z3108,(R Z7434 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z555 79),Z4648,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1443 u96 96),Z5572,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2511 49),Z6727,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7648,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4848,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),Z5865,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6930 u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3547,(R Z7757 u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1092 24),(R Z5104 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2099,(R Z6308 u94 94),Z2099,Z2099⟩,⟨Z2978,(R (R Z7246 u94 94) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4188,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u10 Z1307 10),(R (R (R Z5265 u20 20) u84 84) u96 96),(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2349,(R Z6596 u118 118),Z2349,Z2349⟩,⟨(R u127 Z3153 127),(R Z7567 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4710,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5694,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),(R Z6811 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z7687 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z788 79),Z4894,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z6978,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,(R Z7792 u118 118),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R (R Z7828 u104 104) u118 118),(R u1 Z9 1)⟩,⟨Z910,(R (R Z4933 u20 20) u84 84),Z910,Z910⟩,⟨(R u38 Z1932 38),Z6067,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2840 127),Z7006,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨(R (R u87 Z1181 87) u95 95),Z5183,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u10 Z2154 10),Z6456,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R Z3017 u106 106),Z7279,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4264,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R (R Z5310 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2377,(R Z6651 u104 104),Z2377,Z2377⟩,⟨Z3215,Z7601,Z3215,Z3215⟩⟩,⟨⟨(R u10 Z688 10),Z4764,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1519,Z5823,Z1519,Z1519⟩,⟨(R u113 Z2571 113),Z6855,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3413,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u23 23),Z5031,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1978,Z6188,Z1978,Z1978⟩,⟨(R u24 Z2878 24),(R Z7032 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z247,Z3980,Z247,Z247⟩,⟨Z1271,(R (R Z5206 u20 20) u84 84),Z1271,Z1271⟩,⟨(R u108 Z2275 108),(R Z6512 u94 94),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3082,(R Z7360 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u10 Z483 10),Z4500,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1401,Z5415,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6707,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7633 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4791,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5846 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6902,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,Z7742,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1080 24),(R (R Z5059 u20 20) u84 84),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2038,Z6232,Z2038,Z2038⟩,⟨(R u113 Z2943 113),(R Z7231 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4092,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1295,(R (R Z5245 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2327,Z6559,Z2327,Z2327⟩,⟨Z3112,Z7444,Z3112,Z3112⟩⟩,⟨⟨Z565,(R Z4660 u106 106),Z565,Z565⟩,⟨Z1447,Z5581,Z1447,Z1447⟩,⟨(R u49 Z2517 49),(R Z6753 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3271 63),(R Z7660 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4858 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1799 100),Z5955,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2681 100),Z6943,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3559,Z7765,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z5136,Z1096,Z1096⟩,⟨Z2108,Z6404,Z2108,Z2108⟩,⟨Z2988,Z7251,Z2988,Z2988⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4200 u20 20) u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1323,(R (R Z5289 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u38 Z2353 38),(R Z6604 u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3164 127),(R Z7579 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4724,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1501,(R Z5729 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2538 113),Z6817,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R Z7691 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4900,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1887,Z6016,Z1887,Z1887⟩,⟨(R Z2750 u118 118),(R Z6984 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3617,(R Z7800 u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R (R Z7832 u104 104) u118 118),(R u65 Z19 65)⟩,⟨(R Z914 u84 84),Z4949,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u38 Z1936 38),(R Z6076 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2849 127),Z7012,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1202 24),Z5191,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2189,(R Z6468 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3036 63),Z7289,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4424,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1383,Z5355,Z1383,Z1383⟩,⟨(R (R Z2395 u102 102) u106 106),Z6664,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7609,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z706,(R (R Z4768 u20 20) u84 84),Z706,Z706⟩,⟨Z1526,Z5827,Z1526,Z1526⟩,⟨(R Z2593 u118 118),Z6862,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3432,(R (R Z7728 u94 94) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1051 87),(R Z5037 u106 106),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2001,Z6199,Z2001,Z2001⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z7191 u94 94),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4008 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1282,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1282,Z1282⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6528 u94 94) u118 118),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3095 u44 44),(R Z7375 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4544 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1410,(R (R Z5535 u96 96) u106 106),Z1410,Z1410⟩,⟨(R Z2476 u44 44),Z6714,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3255 127),(R Z7637 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4819 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5854,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6909,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z7747,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1084,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1084,Z1084⟩,⟨(R u38 Z2045 38),(R Z6252 u94 94),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2953 113),(R Z7236 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4116,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1299,(R (R Z5255 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2338,(R Z6564 u118 118),Z2338,Z2338⟩,⟨(R u108 Z3117 108),Z7449,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u10 Z577 10),Z4676,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1465,Z5628,Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6763,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z7667 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4881,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1848 100),Z5968,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2695 u84 84),Z6962,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3575,(R Z7769 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5146 u96 96),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2125,Z6411,Z2125,Z2125⟩,⟨Z2992,Z7256,Z2992,Z2992⟩⟩,⟨⟨Z375,(R (R (R Z4212 u20 20) u84 84) u96 96),Z375,Z375⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R (R Z5295 u20 20) u84 84) u106 106),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u38 Z2357 38),Z6619,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3177,(R Z7587 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),Z4737,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R Z5739 u96 96),Z1506,Z1506⟩,⟨(R u49 Z2542 49),(R Z6829 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7696 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4910 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1918 u102 102),Z6025,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2768,(R (R Z6990 u94 94) u118 118),Z2768,Z2768⟩,⟨Z3632,Z7805,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7842 u118 118),(R u65 Z23 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4980 u96 96),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u38 Z1940 38),Z6091,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2860,(R Z7016 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R (R Z5196 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u108 Z2217 108),(R Z6488 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3057 127),(R Z7330 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u10 Z469 10),Z4448,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R Z1390 u95 95),(R Z5372 u96 96),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6691,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),(R Z7615 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R (R Z4773 u20 20) u84 84) u96 96),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u24 Z1617 24),Z5834,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2597 49),(R (R Z6867 u104 104) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R (R Z7732 u94 94) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3737,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1058,Z5043,Z1058,Z1058⟩,⟨Z2019,(R Z6208 u104 104),Z2019,Z2019⟩,⟨Z2912,(R Z7216 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z281,Z4032,Z281,Z281⟩,⟨Z1287,(R (R Z5231 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6537,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3100 108),Z7413,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4628,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1430,Z5562,Z1430,Z1430⟩,⟨(R u108 Z2492 108),Z6721,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7642 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4838 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨Z2652,(R Z6915 u118 118),Z2652,Z2652⟩,⟨Z3517,(R (R Z7752 u104 104) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1088 24),(R (R Z5071 u20 20) u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2083,(R Z6268 u104 104),Z2083,Z2083⟩,⟨Z2961,(R Z7240 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4160,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1303,(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),Z1303,Z1303⟩,⟨Z2344,(R Z6575 u104 104),Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R (R Z7472 u104 104) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4692,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1490,(R Z5659 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6792,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R Z7672 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4888 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5991,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2706 49),(R Z6971 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R Z7778 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3845,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u87 Z1167 87),(R Z5174 u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2134 u106 106),(R Z6424 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3004,Z7268,Z3004,Z3004⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4236 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1341,(R (R Z5299 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2361,Z6628,Z2361,Z2361⟩,⟨Z3190,Z7591,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z658 79),Z4747,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z5749 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7704 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z864,Z4920,Z864,Z864⟩,⟨Z1923,Z6036,Z1923,Z1923⟩,⟨Z2806,(R Z6994 u104 104),Z2806,Z2806⟩,⟨Z3639,Z7814,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R (R Z7821 u104 104) u118 118),(R u1 Z4 1)⟩,⟨Z889,(R (R (R Z4926 u20 20) u84 84) u96 96),Z889,Z889⟩,⟨(R u38 Z1929 38),Z6061,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2829 u23 23),Z7000,(R Z2829 u23 23),(R Z2829 u23 23)⟩⟩,⟨⟨(R u100 Z180 100),Z3860,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5180,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u10 Z2145 10),(R Z6444 u118 118),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R Z3014 u106 106),(R Z7275 u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4248 u20 20) u84 84),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1366,(R (R Z5307 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u38 Z2366 38),(R Z6643 u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3200,Z7597,Z3200,Z3200⟩⟩,⟨⟨(R u10 Z677 10),(R Z4757 u96 96),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1515,(R Z5818 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2551 49),Z6844,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,(R (R Z7712 u94 94) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z963,(R Z5010 u96 96),Z963,Z963⟩,⟨(R u38 Z1946 38),Z6100,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u24 Z2872 24),Z7024,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1265,(R (R Z5203 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2241,(R Z6500 u94 94),Z2241,Z2241⟩,⟨Z3071,Z7354,Z3071,Z3071⟩⟩,⟨⟨(R u10 Z480 10),Z4468,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1397,Z5405,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6701 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7630 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4782 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5841 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6881 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R Z7739 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1077 24),Z5048,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z2032 38),(R Z6227 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2927 49),(R Z7227 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4056 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1292,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1292,Z1292⟩,⟨Z2318,Z6547,Z2318,Z2318⟩,⟨(R u108 Z3109 108),(R (R Z7437 u94 94) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4650 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1444 u84 84),Z5573,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2514 49),Z6728,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z7650 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4851 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,Z5870,Z1791,Z1791⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6935 u94 94),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3553,Z7758,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,Z5112,Z1093,Z1093⟩,⟨Z2104,Z6316,Z2104,Z2104⟩,⟨Z2981,(R Z7247 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4190 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u10 Z1308 10),(R (R (R Z5266 u20 20) u84 84) u96 96),(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨(R u38 Z2350 38),Z6599,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3154 127),(R Z7571 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4712,Z618,Z618⟩,⟨(R (R Z1496 u94 94) u95 95),Z5704,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),Z6812,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z7688 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z789 79),Z4895,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1873 38),(R Z6003 u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2743 113),Z6979,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3604,(R Z7794 u118 118),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z7829 u104 104),(R u1 Z12 1)⟩,⟨(R Z911 u84 84),(R (R Z4934 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u38 Z1933 38),Z6068,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7007 u118 118),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1196 24),Z5186,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u10 Z2155 10),Z6460,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3018,(R Z7281 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4298,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5311 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2378,(R Z6652 u104 104),Z2378,Z2378⟩,⟨(R Z3224 u118 118),(R Z7603 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u10 Z689 10),Z4765,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1520,Z5824,Z1520,Z1520⟩,⟨(R u113 Z2575 113),(R Z6856 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R (R Z7717 u94 94) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R Z1045 u23 23),Z5032,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z1983,(R Z6192 u94 94),Z1983,Z1983⟩,⟨Z2880,(R Z7034 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z3984 u20 20) u84 84),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1273,(R (R Z5207 u20 20) u84 84),Z1273,Z1273⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6523 u94 94),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3086,Z7361,Z3086,Z3086⟩⟩,⟨⟨(R u10 Z484 10),Z4504,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1404,Z5416,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6708,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7634 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4795,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5847 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6905,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,Z7744,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3763,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1081,(R (R Z5061 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2039,Z6236,Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z7232,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4098,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u10 Z1296 10),(R (R (R Z5247 u20 20) u84 84) u96 96),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨Z2328,Z6560,Z2328,Z2328⟩,⟨(R u108 Z3113 108),Z7445,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4664 u106 106),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1452,(R Z5605 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2518 49),Z6754,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7663,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4876 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,Z5956,Z1808,Z1808⟩,⟨(R u100 Z2685 100),(R Z6944 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3560,(R Z7766 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z139,Z3814,Z139,Z139⟩,⟨Z1108,(R (R Z5141 u96 96) u106 106),Z1108,Z1108⟩,⟨Z2109,(R Z6405 u94 94),Z2109,Z2109⟩,⟨Z2989,Z7253,Z2989,Z2989⟩⟩,⟨⟨Z366,(R (R Z4204 u20 20) u84 84),Z366,Z366⟩,⟨Z1329,(R (R Z5290 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2354,Z6608,Z2354,Z2354⟩,⟨(R u127 Z3165 127),(R (R Z7581 u94 94) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4728,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1502,(R (R Z5732 u96 96) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2539 113),Z6819,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,(R Z7693 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4901,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1891,Z6019,Z1891,Z1891⟩,⟨(R u38 Z2756 38),(R (R Z6985 u94 94) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3618,(R (R Z7801 u104 104) u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7838 u118 118),(R u65 Z20 65)⟩,⟨Z915,(R Z4968 u96 96),Z915,Z915⟩,⟨(R u38 Z1937 38),Z6080,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7013,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),Z5192,(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨(R Z2211 u44 44),Z6472,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3037 63),(R Z7290 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4428 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,Z5360,Z1387,Z1387⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6667 u118 118),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7610 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z712,(R (R Z4770 u20 20) u84 84),Z712,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5828,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6863 u104 104),Z2594,Z2594⟩,⟨Z3434,(R Z7729 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1052 87),(R Z5038 u106 106),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2002,Z6200,Z2002,Z2002⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z7199,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z268,Z4020,Z268,Z268⟩,⟨Z1283,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1283,Z1283⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6532 u94 94),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3096 u44 44),(R Z7380 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4548 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,(R Z5539 u96 96),Z1413,Z1413⟩,⟨(R Z2477 u44 44),Z6718,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),(R Z7639 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4822,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),Z5855,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6910 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R Z7748 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1085,(R (R Z5068 u20 20) u84 84),Z1085,Z1085⟩,⟨(R u38 Z2046 38),Z6256,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2955 113),Z7237,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4124 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u10 Z1300 10),(R (R Z5256 u20 20) u84 84),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2339,Z6567,Z2339,Z2339⟩,⟨Z3119,Z7450,Z3119,Z3119⟩⟩,⟨⟨(R u10 Z579 10),Z4678,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1470,Z5638,Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6783,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7669 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4883 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5984,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2700,(R Z6964 u104 104),Z2700,Z2700⟩,⟨Z3578,Z7770,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3829,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5166,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R Z2130 u106 106),Z6412,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2995,(R Z7258 u104 104),Z2995,Z2995⟩⟩,⟨⟨Z380,(R (R Z4224 u20 20) u84 84),Z380,Z380⟩,⟨(R Z1338 u74 74),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2358,Z6620,Z2358,Z2358⟩,⟨Z3182,Z7588,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),(R Z4740 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,(R Z5740 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2543 49),(R (R Z6832 u94 94) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3333,(R (R Z7698 u94 94) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4915,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),Z6027,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2769 38),(R Z6991 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3633,Z7807,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7849 u118 118),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),Z4988,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1941 38),Z6092,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2862,(R Z7018 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1259,(R (R (R Z5197 u20 20) u84 84) u96 96),Z1259,Z1259⟩,⟨(R u108 Z2218 108),Z6492,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3061 127),(R Z7341 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u10 Z471 10),Z4452,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1392 u95 95),Z5393,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2401,Z6692,Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R (R Z7616 u104 104) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4776 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u24 Z1620 24),Z5835,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2598 49),(R Z6868 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,Z7733,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3738,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u87 Z1063 87),Z5044,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R Z2024 u104 104),Z6212,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2914 49),Z7219,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z284,Z4034,Z284,Z284⟩,⟨Z1288,(R (R Z5232 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2295,Z6539,Z2295,Z2295⟩,⟨Z3101,(R Z7421 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z545 79),Z4632,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1436,Z5563,Z1436,Z1436⟩,⟨(R u108 Z2493 108),Z6722,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3264,Z7644,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),(R Z4842 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),Z5859,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6921 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3521,(R Z7753 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1089 24),(R (R Z5072 u20 20) u84 84),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2084,Z6272,Z2084,Z2084⟩,⟨Z2965,(R (R Z7241 u94 94) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),(R Z4164 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u10 Z1304 10),(R (R (R Z5262 u20 20) u84 84) u96 96),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2345,(R Z6576 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z7473 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4696,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1491,(R Z5660 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z6807 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),Z7677,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4889,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1860 100),Z5992,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2707 49),Z6972,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,(R Z7779 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z172,Z3847,Z172,Z172⟩,⟨(R u87 Z1168 87),(R Z5175 u106 106),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2135,Z6428,Z2135,Z2135⟩,⟨Z3006,Z7269,Z3006,Z3006⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4240 u20 20) u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1355,(R (R Z5300 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u38 Z2362 38),(R Z6631 u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3194,Z7593,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4748,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1511,(R Z5750 u96 96),Z1511,Z1511⟩,⟨(R u49 Z2547 49),(R Z6838 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,(R (R Z7705 u94 94) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4921 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u38 Z1925 38),Z6040,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2808 63),Z6995,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3641,Z7816,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7822 u104 104),(R u1 Z5 1)⟩,⟨Z907,(R (R Z4929 u20 20) u84 84),Z907,Z907⟩,⟨(R u38 Z1930 38),Z6063,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2834 127),(R Z7002 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u100 Z185 100),Z3861,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5181,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u10 Z2146 10),Z6448,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z3015 u106 106),(R (R Z7276 u104 104) u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R (R Z4252 u20 20) u84 84),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1369,(R (R Z5308 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2367,(R (R Z6647 u104 104) u118 118),Z2367,Z2367⟩,⟨Z3201,(R Z7598 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u10 Z682 10),(R Z4761 u106 106),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1516,(R Z5819 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2569 113),(R Z6846 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R (R Z7714 u94 94) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z5029 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1948 38),Z6172,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u24 Z2875 24),Z7026,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1267,(R (R Z5204 u20 20) u84 84),Z1267,Z1267⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6504 u94 94),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3073,(R Z7355 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u10 Z481 10),Z4484,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1398,Z5408,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6703 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),Z7631,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4783 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5842 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6882,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,Z7740,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1078 24),Z5051,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u38 Z2033 38),(R Z6228 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2932 49),Z7228,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4072,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1293,(R (R Z5243 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2319,Z6548,Z2319,Z2319⟩,⟨Z3110,(R Z7441 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),(R Z4652 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5577,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2515 49),(R Z6729 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z7651,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4856 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1796 100),Z5890,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2678,Z6936,Z2678,Z2678⟩,⟨Z3555,Z7763,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1094,Z5134,Z1094,Z1094⟩,⟨Z2105,(R Z6344 u118 118),Z2105,Z2105⟩,⟨Z2984,Z7249,Z2984,Z2984⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z4191 u20 20) u84 84),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1316,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1316,Z1316⟩,⟨Z2351,Z6600,Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z7577,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4716,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5706,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),Z6814,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7689 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z791 79),Z4898,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1874 38),(R Z6004 u104 104),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2744 113),(R Z6980 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R Z7797 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3680,(R (R Z7830 u104 104) u118 118),(R u1 Z14 1)⟩,⟨(R Z912 u84 84),(R (R Z4935 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u38 Z1934 38),Z6072,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2846 127),(R Z7009 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1197 24),Z5187,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u10 Z2156 10),Z6464,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u63 Z3024 63),Z7282,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4300,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R Z5312 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2384,Z6660,Z2384,Z2384⟩,⟨(R (R Z3225 u94 94) u118 118),Z7604,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u10 Z690 10),Z4766,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1523,Z5825,Z1523,Z1523⟩,⟨(R u113 Z2576 113),Z6860,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3418,(R (R Z7721 u94 94) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u23 23),Z5033,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1984,Z6195,Z1984,Z1984⟩,⟨(R (R Z2906 u104 104) u118 118),Z7035,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u38 Z262 38),Z3986,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1274,(R (R Z5222 u20 20) u84 84),Z1274,Z1274⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6525 u94 94) u118 118),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3092 u44 44),(R Z7363 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u10 Z485 10),Z4512,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1406,Z5518,Z1406,Z1406⟩,⟨Z2454,(R Z6711 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z7635 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4796,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5849 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6906 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z7745,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨Z1082,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1082,Z1082⟩,⟨Z2040,Z6244,Z2040,Z2040⟩,⟨(R u113 Z2947 113),Z7234,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,⟨Z1297,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1297,Z1297⟩,⟨Z2329,(R Z6561 u118 118),Z2329,Z2329⟩,⟨Z3115,(R Z7446 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u10 Z568 10),(R Z4672 u106 106),(R u10 Z568 10),(R u10 Z568 10)⟩,⟨Z1453,(R Z5606 u96 96),Z1453,Z1453⟩,⟨(R u49 Z2522 49),(R Z6757 u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3273 63),(R Z7665 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4877,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5963,Z1817,Z1817⟩,⟨(R u100 Z2687 100),(R Z6960 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3561,Z7767,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5144 u96 96),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2121,(R Z6407 u94 94),Z2121,Z2121⟩,⟨Z2990,Z7254,Z2990,Z2990⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4208 u20 20) u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R (R Z5293 u20 20) u84 84) u106 106),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2355,Z6615,Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R Z7585 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4733,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R (R Z5735 u96 96) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R Z6822 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z7694 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4902,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z6023 u118 118),Z1911,Z1911⟩,⟨(R u38 Z2765 38),(R Z6986 u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3619,(R Z7802 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,Z7839,(R u65 Z21 65)⟩,⟨Z917,(R Z4972 u106 106),Z917,Z917⟩,⟨(R u38 Z1938 38),Z6087,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z7014 u118 118),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R (R Z5194 u20 20) u84 84),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R Z2212 u44 44),Z6480,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7292 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4440,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1388 u95 95),(R Z5365 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2398 u102 102),(R Z6668 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),(R Z7612 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4771 u20 20) u84 84),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5832,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6865 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,(R (R Z7730 u94 94) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3733,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u87 Z1053 87),(R Z5039 u106 106),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2015,Z6204,Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7200 u118 118),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z275,(R Z4024 u106 106),Z275,Z275⟩,⟨Z1285,(R (R Z5229 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u108 Z2287 108),Z6535,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3097 u44 44),(R (R Z7381 u104 104) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4621 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1423,(R Z5559 u106 106),Z1423,Z1423⟩,⟨Z2478,Z6719,Z2478,Z2478⟩,⟨(R u127 Z3258 127),(R Z7640 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4823,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1754 100),Z5856,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2645,Z6913,Z2645,Z2645⟩,⟨Z3501,(R Z7750 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,(R (R Z5069 u20 20) u84 84),Z1086,Z1086⟩,⟨Z2050,Z6260,Z2050,Z2050⟩,⟨(R u113 Z2956 113),(R Z7238 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4140,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1301,(R (R Z5257 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2342,Z6568,Z2342,Z2342⟩,⟨Z3124,(R Z7451 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z590 u44 44),Z4680,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1471,Z5639,Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R Z6786 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),(R Z7670 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4885 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5987 u94 94),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2701 49),Z6968,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3579,Z7773,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3830,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5168,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2131 u106 106),Z6416,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2998,(R Z7263 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z390,(R (R (R Z4228 u20 20) u84 84) u106 106),Z390,Z390⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R (R Z5297 u20 20) u84 84) u106 106),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u38 Z2359 38),(R Z6623 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3184,Z7589,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z656 79),Z4743,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R Z5744 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2544 49),(R Z6835 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3341,(R Z7702 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4917,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),Z6028,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2773 38),Z6992,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3635,Z7812,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,Z7850,(R u65 Z25 65)⟩,⟨(R u87 Z960 87),Z4989,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z1942 38),(R Z6095 u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u24 Z2866 24),(R Z7019 u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R (R Z5200 u20 20) u84 84),Z1260,Z1260⟩,⟨(R u108 Z2219 108),(R Z6493 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3062 127),(R Z7343 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u10 Z472 10),Z4456,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1393 u95 95),Z5394,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6695 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7617 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R (R Z4777 u20 20) u84 84) u106 106),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u24 Z1623 24),(R Z5838 u106 106),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2606 49),Z6873,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3460,(R Z7734 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1064 87),Z5045,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z2027 u104 104),Z6220,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),(R Z7220 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z285,Z4036,Z285,Z285⟩,⟨Z1289,(R (R Z5233 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2300,Z6540,Z2300,Z2300⟩,⟨Z3106,(R Z7423 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),Z4636,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5568 u106 106),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R Z2504 u104 104),Z6723,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),(R Z7645 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4845,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),Z5863,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6922,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3522,Z7755,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1090 24),Z5074,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2086,(R Z6288 u118 118),Z2086,Z2086⟩,⟨Z2968,(R Z7244 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4168,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u10 Z1305 10),(R (R (R Z5263 u20 20) u84 84) u96 96),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2347,Z6580,Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R Z7486 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4700,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1493,(R Z5661 u96 96),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6808,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3316 u96 96),(R Z7683 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z785 79),Z4890,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5995,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2719 49),Z6974,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R (R Z7780 u104 104) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3848,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u87 Z1171 87),(R Z5177 u106 106),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2142,Z6436,Z2142,Z2142⟩,⟨Z3009,(R Z7270 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4242 u20 20) u84 84),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1362,(R (R Z5304 u20 20) u84 84),Z1362,Z1362⟩,⟨(R u38 Z2363 38),(R Z6632 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3195,Z7594,Z3195,Z3195⟩⟩,⟨⟨Z669,(R (R Z4751 u20 20) u84 84),Z669,Z669⟩,⟨Z1512,(R Z5751 u96 96),Z1512,Z1512⟩,⟨(R u49 Z2548 49),Z6840,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,(R Z7708 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4923 u20 20) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u38 Z1926 38),Z6052,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2811 63),Z6997,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,(R Z7817 u118 118),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R Z7827 u104 104),(R u1 Z8 1)⟩,⟨Z908,(R (R (R Z4930 u20 20) u84 84) u106 106),Z908,Z908⟩,⟨(R u38 Z1931 38),Z6064,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2837 127),Z7005,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3863,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5182,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2153,(R Z6452 u94 94),Z2153,Z2153⟩,⟨(R Z3016 u106 106),(R Z7277 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4260,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1370,(R (R Z5309 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u38 Z2368 38),(R (R Z6648 u104 104) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3209,Z7599,Z3209,Z3209⟩⟩,⟨⟨(R u10 Z683 10),Z4762,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1518,(R Z5820 u106 106),Z1518,Z1518⟩,⟨(R u113 Z2570 113),Z6847,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,(R (R Z7715 u94 94) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5030,Z1023,Z1023⟩,⟨Z1977,Z6184,Z1977,Z1977⟩,⟨(R u24 Z2877 24),Z7031,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1268,(R (R Z5205 u20 20) u84 84),Z1268,Z1268⟩,⟨(R u108 Z2274 108),(R (R Z6507 u94 94) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3075,Z7356,Z3075,Z3075⟩⟩,⟨⟨(R u10 Z482 10),Z4492,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1400,Z5412,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6704 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7632 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4785,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5843 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6883 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R Z7741 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1079 24),(R (R Z5057 u20 20) u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z2034 38),Z6231,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2940 113),Z7230,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4080 u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u10 Z1294 10),(R (R Z5244 u20 20) u84 84),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨Z2326,Z6555,Z2326,Z2326⟩,⟨(R u108 Z3111 108),(R (R Z7442 u94 94) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z562,(R Z4658 u106 106),Z562,Z562⟩,⟨(R (R Z1446 u84 84) u96 96),Z5578,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2516 49),Z6730,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3270 63),(R Z7653 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4857 u96 96),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u100 Z1797 100),Z5918,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2679 100),(R Z6939 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3557,(R Z7764 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5135,Z1095,Z1095⟩,⟨Z2107,Z6348,Z2107,Z2107⟩,⟨Z2987,(R Z7250 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z353,(R (R Z4192 u20 20) u84 84),Z353,Z353⟩,⟨Z1318,(R (R Z5288 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2352,(R Z6603 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z7578 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4720,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1499 u95 95),Z5707,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2537 113),(R Z6816 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,(R (R Z7690 u94 94) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z793 79),Z4899,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1879 38),Z6008,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2745 113),(R Z6982 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z7799 u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R Z7831 u104 104),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z4936 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1935 38),(R Z6075 u104 104),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7010,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3873,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1198 24),Z5189,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2157 u44 44),(R Z6467 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3025 63),(R Z7288 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4412,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,Z5337,Z1381,Z1381⟩,⟨Z2390,Z6663,Z2390,Z2390⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7605 u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z695,Z4767,Z695,Z695⟩,⟨Z1525,Z5826,Z1525,Z1525⟩,⟨(R u113 Z2577 113),(R Z6861 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3420,(R Z7722 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3721,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1048,(R Z5036 u106 106),Z1048,Z1048⟩,⟨Z1990,Z6196,Z1990,Z1990⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7036 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4006 u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1277,(R (R Z5223 u20 20) u84 84),Z1277,Z1277⟩,⟨(R u108 Z2278 108),(R (R Z6527 u94 94) u118 118),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3094 u44 44),(R Z7370 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4542 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1407,Z5529,Z1407,Z1407⟩,⟨(R Z2475 u44 44),(R Z6712 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7636 u94 94) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4815 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6908,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z7746 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1083,(R (R Z5065 u20 20) u84 84),Z1083,Z1083⟩,⟨(R u38 Z2044 38),Z6248,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2952 113),Z7235,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4112,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u10 Z1298 10),(R (R Z5254 u20 20) u84 84),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨Z2330,(R Z6563 u118 118),Z2330,Z2330⟩,⟨(R u108 Z3116 108),Z7447,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u10 Z576 10),Z4674,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1454,(R Z5625 u106 106),Z1454,Z1454⟩,⟨(R u49 Z2524 49),(R Z6762 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z7666,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4878,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5964,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2690 100),Z6961,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3572,(R Z7768 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3820,Z146,Z146⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5145 u96 96),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2122,(R Z6408 u94 94),Z2122,Z2122⟩,⟨Z2991,(R Z7255 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4210 u20 20) u84 84) u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1336 u94 94),(R (R (R Z5294 u20 20) u84 84) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u38 Z2356 38),Z6616,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3175,(R (R Z7586 u94 94) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4734 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R Z5738 u96 96),Z1504,Z1504⟩,⟨Z2541,(R Z6827 u118 118),Z2541,Z2541⟩,⟨Z3327,(R (R Z7695 u94 94) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4904 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z6024 u118 118),Z1912,Z1912⟩,⟨(R u38 Z2767 38),(R Z6989 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3620,Z7804,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,Z7841,(R u65 Z22 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z4976,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u38 Z1939 38),Z6088,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2859,Z7015,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R (R Z5195 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2214 u44 44),(R Z6487 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),Z7322,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u10 Z462 10),(R Z4444 u106 106),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R Z1389 u95 95),(R Z5370 u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6672,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),(R Z7614 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4772 u20 20) u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5833,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6866 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3451,(R Z7731 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1057,Z5042,Z1057,Z1057⟩,⟨Z2016,(R Z6207 u104 104),Z2016,Z2016⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z7215,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z276,Z4028,Z276,Z276⟩,⟨Z1286,(R (R Z5230 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6536,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3099,Z7387,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z543 79),(R Z4624 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1424,Z5561,Z1424,Z1424⟩,⟨(R Z2479 u44 44),(R Z6720 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z7641 u94 94) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4832,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5857,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2647,Z6914,Z2647,Z2647⟩,⟨Z3506,(R Z7751 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1087 24),(R (R Z5070 u20 20) u84 84),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2055 u36 36),Z6264,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2958 113),(R Z7239 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4144,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u10 Z1302 10),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2343,Z6572,Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R Z7471 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4684,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1473,Z5643,Z1473,Z1473⟩,⟨(R u113 Z2528 113),(R Z6791 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4886 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5988 u94 94),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2705 49),(R Z6969 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3589,(R Z7776 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3842,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5173 u106 106),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R Z2133 u106 106),(R Z6423 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3002,(R Z7265 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4232 u20 20) u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5298 u20 20) u84 84),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2360,(R Z6624 u118 118),Z2360,Z2360⟩,⟨Z3188,(R Z7590 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z657 79),(R Z4744 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,(R Z5747 u96 96),Z1509,Z1509⟩,⟨(R u49 Z2545 49),(R Z6836 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,(R (R Z7703 u94 94) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4918,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),Z6035,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2775,Z6993,Z2775,Z2775⟩,⟨Z3637,(R Z7813 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R Z7851 u118 118),(R u65 Z27 65)⟩,⟨(R u87 Z961 87),(R (R Z5005 u96 96) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u38 Z1943 38),(R Z6096 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2870,(R (R Z7020 u104 104) u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1262,Z1262⟩,⟨(R u108 Z2223 108),(R Z6495 u94 94),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3063 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u10 Z475 10),Z4460,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1394,Z5396,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6696 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7621 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4780 u20 20) u84 84),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1629,(R Z5839 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2608 49),Z6878,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3463,Z7735,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,Z5046,Z1074,Z1074⟩,⟨(R Z2028 u104 104),Z6223,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),Z7223,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z287,Z4038,Z287,Z287⟩,⟨Z1290,(R (R Z5234 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2314,(R Z6543 u104 104),Z2314,Z2314⟩,⟨(R u108 Z3107 108),(R Z7432 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4640,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5569 u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6724 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7646,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4847,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),Z5864,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6925 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3546,Z7756,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1091 24),Z5085,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2095,Z6292,Z2095,Z2095⟩,⟨Z2977,(R Z7245 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4180,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1306,(R (R (R Z5264 u20 20) u84 84) u96 96),Z1306,Z1306⟩,⟨Z2348,(R Z6595 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R Z7488 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4708,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5693,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),Z6810,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7685 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),Z4891,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5996,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2738 113),(R Z6975 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3598,(R Z7781 u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3854,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u87 Z1174 87),Z5178,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u10 Z2143 10),(R Z6441 u118 118),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R Z3012 u106 106),(R Z7272 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4244 u20 20) u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1363,(R (R Z5305 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2364,(R Z6639 u104 104),Z2364,Z2364⟩,⟨Z3196,(R Z7595 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z671,Z4754,Z671,Z671⟩,⟨Z1513,(R Z5752 u96 96),Z1513,Z1513⟩,⟨(R u49 Z2549 49),(R Z6841 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R Z7709 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4924 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1927 38),Z6056,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2814 63),Z6998,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,(R Z7819 u104 104),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30099 ok30099)
