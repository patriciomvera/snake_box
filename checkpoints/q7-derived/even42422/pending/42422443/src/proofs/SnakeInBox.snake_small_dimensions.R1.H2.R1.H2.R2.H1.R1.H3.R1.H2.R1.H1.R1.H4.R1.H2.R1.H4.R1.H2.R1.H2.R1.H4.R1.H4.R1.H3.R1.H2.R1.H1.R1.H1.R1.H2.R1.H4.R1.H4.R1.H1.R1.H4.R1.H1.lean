import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s30332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151745048604) (lf 57349) (lf 57349)) (node (lf 12416524425) (lf 123152819290140) (lf 12416524425) (lf 12416524425)) (node (lf 131405532717255) (lf 1004418178241675324) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039993) (lf 945846087204601892) (lf 2039993) (lf 2039993))) (node (node (lf 11342520453) (lf 136350381572208) (lf 11342520453) (lf 11342520453)) (node (lf 837769598262853778) (lf 9298113881832055013440) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832803989) (lf 6789140484234552836104) (lf 14832803989) (lf 14832803989)) (node (lf 8658067521) (lf 8707664936990316838954) (lf 8658067521) (lf 8658067521))) (node (node (lf 12013707411) (lf 8265105194513416765456) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 1004400582834143244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 8117306059743079727116) (lf 778331) (lf 778331)) (node (lf 3359031) (lf 8117414170323392626744) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 138551351017536) (lf 1237135) (lf 1237135)) (node (lf 14295801989) (lf 1004418176631062564) (lf 14295801989) (lf 14295801989)) (node (lf 16846250155) (lf 8707610881700160389140) (lf 16846250155) (lf 16846250155)) (lf 3424633))) (node (node (node (lf 1335435) (lf 1135014320159031342) (lf 1335435) (lf 1335435)) (node (lf 11476967565) (lf 8265069178910537269288) (lf 11476967565) (lf 11476967565)) (node (lf 7584096337) (lf 1062972120760156228) (lf 7584096337) (lf 7584096337)) (node (lf 14020102025499227553884) (lf 7748461263454904713252) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 15944059559947) (lf 783705503086903312) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 1008919573745631310) (lf 1499191) (lf 1499191)) (node (lf 8120967253) (lf 909801896485978120) (lf 8120967253) (lf 8120967253)) (node (lf 3195139) (lf 1062950674377408560) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 15033171996) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 1004423672578670604) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005126304) (lf 7305712370893166362636) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522881) (lf 8117504242315940200504) (lf 3522881) (lf 3522881))) (node (node (lf 123158188531856) (lf 136353804124246) (lf 123158188531856) (lf 123158188531856)) (node (lf 1630405) (lf 882798991828877354) (lf 1630405) (lf 1630405)) (node (lf 16040714415) (lf 7674647256766074994708) (lf 16040714415) (lf 16040714415)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 954870336271843392) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 7896071250339426730030) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953392339) (lf 945870277333106768) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980484285) (lf 7748542328248197529636) (lf 16980484285) (lf 16980484285))) (node (node (lf 11745222795) (lf 756683909751963664) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 630578720997998600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 7231970428395444469768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 945870276460675120) (lf 3457297) (lf 3457297))) (node (node (lf 12550627475) (lf 100067235512366) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 860290892853379092) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 7305793435686459179020) (lf 1990851) (lf 1990851)) (node (lf 3457359) (lf 8117504244514963456060) (lf 3457359) (lf 3457359))) (node (node (lf 88859811120682653817520134) (lf 981877083783626780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 129755190755376) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315699) (lf 7748479269057321205780) (lf 16846315699) (lf 16846315699)) (lf 11275624488))) (node (node (node (lf 13355835527) (lf 1008922875703066708) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 7822284280641524072506) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933397) (lf 7231754255613330292744) (lf 5704933397) (lf 5704933397)) (node (lf 2105583) (lf 7231925408891845099558) (lf 2105583) (lf 2105583))) (node (node (lf 114908697059469) (lf 837748703044780048) (lf 114908697059469) (lf 114908697059469)) (node (lf 11511308769138242404392) (lf 945830694914506760) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725987057693) (lf 6567707499954620760076) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260709) (lf 7748515314347014651954) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 12214730806) (lf 270351) (lf 270351)) (node (lf 141300197728441) (lf 1004393987374891044) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 8707809035685718540300) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 8707800060372300988486) (lf 3408225) (lf 3408225))) (node (node (lf 22542605918217) (lf 105560632983580) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787917) (lf 882810542673657912) (lf 6241787917) (lf 6241787917)) (node (lf 16712130791) (lf 8707800032884510294036) (lf 16712130791) (lf 16712130791)) (lf 15033983072)))) (node (node (node (node (lf 155655) (lf 13087146012) (lf 155655) (lf 155655)) (node (lf 10994736874783047434250) (lf 6862972514117985091624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297862) (lf 891820491177246788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389615675) (lf 6936777502612443775012) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033271307) (lf 95667175669776) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 9150566950839874437184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839151175) (lf 8117306057544056471560) (lf 5839151175) (lf 5839151175)) (node (lf 8657969249) (lf 828760191729549360) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013756563) (lf 1008885488885170192) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 882810539720867852) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 8707610877302113878028) (lf 1827035) (lf 1827035)) (node (lf 3277113) (lf 7674728341350577111096) (lf 3277113) (lf 3277113))) (node (node (lf 1826959) (lf 123159127523406) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 122606686961702) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194661) (lf 801722100888240148) (lf 7584194661) (lf 7584194661)) (lf 3219847))) (node (node (node (lf 1089541) (lf 100066497790006) (lf 1089541) (lf 1089541)) (node (lf 15906201741) (lf 8265105207707556298792) (lf 15906201741) (lf 15906201741)) (node (lf 15101206735) (lf 990900782491205702) (lf 15101206735) (lf 15101206735)) (node (lf 14020102025498287898684) (lf 7453331372673524531236) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 9887580933094851559428) (lf 1008885487810871312) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855654) (lf 1008922872280514644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104575551798932480008470554) (lf 6789203534629336137736) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3293443) (lf 990895278289027120) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 95668786282536) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 860277698713649172) (lf 4094124061) (lf 4094124061)) (node (lf 942181) (lf 7305739392490930634764) (lf 942181) (lf 942181)) (node (lf 3260741) (lf 8707854095871248138296) (lf 3260741) (lf 3260741))) (node (node (lf 1351843) (lf 136354072559706) (lf 1351843) (lf 1351843)) (node (lf 14027366537) (lf 105015708942384) (lf 14027366537) (lf 14027366537)) (node (lf 13577380161132323242032) (lf 6936804515414115024916) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 756694357259911184))) (node (node (node (lf 11074117765) (lf 105564055928896) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122137102) (lf 9298023799943902789678) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410819158163) (lf 1062972121565462608) (lf 120410819158163) (lf 120410819158163)) (node (lf 1056891) (lf 8117504231320823922724) (lf 1056891) (lf 1056891))) (node (node (lf 13892968591) (lf 6862972500923845558288) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 1004392885984198664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 8707709954294892953608) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 1062964968028782640) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 116559910174766) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 1004410478975811604) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 8117450174931155845132) (lf 7315693605) (lf 7315693605)) (node (lf 3195219) (lf 7674737355146901635140) (lf 3195219) (lf 3195219))) (node (node (lf 100616656707719) (lf 864786790262095900) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315529803) (lf 1004406082942500914) (lf 7315529803) (lf 7315529803)) (node (lf 16980533461) (lf 7453367392674450538516) (lf 16980533461) (lf 16980533461)) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 117658683834454) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416572945) (lf 8265096210403906191418) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820741) (lf 8707493781512778776584) (lf 6241820741) (lf 6241820741)) (node (lf 2056431) (lf 8707709970787567370278) (lf 2056431) (lf 2056431))) (node (node (lf 720655664502898824) (lf 864770300809052176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136902151184553) (lf 1062954524547579912) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369885) (lf 7305577262904345001996) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 8707755013380910923826) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 117660227125306) (lf 778267) (lf 778267)) (node (lf 1153027620231151776) (lf 1004400584444756004) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2039977) (lf 6567779561946705330196) (lf 2039977) (lf 2039977)) (node (lf 3514795) (lf 8707854105766852788298) (lf 3514795) (lf 3514795))) (node (node (lf 31339370061861) (lf 981897974504865820) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315431437) (lf 1004413779926663224) (lf 7315431437) (lf 7315431437)) (node (lf 16577880247) (lf 6789149506826970382372) (lf 16577880247) (lf 16577880247)) (lf 1597552)))) (node (node (node (node (lf 1138821) (lf 819747502097350696) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 783718701655769128) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 1004413780731969604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599003) (lf 7748434241857140441124) (lf 16980599003) (lf 16980599003))) (node (node (lf 11476770955) (lf 113259361976336) (lf 11476770955) (lf 11476770955)) (node (lf 4094058533) (lf 1116998268758130752) (lf 4094058533) (lf 4094058533)) (node (lf 1108007568553951430) (lf 6789149491433807593480) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050849) (lf 1062947375842476080) (lf 17249050849) (lf 17249050849))) (node (node (lf 1220629) (lf 11677319196) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 909832137485139980) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321745) (lf 846753699786522636) (lf 6510321745) (lf 6510321745)) (node (lf 3506491) (lf 7453376419664914595896) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 117661971955796) (lf 4362346525) (lf 4362346525)) (node (lf 14430101703) (lf 882796792805621798) (lf 14430101703) (lf 14430101703)) (node (lf 1957999) (lf 909808493555744788) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 4630585349) (lf 927848738104918074) (lf 4630585349) (lf 4630585349)) (node (lf 15906349197) (lf 6863008546213539004462) (lf 15906349197) (lf 15906349197)) (node (lf 123159329751184) (lf 1004417079669555274) (lf 123159329751184) (lf 123159329751184)) (node (lf 139105067180253) (lf 7305793448880598712356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1171471) (lf 6715371526736136437776) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 1008923971792142422) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 6936804508817045258248) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227913) (lf 945863679390810160) (lf 3227913) (lf 3227913))) (node (node (lf 14429905047) (lf 113260972589096) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 860280997248581652) (lf 8389140541) (lf 8389140541)) (node (lf 942115) (lf 8117396131735627300876) (lf 942115) (lf 942115)) (node (lf 3211591) (lf 7748515319844572790844) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 107758515421232) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188794928) (lf 7674674278363839266836) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 927831143100301328))) (node (node (node (lf 13221798021) (lf 1135014321366990912) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971407) (lf 1116988373153480750) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 1062970465587003455) (lf 133605361344659) (lf 133605361344659)) (node (lf 1007727) (lf 765703199339659302) (lf 1007727) (lf 1007727))) (node (node (lf 26939175837705) (lf 8264925050528321617936) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639543) (lf 860288693024784392) (lf 8120639543) (lf 8120639543)) (node (lf 6241869909) (lf 8707745983091911983112) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 7674674294856513683506) (lf 3473693) (lf 3473693))) (node (node (lf 51131384569877) (lf 11677859886) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 936830092729516052) (lf 1581121) (lf 1581121)) (node (lf 1958119) (lf 8707754992490189996044) (lf 1958119) (lf 1958119)) (node (lf 3211609) (lf 8117477227315245695044) (lf 3211609) (lf 3211609))) (node (node (lf 6715398561535624495238) (lf 864793387331960860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5033730061) (lf 1004411580500721714) (lf 5033730061) (lf 5033730061)) (node (lf 16644980948) (lf 8707745989688981749780) (lf 16644980948) (lf 16644980948)) (lf 13087801408))) (node (node (node (lf 1188972292462395396) (lf 119859854573658) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11216124826914795094032) (lf 9298167921729048674362) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785989) (lf 6567707497755597504520) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023647) (lf 7674755353052736733222) (lf 2023647) (lf 2023647))) (node (node (lf 936836693155233928) (lf 7896134284241535614992) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136351858475176) (lf 1004384090159480844) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218709) (lf 8707529812508821061644) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195179) (lf 8707800049377184710706) (lf 3195179) (lf 3195179))) (node (node (lf 1319063) (lf 138550948364346) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 1004406082002976804) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 7305649324896429572116) (lf 7181262891) (lf 7181262891)) (lf 3408241)) (node (node (lf 101716168335525) (lf 981901273039798300) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197556295) (lf 990893079467360312) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150697582724241866934) (lf 6789167521225479897124) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 92369915805724)))) (node (node (node (node (lf 1138823) (lf 1134999476013858856) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 7822284270745919422504) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436465169) (lf 990899676537126980) (lf 5436465169) (lf 5436465169)) (node (lf 16846250203) (lf 7231952429390097743908) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476885643) (lf 123154966773776) (lf 11476885643) (lf 11476885643)) (node (lf 4094107669) (lf 954876378217087054) (lf 4094107669) (lf 4094107669)) (node (lf 9076798001593970114710) (lf 8707610875103090622472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 909828284765110320) (lf 17248821441) (lf 17248821441))) (node (node (lf 10000416900) (lf 13825064988) (lf 10000416900) (lf 10000416900)) (node (lf 9224227824150620029098) (lf 1004417075508805644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345474209) (lf 990868890009862156) (lf 141302345474209) (lf 141302345474209)) (node (lf 3408193) (lf 7748542339243313807416) (lf 3408193) (lf 3408193))) (node (node (lf 6510092321) (lf 138552693194836) (lf 6510092321) (lf 6510092321)) (node (lf 14430036103) (lf 122606955397162) (lf 14430036103) (lf 14430036103)) (node (lf 16040943823) (lf 6789203541226405904404) (lf 16040943823) (lf 16040943823)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 1008913531397734458) (lf 2483200005) (lf 2483200005)) (node (lf 129754989936780) (lf 9150404811357684154414) (lf 129754989936780) (lf 129754989936780)) (node (lf 102157552558725185994768402) (lf 1004423676739420234) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249050813) (lf 8117450188125295378468) (lf 17249050813) (lf 17249050813))) (node (node (lf 9731956875) (lf 7822176171160722800656) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669463) (lf 9150593986731289870426) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 7674674271766769500168) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244301) (lf 1062958370958917680) (lf 3244301) (lf 3244301))) (node (node (lf 1946378251) (lf 123156577386536) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472891) (lf 860285395295158292) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 7453331359479384997900) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 7674755365147364638780) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 783718697226534940) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 122609505796144) (lf 129207314768011) (lf 129207314768011)) (node (lf 2056435) (lf 7231970434992514236436) (lf 2056435) (lf 2056435)) (lf 1116999919636250640))) (node (node (node (lf 4764803079) (lf 113260637323342) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 9298023804341949300790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 6124949611188743929864) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 909407) (lf 891803990382477350) (lf 909407) (lf 909407))) (node (node (lf 44533509398537) (lf 7084369458605781860368) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543145) (lf 909832137216704520) (lf 4362543145) (lf 4362543145)) (node (lf 6510321749) (lf 8117504215927661133832) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 8707709977384637136946) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280076) (lf 113261912113206) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 990873288258060308) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 8707773006888699510796) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 8707809066472044118084) (lf 3473755) (lf 3473755))) (node (node (lf 8486322024707295297670) (lf 1116994970222805020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787973) (lf 990889780932476978) (lf 6241787973) (lf 6241787973)) (node (lf 8121147479) (lf 7748542319452104507412) (lf 8121147479) (lf 8121147479)) (lf 14362632278))) (node (node (node (lf 9731907719) (lf 123158389456992) (lf 9731907719) (lf 9731907719)) (node (lf 102816619585683) (lf 8043735284817523802176) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 7674512142180183867400) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445859000902036996286) (lf 936842186350526506) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570207763) (lf 7896161305839299887120) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 747674510333100044) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944788) (lf 7305649320498383061004) (lf 138553297944788) (lf 138553297944788)) (node (lf 3506479) (lf 7305757431078695960632) (lf 3506479) (lf 3506479))) (node (node (lf 1269911) (lf 119859653066816) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 891802892548751396) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 8707601874500905631764) (lf 15906726059) (lf 15906726059)) (lf 3539313)) (node (node (lf 11342766217) (lf 981902372551442460) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300615) (lf 882808887433527356) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130745) (lf 882795691481890852) (lf 16712130745) (lf 16712130745)) (lf 107215269134364))))) (node (node (node (node (node (lf 90117) (lf 123156241842204) (lf 90117) (lf 90117)) (node (lf 828755251310133384) (lf 1135030259721961500) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 113813078204559) (lf 990896933999181884) (lf 113813078204559) (lf 113813078204559)) (node (lf 17249018041) (lf 990882084149395492) (lf 17249018041) (lf 17249018041))) (node (node (lf 11342585993) (lf 136352529055856) (lf 11342585993) (lf 11342585993)) (node (lf 1089973376620322978) (lf 8043744292016778559552) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14295802005) (lf 6936714436824497684488) (lf 14295802005) (lf 14295802005)) (node (lf 8658034801) (lf 7674674290458467172394) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161191059) (lf 963849492611383312) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 860288693293219852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 8707601870102859120652) (lf 778327) (lf 778327)) (node (lf 3424567) (lf 8707709980683172020280) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 116562057658446) (lf 1564823) (lf 1564823)) (node (lf 116561454579844) (lf 990896932388569124) (lf 116561454579844) (lf 116561454579844)) (node (lf 15772246187) (lf 6789167512429386874900) (lf 15772246187) (lf 15772246187)) (lf 3449251))) (node (node (node (lf 1597579) (lf 864791194952532022) (lf 1597579) (lf 1597579)) (node (lf 15906201765) (lf 927833889731887144) (lf 15906201765) (lf 15906201765)) (node (lf 6510223377) (lf 1004413780866187334) (lf 6510223377) (lf 6510223377)) (node (lf 14020102025499227553852) (lf 8117396144929766834212) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1140957195) (lf 837748699420655632) (lf 1140957195) (lf 1140957195)) (node (lf 31339772796967) (lf 8265105231896812109908) (lf 31339772796967) (lf 31339772796967)) (node (lf 189122443133012) (lf 936823494652854280) (lf 189122443133012) (lf 189122443133012)) (node (lf 3219847) (lf 882808885621522480) (lf 3219847) (lf 3219847))) (node (node (lf 14228299908) (lf 917532) (lf 14228299908) (lf 14228299908)) (node (lf 4362575931) (lf 1062954524816015372) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564843680) (lf 8707664920497642422284) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3547567) (lf 8707800052675719594040) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 138552827412566) (lf 303139) (lf 303139)) (node (lf 1712327) (lf 945849386612178986) (lf 1712327) (lf 1712327)) (node (lf 1076488969238724782) (lf 7748434233061047418900) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 10939924496))) (node (node (node (lf 11074084997) (lf 981891934036115520) (lf 11074084997) (lf 11074084997)) (node (lf 26941189349391) (lf 8265006131814288850990) (lf 26941189349391) (lf 26941189349391)) (node (lf 133605092925651) (lf 990906273606893648) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980353213) (lf 8117477209723059650596) (lf 16980353213) (lf 16980353213))) (node (node (lf 13892706443) (lf 9150341744470226436112) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 666607518017028104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 7305757404690416893960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 990906273405468720) (lf 3490065) (lf 3490065))) (node (node (lf 14698111123) (lf 102266258800686) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 1004406080929234964) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 7453367388276404027404) (lf 1990819) (lf 1990819)) (node (lf 3490127) (lf 8707800054874742849596) (lf 3490127) (lf 3490127))) (node (node (lf 100617059377319) (lf 92366493253660) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 860288695843356722) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 8117414150532183326740) (lf 16309182643) (lf 16309182643)) (lf 13087604776))) (node (node (node (lf 11208417415) (lf 981902379597906006) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 8265006138411358617658) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132995625029) (lf 7453115184498247565320) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105567) (lf 6936804525309719674918) (lf 2105567) (lf 2105567))) (node (node (lf 88520417976457) (lf 7822284257551779889168) (lf 88520417976457) (lf 88520417976457)) (node (lf 106115288719529) (lf 990896930509520904) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369941) (lf 6789068428839538032652) (lf 8389369941) (lf 8389369941)) (node (lf 3309861) (lf 8117450195821876772914) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 136351656640566) (lf 778273) (lf 778273)) (node (lf 869299194305118368) (lf 860280998322323492) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2040039) (lf 8707854071681992327180) (lf 2040039) (lf 2040039)) (node (lf 3440993) (lf 8117504252211544850506) (lf 3440993) (lf 3440993))) (node (node (lf 31339370061863) (lf 1135012667535654940) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315529741) (lf 1004410481391730744) (lf 7315529741) (lf 7315529741)) (node (lf 16712130775) (lf 8707809040083765051412) (lf 16712130775) (lf 16712130775)) (lf 917539)))) (node (node (node (node (lf 155659) (lf 138549404860444) (lf 155659) (lf 155659)) (node (lf 10994736881380117200906) (lf 7084333443002902364200) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191291231262545068174) (lf 891820484734795844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255135803) (lf 7231925407792333471780) (lf 8255135803) (lf 8255135803))) (node (node (lf 5033517067) (lf 100065222246416) (lf 5033517067) (lf 5033517067)) (node (lf 4094107699) (lf 9298140903429819285568) (lf 4094107699) (lf 4094107699)) (node (lf 5839151127) (lf 8707601867903835865096) (lf 5839151127) (lf 5839151127)) (node (lf 8657969217) (lf 846774590507466800) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161240211) (lf 9298167898639304491024) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 882782499154460684) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 7674611223571009454092) (lf 1827031) (lf 1827031)) (node (lf 3359035) (lf 7748515317645549535288) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 13825343566) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 860285396503117862) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389533805) (lf 828743699055116308) (lf 8389533805) (lf 8389533805)) (lf 3375485))) (node (node (node (lf 872488965) (lf 864793393975787578) (lf 872488965) (lf 872488965)) (node (lf 12684927117) (lf 1008898683024703528) (lf 12684927117) (lf 12684927117)) (node (lf 14027448465) (lf 1004423676470984774) (lf 14027448465) (lf 14027448465)) (node (lf 16980599021) (lf 7674692301558441803812) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731940491) (lf 79172353622032) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407855638) (lf 8265123247394833252438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 7231925392399170682888) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 1062952873400696880) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 100066832859176) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 1004392886789505044) (lf 8389107771) (lf 8389107771)) (node (lf 827427) (lf 7453313345080875483148) (lf 827427) (lf 827427)) (node (lf 3293509) (lf 7305793462074738245692) (lf 3293509) (lf 3293509))) (node (node (lf 1368227) (lf 138553095848026) (lf 1368227) (lf 1368227)) (node (lf 1613961) (lf 105015977410608) (lf 1613961) (lf 1613961)) (node (lf 13577312605488510795824) (lf 7231952420594004721684) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 819744752043212816))) (node (node (node (lf 13221601413) (lf 107215269527616) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 954858786031042606) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133604958691475) (lf 990907379560972370) (lf 133604958691475) (lf 133604958691475)) (node (lf 1056879) (lf 8707800041680603316260) (lf 1056879) (lf 1056879))) (node (node (lf 7600842263877932630150) (lf 7084333429808762830864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 122604673695752) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 7453367386077380771848) (lf 6510321755) (lf 6510321755)) (node (lf 3326229) (lf 1062970465587003440) (lf 3326229) (lf 3326229))) (node (node (lf 981886983751221386) (lf 117659421818926) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564859) (lf 891794096455729172) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 8707745985290935238668) (lf 6778560549) (lf 6778560549)) (node (lf 3277139) (lf 8707755023276515573828) (lf 3277139) (lf 3277139))) (node (node (lf 127005875314855) (lf 1008901980485435420) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436432397) (lf 882810542271004722) (lf 5436432397) (lf 5436432397)) (node (lf 16980582613) (lf 7674728321559367811092) (lf 16980582613) (lf 16980582613)) (lf 13087719478))) (node (node (node (lf 1122313) (lf 1135024766928781398) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 954865383100809274) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820693) (lf 6051198663690790535176) (lf 6241820693) (lf 6241820693)) (node (lf 2056415) (lf 7674728331454972461094) (lf 2056415) (lf 2056415))) (node (node (lf 7674566190327676371080) (lf 9150449830861283524624) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105565532897448) (lf 1062924286098661384) (lf 105565532897448) (lf 105565532897448)) (node (lf 123709890978005) (lf 7453151215494289850380) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227943) (lf 8707773027779420438578) (lf 3227943) (lf 3227943))) (node (node (lf 778263) (lf 123157785346106) (lf 778263) (lf 778263)) (node (lf 1153027620231119008) (lf 860288694903832612) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16644882600) (lf 6789140490831622602772) (lf 16644882600) (lf 16644882600)) (node (lf 3539297) (lf 8117513262709334491216) (lf 3539297) (lf 3539297))) (node (node (lf 26940786647049) (lf 1008919572671741980) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315628045) (lf 936853738202202168) (lf 7315628045) (lf 7315628045)) (node (lf 16577781975) (lf 7674593222366639472676) (lf 16577781975) (lf 16577781975)) (lf 16644333688)))) (node (node (node (node (lf 1204357) (lf 837761900606865448) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 8264961092519480180776) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 936856481008582724) (lf 1712209) (lf 1712209)) (node (lf 16980598971) (lf 8117369123332002562084) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624254603) (lf 116557896908816) (lf 13624254603) (lf 13624254603)) (node (lf 4094058517) (lf 1135012667536048192) (lf 4094058517) (lf 4094058517)) (node (lf 999917328870719638) (lf 6936723444023752441864) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050817) (lf 846777889042399280) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946329107) (lf 12214255644) (lf 1946329107) (lf 1946329107)) (node (lf 138001260109995) (lf 909804096918732812) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 882782497342357516) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522875) (lf 7674737348549831868472) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 123159530176596) (lf 6509830173) (lf 6509830173)) (node (lf 15503843527) (lf 909818390569893926) (lf 15503843527) (lf 15503843527)) (node (lf 7584211023) (lf 936830091722620948) (lf 7584211023) (lf 7584211023)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 963877535123947578) (lf 1409392645) (lf 1409392645)) (node (lf 103365502861452) (lf 7084369475098456277038) (lf 103365502861452) (lf 103365502861452)) (node (lf 1728595) (lf 945866978798223434) (lf 1728595) (lf 1728595)) (node (lf 139105067049149) (lf 7453367401470543560740) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3154255887) (lf 6862945479326081286160) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 9150593984532266614870) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 7231952413996934955016) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260681) (lf 990899676335603760) (lf 3260681) (lf 3260681))) (node (node (lf 963870385950048390) (lf 116559507521576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311901) (lf 1004396185324437524) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 8117450201319434911804) (lf 3227975) (lf 3227975))) (node (node (lf 10773348921001831055364) (lf 16643981424) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107553867) (lf 111063492804656) (lf 6107553867) (lf 6107553867)) (node (lf 1990771) (lf 7748461254658811691028) (lf 1990771) (lf 1990771)) (lf 981874338628845584))) (node (node (node (lf 7231862348606289805445) (lf 981897979403911246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 1135002771931398190) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056162730178) (lf 1062970471157170268) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1007711) (lf 828753594659766310) (lf 1007711) (lf 1007711))) (node (node (lf 44531361882121) (lf 783705507516235792) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558569) (lf 1004406080123928584) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369947) (lf 7674755336560062316552) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 8707691962986127622194) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569869) (lf 136351119769646) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222010417) (lf 945837291984273428) (lf 35738222010417) (lf 35738222010417)) (node (lf 2023655) (lf 7674755338759085572108) (lf 2023655) (lf 2023655)) (node (lf 3277145) (lf 8707773037675025088580) (lf 3277145) (lf 3277145))) (node (node (lf 8486322024707362447522) (lf 954865381221548060) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628107) (lf 936846585403932722) (lf 7315628107) (lf 7315628107)) (node (lf 16913416404) (lf 7453376399873705295892) (lf 16913416404) (lf 16913416404)) (lf 13825761358))) (node (node (node (lf 1188972292932182022) (lf 1117012567442522202) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1466419) (lf 7822347334334842257472) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 6789068426640514777096) (lf 14832804051) (lf 14832804051)) (node (lf 2023615) (lf 8707773021182350671910) (lf 2023615) (lf 2023615))) (node (node (lf 936836693155217544) (lf 8265069165716397735952) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1116998273120780456) (lf 860277698176778252) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 123160135155924) (lf 738667307924226060) (lf 123160135155924) (lf 123160135155924)) (node (lf 3244331) (lf 8707809056576439468082) (lf 3244331) (lf 3244331))) (node (node (lf 1319055) (lf 113262583201856) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 882810541331480612) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 7674584206371291693076) (lf 16040960235) (lf 16040960235)) (lf 3457393)) (node (node (lf 92919941079177) (lf 1008922871206674460) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465414) (lf 1062954527768805432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2039929) (lf 801730896981262372) (lf 2039929) (lf 2039929)) (lf 100066497314844)))) (node (node (node (node (lf 1204359) (lf 864786796906020910) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 8265006128515753967656) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192783) (lf 1004423676336767044) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846250171) (lf 7305739405685070168100) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624369291) (lf 9664593936) (lf 13624369291) (lf 13624369291)) (node (lf 3825508373) (lf 8043744299713359953998) (lf 3825508373) (lf 3825508373)) (node (lf 6510272597) (lf 828737101985349640) (lf 6510272597) (lf 6510272597)) (node (lf 1157563659344150720) (lf 936849882931986480) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 116558232961156) (lf 14227767324) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 945832893937762316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564942032) (lf 1062926485121531916) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 8117477220718175928376) (lf 3440961) (lf 3440961))) (node (node (lf 12953329809) (lf 119861129461846) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 860285396771553322) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 7231925398996240449556) (lf 16040943791) (lf 16040943791)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 102265521045562) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877562298508) (lf 7084387489496965791790) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 102158438002440724053245970) (lf 1062960575552520266) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141304224653533) (lf 8707745998485074772004) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9731956871) (lf 7895963147455695224848) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 107764958093380) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7748461248061741924360) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 936859778536783920) (lf 3260685) (lf 3260685))) (node (node (lf 3959660571) (lf 11275206696) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 1004400583371014164) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 7674692288364302270476) (lf 1990891) (lf 1990891)) (node (lf 3244363) (lf 7748542341442337062972) (lf 3244363) (lf 3244363))) (node (node (lf 30239724216359) (lf 837761893560287260) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212802) (lf 122609640030256) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990867) (lf 7305757411287486660628) (lf 1990867) (lf 1990867)) (lf 1134996725959720976))) (node (node (node (lf 4765048839) (lf 1117005970372755534) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 9150539923744552026166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 6567671468958578475016) (lf 1744981) (lf 1744981)) (node (lf 115457138689183988937637950) (lf 936839987327270950) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 82209907356971112272592904) (lf 819734304535265296) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120705081) (lf 909801897895477256) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 8707800026287440527368) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522847) (lf 7305793456577180106802) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663780156267462668) (lf 116560447045686) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288176160) (lf 1062954525352886292) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 7748569336651822268428) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 8707854102468317904964) (lf 3490139) (lf 3490139))) (node (node (lf 1384489) (lf 1135009369000722460) (lf 1384489) (lf 1384489)) (node (lf 7315529797) (lf 1062954527366152242) (lf 7315529797) (lf 7315529797)) (node (lf 8121147447) (lf 8117477200926966628372) (lf 8121147447) (lf 8121147447)) (lf 14362894422))) (node (node (node (lf 11342520455) (lf 1117015863829921888) (lf 11342520455) (lf 11342520455)) (node (lf 133603213631667) (lf 8265096213702441074752) (lf 133603213631667) (lf 133603213631667)) (node (lf 14295916693) (lf 8707529810309797806088) (lf 14295916693) (lf 14295916693)) (node (lf 8658067577) (lf 1062942977795948586) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570453523) (lf 8265096187314162008080) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 105012756086796) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553499295956) (lf 7453223273088327909388) (lf 138553499295956) (lf 138553499295956)) (node (lf 3244337) (lf 7453331383668640809016) (lf 3244337) (lf 3244337))) (node (node (lf 1269903) (lf 123158187999296) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 1004411579561197604) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 747678905225494548) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 101716168319113) (lf 1008923970718318620) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967755) (lf 1004410481660166204) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130745) (lf 891802890870849572) (lf 16712130745) (lf 16712130745)) (lf 113260637044764))))) (node (node (node (node (node (lf 155653) (lf 123158389325852) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 138546787516444) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 990895278490615868) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056315) (lf 1062939679261065252) (lf 2056315) (lf 2056315))) (node (node (lf 756683911430455428) (lf 9663905808) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1089971177395601554) (lf 8265105220901695832128) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990909030104334484) (lf 7231862342004387381256) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658034785) (lf 8117414162626811232298) (lf 8658034785) (lf 8658034785))) (node (node (lf 12013723795) (lf 9298122862643030704144) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 860290892316508172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 7231871351402665394188) (lf 778319) (lf 778319)) (node (lf 3506487) (lf 7305793459875714990136) (lf 3506487) (lf 3506487))) (node (node (lf 1826967) (lf 117661569302606) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1004423674189283364) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 6936741465019331723284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473785))) (node (node (node (lf 1597587) (lf 927841589735833654) (lf 1597587) (lf 1597587)) (node (lf 12684976269) (lf 954855487496159272) (lf 12684976269) (lf 12684976269)) (node (lf 7583965201) (lf 936857580520210502) (lf 7583965201) (lf 7583965201)) (node (lf 14020102025499227422780) (lf 8707691955289546227748) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1946263563) (lf 864770297587531792) (lf 1946263563) (lf 1946263563)) (node (lf 30239992635415) (lf 963886876006727764) (lf 30239992635415) (lf 30239992635415)) (node (lf 189124053745748) (lf 990866690986606600) (lf 189124053745748) (lf 189124053745748)) (node (lf 3260675) (lf 909830483788398640) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 16643981340) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 1062926485121916940) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 6936804511016068513804) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 8117513249515194957880) (lf 3178821) (lf 3178821))) (node (node (lf 319523) (lf 123159932829786) (lf 319523) (lf 319523)) (node (lf 1630345) (lf 105015306240048) (lf 1630345) (lf 1630345)) (node (lf 62129722499121) (lf 8117369114535909539860) (lf 62129722499121) (lf 62129722499121)) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 1008911880586788928) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 864786793483468846) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211795902611) (lf 1004423677142073424) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104127525053) (lf 8707773020082839044132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745222791) (lf 9297915697060171284496) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 1004384089891045384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 7674692286165279014920) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522833) (lf 1062963868517138480) (lf 3522833) (lf 3522833))) (node (node (lf 12550627467) (lf 105564793733166) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 882810540257738772) (lf 516151) (lf 516151)) (node (lf 1089999768120737954) (lf 7674728317161321299980) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3539279) (lf 8707854098070271393852) (lf 3539279) (lf 3539279))) (node (node (lf 96218610196615) (lf 1134999473395925020) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436432453) (lf 1004403883919212594) (lf 5436432453) (lf 5436432453)) (node (lf 16980582643) (lf 8707709960891962720276) (lf 16980582643) (lf 16980582643)) (lf 11678277678))) (node (node (node (lf 13355901063) (lf 1008923975214694486) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446959) (lf 864793390553235514) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995624981) (lf 7674476113383164837896) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105535) (lf 7674674288259443916838) (lf 2105535) (lf 2105535))) (node (node (lf 114908697043081) (lf 7896071233846752313360) (lf 114908697043081) (lf 114908697043081)) (node (lf 136902151184567) (lf 990866691188293640) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 6936642381429482881036) (lf 6241820701) (lf 6241820701)) (node (lf 3326245) (lf 8707746006181656166450) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 105565599039546) (lf 221207) (lf 221207)) (node (lf 1153027620231151800) (lf 105014366699556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16711999657) (lf 6125057704176870785044) (lf 16711999657) (lf 16711999657)) (node (lf 3473761) (lf 8707800062571324244042) (lf 3473761) (lf 3473761))) (node (node (lf 26940786663433) (lf 954876376337989660) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628101) (lf 891817741928415288) (lf 7315628101) (lf 7315628101)) (node (lf 16712130743) (lf 8707854076080038838292) (lf 16712130743) (lf 16712130743)) (lf 1335408)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 7822203205952626606120) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297806) (lf 909834889686761540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980599027) (lf 7305712384087305895972) (lf 16980599027) (lf 16980599027))) (node (node (lf 9597722763) (lf 102264245534736) (lf 9597722763) (lf 9597722763)) (node (lf 3825623077) (lf 1008911877164236864) (lf 3825623077) (lf 3825623077)) (node (lf 135804116164807) (lf 747672308155727880) (lf 135804116164807) (lf 135804116164807)) (node (lf 8657838145) (lf 882803388063301680) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161436819) (lf 1116971880479064080) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 1004410478438940684) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 801717702841729036) (lf 1827023) (lf 1827023)) (node (lf 3391803) (lf 8117450199120411656248) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 136353267253326) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 860288695038050342) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 846758097833033748) (lf 16980484331) (lf 16980484331)) (lf 3391869))) (node (node (node (lf 1409359877) (lf 878307492936286266) (lf 1409359877) (lf 1409359877)) (node (lf 15906349221) (lf 9150593959243499175976) (lf 15906349221) (lf 15906349221)) (node (lf 123709085573265) (lf 1062958370959122502) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980599005) (lf 8117414159328276348964) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731940485) (lf 1134986279256293392) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730988573316399126) (lf 981902374027870294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 7674647250169005228040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 909834881834975280) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 102265856147496) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 860278798225293332) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 7674674273965792755724) (lf 876647) (lf 876647)) (node (lf 3342661) (lf 7453367414664683094076) (lf 3342661) (lf 3342661))) (node (node (lf 1400995) (lf 15033303136) (lf 1400995) (lf 1400995)) (node (lf 1712265) (lf 122608163455024) (lf 1712265) (lf 1712265)) (node (lf 111225898279995991998988336) (lf 7305739396888977145876) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 837759150552727568))) (node (node (node (lf 11074183301) (lf 1116998271643877440) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 963865985285799982) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 990907373118521426) (lf 120410953375891) (lf 120410953375891)) (node (lf 1056863) (lf 8117513238520078680100) (lf 1056863) (lf 1056863))) (node (node (lf 1187857) (lf 7822203192758487072784) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 860285394489851912) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057755) (lf 7674728314962298044424) (lf 68725987057755) (lf 68725987057755)) (node (lf 3375389) (lf 6936804531906789441586) (lf 3375389) (lf 3375389))) (node (node (lf 33537050976269) (lf 119858445107246) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 1004411578487455764) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 7453376395475658784780) (lf 1892455) (lf 1892455)) (node (lf 3342675) (lf 7674755369545411149892) (lf 3342675) (lf 3342675))) (node (node (lf 100617059360903) (lf 95665028186140) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738821) (lf 882803389875388466) (lf 6241738821) (lf 6241738821)) (node (lf 138555110080724) (lf 7748515297854340235284) (lf 138555110080724) (lf 138555110080724)) (lf 13087752250))) (node (node (node (lf 1188959098322862084) (lf 1008926174237950042) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62125695639569) (lf 9298113878533520130106) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704818709) (lf 6124985639985762959368) (lf 5704818709) (lf 5704818709)) (node (lf 2056383) (lf 8707745999584586399782) (lf 2056383) (lf 2056383))) (node (node (lf 936828446616682632) (lf 9298023783451228373008) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1116998273120780456) (lf 860268902083624972) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103322218715) (lf 7674512144379207122956) (lf 139103322218715) (lf 139103322218715)) (node (lf 3309863) (lf 7748569357542543196210) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 12483166266) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 1004403882979688484) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 6936714443421567451156) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 8707809073069113884752) (lf 3285391) (lf 3285391))) (node (node (lf 31338833158153) (lf 113257214492700) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 936849883938816056) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 8707610890496253411364) (lf 16577781943) (lf 16577781943)) (lf 16644595832)))) (node (node (node (node (lf 1335429) (lf 864783498371137576) (lf 1335429) (lf 1335429)) (node (lf 15772115115) (lf 8043618178033072422952) (lf 15772115115) (lf 15772115115)) (node (lf 6510223439) (lf 1004417079266902084) (lf 6510223439) (lf 6510223439)) (node (lf 16846315739) (lf 8707664933691781955620) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476787339) (lf 117657408552976) (lf 11476787339) (lf 11476787339)) (node (lf 3422855189) (lf 9298276011418640646208) (lf 3422855189) (lf 3422855189)) (node (lf 1108007568553951382) (lf 7231871349203642138632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018081) (lf 882806686598234160) (lf 17249018081) (lf 17249018081))) (node (node (lf 5704491029) (lf 12482723868) (lf 5704491029) (lf 5704491029)) (node (lf 138001260109979) (lf 1004413776973873164) (lf 138001260109979) (lf 138001260109979)) (node (lf 141302345474257) (lf 909804095509233676) (lf 141302345474257) (lf 141302345474257)) (node (lf 3350935) (lf 8707755016679445807160) (lf 3350935) (lf 3350935))) (node (node (lf 4362346513) (lf 14227996756) (lf 4362346513) (lf 4362346513)) (node (lf 13893165191) (lf 990883183862710310) (lf 13893165191) (lf 13893165191)) (node (lf 7584210991) (lf 990873288056373268) (lf 7584210991) (lf 7584210991)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 981891933633462330) (lf 2483134469) (lf 2483134469)) (node (lf 129754989936804) (lf 7822239238048180518958) (lf 129754989936804) (lf 129754989936804)) (node (lf 50033618231379) (lf 990902981514461258) (lf 50033618231379) (lf 50033618231379)) (node (lf 17249050861) (lf 7674728330355460833316) (lf 17249050861) (lf 17249050861))) (node (node (lf 5301739535) (lf 7084306408210998558736) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 9298167937122211463254) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 7305739390291907379208) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 1062957271447273520) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 105013292957716) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 7231970430594467725324) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 8707746011679214305340) (lf 3260743) (lf 3260743))) (node (node (lf 11342749829) (lf 16912449648) (lf 11342749829) (lf 11342749829)) (node (lf 99740291233317385788735498) (lf 114362027737136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 8117396136133673811988) (lf 7718199347) (lf 7718199347)) (lf 1008895936393117712))) (node (node (node (lf 1105927) (lf 1008919577168183374) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 7822284278442500816950) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 1062970465587028060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974959) (lf 846767993437683750) (lf 974959) (lf 974959))) (node (node (lf 44533509398541) (lf 9150368766067990708240) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023607) (lf 882810539452432392) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869853) (lf 8707773004689676255240) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 7231970451485188653106) (lf 3522845) (lf 3522845))) (node (node (lf 85837127537679366701088780) (lf 138550143057966) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96716463925156082222497824) (lf 1004418175557320724) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892551) (lf 7748542315054057996300) (lf 1892551) (lf 1892551)) (node (lf 3359067) (lf 8117504248913009967172) (lf 3359067) (lf 3359067))) (node (node (lf 8486285992611741450374) (lf 1008908577555300380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738765) (lf 1004418177570586674) (lf 6241738765) (lf 6241738765)) (node (lf 16913465556) (lf 8707754996888236507156) (lf 16913465556) (lf 16913465556)) (lf 13826023502))) (node (node (node (lf 1188972292932182020) (lf 1135026965952036954) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3959873587) (lf 8265069192104676802624) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 6936642379230459625480) (lf 121510330785941) (lf 121510330785941)) (node (lf 1958111) (lf 8707800042780114944038) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 927820695592353808) (lf 1204243) (lf 1204243)) (node (lf 136352328261800) (lf 738667311078342668) (lf 136352328261800) (lf 136352328261800)) (node (lf 1135030266232520916) (lf 6789140486433576091660) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3309867) (lf 8707854092572713254962) (lf 3309867) (lf 3309867))) (node (node (lf 1564833) (lf 116561118134336) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 882795693293994020) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 7748371182666264117268) (lf 16846266603) (lf 16846266603)) (lf 3482023)) (node (node (lf 11342766245) (lf 116555749425180) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465358) (lf 1062972119954849848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1693423836756623416) (lf 828752495148138532) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 102265520603164)))) (node (node (node (node (lf 1597575) (lf 1116988376039227438) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 864783494948585512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 1062957277017636932) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846119099) (lf 7453313358275015016484) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624500363) (lf 136349106503696) (lf 13624500363) (lf 13624500363)) (node (lf 4093943829) (lf 8265105228598277226574) (lf 4093943829) (lf 4093943829)) (node (lf 8120885333) (lf 846751500763267080) (lf 8120885333) (lf 8120885333)) (node (lf 3162371) (lf 945857082320945200) (lf 3162371) (lf 3162371))) (node (node (lf 14228299922) (lf 14362001436) (lf 14228299922) (lf 14228299922)) (node (lf 9224227824150619963546) (lf 990896930777956364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1013431976714698912) (lf 6789203536828359393292) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473729) (lf 8707773031077955321912) (lf 3473729) (lf 3473729))) (node (node (lf 15100813457) (lf 123159664394326) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 860288695306485802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 7305712375291212873748) (lf 16040911055) (lf 16040911055)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 927847087293972544) (lf 4630814725) (lf 4630814725)) (node (lf 129754989887628) (lf 837765195719196718) (lf 129754989887628) (lf 129754989887628)) (node (lf 102158438020455122562727954) (lf 1062960569982378058) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141304224522429) (lf 7453376408669798318116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745239183) (lf 8043537100045640073232) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418983) (lf 129755190755423) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 8117396129536604045320) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375377) (lf 990902974870536240) (lf 3375377) (lf 3375377))) (node (node (lf 6107144219) (lf 136350717116456) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 860288693830090772) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 7748479264659274694668) (lf 1925315) (lf 1925315)) (node (lf 3359055) (lf 8117477222917199183932) (lf 3359055) (lf 3359055))) (node (node (lf 88858040197222780681601030) (lf 864783491727163420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 120959097602096) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990835) (lf 7453331363877431509012) (lf 1990835) (lf 1990835)) (lf 1135014318145765392))) (node (node (node (lf 11208302727) (lf 1135020366734786638) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622121) (lf 8265105215404137693238) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820755) (lf 6789032397843495747592) (lf 6241820755) (lf 6241820755)) (node (lf 2105595) (lf 1062940778772693030) (lf 2105595) (lf 2105595))) (node (node (lf 82209907429036952849072140) (lf 7084387473004291375120) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 1004413776705437704) (lf 8120639529) (lf 8120639529)) (node (lf 8389402717) (lf 8707854069482969071624) (lf 8389402717) (lf 8389402717)) (node (lf 3178789) (lf 7453367409167124955186) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736230924) (lf 117659958689846) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268019740704) (lf 1062930883168428052) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 8117504218126684389388) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 8707773038774536716358) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 954868679756480540) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436383245) (lf 860290895269298232) (lf 5436383245) (lf 5436383245)) (node (lf 7986667575) (lf 8707773011286746021908) (lf 7986667575) (lf 7986667575)) (lf 14631329882))) (node (node (node (lf 92918464454789) (lf 1117015865977405536) (lf 92918464454789) (lf 92918464454789)) (node (lf 133602945163411) (lf 954868681635692608) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832804037) (lf 6125057697579801018376) (lf 14832804037) (lf 14832804037)) (node (lf 8658067569) (lf 6936777505910978658346) (lf 8658067569) (lf 8658067569))) (node (node (lf 10134659219) (lf 954842293356625936) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 122604942131212) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 7674584201973245181964) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 7674692312553558081592) (lf 3375413) (lf 3375413))) (node (node (lf 1564827) (lf 12885819456) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 1004413778584485924) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 6789149498030877360148) (lf 16040943787) (lf 16040943787)) (lf 3375481)) (node (node (lf 12416524453) (lf 1008926169741606940) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 1004411581171810364) (lf 114912858300559) (lf 114912858300559)) (node (lf 2105593) (lf 909817289648767012) (lf 2105593) (lf 2105593)) (lf 113262784528412))))) (node (node (node (node (node (lf 90119) (lf 10939662364) (lf 90119) (lf 90119)) (node (lf 10994736881380318601250) (lf 6715398561528040243240) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532684431) (lf 1062954528037240892) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389615707) (lf 6789203550022498926628) (lf 8389615707) (lf 8389615707))) (node (node (lf 2885787659) (lf 92368640737296) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376418857106) (lf 963875880890449984) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761367) (lf 7674584199774221926408) (lf 1761367) (lf 1761367)) (node (lf 8658034753) (lf 7674728333653995716650) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161207443) (lf 8265123208911926280208) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 882782497342480396) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 7674593209172499939340) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 7453367412465659838520) (lf 3522871) (lf 3522871))) (node (node (lf 1564815) (lf 119860592590926) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 1062972118612672548) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 8707628896098669903892) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1008906383028650038) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906349227) (lf 8043744278822639026216) (lf 15906349227) (lf 15906349227)) (node (lf 62128917192721) (lf 945864779774967878) (lf 62128917192721) (lf 62128917192721)) (node (lf 114852675792889672121417788) (lf 7231970443788607258660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946296333) (lf 954842291477118992) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258023) (lf 8265123246295321624660) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 1062924286098276360) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 936852081955274800) (lf 3285391) (lf 3285391))) (node (node (lf 5838921751) (lf 16912449564) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 1062972117002059788) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 7231952416195958210572) (lf 876645) (lf 876645)) (node (lf 3195205) (lf 8707809059874974351416) (lf 3195205) (lf 3195205))) (node (node (lf 352291) (lf 14630649946) (lf 352291) (lf 352291)) (node (lf 1712325) (lf 122607492284464) (lf 1712325) (lf 1712325)) (node (lf 13577380161132323242064) (lf 8707664924895688933396) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 89619861569552))) (node (node (node (lf 10000375941) (lf 1008913531800387648) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 9150449847353957941294) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361361107) (lf 1062963868517261392) (lf 133605361361107) (lf 133605361361107)) (node (lf 9445872513899808129212) (lf 7748569349845961801764) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13892706439) (lf 6715398548333900709904) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 860277697908342792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 8117414143935113560072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 990907372917112880) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 113261375242286) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 882786897200971796) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 7748515293456293724172) (lf 7315693637) (lf 7315693637)) (node (lf 3162451) (lf 7453376426261984362564) (lf 3162451) (lf 3162451))) (node (node (lf 127005338443943) (lf 837765192095219740) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241787979) (lf 860290894866645042) (lf 6241787979) (lf 6241787979)) (node (lf 16712098005) (lf 7305793440084505690132) (lf 16712098005) (lf 16712098005)) (lf 13087653934))) (node (node (node (lf 13356032135) (lf 1008923977362178134) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688721) (lf 9298023806540972556346) (lf 62125695688721) (lf 62125695688721)) (node (lf 46734814781461) (lf 8117197971152999383048) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 8707691956389057855526) (lf 2056439) (lf 2056439))) (node (node (lf 114909770817677) (lf 8265006115321614434320) (lf 114909770817677) (lf 114909770817677)) (node (lf 136901614297257) (lf 1004423672310235144) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718556701) (lf 7231790286609372577804) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162407) (lf 7674737345251296985138) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 116560715481146) (lf 221199) (lf 221199)) (node (lf 9445602264933595545760) (lf 860285396368900132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892521) (lf 738671705970737172) (lf 1892521) (lf 1892521)) (node (lf 3490145) (lf 8707809069770579001418) (lf 3490145) (lf 3490145))) (node (node (lf 31338833174537) (lf 963883575726948380) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241689613) (lf 909828286174543928) (lf 6241689613) (lf 6241689613)) (node (lf 16577880279) (lf 747687701318516772) (lf 16577880279) (lf 16577880279)) (lf 917571)))) (node (node (node (node (lf 1106053) (lf 783718705078321192) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 8264925063722461151272) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 909834883244310596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980599019) (lf 7674647265562168016932) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403029131) (lf 105562780467216) (lf 10403029131) (lf 10403029131)) (node (lf 3825623061) (lf 9298167925027583557696) (lf 3825623061) (lf 3825623061)) (node (lf 118211661586583) (lf 6567788562548890320904) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050873) (lf 936846584397054000) (lf 17249050873) (lf 17249050873))) (node (node (lf 7748434236364146507923) (lf 11274616860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393243) (lf 891789698409218060) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 828739301008605196) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 8707746009480191049784) (lf 3440955) (lf 3440955))) (node (node (lf 2214830097) (lf 138552290541646) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 1004406082137194534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16913375466) (lf 882786895388868628) (lf 16913375466) (lf 16913375466)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 927843788759089210) (lf 2483101701) (lf 2483101701)) (node (lf 15906152589) (lf 9298167911833444024360) (lf 15906152589) (lf 15906152589)) (node (lf 15101206673) (lf 936859779543466058) (lf 15101206673) (lf 15101206673)) (node (lf 16980598973) (lf 8707709969688055742500) (lf 16980598973) (lf 16980598973))) (node (node (lf 79174300680324) (lf 6420223621556246741008) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957927) (lf 9298140915524447191126) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 8707664918298619166728) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 936856480001851440) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 105564391079976) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 1004393986301149204) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 7748461250260765179916) (lf 942183) (lf 942183)) (node (lf 3162439) (lf 7674728343549600366652) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (node (lf 114362498449544) (lf 107764957872176) (lf 114362498449544) (lf 114362498449544)) (node (lf 13577380161132323012656) (lf 7453313349478921994260) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 864780748316999696))) (node (node (node (lf 13221666949) (lf 1135012670153392192) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 1008901981559586862) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 1062964968028889170) (lf 133605092909203) (lf 133605092909203)) (node (lf 1007735) (lf 8707854084876131860516) (lf 1007735) (lf 1007735))) (node (node (lf 26939175854089) (lf 7895990169053459496976) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655849) (lf 1004400582565707784) (lf 3825655849) (lf 3825655849)) (node (lf 53332555816989) (lf 8117450172732132589576) (lf 53332555816989) (lf 53332555816989)) (node (lf 3391773) (lf 7231952437086679138354) (lf 3391773) (lf 3391773))) (node (node (lf 51129237020685) (lf 123156980039726) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 909808494965243924) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 7674737324360576057356) (lf 6912794663) (lf 6912794663)) (node (lf 3178841) (lf 7748542345840383574084) (lf 3178841) (lf 3178841))) (node (node (lf 127005875364007) (lf 1135002771930857500) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315480645) (lf 1004410480989077554) (lf 7315480645) (lf 7315480645)) (node (lf 16913465586) (lf 8117450179329202356244) (lf 16913465586) (lf 16913465586)) (lf 12886237248))) (node (node (node (lf 9740061023700435124228) (lf 1008926176385433690) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446929) (lf 8265105217603160948794) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995510293) (lf 666607514862911496) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023663) (lf 7674737338654227218470) (lf 2023663) (lf 2023663))) (node (node (lf 936836693155233932) (lf 7822347307946563190800) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136352328261814) (lf 666609717040283660) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103053766869) (lf 7748299120674179547148) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162411) (lf 8117504239017405317170) (lf 3162411) (lf 3162411))) (node (node (lf 1319067) (lf 136351925076026) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 860290893927120932) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 7231862348601457147924) (lf 7315742763) (lf 7315742763)) (node (lf 3375473) (lf 8707854109065387671632) (lf 3375473) (lf 3375473))) (node (node (lf 31339370061833) (lf 1135020364117164060) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523139655) (lf 1004418177973239864) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577650871) (lf 765702099828031524) (lf 16577650871) (lf 16577650871)) (lf 16913031292)))) (node (node (node (node (lf 1597573) (lf 92369916395560) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 8264979106917989695528) (lf 15771984011) (lf 15771984011)) (node (lf 7583965263) (lf 945863680263340100) (lf 7583965263) (lf 7583965263)) (node (lf 16846315707) (lf 6936804524210208047140) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624270987) (lf 119856431841296) (lf 13624270987) (lf 13624270987)) (node (lf 4094107685) (lf 8265096221399022469198) (lf 4094107685) (lf 4094107685)) (node (lf 1108007568553853078) (lf 7453232278088559411208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018049) (lf 891813885987192880) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182981046450943836164) (lf 12885426204) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010609527555859234970) (lf 936825694683004940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890896033) (lf 936825693676109836) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375425) (lf 7674755362948341383224) (lf 3375425) (lf 3375425))) (node (node (lf 6509830161) (lf 136353669906516) (lf 6509830161) (lf 6509830161)) (node (lf 15503909063) (lf 1004423674323501094) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 1062930883168043028) (lf 7449731119) (lf 7449731119)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 1008908582051905594) (lf 4630618117) (lf 4630618117)) (node (lf 129753781928076) (lf 819750797209681966) (lf 129753781928076) (lf 129753781928076)) (node (lf 102158438020456222141603906) (lf 990902975072010314) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17249050845) (lf 7748515306650433257508) (lf 17249050845) (lf 17249050845))) (node (node (lf 5301985295) (lf 7600815242275805528080) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 1135024762163953750) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 7453313342881852227592) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326217) (lf 936857579513495600) (lf 3326217) (lf 3326217))) (node (node (lf 1946378259) (lf 119858042454056) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 122605479002132) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 7305757406889440149516) (lf 1892547) (lf 1892547)) (node (lf 3293511) (lf 7453376421863937851452) (lf 3293511) (lf 3293511))) (node (node (lf 92370051022980) (lf 138555109113976) (lf 92370051022980) (lf 92370051022980)) (node (lf 129207314800843) (lf 114355585286192) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023667) (lf 8707691946493453205524) (lf 2023667) (lf 2023667)) (lf 89619862257680))) (node (node (node (lf 2617319431) (lf 1008919579315667022) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 864791191529979958) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 1062972122370768988) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 974943) (lf 882796790993518630) (lf 974943) (lf 974943))) (node (node (lf 26940249612297) (lf 9297942718657935556624) (lf 26940249612297) (lf 26940249612297)) (node (lf 66524279136297) (lf 882780300131205128) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 7748569334452799012872) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408159) (lf 7674692309255023198258) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280084) (lf 105565330604086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241712) (lf 990896931314827284) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892519) (lf 8117477196528920117260) (lf 1892519) (lf 1892519)) (node (lf 3391835) (lf 8707800059272789360708) (lf 3391835) (lf 3391835))) (node (node (lf 8486322021408760414342) (lf 102262098051100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315480589) (lf 990896933328093234) (lf 7315480589) (lf 7315480589)) (node (lf 2023543) (lf 7674755343157132083220) (lf 2023543) (lf 2023543)) (lf 14228676692))) (node (node (node (lf 92918464454791) (lf 123156241973344) (lf 92918464454791) (lf 92918464454791)) (node (lf 3691405331) (lf 927847083871420480) (lf 3691405331) (lf 3691405331)) (node (lf 14295916741) (lf 7231790284410349322248) (lf 14295916741) (lf 14295916741)) (node (lf 1958079) (lf 846770192460939306) (lf 1958079) (lf 1958079))) (node (node (lf 3422724115) (lf 9298086833846011674640) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 1004392886252634124) (lf 1531963) (lf 1531963)) (node (lf 138553499295962) (lf 7231862344203410636812) (lf 138553499295962) (lf 138553499295962)) (node (lf 3359023) (lf 7231970454783723536440) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 117660629778496) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 1004410480049553444) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 8117306064141126238228) (lf 15906726091) (lf 15906726091)) (lf 3506545)) (node (node (lf 12416524455) (lf 1135023662652096540) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929432590) (lf 882810542942093372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2040055) (lf 846766893926055972) (lf 2040055) (lf 2040055)) (lf 105564055535644)))) (node (node (node (node (lf 1204363) (lf 1116999921649516590) (lf 1204363) (lf 1204363)) (node (lf 12684976293) (lf 9298023796645367906344) (lf 12684976293) (lf 12684976293)) (node (lf 62127843434513) (lf 1062957271447494724) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072701) (lf 7674674287159932289060) (lf 2072701) (lf 2072701))) (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (node (lf 1387141674337452068) (lf 8265123242996786741326) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 8120967255) (lf 882780298319101960) (lf 8120967255) (lf 8120967255)) (node (lf 3187075) (lf 990893079265738800) (lf 3187075) (lf 3187075))) (node (node (lf 116558232961156) (lf 14630469660) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227823600260169882) (lf 990868890211549196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 7231925394598193938444) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506497) (lf 7748569360841078079544) (lf 3506497) (lf 3506497))) (node (node (lf 15101075617) (lf 14362214486) (lf 15101075617) (lf 15101075617)) (node (lf 14027382981) (lf 882810541734133802) (lf 14027382981) (lf 14027382981)) (node (lf 16040911023) (lf 7453286327881157722132) (lf 16040911023) (lf 16040911023)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 927848738507571264) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 7822284274044454305838) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 1062972121162809418) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980484317) (lf 7674755351953225105444) (lf 16980484317) (lf 16980484317))) (node (node (lf 13892722831) (lf 8264898028930557345808) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418967) (lf 860264503768612872) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675210) (lf 8707691939896383438856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 1062960569982206000) (lf 3408145) (lf 3408145))) (node (node (lf 6107389979) (lf 138549740404776) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550138) (lf 1004403881905946644) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925283) (lf 8707709956493916209164) (lf 1925283) (lf 1925283)) (node (lf 3408207) (lf 8707773033276978577468) (lf 3408207) (lf 3408207))) (node (node (lf 88859811084653856798556166) (lf 927833887449874460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 122610311200816) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880243) (lf 7674692292762348781588) (lf 16577880243) (lf 16577880243)) (lf 1597468))) (node (node (node (lf 11208351879) (lf 1135020368882270286) (lf 11208351879) (lf 11208351879)) (node (lf 26941189333009) (lf 9298276005921082507318) (lf 26941189333009) (lf 26941189333009)) (node (lf 5704933445) (lf 6936606350433440595976) (lf 5704933445) (lf 5704933445)) (node (lf 2105591) (lf 6936777503711955402790) (lf 2105591) (lf 2105591))) (node (node (lf 79724190736521) (lf 7822257235954015617040) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023593) (lf 936823495659749384) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321693) (lf 666609713886167052) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 7674728338052042227762) (lf 3195173) (lf 3195173))) (node (node (lf 270363) (lf 123157516910646) (lf 270363) (lf 270363)) (node (lf 106115557171361) (lf 860278799299035172) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 8707800028486463782924) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 8117504250012521594950) (lf 3375457) (lf 3375457))) (node (node (lf 31338833174565) (lf 1008911876090232860) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315628113) (lf 1004406083345154104) (lf 7315628113) (lf 7315628113)) (node (lf 16712130803) (lf 8117504222524730900500) (lf 16712130803) (lf 16712130803)) (lf 15033720928))) (node (node (node (lf 9731907717) (lf 1135030262339436640) (lf 9731907717) (lf 9731907717)) (node (lf 133603213598867) (lf 9150539929242110165056) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 738665108900970504) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658067553) (lf 7231925411090868355114) (lf 8658067553) (lf 8658067553))) (node (node (lf 10403094675) (lf 8043744265628499492880) (lf 10403094675) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 860285394758287372) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 7748371178268217606156) (lf 794719) (lf 794719)) (node (lf 3391797) (lf 7748479288848530505784) (lf 3391797) (lf 3391797))) (node (node (lf 1826971) (lf 136352327729216) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 936838888822538276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 6936723450620822208532) (lf 16846250187) (lf 16846250187)) (lf 3408249)) (node (node (lf 11342749833) (lf 1135026961187029020) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967695) (lf 936852082962071612) (lf 131405666967695) (lf 131405666967695)) (node (lf 17249018041) (lf 936838887815643172) (lf 17249018041) (lf 17249018041)) (lf 119859854393372))))))
set_option maxRecDepth 524288 in
private def p30332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x170c80a4fdb86f23f6a7e5c3431f953fe61bc8ff89f830dbc7e04fd98a123f6212ac34f04a9096e1a7825a88231434208509586f23dd225fc509097d0e0e1ba838287870de41e143bd86f20ef21ddc3790775102e286840a88131434204440f8a1a103a161c34d05850b1e1a682c685930d34164431f86960c7a18cc34b06310c5e1a5831683af06ac0eb41d38356074a0ecc1ab03b10a060d78280850b06bc142445986f611620e8c1ab03a112662858498892f142c24b44958a161252160c34d05810b161a682c49f1703047c54289835e0a22141c1af05050a1e0d78286843b06b410e439d86ee0e721dfc379077d0f061bc83c088af0dec22b44918a161242249c50b09250d961a4836486cf0d241b3436386920d8a28fc5070a3d131e28484c68987142426144c18a121302262c50909891476283851c8a37141c28d45218a0e1482843c377210d114e1bd8452836f06a40db4fb58a163ed27e3c1af1f8d3ede1a68fb69f5b06ac7d6474b809e1d2a849c55703ad42460818120a11f094c06280bd01091b5e36b816ca11b155c0ea508b8ad61e0e29a85ce8e071e0c3815089828e048a843c0670ac20e72842c0c50182009a1bfc36d06fd420e278851ea1033654754814d1a3111561bd8454a0ff0644192813b02ad41f60a380b903151b5639186d488cb184c18c446388c638dc6b784651c7141ee250849d133941e63b187818f061e0283bd077125e0b54495507785ae0b7c4ab50758aae15aa839c05d0082021222ac5c308a941c628585eb072e125a22ac10d08a941be053889ca0db25fc192896ea0d70de42c1854486370d2c18d506980a20e0a833c10308ad419600b801d0109418e00d8084a0c301740eb44538a12142c229505f8abe156c33c505d841a0c62523c267148d39361bd810308a911be309831a88c711bc6ba84631aed11be23784671c99416e1bd84548d6b1d7435a472f8356155c0e946f78e5e1bda18ec34b063941661a586130639415e33d862484b30d3c12c505584aa414e2cf859b0a89414624484a4a09f0344443420b834e021c105436b8d320daa6abcd57209e35241e78d62a09f355c82783cd1a95413e1e98d579ab2355c1f28d42a09b413464d80d31a1d413606a80d918b9412e0268118a0930d2c2dc85bd063d411e1ea83d11eb541161a585b90b7a0c62821c5d50b761212395c75d0e5506de02881b6a08319042e7503f8e5a1b2e38a86caa07b0f941f38c689f2315847c8503b822a055a81cc3490d32067c1b350378d26191a81ac4270d121654819c76520631dd43b985aea05f1a640cf8368a05b16541a382670166091a3b8c78d0f1e1dc2815c0bd01dd40a63498368a04f1a041ac502589fe1a242138512a047066c1b45021a0061a3c33c501f833a3ffa291c6990a4540762fd86030cf103ce045820881db03cc0b980eca03706a402681b6a033098413588ca8a47141c0cf8522a02f15142e2858ea02b043422c42ab868a0aaa809c6af0e4d4046018802b1a89403e1bb806101920e72806c0271f2a09f4162500b81260ef2804c7990ded401e3b086cf8f1e1b3a802c5af0e5e1cf2801c60f0c1a1512800c19b1fff02f40784ffd9bfe396c0f08ca29ff715ec2d141d5835607527fcc093077d3e460d58f909fef3b141e78eba9feb0d2434b82e506d53f867f98f571fc23d327f9cff307a20f3c6af4ff39eca0fa46a94ff18afe0efc1dd80210c2a15127f7c1e11c95334e6668cdb079e334a7f6c34906d53fae2e5856a9fd318042b54fe782ce03727f2c19b01e53f8e09e84ac9fc30f5c1e78d449fbf165413085ae9fbb16540dd8248881b1434064840c9fb7024c1e04fd98c2a111c2614fd79fae3d5c1f38d5e9faf0f941f58d449fab35747b783e91ea93f4e05e80ec9f9b13fc0cc8fcd0a263f4638f87678ed21d9a7e7c19b01e13f360cc835c9f97182c09f83029f9314241a5861d0cf13f1e2e1810d05093f1605e819b01d13f0e2db85450bc217427e0c54f00b60e327dfc1e11f7b068c03786df0d5f1e243574fbb808e04627dcc69f0e493ede2f7813105893ed62f7813109291b263b686c89f6717dc2fe86789f6305cc0b882590cde0b1a091c61109850476091801302393ebe28385229f530de47d44fad8aae07dc15a806303ad3eae7d281189f53160c04e83be9f4f15142d185b90cf13e9607f80fd031510362d0840c84af0d3c12b4fa38a1a16842084f7f835e3dfa3b7c50d08191cde3ae87368e5f1e643b7469f8d3e1cba7cfc1a9036d1d2e1ba8f9e8ddf1e1c377473187a63aca353c6a70e951a8e35187309f430e8475b46e98f121ba27cfc4830705094e1a782529f3b0e9c1d08d4e9f371ba43c486f08dcf1e1c37346f38ef61bca7ccc7650d831dd43604f97825604bc0134f95825a04a40134f938a1202fc05d80270892130c260857f077d0da61a483689f23019c0eb4f8f8e161e643c5435b86820d6a7c6c07700fa009a7c5c6650cc2083c12b4f899f0e3e2416889569f1325fc7c3c2db059a258a7c2c4a1093626827c1c45d08d23c2a7c0c3e519b13dfe08085bd05093df67be8f1d07d23c1a7bec3d707a23c3a7bdc3e91e5906ce15782ee8347068c0d94f79835614d413d81d89193099413788c89eef017c031818a91ab099413788d49eeb012c1c14f73808e04827b8c19906b1) (ReplayFast.packedGroup 6 0x1704261519382520b028c8c2751f95463e13a8302a23b099c88e45dd824e17728c6c1010501462e09884968e0f411c31245dd8a060d0c2ee827505561c1c32d50c58cfe43128c4c37b06f213023a2c0c904b11aae3558744a30f050c0c551858d3214828c1c65d0cc24606262917f82f61dba8bec2e31fda45ee32f866122d545e636a8158a2ef1b4c3884795827618243ca81589fab1d943288fd4a2eb075416351738daa189284cc4e1213145c61078256a2df1c54388516d82f61312884c1c304aa094c3379108a2d7070c12c910983020b1a0ddc1bb059e394a841c33722111aa60649082826f1aa437a4113822604da8b4c66d0c8d459e30d9165842a0c728b1c17b01e139a66648e6903c238ba8b0c6cf02b142ae0cc90aaa2bf040408f515d8106407a7fbcff71d5d456e0ce91598d223eba8abc53b0ba145161099144a223144c7cc9110a2ab1d5c3b0515386b645460ac86d30e3d453e05a80dca08b41142e850f7a1ee0dfa8a6c593016a1b128a5c1731f5d452626f8512a2134424106836902de05cc882514782e60da28a2c279004d450e12981f30465450610291038276440a89fc689227b40cc2895103865a440a89dc19b205144e615d8284a26f1d5c39f51358cbe0b1a899c65f0cce191a898cd191a260f3468a512f83ea406a896c3d11d6944ae2f38678a2530ecc893c59707e916fe2df8678848f165c12345aba04a1d943b985aaa24b198412c5123a2460f9c1ea8eaca2473acc1e88ebca243160410e511f8c360c7288cc58b223144762ca875f0eca40243b9902d0b5a08142c38238a23718442768646a23302cc2ca86c4a22f16dc2e8511582760c940ac511386661a041ad50e1831e443419690e0a22302cc13180dca21f07dc12c510d89c2442e33f8512a213083432e8661063a05ec86a51078eca1dcc7ef503584ce40d2882d0d50cd20c72881c6090609440634090ff86b6189c87ec76d0e3141563449055204943ee1638f88a1a71a2c86950f982ce42c287bc6e50e5943d6276851ea1e7182c1d984aca1e31a4484f50ef80fa02b407650ed9f2a0b1a875c0b707ed43a6209851aa1cf18742634137826e055a872c23101d9438e05680ab004d438609d84e103261d8436780a702b142a62c990a8a1bf011c05750b186b642c406e50db8c2e436a86ec0bb01e1436e0a0827f063d43662ca826521a5435e05e90d5841a095a869d0b521a31de42d650bd8b1619f4274813d0c0e0ecc31390bd09591e5631386d58daa1e52867c08301d9433609f860b06091b460ac86d101b93ec67d88158a19704fc25650c987261512863c05d03a9431682a85129fcf3f9c0ac50c38b260fd2860c17b01d542fe09e84d70c0e12b285ec7150f25401e0c99006a1771ddc2d750b982921874262464b8722103c2d8c66f092d16ae2d8864b0b5542de0c98512a16b0644859c68b06b542c6361871ea15f02f412b50ad8d1a0d6a803d025200e0562855c68d06b63f467e88512a15302d41fa50a79d660f7468c50a587b6344a851c159200e144a3bcc7210ef142860ce851ea13f10bc84ec19d1f5d426e2c985aea127144c3b38776a107168412b46d18d821b4283ec6a70e5141761e88e34a0ab189c823c76d0ec10dae1a4836aa04f3a8474a83e91a1d40660b687968d8b03742d686c50ef1403600c80849fe30e4424b4fe38c0e1d727eec0c104a5010e0218f9e9fab1dcc2d647138e261daa7e6c10d0b860a1a7dfc76d0c513ec604f80ec9f2702e47c94f71869a40323d0c1ab21251e7e1a790548f3b00bc7df479984c23f721a0c3411f991e3e7eb8fd48f1b141c84147898a1241f23c3c3d7208d1dee1a7905c8eeb09b480c47698682409a079c57101e51d762808fe28eb705d47d843b586f23fc21aec34106b9091e1a38246840f069c1034209834e08221b8c3710769144e27f8512870f0dbc1c3438d86de0e320e0c1a5038106fe0d281be837b06940de4249868e0922156c34505590aa61a282a886030d0c180424b868e092a391c3411ee10d661a0835886af0d041ab435586820d5221dc37308750e261b7838887170dbc1c5438f86de0e3a21bc373086d10fe1b9843e88730dcc21c44a98a0212a2256c50109590fd628283f48d571c8c35547218e461c82389c7230e251c1e39187068d8b1c8c362416d8ed205b2369c7690da51d0e3b487428e2b1da43ad46c38ed21b0a006c71500191b9638a86e48d6f1c5435b46a98eba1aa23b9c7750ee51d063ba87408edb1e3c3c647578f1e1d5a386c78f0e191bfe3c786fe8db31e6436c47558f321d5239ec7990e791c2e3cc870a8e031e6438047538eda1d4a384c76d0e111cee3bd873a8df71dec37d46b98ef61ae23a8c7890ea11a763c3869c8e8f1e1c3a3465b8f42196a3cdc79b0cb51e5e3cf865a8db71e7432d46d98f2e196a0b6c6d902d91aae36d816c801b1aac00646a98d520032352c6a500191a86350800c8d3b1a740065099832613fc28987610f1e1e343048624a12f013c23f838285ff0d0c17f430386860c0a182c343060912ae28084aa87e714141f943f78a0a0fda21ec37308794226284908888cb0d2c23241238a12048a1b5c19f06d541860d590609eeb0dd47ba506986ea41a2835c1ad20d511be1a5846ea0cf0dec8335025832e4092815c19b2055402e1bc900aa02b)) (q (ReplayFast.packedGroup 6 0xe0a5cbcb97210e30aa942c5bd2507040414341fb83f6010a92bc5bd24ad4a06008801f023149fe284850d20150e2e02d854f07151a9635386a4a4fb0da417a527b8a0e1424279527985ee0cfa93bc5090a1a02742c183c2a4eb190c27a52738b7a0a1a938c98924df10844c5526d84de49b24d2c2c905dd247e48f926f134a13844d5526f899e135c4d84247816e091a81fc2c705051d4681f81168e4f128c3a88726a4db1a2c2c98195083e40c6818835ca0671a242139033204949ae3458356a06340c438e52698056034456ccad900e9499e12081bea097040482544538b76114a80ac37b20294996284850d22a715dc1dd50f989d21094053818f0cfa0ccc13790f922a546e630e8149063944c6292837ea1ff1a0430390fea247448c898491f923e46e449050c182de4302931c05b037d49562ab92548d771b2435d5261887600241c6525f8c2212fa92ec577077d496e29981d4a4b3160c1e05257860e0a1a92ac2af03ad46ee2f791baa48b00d40178c608df7084c0a2831684e306fc13886fb0dd543de2a5803d15fe0a441468b051606492458e8469248a43da927c54b007a068a922c34d0692076c1755067895e419a5ebc2a316052d5e01e91c295db28d48f48aed16ae0a449224b5796720a745e34aeda4aa28d48f48aed249208c45ab4aed95fe0a545764b57a49e2f5c5ab83e516b5495651a91e917960a545a25253879e2c8a928c19122a5493e5ad829517b549361518bf297af0a541f28bd6a4971804176524986960d24923c643067d491614a8b40a48718fc2e94b83a3d22dbe1488bca946b47a45b98a3516d60d341a48b67a3ea0baa5b1c4af077928d651a8b6716c60d2c1a4833e96cf2dbc5b34b6396ce2d8c5b7c28b16dd2d8e2348643170528e629d85cc946b2d9c579852105460d2c1a6834f06920a2c5b7833f044a2d8c5b28241146628d416d85cb1471490637381bea47f004c00f80aea31b0d2c1a6918ca47b0b544a046c58b161b1255fcabf006200ac5844abf95aa00dc55f523984ce09bc4a24b2d8b76416a594c483023d1486596852124722ca291dc5bb0a8948e61a6834f0aae076490fc01b001e0462594cbe516520a6c146921f16712ca61a6834f0e5e07d4594828f243e2d9a809d01306fd02260438089173e485c6065237807a43de87b81a2a46b00c41bf901300dd483611e82330af208725f2c34d069e155c0ec801900aa003c39781db03ee07e40fa920d16d62f84568854b007a068c37186b500de2f9406680ae97cb2f945d48b0300b24892919c5330b1d48c62e6922f8a76163a916c26f04ce28fa915c5771ff148a631f85cca44f0164038522581a201ba911c53b0b9d48862dd810308f6416a90fc34b069a0d3c14182810a6a487600d81d8a4370d2c1a691e717954866048821ca42f0d2c1a792158b06027410e520b83e2406a290cb2d0a420e9c9055213871a14bc21d52118d4e1cd2907c9a9099626ba905c34d069e1cbc1a6834903ee15a47c48beaa413222c16a888e95c701c456cc6af0dbe068a290c34d069e14841c1800f03a2159c0ec452188264824290920b0cda05f423b847d09851486209866502ea11f42908ae3078e2b62906c34d069e30a62b0806703b12b66209818702ea0eac56c80f11766144406c889895c730d42099209030e05d41d583a115c630a40788bbd07de0364448520b869a0d3c1dd83bd0a6600640ec52098cee061c1a6834f081e0e4c1ca81d8a40f15dc7ed5205803202ba901c3f91f5148062578fdaa3ff16ec2e651fd88fa3dd28fdc5770b1d47e6240811ca3ef007c08f420b8ade082a5c6c34d06920bba596cb8d165a0d341a491f58ad20bba8f9c5bb0ba147c602c838ca3df16d407d843a971b2e3459691ed869a0d242b48f88a3d711ec8484b8b8b76419a5afc34d06920baa596cb8b165a2d7a5c5d1e917160d341a4828d23d52cb68f48b8b069a0d2480d8b2d051e47ae1758b8ca3d30d2c1a691e78b7a0a0a3b4c3310ed142c6345819504de42c28f2c1ad035609522e0c44f093116fe2e085bea3c7176c13a82d1055147863048626a2e3009c8429170a3bf029c0c78158a3bb172482941c784ae096410881c70a89476e32f8496a3b305e42635127816e449a864c76f081e0edc8644707899a181c33f8193221a0cd438351d7829218742614139817202ec01340a5814a04e40ac51d58276182418151d3867641628c2c19f230947462f682c8a39f132c1d984151ec547360cb841d229d472e0cd91c985d246fa8e3c4e102b11e562748794a38b26dc3ca896ea387152c1bf51c1a08e18a28dfc6971fd91e561968794a37b3e5c24b51bb826212628dcc4cd124d3da630390c49ea3355c3c38f5107d23da28dbc10b020e062a8dac49f123927fe26e84df099627fa8d9c441092144e626e84df124d3de67bc9138a3631684064840ea35f1c3438c50ad833242b2865c60b219546b62de85d09fab13a42c5867d032610848868fd5218946ae0c7867d014e44627f3c18f0d861b4c7f351a9814e063c211910d234f3e6406e514d8d12065c8a651a5888212528cad19502860a028d1c05703811d162d08744a343094c8cfc181059146567e391950505467634c851ea33313a42c5867d032610848cc90c50eca19448cdc7730b4d46660c984212219465e19b902ea32b) (ReplayFast.packedGroup 6 0x4b403453b5a76a26ca9dbca9313c20cb453253b592fe09944a953b3922e0cd44c053b1822a265a6ebcdd71bc20f3c6e553af935a25ec132894ea75b4b347b851bda6b646f29d5c1af0a8a09f487149db86460cbc19889daa6d705c49b54a71864629c419a89d4a75306b40d48236a74f152456c53a58cee19a433a866125ae07f42d1857d046d4e8e11c831b043929de2d28f0294eb29dc210841714e945460c8832f22a12766197832313b1275e197832313ad4d9629b9364939f2814132832f0662273a502c32f066228129cdc6770cd219d4330939aa7430c7c19f539f8af60efa9cec08f011a062a9cdd05f03b1264624f8990a733127c3ec5397893e252a9cac1151241458e0b79162a72712142dd85cea723211c20a883ea71f36f41e38dc2a71b05ec18f538ba6c6208a9b4c17126d14e267c791e0a70f02fc04192fca70b05c41625383a2ba24f29c0c4f123394cb63c5932d23c14dfe24f899ea6fb0b2c101537b8a1e127c9888443133d46860d681ab035e46829bcc1af05914dde32085d2a6eb06441978358a6e706ac0d48202a6e314d429d85a2a6c31414879860b26c11b5636a9056a6df05c424a536d858a0b0c09681d4a6d706040785369830203ba221c44309294d3e0b7836889cf139c9a747858d06162c3c285f4a6cf05e409151e384ea1d8c3af87030e16478c12082fea6cb14f42d1503b82760ca481d5363835606bc16153618eae1e6a9afc5510ad54d761c8877ea577167495d52ed9e7e4bb479a4de39bc6117c6e8515d885e45728a8d15106b14d6e1bd83770921170e09882c91f6a06bc1bd85c30a8916c60b885b0a2fb0b8c8be875b83861d6a9acc60b027e12aa9abc1ad03564bea7e8c6430ba91dfe22184908dff15142218fb48dfb003c0ec464983320cbc7e8429f84ea176c14f86490dfa05949ab4649853e1bf437f870b0efe0c0c32485f4a6af1c0496a53558f16415a9a2c497268a12429a9d0f3226e44a29a8c4c702f212629a7c6250daa055a9a6c4e30c514d2e09882c8a3831a14270910d066a47029a4c73724c54d1e0b784c2a68b04ac22b534382f20b22350c6af0d41416e26284bf0286416a7e8c4df1fa14d063468fd19fa21c8a99fc76d0efd4cf620d9098a65704949954ad9805e2b6299dc23f03b14ce61c885a2a66f04240c54fbf9f7e1c627becf7d1a66349c1e78d2a871f153c1c753358852148a999c6e724c5490609882c69f33490436e40db9f32036a931c54f24c54cc60b88fae86130424184415f8eae1c620aec42f1e85056e0ad815f02b94cbe01c81a2a65b13248ce5079a21a41e42fa532b870a125a994c67f2131403e843900f04a54c9e0a08f8ca64b2274168888aa64726cc16889609447288c20a8a2aa643018c0eb4c7d83de078c63e531f9c76340c1e88e44a63b4bc471d83dd1a054c6e98889b294ef2a3420a8a76a633052418f4e399c72391471d83cd1c9d4c5e03381d4a62b0f9467b519b8182466a989c8f5082a2422988c9ad09422652184c309050d4c3e1d98d58a61b1ad437a530b8f1a04720dfcf9b037d1cde37687371f814c261eb83f4a60f016491a53058d3e0e3280fc42f203d4c0e0168c84a33702441294fdd87f63ea47ee4785a3361e12980c18101d14bfe0cd8feca5fb10ac0784e4387f63ea271cce431c720f4c7194e43879e0f9472152fb817a094a97cd19b0ec94bde4be82db13654bd612785a29a7334e41e78d34a5e74bcc71983d719ed4bce1f483cf19f54bc61ed83e319ed4bbe71a83e919f94bb61e88d3ea5d705bc0bd80e89fbb168c7ee83bea5b70fec7fc4f9382f63e4a8b8d1e522e1071e82981c69ee315047b852698bce4b6a87bd1e921ed3da60f59268899b13347b44f7980c63de28a6c41f2299471e0c991c6a35710948d550d98d16436284cc32b21314ba62a892ce9f0b41ec7c252b7832e4ada973c035034544a605b9128a1e704fc8794799868e1e62966c12d2599491601e92448b83179c2e051d5865a4752889c191222544360c9910c8f1b1a443c640f3834e03ca391c68d0e452e2e23d8b8aa5cb05bc0bd80eea5c7021c2b78208a5c311b41bf52df895e0f0296ec04d02354b6e2a185411f2e009c1cc8496a5b33e94090518b8bde462a96bc5510aa619e296ac5db05554b4e10691b8a5a3007c00980e7015d4b3e2b9854480c301840c552cd83920b1a965c1ff008543de87b8b08a59316fc14347db8a1a02fc0c547d98fb21f6c2a252c78322065444252c5833226ba961d2c307ca0f3c79e52c39e660f4c79652c189fe140c55952bf922e04544ba4f859f0a26ba95ec33d22754aee2cc8544a57319a43b752b784ce02cc21391a720490d06346834087ef02d420f859307ed46760cf919ca30f14248c352b58b2640ca959c19302b144560c89114a5634a6403652af891247ba956c5bb08b14aae2de85cea5534aa45b4829d17914aa614a829316e14a9e000837ea54b08348e94a21882e2882946c50b0a1a4a32951c29d171d4a862e584f6a53f1b9c356529d834e0904079529ba5360a3414b8bc8a5372f7c1488bc4a5331adc39c5297855e0a0a94ac1db036d114e239845284e30904138479d80ae1e72949d285179d4a460808118a51f141c284848124e94a365b0908716f54a2e2de848124854a2632185d28d571aac1fa5287809e))) (q (q (ReplayFast.packedGroup 6 0xdec00b8375004a411e08c84848e27443438991029f7f469427b4f5182864f2a3cdc3310f364dd26abc3d11e2d294e2ac93389493137428949cf8af60fec1dd48d991b2273c19a8a48909b19dc33a857d043a213404a818a82cb4b540b2830291b3294c13788d891cb065c47247879aae3d443c383eb07ce3d4a520d04720ad269623780250509239605384df21451e6e2748fbe8e1f34b40688cb88e1b06b40d482328dab0cd4476416b80b6070206ac9a50cc219bc0b58a4105c60d947f6836b06420cdc19e8171058a3f3499e93ef27da1a1436a93c701aa248c4b69099136905ae4d2859111ca0c845208337067a1c349f793f3068a176c168870f124625b44da82750c1219ec0b5470f8d06099c9e38911128625549f682750c1247548ce870b09924d52386c591264a4fbc44d888b110a223444f8683068a176c13a860902d74754387870d0e061e6c0b592d4946f162c8f04947a712440a472c9a511ca40bc91c490d82e2147a472c9a527da4d7447293f5121a2694211866124720da40b781970d0a06a43348a3704460c744a38951124625844b6813b0652478c8a44a378cc248e41b481710cde08e42be93f704ce1fa49bd8a3726fd4fde33787c7093e12844a58949088628de838854491cb19844d2923906d205c451b866106d205c448689a5047215f4472494784ce127c4a3894a946f15cc472c66f11ca28dc83885a2a7eb243411e8573134a19842a885a324720da40b8935d27ea4fb4337849f1fe2267c133894aa7eb19bc51bcff111c9231e51b88c6a7e30ca419589e291470cbc19188a2a7d73bdc78183cf1df54f6e01f80ae9543106455053d989e2191a916d22d27b229f2529c8d904c6294a9ecc2631495233647188fd04ca23328e0c5730b1d29661688a5894a336a476682951c2d251e33089110cde137c528902512aa1d7c19e873d06d205c424b8ff1070a0fdc4a34a518b16470251bca5104de28da988c42111d1471e9ed80268c931a3432440db81b6144a486c90d14820dac4d293ed262219844868a4106ca0cf419b8321013e4d7436ac685278e248c4b689b50276138430486d5238d4f1e13384271222250c84c8954a6bb26949f75311921a29044d2836b27da4c4444d533d9f6a2392988c66106ca0cdc19e8fed06d64fbc0b8866f2622106c4728ff111214c464428685113e42644465209a47e3eea83cc26511412a461c8918a94af223c16d889c94a3294452b4a4993c2236e13389c891b32a4c1338a48871f016c1c748c791b2231c46d4a87a4122272528c2671465293619e9036915b0cc419788ac948f1edc13287ae946f098c51b48c784ca231a486c90d148240bc291833d08524f62486c551134a19843378a47046215cc2d18a4106d205c47f88903a6fe239413393ed272e4fba472c89d27da127c44a48cf921a239446748eb91d6240a486c90d04ce098c5434a4794820b8c0fe89a527da4fbc24f84a10d0a291c526826726fe4c443f289230fd24f1c9ae8337067a262c4b689b5083a4262526c68505962544488894b1282109c9e385db20f20cf44aa4a4791361e9444287a3112a224c9e3935d066e0cf4448888d267a227a520c9a5247123ae475826f27e12436520826f1499240e9f5890891cb2394132890291d72a341318a4e91ab23ac46a8a9104c6294246ac8d5148d23ae475890ca7e725841338940a7df26cc4a98267113948e69f79239111e099444453f184ce290a9f7c97d1136098c4a853ed929e26b41338898a7d7234413288e691d72354475535d8cde4d7495d53c78cc208d41b480910cde05bc0b8835f092a08d47e393c6a7d30e8c9f3d18b05dd4f967e6928509094f8e00a8021015d48160079204a7c348fc14353518cd219bc9a853df816e092a9eec7d105aa1f2a9edc6770cea041499b49a581062692993c145264d4f160ce80bf085a03ba9b2c68b06b122062778978909b02649dd481d91022134132881c934b4d942b989a503364e1c9d2539b93be298c1968a8e934b4d942b985510b464f6c9b290ef27ba0ddc1ca80ed045e02ac9b590ef0cde269410181ab27363dc497449a58cde07dc17793c513494f7605f916301da15cc334840b0b1e0ebc903838309de11dc26153dba6ca15cc21593a58aa2168a9b2c67726ca4dac8b193a503364af43ed93d9a6e2173a9d2d36501da4dac330909f0cde4ed49ad9071092e12541c8839926e2168c29f90e3088a17429b2c661213e19bc2159365274a4bfc2a893b50b4614fc9ec93010746125a9ecc6770cea19bc05680ab01c2039c7cb91bd031612541cc810b21c54dfe4d9937f13594e96330909f274a4ed42159371257a173a4b4c49f134625a484c891ca74b10ac9b286770cd219d4330866f25ae0e8c9d285a3092e02b4055853f1f2d4ed69ec93b526fe4eba9ecd3b5275e127c4bb826512954f4e2ac839ca78b16742cc80bf278a01a49e993aaa7af0f446e844cd8b1613329e5d3cb098d4f562de8284a7a70de49b293d1817e102a4ebc9d714ca0ca44f046878d0a1a1c54653b1a76224929e7c41713d54f362a5879ca797131422484faa79302ec03453c78cd2089418d93baa78b15641bb8599072a4eaa9e1c059278300bc7de53bf92c20b544be53b793ae4eda9dec1990326245a4d2c1f713494eee2be821ca60305c498053b98176) (ReplayFast.packedGroup 6 0x13f4a1e949388b61742a48c37908262ab247fc667091a23faa46c187030213f420986790722126425c8408a91719640c0866f080e125aa43d48b290d28ae45f842514552aee27e948b157619e4259948798320f6c62a4abb95760f6c55e51d988261dbca4391c123b1522e1ec83df183d0e6e2ce839b081d19662098659291652342dd948f87221462a46c66f08b60e449a2548b88262a6a1b8c37906e11966209865915370e44207465988262a6c2dd866f26b616642ce86590a895226a4391d9987a0f1460f4a9b8cde146424a840115351966337845b082600541c186590a3642747d784ed27c605c48e084970802356232cc4ff0fbd0b7e32c816305be4762a43c3c907b6303aa42c4eb234a05c428e5483882648b6330865f24592ade29a853907362ab2482c905084a2adaa40c45b02394ae60a18026a3b309ac1ae4aaf88821dfc8d984930cce17ac0bc8f970a8a0ee42634aada576102420783b70302511c2a24a9b82f2060495c84c69507476424a48ff82f6100c2634519892612440c0866f081d134e2818501155e2a6c55684130a462a0c21288ff033a134c28c851c9537104ca404a27a84e178c9b745198a0614044fc8333155a141454d865302c61464212858b11fe44041359387144d520629185030a022a0c28d909d099223fc4fc833329021b3c38c911304de2ab2a40c16923bd50de3489436a8ff1024205866f28fb060424c516d8812102c334916ca2ff12fc260866922fd439e0a490e6a6a34d44204547b8c2a18642a2547983f203c2a3bc0bf081d51d63378401093147de00891f6a8e7162c60f54718aa6179c2a2546f8096024c057546d80923e7a2b8c6950a350dc62bb854481171414280808b0ae20dc2a35c5050a02140c27f8aab07222a7a005c00b015151a6348851aa8cf15bc103506788ea419aa32d07d06fd518e0498026a8c3140c27f8461094651643a3874ea8bf1d4c39a545d811a024c3b7545b8ea6128aa2cc5010a0603e421c545780b20e22a2ac69306c9514e015806ea8a300bc05780cd1f79513e3448512849302dc124534183324d02820d22f208151360cd9386a897171495d5449869a179433c5259813a49627bbcf7703b1511e2f58496a88b16fc141516f8c1604fc879916f060945de09d910322ee477aa21cde51ba20f346ee40c5818a075a269c4e909a627e2a20c0c104ad50fe7c78624a87b16e42db86788e4718047e845e18c260c7a180c2cd04ea1c8c8d783008bbf17842ef8544a87716342a25439864240baa1bc4f10a3548b61c88ff10302103a50ec69725fd1e662b190028def1a0c0598fdf0dee1e62228c477070501d62f1849680e71144263400180ea00040394a118d2a10a428d4a0b9416284446082631439233691688cc8abb157433c4a0b941609bc13288ae9417282c13388b4a86b1a5428f425b8356096aa19c19528054ab69568484a85306541ad42498b2e449ca148248a67f4cfc3115431883e42c2a17c57f077550b674a8e9f07ca3a82a15c09f047150a63a186f8a84f1a547d750d18d1643441ab54258a6615d480e856aa84707ac973513d8d12064c89e49c38766164c33e858b09a6181c2d387770e2a1d0c256816707e926e64dc89c304ca26f2a10c0f901ee3b829cdc14f02a63632549c2d312bd29c6538939a94371a2433f8a92941f286c50752e1805a4b827bcc1051ef146ae13391aa9fdf15f47f744438bce110a343c6830d0d1dfe2f3877ea1d7165c87552e78a924b9a98bc695213d49062f792408ac3158498b52db8af64b6a2e0c12b0b811aae28286aaa233109488c5415a82a191a7f0c3e3079234aa6accfe11a8735641ed83e30792350aa0ed41d283f507c1ed83e31a4d507e69683e91e1150767918f0f07ba34caa0dc3c91e0d50661f383d91a59505e3f593990fbd50568fe823ca827039411e4f538af60eea6accd5907960f747a94d599a960f146ac5093a1262aa2a08c05d27f9503e334866f093250360bc84c2a817135426f8aa6a813026c25d814a99f733f41e28cfa94470f841f38eae9443288c2108a20949709741358a4aa80f10bc0764a15827a04ec50a45a9817a03a21aec5a906b9424e4ca8a438936267a50dca4304ba09ac52745ad8d12424c2d64a0f941e286aa02c93b125e0994494535d927a127c49a52f9a6ba0d7297ac68925f2144a7f7c55b25e91de673a8fef19b516a63bc85a8a80742cc9aec77926b94226844925ca80306b40d48234941b283450c826514494c36986806e90370984135881a991b07b464653ff99a60f141ed8cd49ce70f1473953fd8ab607529fdce4b079e38fa9fcc3cf1bf94fde023847521214fd6130894494872a341308a42941f28ac1328a0ea7bb0c949ee49598b323f6c9e842d585aa25629f9c4011ff5471e0d791c69cb3016402b8e5898ef00e463b4e6f80b2015c73753ef864a20e29f6c3c907b63ab29dec57d0b454ce699c93bca7bb04ec92853cb9a660f2c78e53c7882e44a29aad35512fd4ef69de897aa71306643ef537ba7ba1fb21aec68b06b94d569aa897aa6bb1a2c2d65355894225d22d4c68b0b5141ee3bc90b29e7b41ec4c8c991132503ae0b8818101d53cce79983d9078e3cb2799cf3d078a3cca99ec20f015608da99cd3bd032224828f1c20d067608d28a4c09f0465428e0c88924a133)) (q (ReplayFast.packedGroup 6 0x289e1d28c088a5b2e7c290899d03ba14b24cec52104822e7a4c3c37d0f1e0f741ec8d62930b010408f491d9bc611b42308f5891ff065444c477da736337c0a88d1087df1df41f7927f24ca2c841f18c5687df30e41f78c5707921df21f7c3ef170a08bc3be83cb16411df63be8c448f23021c34e477d874e306c1f78b850efa30e43c88c57045e0f4459047918efa30e41d383cf18351df61d38c1b24fe499459083e918ad0fbe3c88c1b0efa0e9c622927f1872141c28683a118560fbc938479191fe2b9c3c8854b007a1df4283850d123a311421880cd177e07ac7de491d8a1214341e2891c91ff0eb4286877d0a1223fc48ed00b187123fe1e28c448efb2c843be8c3907a2306c1e583a718891e46285850d00ae01645cb477da4ca315c1f183e9188a0e9c60d47018842513a32bc0870a5b14b42938525037f06fc104452d8346194c36e852d0dde0822329cf990345059616882750bb6182433d81650efa17d20b2c7010e160592326c1711fd913f62f1849089a7171c2a242df869e167c33c41638f22104c26984fd02c605a6514851d0a3605bc34a899d0b7611dc2e6416385be1414281898509a61e4427e84eb0706004416f841302c63ebc47f865f0cba14ec2dd83bf1505058e3c884fd0992104c514852305be194c282816902c619340ce8919112225cc32b898e89a7134c27e465786660e6e053839a89fb141416f8501130d134e209879109a614d447f817120e20b7c28285031309134e16f85050a06134c4c285b70f22104ca4285b70b7616e429d84130f2228a416f8a27092a05e42638ff92462195a269c2df0a0a1f4c20985030a0a0b7c3c8891d06f623fc0b78a2928f6151427e84eb09a6521a514c69109da146a27ec4130a06141416f8791123a23fc0ba84fd0b9a1a5428d84af291215cc33c85e31309247647f816f123a267427585cd144e26124cec4c30cba146a48ec4ed024523fe7d7851d284e18dc27585cc91f30cb431246578cae525460f4147828e4ae2436c03f28c51e4616f87818a0a13fc4c446598a76174a32bc3e307b62c2a269d47b06e213121cdd1790c490b7e16f94830a06195c27f886510ce134c1cd82df0cc2104c5588425120202fc864465789a60b7c348865d0826195c27591830a3a0edc0b7858f098611dca43465785be101634884048a33066c1b144d385be140428184ff0826134c9168aaa89a7146416f869109a51466a4182de8807067428e439b85be0e6c34885190806134a1cdc4ff0a32140420982df0cbe19842dd850307362aaa28cc5bb05be197432f850309fe14648eb84c302de05e432b8659092a2a8c4fd84e5189a118422f8b590e96306232cc2df082619742dd8519098605bc28e4657882614742e485bd0cbe140c27f8443156a27ec53784e9066a2f646028275067e29741b082c48a33104c16f85bd099218dc28c84eb08fa171c916865302d2058c28184ff156a27ec559833520ae1e4c369815902ae0f741f18bcd17f2307c14a822d16e9146616f863709f60b7c31b84058d2a1752201c2df0b76198432f841307370e44a3e840e85bf104c16f84050b760e6c1c8947e8737104c201839b123a0b7a202c41305be100c28c88f90cb213f427f840510c21104a47451986f60de41bb9350880b4aec55b8aad28f615141db876f030e23fc33c440387360b7c47c86590a0213fc209899d154d0e6e16f839105be104c1cd85bb0a310e6e209850111f213fc1cd886f10da0b7c32c8aa72576103c0c084030a32511c23b8371290d100e47c84ff0a020e6c436886f05be104c201947f081216ec95d440387220b7a1cdc2df08260e6c1c8916c87370b7c47c865909fa13fc1cd817b030e1014201943d291a199c261844110c252421cdc2df08260e6c3348a9a8737104c16f839b06f223e432c84fd09fe195c1c8840f281e110425d88610c41195e2dd84c302f205f4a3a943c85bf23e432c85010a0613fc2098aab10ce219455182df0cae2ad42e48611257646041db85450f020e4c207478189fe140c47c886710ca19645518657156a17242808aab08260b7c30892bb23020edc2a284fd030e4b5a32bc8f90a0613fc558861f05be196455185011556104c2128901017e195c8bf847723b1195e47c84ff0a060b7c3c08ab10b16195c30f886510ce140455584fd076e10042c78abd287a15123c0c4ff0a062ac421289010b16187c2808aab08264f441db858f18aa13a44fd465789fe140c209859d084a24041c994768c4351ec2a283b709890b7e47c850309fe19645518501155627ec2778ab508fa132443288670ca619342098ab10b16109431089010f221e4c05f87810da647641db8aa514520b7c96085c70bbe4aec8fd8aba85bf195c326850309fe17d416f82cb25fe2a12552c16902c6140c27f944d01062a141998fb091f3104c8748ab911f213aca1b84d291f32ae432c8503154a109484f88f89573104c7d7817102e6192a4cec473291d2476257948e920b052430e831a8cb3241432c850309fe2672233cc4f08ce307a482c6590a02140c20985230a3642744cd84c90cb2194c0b4864d0a0613b4482891d12ee2254199917323bd241628189048cb3104c32c81730302522c88b8faf0a0213fc55c85e31fe1445e32c818108b617cc88b8ff0a92b0f74592548b8cb2522ca4685e3030e) (q (ReplayFast.packedGroup 6 0x2f434583010642166c33484e9217a26a403e809f044a3fe48e2825321ce052418f81c31f8d01f61808321136616844c68161135e42f44d4861f033a02f42cd86690fda1fac2d4807700fa051c26d896f041a0c7c12991c703e6163c99e44db8c3e0d4493c830182c226bc4d985a1131a1644180897f0d16136c4db892521460ccc360871b113a02f40ce84e9082e42f486989a904d64b4c49e896f238a478404f878b0b521c2c8a091428e3709bc20f94028d8326cc26d858b136d136e1808161135e16844c6859b124a136c27684f113520eec4cb83b30d82047408a8dbc8d830cbc4bf44db860224942cf86690cc21fb43f58647259e47742de899709ca1dec08e906d022a370a180c161205e26ba0b0c71b136e0c0426e816086031c6c4db84db136616844c6841b0a1e0c84180897f066e25bc994892482c3136c4d985a1131a106c344859102c216b428985870eca1dac36087210eb21d044bf47598e3626dc26d911312491d0638d89b709b626cc2d0898d083619848118925113a1c4ca1591cc82c3064c492413f8766182c09f90f307361d640b0874107e91c6e492819309b626cc2d0898d08361a2426f85130ed61c8438d897f065e42ca38dc9b30b42263420d81930d12137c28987610d9e1fb43f5908312de477481d899689b7143c3b489b709b61c6a3b4c9b30b42263420d89250ed22274137897f21062bca3b4c925136616844c6841b0ed224f456a8af3a65225ba3b4c9b30b42263420d89250e264bec886876b0e421d843b681930d12070c579896f21061da44bf4af389c2182447c4713840a0834389896e8e3726bc49285a1131a26cc20d86890326144c3af876b0e161c8438d889d04de25fc841896f02760ca483790068e3726cc33792bd12fe09ac19793651f1224f416581c322120b0c102820d04e625bc09d82fe860326bc2d0898d1366106c2c892c52156500c4d789b30b160c044db44db89be2492180c7ed0fd647744cb84db12490aa64d781b90386258c13a8323258a1a347c3830106b2193c38d870305512b56841897f04d626ca55fc58b13651da61a88f890ed12aee09885ef1f6e0b240e182f4957326dc2748924956311f41c1499180b207942a7806f253e468a266c42109991cc639889ad082e2622398c41524dd1bde340813d09ae4942312c0b5286112b626583b30737144c8aa84ac860b0f3c3984165932a05944cb869712360c144c9819f0736259c8178ff506420cf44ad899904ea19f430491d50e161e2c28f84c90c490e6e182919713250c1648d8abb1126063c213868907362ac4182944f013e44744a4908312ce246c55d8893084e0ca41cd868915a90e6e48d833d066e26649948966860b2aec44984271236063c558944f256e1d844a486cf2106259c09d8329256505964ca839b02ca24cc48d8abb1126063c341826d205e264c21386f72106259c09d84df256a44f428989830ca21d7c354870b040a0ca418246f79576224c4c9842712661a0c4a48fdf13221bdc3bb85ef0262462c3a18ff1070a0fdc4c1439b92360cf419b899912ce04ec30483210cf6246c55d8893031e2ae41cd4165957e0b8c4ad8af306420cf419b899902ca259a579caf312ce420c55d8893129240bc4c9891b014e137c95b89949613184c81b4af3a05e264c3428abb1126246c09d8ae78652239621188e495ab246c09d902f13262aec449842711c92afe55e85f30ba92af619e945495772aec95e85d495772aec34b819b12362ae419a9023066e3fd44b3895b0276182413a83030e161e2c4ca8a378cfa28da55dd2bd13312ae6274891a956f14d42e945ab884e16aa55ac32b02c92ace26e90329563137c48d46f79126256c4998949084e1bda556c1df03c2326a552cc8d1ca52a6e33486750cc24b5c7f44a8587c20f7c6a54a839506417471f4a8387960f747194a6f8cde50441634a5d8aee0f02518d0f715e5289e5138d271a5a0f146954a27944e3c241e58f06944f0f746ab498787b6261a504c6e92751281e1ee83e91c95271e2c7899d8a6615aa37ac5370ad51bc629c856a8dd314fc2c746578a7a163a12dc1ad04b514b67da8f90840f0d3409493370113179416240358a420d2c1a6834f175e02245cf899d0cae2c248f48bcb0a5a2b540f2803504562fdc17c8a3114120a8c0fe8be0806b2ebc290852d15aa079402b91e9179600d460e8089173e15bc4ce8b730a9200bc0d186dd0dde1b9c1038275037914b62968baf011226741a5834f0dd21bd410086f114111bd65b991e917960a345f046f1811247a45e58baf133a0d341a78275140d1ba6296865723d22f2c5848baf011226745cf834b069e08ac0ff8bf705f22822296cbaf0a4207742964657811200d45d78521013e08dc32b81e525962b5232bc089173e00d460e8baf133a4b8c37a86b5013e148432b8ad5157e015c912465781122e7c01a8c1d175e267497186f10dd214849318a268a5b4b2c5b94089869e0d2c90a8c0d006a307404483d716110226112822123d22fdc5b78b72806b00d45d78089044608bc5cf899d24362c24290834b069a0d3c17c8a3105462f840fe901b168a05344e34089806a2e0c5b94035975e14845fb8227173e267401a8ad500ae0794118822d16122afc32b8b72806b2ebc5fb82270a4208c41168b0916e6022401a852d00b6) (ReplayFast.packedGroup 6 0x2e41df444f86ee0e5c0958495089e15124d4c5bb06e1268611e8091046925d60b2897491f318fc8fd48bb8c7e163a3c5c0bd04b11dae2f18494895704f4255474d8326133c28947418842137c2d64713882e270a360c5ef269514be215947686df085430d831e841708443cf40338a5e00cc1f4820b1c163a342a4803307d20dbc7b48caa841700cc1f48e8d07d200cc105836f19561b0435686ef0e72082c1f483e300663b7c1f58ee307ae3b741d181f50e263b6a360c1db00020344746452f80660fa41b78cab0056082c0ed83e31dbe1adc1d192271db514b602b86ca86df0fa41f18033075a3b7a17bc52d210d082e01983e907c63b7c1d68cab07463b6c1eb8edd07d63b8c1058583013a4b7c770800d1b363ea41f6805909120e2439c86e50d7e390c3a0901b1cc214bc705400d88c20032105c03307d239fc746803307d20f8c76f83a31db60eb4655805900560344036803307d20f8c76f83ad19560e8c76d80590ed639842ab8087034e0dbc015874d006a2f3c1f58ee307ae3b7435686ef0d3a1b04971820b01ea08fc17b81d500c6017c0c584b502951dae068802b11751d361f483e300663b7c1f58ee307ae3b7474683ad074632ac76d802b01a201643a6876b1cfe1e2c73088bb83ca1fae98683008f170fa401983d71dba0fac77183e31dbe3a341d68cab01a21d343b583a31db601640158587013e1e2c3f58ecf03de01bc35786df2846406c70547eba41608da3c5c03307d20f5c76e83eb1dc60f8c76f8e8d075a32ac068874d0ed639fc04381a707463b6c1b780590056366c03686ad0d3a03d431494208ed70e8c76d83ad195605c42c1809d1f524b7c2158ee10926122445d81e503de398476785571fd11d3601983e907c63b7c1d18edb075a32ac02c8e8d01a200ac1f58ee307ae3b740ed806f0d5a1abc377869f0dbe508c70581f50e2739841808713013a39fa3a0c035179e3ecc83a47139f820e2c24483ed16c63b82365c1e700e118a623986288d8b0f04298925a8d830f5c1f480331dba006404e81d51cfe08fc97146bf8afe12cc1e04531a4b21aa41de43fda8b61cd204bc09707fa0ef2297c1e125cd10ee94c9226814312cca17403380660f8c1f583a71dde425c6d0403387c600cc1d3876a80671d0422d83e30d8a11c436086bf001b03e41b9803300b2122421d85310a5e0e3439c86cb0d6e003408b80a100d910ee07c803300b2122421d87130e991dae1d08ee68ed30dcc02c8489001a1d3421d475980260e0a3a0c6c520d20f8c1d38e0f053a3b5c14d87231da11c4e36586b7022e029c03646c587c60fac1d38eee8d830e9c77646bf87560e9c65646298b76189e25784568c1b0cd431445dd864a42d2255c193099e513c8aa84aa87ef410c2e7434388fa3f42180c24125c50bfe4ed93f113a10a262578b8a839b0884576407f867a0da203ec9b300fe01f414481cd113a09bc136897f127a2af419e836902e6443a0e6c1cd136601fc03e80bd04b20bfc89d897f04d624f40e190d712c625bc1778f890506276413a8ecc85ff01fc95e807d017a096403f89b3060224f40e189630642095c102897f0d16435c4b78f89124a09d49ba813b235e0bfa144c9b300fe01f414441cd936601fc03e81cd05131a4c348897f04de09ac44e893d017a435c12c828904ad073603f89b300fa0d3c1a1889d04de25fc19e81cd06d10d0e1a7807d017a09641a1943d02ee51e483a4343869e01f403f860d055210bc2e4832b9f0a265a180c26b067a25fa154c50b225507360bb943c80ff01fc44e81cd12fe09bc4d94289840a0aa44b7407f924a26dc0e6897f066601fc4d784e100fa02f412b82050cfe435c389896f22061c4438586d30f1644541f191e0839b01fc0e6889d051226dc4d7807d017a095c102819b21ae25bc195892509c24434881813b08261c4407786d3013e4aca144c9250ebe1c2c03e81cd113a02f412b8205136e440c841896e839b26dc03f89af0cfe420c4b78609039a1d843b6892509c223e20e6c07f135e24944db84e1204a26ca03fc07f157e26da0b0c5bf051101fe03f889d136e26cc33e826f04da25fc49e902f066e45f4190896f124a258c13a91d50e164cb203fc9b700fa02f412b820513660584817897f21ae25bc193807e82c30c8403e80bd04ae081486b896f00ff26dc4928ab922063e3c51b407d869e1fb43f586610cea16844c689b302c226bc180832100fa25fc0cf8343017a4bfc19b833d12de26dc49286090cfa2ae42c590bd0c4e26a43c5870b22064754102827525f6258c15a81cd230e1e240c590e3004e01fc97543438b42263444e80b51366107c0b089af00fa25fc0cf83010b2224940c7834320de037435f86cf06ae26dc19c896f09b61e344cb43578cfa1b121a1c18f0b42263405a8161135e01f44bf819f060214144d986610b2219bc1368fed066e0cf449e82cb12de26dc8be83430c1204ec33e896304ea17748ea89a10e221d0c0b6932b07ed01f61808321136616844c685910d1601f444e826f083e065405a862528521c6c38f8743261101f60b089af270626cc03e89b70d160c0419087ed0fd609ac16c83570e3e1b4c8ee899706762494851896f09b7139481d407d86020c844d985a1131a16442c5841700fa24f413582d921a101f649290a3136616844c6858b0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c16254870387a20dd41bb837b1e621224795448b89161f822d6c59504ca10842d6448b89161c0c38284a725411c561bb837b1a6e122469e4155814e0552382c68d0326132442d81271dba1ee440f80a708464442381c4c9003a1f1c3ea81270f4a1fa436dc0a7256d1aae1ba8377075e15a4832448b894e0aac26484f70916172c43e44a986ee0de41bd8f3709123cea245c13d03260fce2a0853d0a6e1f641d98415016e1f1c00e868d0a260e6c3af86510e7a1d541f98489095102de1d983472252165c05b873f0d561d5c24584a885573b6c3f6884105560ab626482ac85574d6c2eb837706f646ec76d865f092605c416b8125095a0aac381834503020de4337841102f2199c26387150e0a1ffc3fe880d0a02181c33d86db0b26202238ac4f11aa51c169ad865f06ee0dec24981710bae46ec76d82d7024a12b415587050e2a06041bc866f082205e433384c709921f743f787d507663f8a256c37706f646ec3e542d78596212a156c37706f6124c0c0837926b619bc20881790cce131c09285d71db646ec24387dd0f961fb43ea87bf0fc210540c9813d0d0a0ecc28984ad0ec61d7c32887030e7a4b54156912907e60b5c9a44d5386ee0dec249818106f24d6c337841102f2199c2638171024a197c76d91bb0fae1f743e587ed0faa0d1425087e11f5e427c3f487bf08261e942c9813d0766063c05a86aa908321046a7cedb106b190c41a4c8f83d60774647484190821504321886f8c02173a420c5410a7a14dc3ec8377108221bc6a98d4f1b3a0f44694829b19d136761bb83791ba60a6c7884d4f86ea0ddc782829b1b8d21be1ba837906f612246a7886f06ea0de41bd829b19de37341e88dd89aa70dd41bb83791c6238f41e88cf890df21bc71b4d4f86ea0de41bd8f191a5e0f447854bf786ee0dec70884891c1921c61bb837b1b4612246ce486f99fe0f44720485782fe19e2420c481108121462f282c2887f140c280843e90970d9c9bd48478d2e408a421c025002e0462420c025002e046a41fc69706c920b60fa81d68ff3190c24247119f720dfa0b5c54f02d505762659352824f0ddc1bc842b27a100760938711003a0dec1bc815d21ce210c3fc8851066a3b7441f90bd109505760938711003a1fe44288335067e20b43888127003a214476e883f0cae212c2c5841702b920b60938711003a20b442887f91dba211c9c89328803b00740cd83690a821a5c2e7401d8336007429b883523923fd40eb92fb044a3f141d6902a906b15042e74711824e4af4425871110862fdc1bc837b09de210426490e7105a1fe441a884703261c043b084db8d9e136a388c7f9106a211c26781930e22161c76e883f2722212c2c992f4906b43c40934711824e43c4388483189da2fda388c8471dba20fc20a87f909be049c388882d0326212c2c986890e021d84367813f10862fdc277903b10811c4605e8541004a005c106833b23c6094c2328f9f03860a12093c1270f7d0fc615b81d6824f1f441f887a51dba049c05a87d4824f420c3d281270f96150401282871c76173a093cedd0e22420c093813b0f991c4628287d4824f420c1a2818f0fde1f34093816d0e2209d48ea41278a8214f429b837706f6049409384930fb118c6337825487e3008c00b80af0fa220d4349833d06d205bc84188830f4a132476e837506ee0de41bd843110ae029c6ac8d3b1a9e354c2c38631098e0fc4194883087e3063c1d983f110e24bd44374883867a40ba43cc87910fa1a2444148798d061a1443c4ee7879e3d8a41ac7d10046005c057883497ef0de41bd925e90af108c20c8856906b3b741ba837921061e1c32b83790d260cf403f902f02de10c48c48ee717ee20d441891cf10712fde1ba837906522fda773c3790ffa20148e787fe9dc71a4c19c934f08dd3b8686191370eb9139e08a84e69dbb16841bb83790192104276dc5e326b53b360b7851e9cff03247d14e61a4e63f3408481229c8b0b941b24e3b85ca179416281711fe938ce210858b0b59382e7c887449bc74bcc98f4d57a5e24bba6a5c0130022052a31dc63b0c6219e2695cfbf09f5251e19689469a230b1c32f92fe9a0b270c6ac4cad8996137c26c89f098770fa41e88c3a991b13840c990c4861b1604186821c986b0f9c1e88c34901f0674a13476b902e203c1328814872f0ddc1cb923b0ed5315e2b985750cf131164948267110d291652283689873152c91b4c2b872e170e2f785c296e72dcc136826b111d30762dd85d2983709ac4714c0da0a615142bc8256981312844994c05822a248a134c26912752fde7998f411e5e0f9c69d4be18ae615e48574bd9881a0bda5e7cbcb1c760f147224bcb87b60f247194b858e8a4e7c5c248ab9156098c4e64bbf821a3ed25d7c51d0a362e7e0b9866104ad2e5e1e78f16970b3ea412a4b83842208d2512ca2512c109a644d826912f92dce443892f04de24ea5b7c5bb08ad2d8e6ac809d046d2d162e2854496430cdc9424af3884e4ca253ec19d01dd2896166897c91fb23f453e8a2495ab1d147d44a7d84d229f250cc26d04de2862533c33514cd2afe9ae893895734a747434a4b87c6341251fc5e5059127665258a3f04c229f24e8cf5109ed082e29d820a8dff0ddc1cb86fe8eeb1dd44ec89d0948b05cc12c49d984be097447449d191a609a452249c3817e) (ReplayFast.packedGroup 6 0x468415388248fa3096c3f2826f05f306bc0d68e8f05f239e212dc7c5068a096c0d781ab035a47941298669271a20ea3e6c7bd10b1096e34687bd04de096c85590ad0f9620bc26c8853099e1fea3e5c71d0ee609bc84d425b8f7a06a40d6832104b620bc3868235013e161c8a643458f721f7a153c345035e06ac0d6826f0d1606547478e791cb60bec152c2fd054a0a9c80c47c78f8a1ef49ab87c70f96106c3db841d10b11f2e0d787c523ca19a40d681ab04a605ec18f866f23424d5c0ed81a9002a423c7fe87e504da1eb43d58275191e383a3e3c7c526ae076c3dc81a9035606b400a88770f6a09b420d908f1ff9106e3dc87c50f7a1f1c20d87b48f8f1ee43e287bd084e107c42a47b19c1e387c1478d728837106c3d847c389c242aa12dc1af035a0c5c18c817b0cd2096a1abc3570ff6202c3fb858b016f065405b4357814e063c3e18593016a18941ab884e8f87217487c883c8f7f105c21287b08f7b03242d0825a8f7306b40d587c504a647940b9866126ae4f8c28f87b909e228223dcc7c526ae06ac0d691e50cc2094c0b9851f27c61ee42768a088f731f149ab81ab035a4794330825302e6147c9f184f9275206a40d6864504651e961d98ee08f33161c9d4477d835e06b419d84648eeb108426f90aa8ec706a40d6875127c608ca326c2c30582197c3264751835206b495e873f8dd208d226cc14909b11c6e38d845f08c236aa38dcdb308da3c2a38ac5a1273d1bd62ab81f920c11aae00b87988d43024c86f427180b2153c0f282708a8300ec3a8837e8a7b1d2c3c345378efa420226cc1af035a187418f40db8326137c21180a701b512b69f1870c89531dd4505448b898e130430884fa886b345475683e91d7d0fce47e8a19183622e21bdc68b206109a65b9826886f3109420b889086ef07149e4437589b20d0216bcaad154905762f282c6827f3b2c1828ebc824f14640574121a5863cfc79a83cd1e89046e3508070804b10540ae40238996105409f401d8d264bfa00bc02506ea005c1bd801d0046411c3eb40238236008c76d848a82370ddc1bd8023092605c400e935b0cbe147c3f0407f8d2601fa05bc5930e35008e39f801d004a005c01190990ec6046c34a8a110a3e05bc8c487dd0fae10d43ea4023803a0dd41bd87ed093a1f5c4218484803b008c16b873f016e12a409087e9095a049c3ea8379003a1f443e391cb0f86098442392bd0f7e0c847ea87ee86f30b5c3f4841b09920664a2787610d9e02dc04f837906f61efc88a87cd21ce1f7409e83f2895b1fa404f84c90d561e9495b84311dba1f1a254c0230fc1048624f87ec8047048405b8023002e02bc1ba8377085e14dc1d7443586f20dec21a83b30e2a11b46ec43599d2a3a641e78ea085af353c9ad866706f20dec1bb849302f2131c8dd80b70046005c05784a909ee0d6416b853c86b315044d242d79db612a401180b7002e02bc43c84131a9e4d6c32f902326721f441bb837b092605c48dd82d7013e1324256871f06b21bd428987610f7e1f343abc6cf22291bd69f78804895b1d9c3698513095914f676d837706f6124c9b5853781061bd2256c805222a20e2254c0b726b6197c0118017213e02ba090c0b70046005c98b80ae816f150429e8537095204849cc87ed016e005c156c5691f3d0486090837706f646ec9ad849302f2199c25684a90a1e1504012828506361f3413a82ac8caf02fc2084121906a3b6c05b822d02421cfa254c6570fc212a427885410a7a14dc2e78edb0fb1195e3f084a90a8214f429b8d530fb102de05b81210c7e195a381c23d046e0cdc10e45d78d1609942d7412186ea0ddc1bd81210bae1c541eb87571a8d04861bb837b0e0604841e88d61091235423abc4891a811c561ba837706f20dec3ab45d787d20f3c2eb470386ea0ddc1bd8f5909123d2a2ebc37706f20dec6a684891aa912a625487ed262e1aac214837906f61e943ea85d70fae1c0c41887bf0fba029c21a83b31aa91c0e3eb8017004a1fa41ba837b0fde195c2c5811b1239175e3f4837909e213ac3df87ef0cae1f74053858b261d12a61ba8379093a1f5c27884eb0fde1f7432b87e91ab2162c214812107661f5205bc7bf0e7e02dc139837726b619bc1bc837b0926060420881790cce131c25683450bae3b6c26487ed0fba1f543f486830b264d843e6831b064242f432187ee891712843f642aba1ce13da05bc0b70f7d04861bb837906f63d9c2448f5c816f02dc25482aa816f122c09082ab093a0cbc19a801d0fa2148c209842f08521f5c26484f109d620843de885f10ea063c09e80b689170484155849f0fc10aae155873e82430aac39f848b108212a43818121065e1f42090c541004a005c81c81210e2a0a1417287ec8e2b21c414e8bf68e0712a424584f1066a1fba254c84109521c0c38a448b8556122c39f87638fae126c3f0473f8a8214f429b87d88e0b11842368f3089170aac264837906f6122c382886710c6439c277883310d618248ea867f065a50fa382c48b10820ddc1bd87050e2a1cfc2448cf9053a1204674473f99fe0a742408cee8e0b1cfc38247579e9e12247a3473f829a1504012837706f20dec3ab8489090221c46b8832f052e0a1414387d10e7e36b23abc481029a1504012837906f621c46ba832f052e0a1414387d11b661cfe87382e510e5)) (q (ReplayFast.packedGroup 6 0xd5c12d859504ce2aca38ed0ad0e3a1dcc2eb435786ae1e669f18a0886af039419e83570ff6096c3cc80b30fca099c1ab859501ca0c843fb868b286642c4a14871f0e860f5c85447998f4e0d5e3d180e506ae0cae01080150c820caa3bec25b0166099c2ca80e506421df21abc7e506ae1e6443f837506d51e668d5825a86af096c3f2826701ca0c841ab477da8661e64858470789b21ecc3be87070f7521f619e80e4865702bc9d440659e7a0caa030c06500c121ee2b1854490f31a2485b4875814e3f9a439c67d05b6188c87e926a90e3481c1e0857f0c8d21be063802690db1084324486b88824694277936690d307f480d486788f616ec432c6010ba1218e23d91f290c312448c585e70509217e187833e8b2f165c9ef485b89d6147c0b891a48e6f13747194479809e040c23c811e82d71cdc0b548598aae06ac2fe8fb3287a16042a248578b7a49cc141801303863e7a038c02d00e115762ac855c90ab0b643244017802e3032429c0171689213e00b943a8417005c10544d3802e134a425c01710d9188600b86209093005ca3d4845802e2aba421c01728e1051e00b81468bbf005c2ef4841802e43b241dc017289520e600b9144906f005c9934835802e4eaa419c017257520c600b92e8905f005c8ee482b802e45c209cc0170271071e00b81c6904b005c8294823802e438a3cfc0170f3d208600b9020903f005c80b481d802e3f0a40dc0172005204e00b8fa6901b005c7ca480b802e3e4a404c0171f2d201e00b8f8c804f005c0134545802e1512298cfa90a623d4ca2048058a8614fc29c941690070b4c3e447ff859e1f223b5c17d10ad1d060d781ab147d0dde33e874080ef01dc1bb45d78b2a175a121c2430ed51bde19986f68ffb104c4c347f583ba2ab23f9c67715351c362a1870c8cb7150c32d41998d2e39120a1c19911fd01ce0a180728d1b1a3450d416382c62d423f7c163176d1fb60b18c128fd3058c56f47e182c6310a3efc16317a51f760b18bec8fb3058c5bf47d782c62c5a3e5c163188d1f1e0b18c2e8f7b058c620479b82c630923b1c017047e096c84247518d0a25a2340c6810f350a7e168829e8e83099c88c473f86fa4ffa390c95928ed1c362f493ac8cb717a47b845dd89ca502a2d6c32327e112b6354900e88cb0b5c6f38df503ce31fa1bac54310dd0d9e12d836704c6099c4244367948e096a17ecee50066347a17dc0bf0edd0be641d8421106d0a96211837481cb12b439f90f101c9091629c93170ad5090e12d825d0f8d05b6348911a82b305c416440e58ec603940d781ad0e7e11940ac87f7065220aa0acc0e5035e06b439f846502b20c8c3fa4159865e03960ac80e502da1fcc3b1882304b6090c414416d81ca06bc0d6873f08ca05b43fa82450ec620aa122c1af035a1cfc232825b1076090e132877482db09d43eb40e582b203940d781ad0e7e119412d8347035206ac41b8803104e04ec3eb84ad046a1d442c3884510ee43640c8868b0b2a09940b18e55048a0a920acc0e5035e06b439f846504b606a417c8159108a20dc40188770b2a099434585dd0e4245240d781ab0d82219428181ad0e7e119441b825b068e4f7427288610b9621ec2ec865b05fa1f5a0acc2f902b203940b682fb0fad05b60d781ad0e7e11940b6415981ca096c0d581590486091472a416d8b5a1fd20acc2f902b250042c387cf0fb20be40d781ab0d8205b41b3825b047e2074132849f10d10d9e3ec81af03561b043ba937e82db066412d88070b2a0994386415985f2056427f82f9035e06ac12d83472802161c1b3825d033242b438f816d024a0b0416485e505e91c36210940286cf096c3fb884903261654130874082b3096c11f88150ed6056217cc3670f7a1bc2072c73f01ca44ec25641598fe21dd440b40e581ca096c11f81a9035a08d42c381590fee205442288490326206c2ca874082b306a40d682350b0e03943ee825b035605643ef8199064a201c3e587f10b2a10846f78e5103be4be20acc0e50fba096c11f81ad1006283c1928e7681cb1f7412d81ad01ca211440183251cee099443b40e58fba12b40d481ad0e1a08d404f80e50fee212409d819309be1c043b086cf06520562072c58704b606a40d581990fbe0c94403859504ca108417c92f901ca4df23efc73f04b606b473b8265100e137c31f8e848fbb06bc0d6873f08ca1fd441b81af035a1cfc23285ad9056064c0d781ad0e7e119412d81a9046a161c41d84df0b590d5638f83548fb306bc0d582e710a11f5e12d81af035606b473e8e8b0482397a3eac16317fd1f469c487ce8f9b469c28947cb84b609743f847c784c221223dec1af03561ef239fc1a9035a1cfa1b3c1af03560b8c16182c10cbe05c41b347c585d220fa3dec2e510a11e6604f879884b71f140d581ad25f6096a3dcc661228d10760d781ab0d82150c29f853910a2505a20dc253068b19840b98fec854f35e41478e1484b7096c3e287bd0f7210c212dc7c5068a096c9ab841b0f9a10743db425b8f8a096c9ab87a284b7096c1a287c70f8a06bc0d581ad23ca094c330866902f605cc18f82a7102620541b4833d0fe24ca440c42a78f8a096c3e791e5035a06ac12981730cc20da48e48543067a173a12dc34509fe1f143de81ab035a1a3412d87e504de1f4485687cb23ca094c33785910162) (ReplayFast.packedGroup 6 0x1204163831d235a174c2ab821510a50ab60d2879907de141c28582ad05260a443e48b3f16da120480d856900c91f2630083210cc605dc3e481fd24f91f26300879907de141c2858b2b09020192156c273034a0ab41b98bdf25521eee30081fd0cc605dc93e47ab801e3e7a365c899112a127c44e43738f320fbc32183018a0e142427b42ad834a1e641f782ad0d962cfc1808b2b08a61c8c5aa845b08fa2d243dd803d0a9609cc1d283730f551eee5628b370f2307ac61c43018cea06240bb92cb03fa087c562822b0fe2095c5998af1166e03a412081e501a222ba09bc13706011b2e3cc928f07dd0dcea3292ae855b2d0c0d28bdf0f320fbc283850b0902180403241a58f320fbc22987bb259619d40c482ad15962eec1b987c9174e16f440c8b37053200b407c882d175a2bf43e982cb030a19c41638b890506069402b86cb060e1ab43c88b9890330134240915e8f930ab43cc83ef051e0a2c59b928f17590ab6331817705963fb43dd92cb0312061433887fb105220b407482ad058a1f245628af110320344166888a8f9306141658671058a1eec965828f0f922b3c068888b059a223a156c7bb0cea0624156855703ea3e7c007801303aa435493942ad8b7a05dc3dd81850596198c7f68671058e3e241428013055920b63dd82cb0cd606140bf8671009208ac1108f9f16860c740fa828f058e479c5e448298ff61eec96582cb0cd606140bf867106420a641458353167616f440c804904423e7c18e81f5207d206656281770596198c7f6818915e203a4068888e8ff71e641f7848124f51fc633a8189165e2d0c3e9c1f50aae087c7cf8257001e07523ddc79907de114c3dd82cb030a142c338850d103220a43fd87f1052e1f4c9478c01058e12248438bfc8fe31e641f7845310321eec41487fb0536142c28687f1210e2d542448b4c9053079c0ef8b81159212241d28b7a90331eec16c82cb0cc6142c0bb8fed12ed086e10d831c8ff72e04244928c8fef141c28580648f771eec3cc83ef08a60b2c0c2850b0ce21fdc162881902220a6c3df8b81251a190c3fd4819859619c40c287f7058e155c9b182c50b7a15143cc83ef0cd605fc40c8b2b251e45949424819859619c40c287f7058a16f43cc83ef1032174c22d848108fa30e45a448198f320fbc32191f90f7d205e2b492aa8fef1eec3cc83ef08a60b2c285850d0fa61efc32187f1210e205c5aa8b2b169a0a3424487f71675205e3dd87d30f320fbc16587bf0c86114c285829b051e2e049468b690ff712243fbd2ab0ad224d23f8cb2f05362d823ddc2cb0f320fbc0c2867103720b1c3fb87bf08a6190c3f8829b051a2d5459d85bd0ba60a1422d847d00362d243dd854b007a2d3438887a68fe30b2c338818503720b1c3fb87bf0f320fbc321845317022cac230828f16d216f4142801b0f764aac5bd85f30fe11fde1658671030a06e416387d28fe31e9ca2f90508fa70b2c3cc83ef1efe4a3c94d8b6905162dc23e4cbc904562c023dfc7bf0f922cfc14b8b428f930a6c14e8bde8f7f2db4595829916e11eee285850d0f691ede2ab882c8f6b15541ce47b389121e9c90891ee8f5f08f411b8215067d1eb602081188f572d3414a8bd08f531ea414e8b8f03c22b4a3d4cb2f03c22b123d3c4891f811e8e93b8be88f33141c28687990f461eac3d38c11187e0f641f38c31162a10c41d183ad019a308c56e8059006211a403686b70e5a470c3d447ab8f461e641d387ab18611e8e1e683c70f460eac1d68c148f470f341e983d50cd605fc3d687a318422c34118822f17f60c745bb829d05224a4c5a447a38f320e9c3d183d5078e2c643d68675031205dc5dc80f104ae1ebc1e38bb907aa2c64331850702ee14242c6823106d227fc47547af9eea198c283850b02ee163c11883690b964ed23d6c3cd07a60f541e387990f5a0e9c3d1822916311eb6610822916191e6693287988f57141c28687308f5308bc5be471d80b21c723d3c3e507a630423d1c7a307be0f4c61847a3987e0f1c62447998a12143480587990f460f7c1f583a716311e8e3cc8b2707c20e9c62447998f3230841f58b0c8f330f941f38b268efb0044806468185b6162c340474f9272302449e471d891203e4251874f0d3e1d1c909470790c204ac24943678c024aaa1abcfc721cd0cae1f58eb48377039412d854303760d9c1ab826704be0cac40b435786ce039412d85430f6e09843d4832b867a1c720ddc70706561e8c0dd88170f521df440a41bb8f460cac3cc80e50c861c1c1ab825b035e06ac29c86f11fd217dc50888510376209c41487ab2716065c2ca82d906f51e8e43e87998656150c0d781ab0b9e1e641ba885103761f223ccc7a904b6205c40c91ab0fe10cae2a1832b0e3b15a42e7432b86560392383c4130a861c1c38e85d1286e173a38ec0e50d2a146c32187988e0f1c1c3db842310ed1c1e21284210f6906ee12d81ab03750d5e383835708321f4a383c7b70f7e0d5e072832104b61f941ab87a304ce1e9c38e87068f4f099c344859520091c1e3d187e50e0e0d5c12d82670d1216543d390ba8db7137c36d47a784b603943d3885d067a20f23d3c1970166099c36180dd0d121d9c28983d521511e8e38380e50f761e8c19e87ae8f470d5c12d87e501ca0c84132871c8e0f0d5c3d187a70e0e4ca43d647a38fca))) (q (q (ReplayFast.packedGroup 6 0xf3c6344cd587d20f4466a40998132087269cc4850fa64ab269bc34905d934d626e84df13c50aa615486749a1b06e4290805d22c6017a620c2d71bea32040f28de88feb16ec08742d785ae1fd40f581e919212dae5d481dd16d5286e04d83bc9433286c50c8c4099ff0c2c41e4cfb9052174267cc6110ce933be334864699d716f41644ce99e8634ec1f48f2e9777199c5dd4ca187b60f8c69a4ac78a4232840f381df158d32862908ad103c22daa0e9c1b903a61f2629087c8991f110c9e94c57828e1302508c31d0282284418c4c47869a2034013818b02120b2259dcb3b03152a0e5418c4719ed173641485cc98930b6416e897e988f2a0c67d4c43a8323c841ee8d30988337fc72d81df1d3530fe1a5818a986332941e38ca0985f20341794c259ce639b2611c73f19a13086404880d17fd307673583cf1ce1306e1df8d58982b03940134c139fc24f2a608cd3907ae3dea606cf031a4a0fa477b4c09925e301616d893c9803137c1a04bff8aa617c25fecab512bd2fee4b483dd078a34525fbcd0d00663a425facb5505892fbe0c08fad04b12fb65aa82c897a308ac10149419282254a2e0cbd10405113e934844f0b812fa630d861710f52f8e3fb8fe897bf01e486e4bd5822a24425b8c961136a26cc55a896c863f0c7c30b8b7097a720a42e74bd18aae20825e4c1031f752f161278202977f2efc7db4bbb8b0a210a5dbc617063d12de3338bb6861f0c3c25b8d4a977334b478b83d51e4125061688940976f16145aa461d8c3a4c625d6c1410316041418f4b3b80322cea5d3c175030e03a25cccc051329074602f81d0971f05dc3c34b6da43a0a12319c63316d92e2607380e103152e1e217840297032d5433a4b459c4a2d146db4b7f8d1e204a5bec24d05912dee3e481d68e0f0adc33a45eb9f8e1c1a154c2a90bd615125bbcee5052a37425b9c66312e9296652c8a9496e3186c2a24b6d8c7a19d25b4d3d71bb92d866738cf1079e33aa5aac5ed0bd215125a4c42116912d46347823f04b617e416f8852969b15fc33a4b4988464c4a5a2c2951da52d0e154906a967f15e42a24b3b803e04ca59bc10f0ec52cce6028164965f05d40c380f0906f039441b831c96570d8c1b2817322492c9e7d48d5887e3157c1f8448b891613ca58cc1b90a42062c4068820962f07dc83a43ef88da4b842a0872d00120fba13fc27f0a892c563498a44961b18d44144b01882210c257ec8290a892bde0cd80ee95e34dc44184adf8b7e151256ec101004d2b4e23b8c1c959f224c08a8884878721241e14acb853637fa564c47709252b160a384c295671c347c44aaf82ea061c0774aad842a161225fc849097d2a960a5818a95374efc4d94a47a3ae485251fc8090925286e70f8e9b03ba399250cc1e303d237aa508c5bf05090f0e2bf83c294173f3485c901493ff27fc14d828d1b4127fe6d882951da126966fa82991acd266e0a28141004d261e28e851b02e2476a4b4cd131d5e0f2c75649599fee23fe9f68ebf078a3ad247ec843237922e624f899a843308640a29104915f0c1c7e6487f88d2128a43ec69121e9017e031805f031511668e8812908b121de2408f72823f1254095811e82ef0efc1de857f098501860bb806090b305dc42c455d82ee1572430c177288921760bb8c568c7705dc31d416182ee058216fc17705bd081e0bb8206907b05dc964482d82ee4e72414c177287920860bb8f76903305dca12481382ee51223fdc17725b11fde0bb92d68b7f05dc2df47d382ee46da3e4c17720bd1efe0bb901c8f5305dc41047a382ee3eca3ccc177102519e60bb8fa48ceb05dc33c418b82ee062a331c97b093625da286c933126a126c49c450b82ee3eaa284c05d03f24232283c3332681114e1d785550ad50fbe35b807086e741d416442ad8a6a17420d2c1fd036d06260f081a282ff4a643d3417786e6141c3cc83ef02fe069415692a906ce18fc0c4847d08b605dc1d284530a1200e414e8c0117fa2fec3d3854b0e2114265c08b7b170e2ddc3d3854700761c42283c17f02ee069415692a90f464a8c5b042ad8f320fbc0c4847d0902116c0bb83a502fe069422982ad16562d345aa8b3b169200f42a5837f0e4a1a7c3d387a3165d06260bf86010fed05de0d2817f055a1e641f7817715a62b24567829d0b7a2b14240886482ef06940bf82ad0f320fbc284850d0c0205dc5b48367235a18fc23e8b8716ee0f3c1f48b7d20162bda0bbc17f0c021e641f7817703b607ac0c4848120ea1ea20c4c17f0c020ab48d68ba682ef05fc3008453055a1e641f787bf02ee12048d687bb17a905de0bf86010cea062433185070a1605dc55f81f706d209649da8bad053a2cda3dfc17f0c021e641f785070a161fec032847d17f60a745a447bb88be30e23d1c05d0ce307dc92a44538f32114c1f7466b83fa0c067cf801324e506963dd817e830b180417a4137810e069c02b813682ff06941568bc50f320fbc33585070a1605fc3e483012556019431f864308fa2fd43df8be3030a0f3c3d1831c86031f4c2e5879906020fba0c2c5bd030a19c4939828300260b1c3f8c1f51f3d1f4e0d285090a160ab45e2901517de1f2459f817f08c216f40d7879907de19ac2e9864317be25d4191896722ca21ea3e4c1a5055a2f142de81af0f320fbc335818502fe19c49478f7f250a) (ReplayFast.packedGroup 6 0x1d0672084a78f9e15dc21e8be1094e0e942c7874126d2203c03a85cb09351d063be8e4524b918ee2de89fe894f0bd42b5935f1e122fac2a98c430c76163a21ecd79094e10f49b487cf0b0e15dc1d289df0596203c03a87410ac621ec26985bd01120b4a253cbe1030a3a6a21ec7cf087a277c6bc85771da2163a21ecdc70efa2f847578d170f9e3a6c17a8d791446297402185771d86129c6ff92df1d8238f422f898516ae364c39280f9053a1d1c21e8ea70b664dda5f0c3ab17c1341605c8e5097c338543e792cb074a3a347698d7917c24da46828237164e374c9e28e849a0b28744ce8d0497c33b4c6bc87cf1c2a4b2c74683a50efa37642918a2b17c2078c0f491b11aae14246f64ed38f9e385474685770b1e2af473989de9da306ec74cc5c510f53a364ea88f928393a16a3b8a0f14de39f62108a24988b311449d4e798c82515273bc29b051e37ca739c6410b8a039443d4e718b0608da72fce9508da362a72acdf51b160a547444e51846e160c3814cf98d2633e270ac6011c2939161d291b1095138f602187cf1c7a39066bc83a51bb138f62bb8e338b96163a70ac7cf05ea0d2470a92e526d2066c57b87db01723ea492e8043046d385617a82f10a462fcc1d2918a98134dc44144b4d8af62d325f0cfa924ba08da5bdc5091c7909f613e82c8876b4e7c1da4adfa446163a515ca2b08461084460434588160d142044acb9596364a557c6590b1d277e6248c088f9f1f3c1d58d588f9f1f3c720909d0d22203c4e3496990262dea3f2c20d067d1f3e1d587ce8fa317ec11b8337277638523e7cd591c8238cc5578e451c820e949e88e330ac6394471985631c8225a49b487cf04864b2c557878b0fa2277ca0247d18bf62b7c17547cf9c82155c5f0896904864da471983a500ea134c24d474184b61f443a087cf0fca16541ae4adf82ba0b24301881915bd391650e88191c8939462b985a31b66207a719c3ab1c65391695e858e9c67390471983a520ea267454186f126d235642b588310b1e511c3c592bd276939061d58e411ab121362058409236205cc0c0884c9c8339147198e410ac606ec2fb85fd103e082c42e8349095139166ac86f51c82158c0dd85fd1b3a207a720c0431c661df40dd8d5920ea29141344e3d97960b22522c349133a2a0c2b589c710621a4c19e87f704662914309821c9ae335c41434e33875625a2718c7b31c01384616c89749b3b0d342f2885c9a2b17fc6ce43cb9c2234541e58d1a9a2b0f8c1e48d149c23345c75d83d71d890f2e1e58ebe97e71b2c212937e97c314cc5f090c696072c0c1f48bf29c1719448804b81869a2e026ecc4a9046e374e8d88b269a0b341457b4b73970a38423e0c7c1225a346a549c9051dc613da521c9c315ed0ed61da86748f830f3c3e04a0d9c1646c24dccdd91ba609ac4dc495da73e1afc33a47c187ae344a331c09d04710b4e16987c08937198c50642d396e6143454982d309362572331c45b0cc614341358a431359385633a878b06192836849897504d614324ecc9d91419384692c8905242937666ec89e09c1b125c248812b0c512a0e29a856a9007111c25f47c192662a0c4ba42439b66090a3a0c7cf0e82200c3e04def9cfe10c24fbc23313a715e42c7432793a627dc19389dc9bd709b49bf4de99066103a6eec82504b137664dc825d1399374e4dc8261139137365aa88409b8f004c8314d9d8bf221742694b239d32343c1e88e94802f36cc00b4245848a06ea531c4e91b39071e6d981c68f3f36cc3cf42199646298a060c0c10431185620f90a880e718540394db3a6ae06ea615c08100f6020c0dd80268f9306e43e44397872e01d2273c33509cd19ee615918a8c1b19ec3064d9d865a45da40cc573103120e60d7883897f710342b0496997f625a475d83d11a2d35066248932972f35041ed8b969a833c741e28f2284ff050413f4c97992e3502669d1b9202928be6c78df9052a3a32513c03f240a02123fac5bd0fe9277e5138a2f143125964b2833113bd30964bd82d91271308e1f28ec2983b0b149b1880c97eb2fd40d582c0979708dc6b8821c8ef31de45e58c2503ca308a3bcccd30ef2079460e4d799af2346c8528d169af335e475783e91d8935e61f183dd1d69165e804873d0b2d35466a88e9a8b2f165c8938205076216126a9ccb903d6387a64bcd5307b20f7c7874bcb97960f240f581dd192d35c611b8307047935867d482369aab155c1634a8f9c3e30e478449df866a277a4b2ca03065e2a3a420d363108100964bc896512f6251401289728ff30cec7e687f89aa73c8c78483e51e41354675083db1d29275662189d507c2349a5fec21f274125ae4d7896b17fa26c24afc97b059a257a6a7c33b0439353670b8e9303d632c26a5c3cf1e35351e7818efd07b63bda13fc0e504fe0c726a0cf291e1a0f6c7904d3d8212062a629cc1d1ce92d9650d8584964714840ef81e316c92c7658e83e507ce2c8a58ecc5307d22c7269dcbc116d70fa457d4a8385a6256a531cb6b0a4128be54181e917f528b603c8822902b16f42e9481190220b3440a4a1799660fa465f49d598863c32191c323065e0ca4531432393be0c8c4ea4a13942628bc5168ab5142d299e0a088228beb19ec2fa427f842a09fc18d45ad8b5a299a66ac53b0b022ffc33a480990121252631ccd518c6)) (q (ReplayFast.packedGroup 6 0xbba318c25302f6060459b427d8c6209f2758c45d1d6109f63cf8253030209f43b1431585620acc18a876b0315345668a85ce93b70d241a582fe8b5b0a4c6b942ff85fe276c2d649858186104220bc98511e6105c98947978b2a1e5a538ca71276d00961a0802490df3c4433a40c3818621ba78ec42113ad058668281609e374b1c97c4f19a112454a339c673092901ce03982809e231f242d14f0791c6229c19288de9dfb46e41934eef8fee15aa18ac18b062a0b7205bc9f513ba229c05b89e49d9b2034164431986320c5c32e8ecc86e72d541b945dd995a1772770c65f1dc13bb67da806489a3134427289fc9dc3199c33782a89dbb2a44218410b8216502270acce507a236f2508ca1105064dc44304a11863a28440bd93711c293b6e2c6882f01dd15762e4862b0aba213a40cc8190b1d19ce333866f0ce60aa2522ca45050929fe04e83130439296e81e8cd107d6318252ac849098d0b4616882db059a296a168ca5505a229fa76bc3db07923cb25dbcbb71e0134967498cb101a2349276ac03b006231d241ec1011079265e4cb82db12e93b4e90a82388197006c0658d049d1b3cbc79c83cf1e85333e1f48cce96e70d2452148ad813a2dca36ac8ad0daa22924d7c9af12f53a2e7458e8d07ce0fa47944e8d9a660f9469849af85b626ba6a5ced31d1a0f946a54ed39e1e3ca41e68f1c9da336ac14a8ece9687485c5a14ebf831e2262550c19703262212167c2cf154126de4d189b1093e26da45fc5c90a8922d645a9341117d3a3678683d31e0d3a2e7878f0d07d6349a742c851094d39e60ae84a6982b305474a4e57a83a402c5cb4bb79dee0f94781431b976e089418d4c959cae078c0f78c949caf327c0f38e569ce707a40f78c869ce3187427b4bfba3162fea253c4a717c139461f58d2c9c8b3c5c79183d31e412e5e5cb8f0f28363c22246c441091a2a92720c3d71e2d38f62408a6d0f4538c61e68ebe9c2b34141424e0198723bda6fdcf5f09123daa6f6c3a3160131f63d082d6988319d43fb85a288cb37fc65181ed1d350b5e2328c4105ae31f2387d04d0e1e3a6a6f5c7f70a89329670181ed1949379e5aa82c29bb34db43974d49806200ec6394c4390f616062be85810f452a068c58a8097f74c8424b4bb597f6421a5b2c3a123612a8649e82d112552a1602f908c95033e44990807494f717f42fb87a91052174a536c5b90c5a174a2afcfb51f221244249855f26410b766828286859f0b7416749d593aa310c7844a698cde467a4f9c9f314f60c945344a2d87ba3cd2408c2951da90c9e408832715020cb45304a27891205aa3ffced7052a36fa3c7c78f0ffb1ff43ff4985884a2a82408c32706660c9453647ff950a3d6c1f18d488f9f08445aa477d90ba163a2eec5dd13e51bfe20b8a968cf3051c50d453992ee25fc24e897489371a7c1c54145803e05140c542d3a63a2612103c39116ca1bfa077c6350c562e0206fc977093e25fa03cc3ad074a01e41a4834f02ea19940c386771f5e103c12e8731176901e603c81bb01de0eb437880e504620eac06f824301c7180450e40df8de206ec0d781ab0a723fa450e88511aa21ffc408407981de01e451380e301be19e4516407981de1df41d2803f144e038c06f8a2d0fa628fc03c82d30bfa180498b8fed040e1bd43e785c709351f3e6ee825c85a701e4077803f074a1df451380e301be28b43e98a3f075a2a0c83a85cf0ba2377495e9437276901e6077803f074a1df451380e301be28b43e98a3f00f20eb41d587cf0ac617f430085f7262e3fb41038de71bb2207c1698d508f9f267454185d10f9e37a41df89589bcf17dc2fe84d31bb321745a6895894e31084538477d81561df26e3c147098d289e51380ee9b2b21242614d619bf6379c7188df297b32f642b04d57869a34148c944b78cde12da69ec28726e220f260acc391be90976a028c1512a209744be4d05820a34f261fc19506ed03be1d680ee982b09ac9fa4beb96f624e25f0c92b059a24ba5bdc90f125a4ca449f4b6196c22da65b483d707d237223f2c2370fca08f2599c33d04792bde8c586cb1bd62afa0a2c2c9028a49ca552cb4d0775189e96f853b0c4d29f61848287062208e2537d3d50b7a29160848105187e0a0a521c9df17511f3e3e7848527261f4c3208c1492c713dc95643c1969a0f02167c2cf12c51f0614e87c0944b0d241af83371549283e6fd8e01255e37ca3e7c8bb0c7e488a195c7cf1a260cac75947cf8f9e0f941f38d1a8f9f3b2c1f48d188f830a5474544358f8210d2253c2d9059e255a21ec46908da3652077c3ab008610f407784a720561f3c6828af6894f1f3c077843d0efa4b2c1d284a6940f15ec2bf87bf1339261671a8a0719f91eb610f8b2a8e832b3c1368b32894f2614728443d887a0b2c3e7857701de2af42c7443d8f9e15dc0778a430f9e15dc02180ef17c206ec6e3843d1c3e1eb44ff863b1cf221ec955443d8efa06ec3e78577008603bc21e858f1ce6291221ec6f505ca41d2077c043087a0e945f087cf094e0b2c3a08fd71bb24da47388237047a270c5938dd314fa03bca3b8509141e4854537818d0b22286419d8a25127e162c97a4741894e277c3e7843d0aee090c2b1881e894f129ca0e84a7074a1f3c17a82eb0c0617ec1a68b4d0e824da411b809d1ba62dea4c2d1b11ac1) (q (ReplayFast.packedGroup 6 0x80c2b98be5185221bc2098b0d092210a447585910285212e10c85a328aa18d431584a916e63bba2d1c6010432091408f86350b1a18fc0dd884b0b460bbc07780d50b3a3dd41c185d1235a00442dd920d08de05bc28f8eec8b3b08642c681bb01de1d2c45f859d074e50dc20b88fd9bfe3a9c14e8d928b47212c10c902f0b45212e10c863505e20d3447e411f843216340dd884b023e41a42eec567117d047e425856904322abca2a884b036a08bc31a858d0c7e06ec70b81f50b9216ec2de8de71f12275408f851f02ea10a42ee411f9f12300c08f806498071c6c4668b3f9d123a4c1498d8a955f07f4425c2190b1a212ca2a84a928aa18d431581bb1d32290c777484b836e09122b9c20318520eba10cc819155e2b7c0dd82190b8e20941a78f770b1d12fe00f827f043908662b984bf245e48cc8e0858f15be2cfc2ba883f0466027c60182190f4515ce557822310962b7c7cf800f1aea0d3c0dd84d30ae63dde2ba87a29aeb14d43cf81cf0f41212e0db822f097e47048fd858f15be15d441f84a910961a546ce8d15894e2c8a425c83f03421e8c2fe85f70306212a61fcf7520d208ca617c45f1ae9300e49f8929125e221c61f893a8bf3020410144bf837609145578ad323f611f4919858f15be345425f85f90bfe0d241a58c2f18053dce1618f8898070bfc59dc91f18052a2e2658a8a813324848da8924812b087404c809516753dc63da83ae9bd3158c2694393872637a26f7c3a31bdd3dae31f8aae9ecf11f49144a5da3ee42440918a5c9ec7260c4ca841f11251c76230871c9e5b4814796431b8c2e0c6a6eecdb31bb933fe32e8cfe94ff160c53f4cf9869233e27afc4811fa1082e6d9820a95bb06bc56e4b3f835a2cfa368c18f0da12eee3378bba99ab15f466a4b1983562c6209bc02b026d21c6049887090e70cc44394cff8cd233fa034c3a300d12e7e1b28b9f06c525064a0932304ce4c927aec1bb106237b27adc42326211d8e3b1882504ad237613388dc9e87277c7a18f889eb30e8c2084f53a0ea2a0c3cf4f51a0ea0b5a70bc5670a8938067008e169e873d0c884917b0cce19bc2bc8b809e9f0b0c1608f4b8cbe24327a3c28504fe0a0a783c04d0ff527d678389f516913d0e88481c3041e088c10182c7010220327a0c1cb058d3cc61a4839f08623cc42d08cf8985f30bc42e4f3d869a0acc42e42ab85560cfa79dc24f21193ce61d3824491b709bc46d40c58b1e48cc917820b018a005a063c40d0ac2031a4c3cf3908e2261a79cc4910926197c998498583760e7c4c28430823f179c08f4b01873e2c0279bca271d8109161228bab840201e24edc33704fd212e1a7818713b612a44258baa8187030c2074147828e2952615c0811856217e1078d5c90970cfc1a5885e8817030c425840a82874c6c0a193549e5b06ec91f884a8107020c03c455d8c6a157207fc0ff05fd3c461b0869a91671a44850485f8316217c33a48b1916222cc55a88c494d71e7c86d8d5c910711cc8ff4245848a180456f42e98a4a4c14356424585d216344418a6b048a18043f98f2c985f05d428f4a6b8ace30bc11880e5109e15a40fb82e911061a4431f85bd0b6e29ac1774c2f85d2220ca0385670376213c2b481f705d21a442c682ef16aa18fc2de8a6b921a0b224fac26f13ea0c945354af1893a225240cc58f05db15a491142e985d20bb23dcc2530f7209522e1c66106d10bb62e182ed1032180c2fd856905d60d343be481985de0d3411880e51a29170e2e182e986920bb440c858f05d2488a504c94f272e254a1abc3570505213690a884c8897112c31845c38b860bb4175834d103127de30090408b870bb44fb8ba70b86180c2fd877c8b870bb434d89f7174e1df4504923325d6170c11382ef067e0acc18f49f78ad206ec2e1822703ee0bb42c7820b23f61a6c19f834b0efa0bbc15985ef0c3a13dc78845c383fa27dc176c2ed0d260d2447e82ed0b470ba42b3833d0d260da40b880e50b1a213c45f881d0b76125403242ed95e2168c2e186010462039405680ab20ea15ac61785550aa64f241d780e701c2311c1764af18b86168c5d3863511fb18ac5f145a38ace2bc411880e503ee170c2b4858d11fa22fc597823101ca213c11492fb0b1a3cdc2d18b0c9e6f4dac05f864b00c923f62b38af1046203942e180ad015615a42c683a311fa22fc0324ceb806a30e451a4af18c82170c076842b26022e9c2b3856903ee03944278ceb15e22c32788d3b5224533ae3c5866f19d60bba3d5c7ab2119050e0a192f89b432d5413d934308dd170e2e1818495ab2b5490a48eb9e2223aa2e1d1f50ace06ec2c688bf0b851ffe3ff829d052236822e1c58d0ace15a40fb85c300c9377e248806488971e7c2258d5c91ab377c46a8ace9abb1d8c12945ab84da16aa46acec31aba034466c48cf91aa233c24e88cc91b32654449826f12e91b5646c86d49e6706742d445b18b623eba798c6a924b239fa796c0ef05e5116629a901508b137ce018803b18d50c5e14987c11be503fe0238fbb252203fc18b4d15a45e48cc68a8aae9e573eec656d20901fa03fc5c445dd8c6a30242e844d1995a13442ee4e159c2a36e25a4ca6106522772063c40b0812031c9fe44179692105a689cf1d0645288e51190a71d85288e5118d1307b2345a788c8d5093e233a59bd22317da) (ReplayFast.packedGroup 6 0x17dc2fe81ab17f602ac0568de9076a142c2c08e37067e2fa42c28bad104a0afc4b14017a4560e340ed8f511e1a0b5c2e38e330bfa367400b872e871b116c61c8c811c3638740188059246a01bc29286ad0d3e0e3424483cd1c4211cc7114a0b9c3232cc78281eb005e01649e0806f0a4a15243568f0f0d3e48ac1c6848709123c2c910847314163b42609c3a701d928de7c489df1702070c9b84673a2760bd20c1c67303060aa218ac5bf0629231624a839c82c3062c18e81610ce922f660988bc9183266c82c48bd9e46390469644e389c628da3bdc77b19d122de0038055041208fc0ea4713918a230445b871311793b8677084909e1b155c16b4efb83d64f0277bca5509ed3bbe02c94529dd7089412b4ee783f201e276dc0cd00893af6a408c3885d3122402c93c105d201ba74cc1f50f553a260248e8583fa3e7a739c4af24b132360418044937b0cd419889bc8c1318241968c8c903b455c2e8881d0b76202245cc94505b6254a265c4cb1172483a738c825277539b67ac876e9c9f10c45934e37846a2bb42c04e2b808a08f2713c60f043937ae31b862d105237aa707ce1d079e3892700c05703c22b8a57ecafd060a3ab41f28ebc95fb38e437e829510323bac1e68b76855b0ab457e4dc98c8e0ab440d46fda8861bf46e783d31b91367e6cf83cf1b3537be1a481d10a150afe0a4861d1ef2062a0b0c2bf02c10c5618a8a448b9b18fc2e64c2f9bde11b46174def9c6e11846b74ddf9f8e475c8ca4d759df63c041e68ef68b6316c46ba4ddb87661af439e86149b1312048ce4d7588520e44916914b081d16c621483910cc216c26a9d0cf0fa301e4076436980f203c20e8c19b1b121a5c1b480411aea011c17281d11aa60d247e2804d00221f426c4cd751aa601040238fc5009a00444ce87029aeb354c02080471f8a013400891cb1666488c3814d53809e0912525ce6b149639b2620cb4d188134de74289de9877099483d85d6962330ec9298b109a4b08dc4d08213067d06fe2a781be9a2b3d5c7a683d31ea933be1f28ee699973e0c786845f1e4932863308cee962b0cf458a4c638fa618a242dc4eb0882216c28f8667268d218633a82b310c12b8e0178ae282ab063c0aa47078e8a16843834c61957e2824130937e98b71c0c1774c479e7203b261fc44d09f110b60ce80bf085a03c22acc55927e530461e48ebc98070abc5224be588563fba0dfc24100b606fa5f0cc5b006632ba554ca830ba12a6654c841515512dce1a68d3696a3378c0f58630967f158c9de87be96474fec71a463198c618c231ec63d1e211dae31b862d0ed52abe0d58067004d2a769e48a9c8137026c1df44999086126235dc6bb022d2a769bc8c4695174f3c5004a2d8a8e4c1a50dc66522d120464088e268f6327fc3d849f5896a286a4eac2ff116923ae122823691ab120489948b598224bb20e8c34925d63f140e8484b90464c022d6c7ff1c1e16b471548199c9e379414a8ef48f83208c074477d87b23ad23bdcca1145a34fa37ec3e5079e376a318ccd119960f5c6304445803e111440445eba31617aa2efc2911b1117760e187448b3b1374545446f9b1a1f046fb4465a6de0da2022c0450c82031640c80c488c74b1c48b42d585aa25ca16fc3ab1945086623a811c83e739c419f411f89fe140c2828a9c818b01143208079023e271c06294270d2a05d42fb877c823f271c8e0858f0aea011408f80c503e628ac10c8321046247ec16f84a7069a1e8a16fc70f1e2e34b41ea88b4843315d41a487a283e7031408f8045045a0b5c0c391fb018e105a0c3c46502bb39cc6a940c5823e011411881bb074e271c0ae836b0d2a163c8fd8d9d018a12a468a415d938e0e9c08f8045046208b491791fb1bde3d740bd81730302061c542815d05ae46fc2548be116450566824833e823f011432080ef8c02422a022c1bb043216343158635023e0d3c07782df08de16742e88b0d02b241a461f8383049e0114101415983760864237859d023a07cc0dd80ef043216343158635023e0b7ca2a846f1e8618fc2ce85d10b7616f43bd81db167e17742318a51053a05622eec9f51c0107ce0dd80ef043216343158635023e0b7ca2a846f1e8616742e885bb0c7e0d3c58685a11e3216442de877b0b0e088c11781f313aa104c08e85dc83e706d40f9811d0c6117762ee92bf159e34944eb826f1e3517766da8dab0b470f346d7459d8b1a1772237c1bb043216343158635023e11bc16fc8530bbe0b7a237c219023e0d3c31a862b1ddd05662318a51052236620a1c1730f1903be10c82450c56047c2c68b510c6a18fc0dd80ef02860bbc76d81c3235a0e9c360851b00c9050e10c874b023e0d3c31a862b0c7e40bc1b4816f02e6071c2e485bb0b6e2c347ba838309863cc42d0804509a2105c46a40ef8c5616345a882450c6a050c0778b551db646b461f82f5049e05641b441438c5616345a882f0823f08642c681bb1d32168c08f82190b1a06ec42581430dfa03bc06a859d1eea0e0c2e880110b7a48345fa817908dd1bf670b85670756172410186fd0705050e0dd82190b46212c31a858d0c7e050c70b85c90b7616f47da8bf502e215ce28f8064828706ec10c811f0b46212ca2a86350b1a18fc7c48e170b9216ec2db8143075a0e9428d8dde828706ec31586351c2e16dc2dd85c90b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd41a5834f038104de09b822b034e09dc0de822d23d22bfc0198bda84ef054c01a822d160506f6290834d069e0d2415188c6826f03dc09b8035013e06f469d415383fa2d7a09bc15315f503de07f80f715f604dc5e081bd806a0f9c1e88bbd176619148fd4137806a03dc07f8b6a822f06f497140f781fe069c8c6803506da14841a6834f069203dc11688692596087c4638277022e04dc15182cd17362b3412080d1119504de2908bc3173a04dc56842778a422f5c57f41c1846e485458841a781062e9a07bc0ff006a19dc46180f7163a30d432091fa826f09dc09b415384562bb208bc521249a2f6a07bca3101fe2bb2077c5571bb1034e3fa80268153346c0698ec4810f16f44b1406d88ee47ca005c1fd0b6607f40db800b006a054c0438e8500263cd40368eb501520a4c772406d83fa00a6a36823880174b2c0fe946d001631a4014806d07ce3372014c1fd28da08e400592cb194e2ba40438e85002602a430081fd28da08e47428011036e21a483a83ed005102a66bd927306ce083419c89b8801702a400581fd0c02069c30081fd05ea18040fe8087205e0bc4360809880530fdc65082f5206e2c547718e26801703bc0fe8b5f02a6021c742802928da06dc0058d7b0655002e068800a81df02a40fe8153010e3a14014801328da34246b1805708da01c41f786ad0d66149437386c90382045c15080f727aa348a054c1531d0a003c0fe946d0ce202a469186010526069c69f40a99d0a00a404381530716002e236800a80db190c077400b801601b400380090d7602a2005c6b30d621b2435c800b022d0e2e0fe81b71d0a003c014808702a60f74338855706da51b406880a308da0e2c2a081170a4e14ac363869d0dde016445b8e7b1d723b149018434871703dc748415382a607f4a3687690471054e965886918f607f4a368cf1036e3a140088d9701a237441f3838b1bc9021e0fe946d10d24b2c0438c7b19e2054c0688d9687db07f40d486010fe5054e434808703fa51b467883f11b8a054c6f281b7259631ec74280110c66361c6cb838b9ba22d6c5b483dd1f521afc6f083ed07f6480c3df8dd5071641d46c0438b83ca0e2c94c8eee8c6707f4a3683f1040a08e21f8c1fd28da21a40438cf1036e37449658c7b16b63a14008800f043e365c6c38b6907ba0f9c6f08de507461afc6ea8caf1b0219c41f8908d0d8a1aa438a84b512ba18cc1b08bfc995f03440f28d4f253e3bba45ac0d101b2357a043c769010d1fce84587f3133a37aa043c1fd0c02021ca3681b7047241d41398caf029a22b445a4caf852634fa3b4c1fd0b6718040d3c0ef067a0bd2077c1fd01dd021e742802903fa51b40db92cb19fe32bc7728d2319de1804236814f043e3bd474086430e46069c04385cf08e616cc77980f90ed23ba41d183dd1de133fe0fe8b5f1d0a004ca368cff24e60cec1b34cff99fe35ee1b386370c5a2f8a6b1c1e51a35353e02c854f03ca499a67fccff02a205346b14cff9a7e053c7a24cef9db205346914085810602120f3c1e71af521762a2881b10ba191a656c5bd2511189e23883830022004c3134c57995a21da625c9a1015d06f67cd81bc988f145431b84fa889f14ec22748c181ca2302594c04f16512f960d68e70975b00c42964b7386962eb2584c3db19dd11160098444900714d440148c3a492230a19cc3391611064e0c98ebe8cdb19b467f4b3786fa256254cd2ab166d05161a681449527076c7a8457b8af63f72545c5431b41102e01f840a94fb042453e444f8a86113a3b1cdb30ec5239607f8f2a862f0c8418b48c39c7a3d7a43ed02f1525031621780c48ebb067443e46cd847a15e411943f58c8218fc6e143b3a59a009a0aac16711c902d605a813d07660554366873d0eaa0fd4328875c916322c446146ff9532108437f4a1f9516108420a89ec938b063c0c8888e8e9f116c3a749bd937a287c19789c493a706b48eb921518ad15e60418b730af206b44e9862b0c6a088c11480ed174e1fdc427885315062c345f2820296e708a46234b3b817a377217dc83305f52b8e05e81c6958f4a0456e4a43847a353c11b4457a40212bc29d809708ae4b443e9449b805e068c3ce86dd083e126a310cfd90c41129600084a50ea61aca51ac0591df5286e0ed8f9e925707b4571435783b601e2039cfc706ae439c03941478022024c0a348a587ca38c2332c4691d6105f683a899d1bcd0096265802482eb278446d88a481ff24ac1178221045619b4332817502fa0d24023811d23d6120428f8a1b098603fc59d492b98960d341a4924b1256020c0668c4b0a42027c3a58035146a4f34568834d0692129a495cc4b069a3dfc290834f0692290c3008b73158e12a45d48ba5054624aa5b9cc4b00f1290e6258b73069e0d242548a4299d7020c1014c4b8e96027c0ed8d9d006a33ac234845f008e47e48488c4a9b3b116c2418cea99d3083c127866f178a06d44204c2f9d9a0b24056930097f70d2c0b7817b1e0d28b605e836884a3094411b4a0b985e0a6c1468d9b08be368a4b1c47d0ba51cbe47d90ab11c50e3667a8c5d03d6343a00bc3a7074610ac04180cd002e282c74a4017810603841d1842b019a005c22d83a3010603341c68c391902386c5168e24871b0384073809f074e0e8c215842f0106076c7a88ac71e1a0b5c50e85cb0b8e) (ReplayFast.packedGroup 6 0x34a23e8c3a7074615068138f7d1d1615046938cf518721eec2368d2f0512338a2a0ca170eea03442a0854b07d24f0c78a47759c320fa471245419e1e3c142a48a348a57282c38d43f393b20fcc11f8068889b091411e42d18256208a135c3b1217107164a4806984d601a40e2897506a20b44226842b0d52168403c87d1081a28341109259030e18445bf82f4889b02f42d090d50d5201e421684130fa210345068225044249643088b7f1a820bd46a68f1d13e50b460348079203e1bfc034807912ea071480f899310aa246a135c06900f2407c4ca8993038a25d4135899912360ccc3ba41c580d224ca069c027089a2b12034c94912ea096c1688351023a02f40e281b5038e14ac12982210106141c05e8fd326024bac03480d28a570d440fa81c586420714193852b0d9a02ac056915d103a0192168c56912ea25242a081c322ba0b422a0c25b12ea25241a8878b0a0e19bc2a082ef010646b46174541929202f41298579132e1504834821f04423032403c823100e3cca2a0c0bd0f16150412942d186a20b4499c931b26ca1c7c3b389931236137c38047f78cea18443fb47958cfa1e524dcc083203d21be5c0886f0ab63fbc412827b063d0c0e7e58303027627c24c8c99107ba0fa473a49919a120f6c6834035806a315a22bc03508ad217601a885c87db00d41f64161806a05823fdc0350ff50ab601a82ac92d300d46f545cd806a17324b1c0351dc1257601a8c40857f00d415f4861806a218218ac0350629232e01a8c628e0f00d438345c1806a1702463c035167d025601a809490df00d443748c3806a284245bc03517c520f601a883c90ef00d467d485f806a2a12246c0350919216601a8a7a85bb00d416e4581806a16021e0c035078120b601a8d04905300d450343b5806a0ed2410c03516991fde01a8aa48fe700d460447db806a25a23e9c0351a711efe01a8cd4855300d415447b1806a2f4a3d4c03517111e9601a8b0c80bf00d402f4061806a01823d1c03510b11e6601a882c8f2f00d44144789806a20823a7c0350fb516fe01a85be8d9300d43e946c7806a1e22362c0350f511aee01a87a28d7300d43cc450b806a142a33ac0350ce9062e01a818a8d67020c83946b1a34a1104a06469d833a066c34d424f806a093c42c4677806a06b462146718536366a065c0351a7a007c0654645865209c2319c825215d16ce65f81e51ccd079e2d981e718dd16ce0f781e318d915767348e2f18723cd2283c0110a0d15060418bc48a57171457141c5817a36cc0e24527817a36cc88481c31aae083c3c5880719d114861c080528a0f007c42f44bfa3ce1ec2231c4e10a0d11162228c3f09290fd601a87f687e308e490a843485174dfc9da8a090b2a0dec012897a845b00d431f88bb238215d43d18ade822f3abc4348f09022e087c797828b203601340d485bd25060fbc7bf41179d0e3c2480d81db07e23cbc115822d1a8a3d5c89781ff1cd6333402b8241022e0a841518f7f1dbd0fc6784904b05170a2c76f43ef90720724109434b820221da1a3cb091eca0f347b74271869a36e41d38dbf068e371413883c91b7909c61a68db9069609c4a37434b99ca0d1c6e2834b07c636fa1a5c34b069b0d3463a83471b8a0eb41f7438b81ca151410e8617097d0d366c6834d1ada09c41a38dc5079e0fa46de8ce5012601247428127012651b40fa8b8524710d366c681eb006a0d1c6e287bb18720fa41f283cf07b6370422d8ce51b8636f422b8dbe84e336341a682711b720d1c6e2838b18ea504c1f7c3db1b7d0e2e1a68347046a09c46dc8d6d1b8a151c06683db03d636fc9e18dbb24060f3c6de434d9b1a0d340418c75069e35fc02b81e5071607f46d485191f120a840418c7504e236e406683471b8a0f6c6df8ed513220e8c6dd438b810631d41388db9019a0d1c6e283db1b7e151c217874f24690d3e0fa9074869b15a41a38dc504e236e4a3683e919c909c613881b71ada020c63a83471b8a152406683a11b7628d46c64271810631d406683471b8a36341d383a11b7e354c6dd85a500b209c46b685491df509c66c6808318ea03340fa82211afe09c46c2434b874e36e21a4c715215d0d1e0228083068e03b41d3834719ca36e470a83e707ea47ea1a3c035008a03340418c75045e0d1c6dc8f751b1a35b40f580ad01ca2ac423b8dc105d236ec1cf855d1b7e47ec9c742e9805e0ba21a3cd8d1ada07ac2a58ad885ab013c9484277852e0a2c14c8d68838b083412b8253038a19a40a08a67063908ce1068a6a842708541098dcc839b13543d241c1868e1e5a0a0c0e5041a030418e8233028206d401381bd838a3572034c3ad00d1069e4d093db0479054e70283c91bf904de16a898c81ef15244954035806a0e9c01a80f7069e0d241d58b2f247103fe4e2846281ef03dc5d4860101ee2e345d440f7869a0d248f684a6806b070407b803501fe47a459a8293174900d607b803502a634ea07bc0f7006a0d2c1a78137034e3b4c58841a7826e054e0d38044826f070404f80ff037a47a4576815301fe04dc59882931735070607b81c1013e03fc8f48b4115da2f1c0a9828f17b9070607b8035034e2c141f48045180d06f604f80ff039904de2908241026e2cf41498bc2826f14841a6834f06920d4c14c8a3305462ce207bc0f7026e2bb404f81a7008a)) (q (ReplayFast.packedGroup 6 0x2b6a051c45727ee299a04bc02f031101be117802a801300ac025800500120ea401bc4510f790026002802b1eea116c23b83fd15c10016002802b012e116c22e8461001201bc07d80370e9600d460c4097800a025c3f683fd14d5025e1d383fd044d01be3a486a3000a1d2c037400980563dd45a340058a0a1404281845f012e10e421b80050011025e28285030e921a9c3518729070e0e2429292a6806f00ac3ef834b0fc100ae04b843f07f20f3401580370a0a1404281845f014610e421b8009801214a43888388814700ac21f83f9012e117c1e680370a0a140c3a486a70d461ca48988386812f10fc1fc816901f20db40518517012e047c0158b5308da0ff45064097895e025c46543f9805605a405183cd085e01141f48c2c86db028c0b4842f0b69053e236846916b103e635883cd00560f441f48c3d02d2028c31f80c48147140427f80a313fa141454f8169079a10ac0a740a3879a028c053802b07d2173408f837d0a0613fc07c81bb0e6a2404022839107f22d7425783b708ce210c47d40f98a0a13fc4c4842b02d1028e0b4850509fe27ac051842b1151028e1e6802b09fe0fa428289eb1002140c4fd85cd023e05a401b837d06da033405183f9008a0e442578b5d189e30b423380f900b229ea39ac50509fe27ac05388f28b9b05a42da842b0f0116d602285b4823f00ac1e6811f0b9a1cd41e883e90d6230f431f84fa8f4b0e442084735823e1204358c02b079a0f441f38c368b9b047c0b4842f07f300ac1e683d107d2011461e418388d22fc208fc11f030616d20a6c85b0cbe0532148c4911e96124a0c1c11f052211ec0c18168852305a42bb823b023e0a442dd8e4d17160f5425c84bb01ca0aa41fd939f2382004452e429182d2047c0c1c9c5030508ee31a858e830715dc78c858e823f05a408f8429023e0a24240802b079a140428184ff03062aac55183e9076e22ec358418382d2047c1fc83fb0512120401583cd1c1a13f432f86671ebe173407283e902d20fec015850109fe313c22f8183076e2a9a08fc78109020a2421f8169023e3ea470684fd092616dc9148f5f03020a4411d443f874605a208fc169079a10fc08f46b188be313a2dac02b079a0fa41f38c5487df4a142de8f7f035e406c02685d317f646b417383ef23a511062fe85d314da0fd442943d588f616ec9bb4169879a00ac1f487cb02d218fc1e891fb0f8d05a6015837d140d053e0538906829b1974358402b879a00ac0b483d50b6a2d1c22085b1085e1414280814d13d227b40228c1f07d6162c60c84ed13dd0536282814f029a029c60c8bf911ea190c022947311ed1106282850109fe1cd454f89eb029e053460c8bf90c8613ec2209461182d1cd621581bb0a0213fc39a89fd1402271460f83eb1462162c60c83fb076e12cc501863705511cd621584ff029e05340538c1917f2242432189c528e6242a2dac169079a140c27f843f13f6047c21580a7120110fe2828503085e10a44f380a711e10f561d38168871f5184613437188d60ff20b4c02b079a1fb40b18371079a1f840a785050a020e3c1ea816913d10f561e687e1029e140428185b102d227e21c7c14f09fe24821b8c47d02c62ac400994610f7a189c5b787c706e228a4569437189f618fc1eb87ca844f0eac3f4402b8056089a148c04d0902145c3fd402b879a0e8c015874b181500ae01582278e961fb2015c74b00de1ce4372802b183e089c607857723f622ec31586410c6a03941fa89a906e23c641fd87a480df0e3c4f98b911dce2b5a015c74b14d61d2c015805913e61ce435b8bb101a2508c0378b7503b6406a113c7330e76022c1ea8ba11832088c113928b16ea2fe41488bcc879b0f34577843f0e962c2a21fc43f161e0e8c3eb443f879a2bbc21f845b08d2117c58f8b1b0b76419c58983cf159910fe21f869f0e4a1cd435383cd15de14042818b5715ea01348f58b1b086e10e4294800506fd10fe1e68aef071e27cc57c8ac103f21aca07dc5b501f610fa1e6c3cd0e521d4c5688b1f154a2c2c28184ff10fd0f365688b1f154a2c2c28184ff079a1d4c43f43cd879a2c4c39a8ad1163e2a94585803b1586116c08885050a0612142dd837f16ae0f942928af5164a0e1c0d483710aaa2c3a568caa5161600ec561845b08e62c6ca2c86a70e5208b4592854706fd0f365528b0b079e2c941e6822d163d0f3655283cd16152a96561845b15492b0e5688b1f08d61f5c1d683a315852b463eb8ad1074e2c2a568c46d0fae2b441d68ac08a2b028428a867495a32a94585850309fe518458d84a30b761d4c39492e10a8e2b369218b24954b2a943eb4ac395820ff45874aa5873e2c3c1fe83ab15812a5e1cf8b4a87fb140c27f83fd13e52a165ac83e516b929ee1d68aea94d70eb456b4a6796ba0f3c5a74a4b806200ec5614a3582064b72519c50509fe047c2208a96871f1414281838e94630f5c1f48c0e94230e8c6134a0d875a2b82505cd530089210e42191b2940f1f5c3f083e70fd91a964e2922a81f3516407c86a493e71414281945693b307ac0d149c5885601124c8c4a70112277a40ec99114950ba63e8870f05d23a8464d8df5204e15241d093c100b23a5a174d41d074220741748999997e32e41f18c5c903b387c67a83e31c490ba640e8f1505d201b4793481d8a923bec02c8f1307c6) (ReplayFast.packedGroup 6 0x197c05c819d02e2063416581af1c2e459c11a8fcd27ca398490a84950742195c12d41fb8172032c32383ed010608d4065913b0b7a06bc30088b70ba20fd41778317117e06262be8674828b07f417a40b9804a05bc06585bd035e18d43158579063a20c44304025819616f40fd80250c6a18ac2bc818911860acc79e93a50ce900962de81fb019606bc01280b914de20b416e8c0305660ac4309818b028a04d4188814904f24bac0788229013e3eec024946d153a0b9c2e8815305061dac10387d2850716f417385d10826032c89d82cb1942035426484731f6a4dfc06f868b068245444904279906e01e2114c0cb0b7a02e416e8a6f0562062c1888234817300942de81fb019644ec0d780bb017202fc1148e89015a208c11a8fa92522180417782b304f22f9489086750c6e38e437e829d024108a605d80cb22761b3411c82290c020bbc17a81b5107108a6065866b0d9900962de802503f72cec05e8c02804b032c89d802503f6479c17786130d1e50520fdc229019644ec16582af03f647f40258f7501061e342e5847726720bd47da83a1270e4ee44e9883904b71cc414541fb804a032c366402584520b54065913b059616f40d78221036e07ec0da930114fa41a407480ed0e9e172c23e84770272104c17781231f6a1e3413c93b5004a14dc4904229834a032c11a4189835e20cc05f831482a71a449ec40cb81960cec8f340cb867a0a0c0c185cb0c8618e40a9822903120cec12d8fcd01963ed48508a93157d06260c185cb05e9054e14181830b9616f432186390c8218bc0d781db0676096c7e682871cc2032c1c08fb5003e006c8508ae32672062416582b3055e21841e08591106603549e98c130456037c9bf828b06ba16240a98c311cb251420c4c5bd0306096c0658ae306760a1c0828283182618e432186410196428414181830b9616f4184822b0f522f4418b83a1031203d49e880d50e623b1476183d31d750c5e15982bd04050a0e0c180830196096a0c1c5bd06760a1c00983830b7a0cec14186390c5e060c40985d0830716f419d8287003e190c7e683090c8206bc4198b8f0b7a0a1c082801b05063f347da830903061ea40418f7084b70cec94287f88453406c0db87f8844f249416d89168343326c74e8d8b0e3a3a5a065c5bd067618e40d78227104a20cc06583a70c72190c28d833d0341089e2de833b05063f347da862f0c720fd4190881301ea2184069856b057a0eac1d394370406087c3cf833d01fe282406f937f0d96109461d41c18ad217420c1c33b0305062631c862f035e1f2415e8821117d060e2de93e082d3392c791829b1bc1058e1c180131659053e11f825b1049037e06f897a823f3a4470282951b2d001600281c081f7001436b40f9800a1b6207ac6390c5e19d2069c6bb10ed028e23783170bbe359a045c08b1d8a1df4765408b81163abc1ef8eb281170f6c611406f9b1e36441e78d9680bf2b7460e40378d5214c2015c42b1ff100263cb8544800b017c002800907461f62004c037001200ec236850309fe128c3a9872906fe151c0158005074608bc3e5405f801200dc23680f8800b0014004803708da00ec28184ff01f2128c5bc87530e520dfc2a3806f185900de0048005005600dc605804b070611dc1c74037806e0e8c3f64037801200ac025839f28c200da004c0050012017c0b18a97168d017e004874b00be1fb2004c00901a60024002802b02c62d2c04580e701c21b2421780a308b6053c5968b6f0962123c3d440a3885628cca35408b82c600240228b5d01461324239808a81470114542408b879e028a004c009000a2d2c1d181628013022c0048b570e4a1d1c01585010a0603ec3de843901ea3eea07dc08b000a2d5c392874714221404281843901ea3eec01540f98a0613fc3938b56811700ac00285050a02017c3cd87d90aaa06a411583a510d248243ea87ef011614648b1811d06a625e44b984810c41022e3ee805f91ca00aa004c45f08d247e4626400580120e1402f80050f9632341d74005800a017c00483ad01162bac60f80d316ba11b41fe40d3979200aa045c50509fe01144e2842f1311001602f800500561ef462780d315c227cc399873b01f230cc0458229174503e6352802a81a700141d687bc80bf017c00480d30fda0f3c3e3802b01063cb2069c3ad00bd028e0158b4f08ae2d6202fc0090146017c22d80d307fa2b5a069c54707ca116c00280d314960dfc392869f13e62b842398ae481a7120423d8c4c8147002400287ed0f7a1fa42a383cf0b7627cc3e3869f0e4a4b841f2816320ce1f8202fc009000a00ac02f8c1715ae16ec4f987330e76028c60c8457181e022c5d086770ba1028e004802b000a305c1b883d3168e303c96d85bb171612e435d85d080bf00141e7805f07ca03e202fc3cf0a8e161c0028385005600c44f9869f0e4a0dfc1f280fb0356017c6198c4d25c2024c96d86bf16a6437c35d8047085e28fc7c2405f81f6155c0d589f30d3e1c9401585bb0a8a4b8405185bb035600ac61b8b59012615fc0238e4d1716437c06984bb01ce017a07dc03113e61a7c392837f0e721adc015811f25c205a422b80fa82d327cc34f872525c21ce435b8a671726219c5d68be6823f27cc34f8725000a00ac62692e1006a2d4a07dcb59172a219c5d6818281f300ac5708ae508ae))) (q (q (ReplayFast.packedGroup 6 0x7d407e8e5501de041c2348181038e14ec11f81f903ea3eb40b88557035622fc95f8b9904de2b3c7ff81c5074e14aa230c3f303ea018c7d6818102f206ac2b488231f7603bc72a846108d21234251cacf257e09bc5cc448d8b92071c91c44698b9e0c6c17f833f14a111867d683f303ea06ac0318fbb1caa208c2b4818102e205e42ab8fed06d60d8c330822504ae1e24098890287e711a408e848d0aae018c0eb812902623eb40b880ef094637d4596848f1c4219847f6846107e5128e2ab807900c6075c0948131211a3eb40b8946d036e16a4596848f0cc23fb4022871b07e6409a247c55703562164554448d88d206c42ab806303ae0aec7d68079023a03bc72a8295195207ac18a446980c642340c085570ad6093c2e3843f829e095a148c29108d210fa237c03d1be500e601d8039260510fe14883a30a3a11cc7da852305de14742398fb50a460a4421f814d0b6203147c48e5688d30e8ca1344459d4a3a8c1e78eaa887f11f41cf851c85231114148811f087d11163bf811f08e650d42e7443f88e61dfc27e85ce823f10fc2788445090a1e340b89071018a43c40dd881b02a6032c2e5816f27021a440a685b108b611a48c585ef1f6e0b2455d848d0cea0bd40f8878701aa076c08f44699f120bbc233ce8b2016352a222d43709e20e7c23b8290887f50dc278814d0b6203144729281077a14f221ccf8905de03ba0a6c4eb029910763ad85268813029c858417f80b605fc03843e789861304334809328ee05da1eec069245e0f44374858f106215d435d43d195be01a679c8068847704a442540698c820e9c1ee80e50b1a011495e8579138a08b411d862b07a2213c42985bb0fe608fc97d8a37199601a21eec0e50b1a22fc1e8c23b0c560fd21c3c8bf02390a1e1438990818b0f4432f86950d220114062869d0dd20f74041842d01da4dac5ef8823088a0e1c7b843dd808a031420143d1a13e01121e3ca8320ea2cea1e1c04b015e01144d043b781be4dfc13786ca86f30de44c5841911350be68d8884c84eb26fc4e0916f137508c64878887127e298c49641af927e162c49d415d86661f0a077c0ef02ba36aa077c1af1b6e03bc671827507a223e46d740ef835e36dc1188d6b191a31cc6c580ef035e36dc13a8c3908b63daa118c409035f0be46a48c73035e36c41f48ce303ba362c3c88d6b04621c9437383a31b5a51b40fa8d7d1a9e0f0a13ac27519c636d40d78db107ce0e9c6d542f9835e0eb46d842759b6a05746d5827502ba36ac6da81af1b62271491585a284eb0f946db415d82ba06be20983dd1b5610e467183c71b5e11a46da851108de10fc1db81af083a209c26c8d9904ea0be21dbc41307ba36ac21c8ce3078e36bc234846f087e119c1db8db5074246c484a804b108a123c1ef8db70b1e2af49da8d8a891f0edc6f4446f88d236d421c8ce3078e36bc90383df1b6d11a621c8ce307ba47f46d544678872338c1ee8dab23fa10e467183c71b5e48ac6db83df1b6910fe201946e878f0f746d5843919c60f1c8fe8db48873027c2098a0b07c636da21bc22f14150db62b585fd06d90f7621b8d6b07ba338c1be8d8b07b636dc6468c7301de30e41e283d91b5e36d42bb92010e3510de1ee8ce307b610261178db687fb18d433a43f98a0e2e121e1c2211b0508c62a381dd06fd079e2a4809683bb116c0ee8dab07d20f3c1f283db19c636bc6da8db108ae1c6a0eecf7519c60f8c0aec3a71b6103660f580d915b103be0f581ef1ad502e60ee81bb02ba076c03c856304620fe4337859910661684022860109a616f43a0811d01de02e41e181e7036e51b4a0f43f98ac607740dd869706da08c40ee815d03b601e420480c7074201146ac946d0ef108c62b1815d03ba06ec34b86011fda05cc1188e6d06db17dc4108008846318040ed8079157a077402283a702ba4cd40dd866f0b3220cc1fd85a11bd216f427d8741023a03bc0f38d4a83bb05740ed8079017e066c97e415d8c0207740ed80790d2e4bfc1b58417086205720eec23103b601e434b81dd0f560db400583c38b66078c0f78c9886db076c3d58f9f002251b42b181b706da0f0c64a8cb30bf60ed431843c383b61eaca3681a907860fa462c43c383c61fcc2fb860110f620841e78cb686db076c7cf80110ac606a41b68ffb07861aea1b6c1ef03b651b40db86011ef9077634b81dd0c023fb41b2817306d907760ed90831f3e003c3db88571c7502e605c8c6b03ba31b21f7c523082d08c61f781db00f201147f28231108d0fbe34b8f3925fe01121f6c62d0c6e19d21e6c953247a251207dd16101f50c1675a83051d590e3e24183ee870f3d9c31f922e86e311549208fc68247130c0918ab710910db610f825286bb02fc05e86b88697267c132897685a34c0409782d0868f13f42dd9344862b243c08a8932862310f42358d8e861333dc67382951a3d0b561058dcc855f48543c3428b8cea21241e0411f814628bc08f822507ca30e418f92471c050a0e7078e1884f30f941ed8e4884b700bc63b40a9916a02a2114cd0101a2380a103c5bf1ae107ee1a38d148367236c83c40b983d607946b24025819602e401285bd0c264a5c59d8287003e448411a80250b7a184c14380131d090096065913b03f61a3c17a81fd019644ec0fd868f004a05bc17a85bd03662cec2e886370cc2) (ReplayFast.packedGroup 6 0x34450a8b0701f50666013808904520e8c57b4189804e013402780470022091422688eb061a06640e2808909521c0c1b08188838b06640138047009a013c226801111d60c34114804105c6035433a81c501da10bc07a869a838b009c11482e3247106660278047009a009c12288eb045217a42f6811d20d612043c3408983a20bd2013c0470436013c0238089004e47e43c74089808e013411480130a6a17b46b885570585009e023804d046e071411480410026004400782bb03aa0bdc79d8027033215aa013c00f0022011c020804d0452071400982bb03aa0bdc11b8f3b0112009c3d189de8113003c00880470082013411481c500260aec0ea82f7040e08dc10682c5011217a40eb82870fa1075e6248047009a08dc020804f03ad081e00781c5008e013411b8f3b041a004c941820715061a3c34b87e485ef011c0268237041a0714114804100260b5c3e892730c9a34da0eac1d50e062f2c160930109510aee11b853b042235c40ea885113390716114804d0082013c02380150022080c0e1856901aa0aec0e2823d046e0bdc2c18f5f0f0d0bde11e8237061a1c0c5c08a430d3507162b481c4857708a41b58041009a15a410181c3009e011c008811d038a08dc15d85830f5e13c43c342bb97962fd49809238845301340208047002a004c008800f061608a420082bb04060dac2ab8f8903b2201c23042bb845210041778d8902390a0603e8913156a249a114c047009e08a4026830b11d6091414081f705761d1472742bb8452011c026804f06161134475824508020a0406a82bb0b061e1c6ac83a30c7a1efc08e8475092606042088e4e8577013c1148245008e0134200801118b50a060e88b6684530c2c0268041009e011c00782030aae076420082291f8a3e240e282ba84531004020804d0616011c2309325061601040268047008a1184200822916663e22114c041009a0c2c2008045008e38ac230800f0406155c0ec8237041a004c140830b03b6010402780470baa116c21b8f5f08b60134020804f008e0bdc1148c88886f30e41468cab01a2347a17bc43701a20bdc1f28c84886f4c5468144018ad20c2e0268041008e003c185840106d631f455e8437047a0cdc22e8a1d14562faa22ecabd06d60b3c22e8413209a3f94458445d96f6284a21bc30b080210dc55e89c6886f287402244018c020bc2185c2eb094e0134027830b008e08dc02081d68617011c10d41998d2e066471d8813061620f2145c3fb05150f662b2885887ab1794420438f8b8e20cc35d43718a32066c80090cf26d6458c97f8bd10cbe0b143c442f7991630e466842dfa2662172151c58b0cfa0b7c3c285a70c9e0a8a16fc6550ca24cfc2fa42a38ee2188a10cc13b231d060e1388a5105360a3c70441119ca23c8a080c5bd0306174a04bc2a305be04440808e9b012e2b2a080c0971b2608640888e9b09760a8c0fa8e5b05ee1ab434f837102023b021b8c47706e10bde10c81f51cb6025c6c981111d3600b42964219854606dc04b82190223025c6c982a3034a0442151c0970546086415180970222364a151c2a3141635e2151c0971b2601241158e851d4e0a6474d421995963a6a080c7a71f41025e080809723f2022a04bc097225e396c4348e9b2036076c1c784831d1e0e8451a8eb705463cda080c437012f0864760809708be11741ea8eae812f37fc0808ec3012e3a6c14682971d1e3a9c2408cac812f0f645d581011d8608641d7809709020bda04bceaf1bfe2d5c39686e50a96025c65142f783ee157c17b8bb50802123a1ecc10107ab425c761410182021d2c26483d9011504066ff874b1d5e04040c38c3882033a6c10c8ec11bfe010414682971d1e3a9c08085bd1efe495c3b182a10a120e9472d8a19144e3ada04bc0971cb508661ea821908f2022a1eac8671d3637fc14b83d51d4d04466ff811111fa0a5474780cb06cd12ee1478e8e87fb18ac1fe44b983d207b464e448da55e41f45ab43d98e9609121e8c11d257e03ba132c519107e2cac4a0421b87ba282a0e2c3d1141503ae41180ea821f07144ca826512e9042600d87a10f6e1234084810f1c3215a437a81db04360e8c54783db07b238941168e228437386464080ef00720ebc70d92270d6e1cb41bf854707a23892084c48d00361e840ed8c39021e15a42ab81d901de06ac14a81091d9d043e009845100260e0c08383a10aae006c0ec83a72362004c37a81ab08fa086c087816f22c619e428e923f082e2ee210dc01b0f4215a42ab81d9035604262de81091c2e4aac8f3881b0196086a0e2c1c511b11236246923f091a006c3d086f50f6e1182246c01b0f42155c0ec80bd0972123438d44b98b76071a246c45b0eb103f6481836b2471018e2148514804f3eb407e802716521acc0c0817100c6013402380e9008a1acc15dc23703af409c7be941d240615041c68a1703d61dd2031c0fd00c63eb4013855703ae0aec0c08171211a20ac2cd81ab0aae075c0be84d30ff50fce0498045172d009e1f980fd00c606ac0239281004d041e0b88181020e0aec5374469904616a21f9c17103f20604234410787e605c40fc8181020e11a607481f51f5a11860ed8569008a0ba2083cfad08c2004c2ab8171030205e400f8b19020e3fb41b186611dd5041e1f9856902f21184009855702e2060400f8b191f5a)) (q (ReplayFast.packedGroup 6 0x4c8c213896a896f0cf455e845783fa08d2226cde71f1100e601c8d6e877b0b5411a42d3945e30e41694025804a0d9a00fc4af0c52007c1de437783760b542b3881b14990af6391902e82d71c8480541619f02336a031c2d5197e11341d383a31966285c65a83e5079e317465e8cb701264b6c35f86bb08ae32ec0b0848902d6018c33a863726fe162c4d1416b85aa11341d18cb5074e285c62e8cbf19660f9465e83cf196e115c65d816125b6024c35f86bb0b6e2ffc0b582bd19520ddc64080490fe105ae16a844d074e285c62e8cbf19660f3c65b92db07ca32f404986bf0d7616dc0b08bff0542154c1d18cb508ae32ec2448c9102d6076c2b5416185aa11341d38cb3142e317465f83e5197a0f3c65b84571976117c96d80930d7e1aec1d18cb51c1a197c2a98b43092605e40b88181020e32443d98ca904b6058222bc47308ad113665c8cbf13320f7c1ed8cbd23fa32ca21ec9f50f5110ee7d48137886204da205c975064b259c192891a880f041c16243cd8ef63f6c1e2431b89be065c3e64311823a2e6407743059e9a2ae473542d39c0a37e41f28e0284f703d419f41df823a2b3c07741a7833e3fb209fc43d06223aca09bc41703f5035e7e38fcd2482334a042c43b0f4d02060308407073901ee182813e80bb0b2c87d401981060eac0dd8019191a0eb41d285230102017403c82010ad201ec9ed923f1e5a102c1f980850a3a07ec28d8171226a04da042c08300f232340ff81a70c86020c1d583ad0102006402e8079040232340ff856927b63cb41f98091011e48fc61581a70a4603fc04f81bb010a030c0ef83cd150e2a6c13380d683bf096c16140c3977612dc5ff4085867e3e2413d831a80bb00fc02e81f90109020603c8019075a0e946468083075607fc2918d79046e374c91c4019991a030c04083ad03be01e41d58083007e0804057809303f62af427b84fb08e6159c00c41df9dce030c1d6808101064f6c2268096818701e42b48083008a0eb40408079012e08040fc81ff01060eac6ac8b63170a50744819241128102061d680830756105c1d291b10a122eac26884cb008a20740408a2b03be4b2c169408181060eb420b83a5008a13448d881bb075602042b481ff0ace35e427280d50185139600f84172362350c3fe8d790d7e240c06a8237245a2d0a268c3ad0106105c1d281bb00f201ec91f840a89970114a0e4305914a0c12261c59b0b3e134a0afc15f222506ce0c780a701ad05d60ba81b31155098e4648a3d04c62382260d1b101aa51da25ecb27046d12ee8b587cf22110ff6674910887bb4bdc21089ae8647109452b42d580d2011209bca871536107c09b421ba212083c16a412384a629a412a4069824601a432089f680d3048c3008adf00d20394091860115be086c012913b05de020c9b5858d08b9086e33981238436048c8e0421b8246086c2ba853b0d76173a10dc58f0247020c1ee90e50b1a048c25d83fc8247020c1ee90e50af2086c8b19059015602b431f88b30b1a146407286610aa220c445f881f070615ac2dd870d023a048c21c8f8910e235d42688b991e42108419144bb81ca197c2a9800889730a847c84155866a05520e8c18f014e07421e2ce8d1dae3cfc1e28f34891f065421288730ca24be2246c90f091a13a449f448d891a24e448784d509ca24dc3ae8933110e4e04a1b80a7127624bc062842902da24c41908624891b137c487415f82be42fa0aac67f02aa46a223dc62d09e911e603e895288eb39e44ef445d83ee2fb21b9c99d06e5113e5239258886f296c21b444da33648e221bcc67199e3372208c367014510062188417012d0b3652c82cd05b6297a1c9c595206508661948218870f186c556437788be12321a6c6831fbd06f600781bc816b36cc3194021883202d200cc02100310c3e29d8a8a861b179c227416388ee058a185c02f13b1096e06592aa807b00f412d42f78a86200a172c47b14690b763f98544857706a46e4417d8de205f2156c1a90559051e28784ca816b135405a40198032051a15bc2cb1a6d0ad60cd8dee850f14d41c94275933e09bc4bb425182e2060416e4245885250da118ce0b280508a633f8a48825f487c0278ac68257020c05f864b025604bc07542118972320a103c39103af20cc29741d58ad206da0e8c58b0f29071661c819988da03ba0c4c29b052e0d32092c6651d8e117c75940fb832a30ea06bc595084a02cc1bb80dd0d861ddc2eb85af0d062a52027d1f9002a013c023801114460cac89189c524b9033e2e38676808315a43ed40278d9a38aa00ac04f004e09140678047009a08dc11e80270452005417382e5008200443f2830d095203b421588c6819f0054044c5cb023900560138229009a013c02380150312022417181c30ace082c12283870fc9022601382f5004e02240228047009a08a45998189046e08341028041009e004406782b7170a2d4411840cf804e013402380891c560d7c0228189046e0834114804f0026004406786690cda03ec06b830f029612f43c340fb83022df206bc259056a062a067c02701120114023804d1c5608a41b08189046e084402780110e0e19d460d802701120114026804703120944715811d08b62ccc11b820d040a0c84020804f002600440cc919d09d6390c2648a2516a218c46f18275024a1c4c06780d71872) (q (ReplayFast.packedGroup 6 0x34b408882a71e424a1c31382a285670ad431382b3212e03ba159c02d056634bc694871d0912016420a842325620e2215ac2b507c60f8479442b59a660f7c69842b387c63c540068f26854f3c4c69681111e42425c23882a381de003478f429195260ba2124c4070585072e28d851d0cbe4e120d9c2db131903ee4ef92f726e63e242b380c5036613c43c694370d2243c440d864705221d6c12d84130852295c19081b903ea072c45c8afd01f60ec41248972836703144ef92f726e64e4c27582270366072c05841b393be3e240d988b90bba14c40e19109086a088410141cb9f12277c0e188b90396099c03b8a5683674bdc0d98a57085a10bc4ac900b01d90a469c98f4f0b921a4406582de85030cc449f427b8696252a131c263147623741318a64845b20fc48141cd845a06b616a8e8a834b0a9c712418b85360a346d34185841a1872014c029046905ee12d9455255505be20d825482d70d4c9d9414b8ba2455c2dd8962828b2bc444e41338eea33d2094c0310a8e404a091c7150ab102c695592230899028e2b281ad0b02134a04ac0c91cd9022e2e2814f0d89020643a835480ef10bc878842d213a100c0ce83af26d6197c4418bdf1189014e3008b17133a19ec2b5855326be014c072908b155225a467c88e508b21212012c0810c022c5c01280770d26022c9c085c900a6039489d9029086205bc0b88173106639b404a9059014607f4180837305e1028e029808b00ee172401286930c022c5c0728081270244ec2188833205205cc73683bd012b41ac4568ad506260fd2040c019004a01dc30082d5012a020425b8452812b180400c8025011601dc9c085c900a6039416a913b205205cc040845303fa159c1718e1706ee206c835857d090239b420b8b231e8e1ffa040c02500a601dc89d81a50786009a03bc08b00a6180416a8367012a1e0c2e78b170ad607f405188ad00ee1d2c1d083a708fa1dfc17b937f123e16b420885a5103101de09183a300a60d9c30087830ad62c5c05188ad03fa173c2dc801924460254045802501ca009c05888e501021d141fb843113a2066c03b84688247014c1b386010f062c5c05188ad0032173c911808b004a0b541d78d59016202048008443240a1d141ce40b1812248641c5887d1f764e4a051c6010f06014c2b581fd077902560128053205d022e30085d50c021744012869300a6180416a85bb0b7216dc81b82bd08ca0192012c05301ca180401291ad0116025405180b10a760bd4177845d1dda05c48ac40b1804a2192051c601004a47ca04ac601004a1752045c0250c0217543008025012a14e40458b17085e46b40a2805305ea0bbc0e0811d061e028c251827113ae09bc45140958c024fa2045c3a3004a18049f38064804b18041778053030a04a40fb808b004a22b45d580e50c020b54360809526d60b2454c866f226643c43c5847d276a256204ac18503ee022c01286c10c0205145d5805301ca0b541d1842f277202541648a990cde23543c593b501450256072823a8117014c072860105aa04a404585bd06ce0bd417781fd0ace385c159906b103615f433a8637012a2e0c91c409585aa02541c0807a8117180417a805305aa07f40458601162e014c09488ad0162159c0fe8bab002a0e040ed845b01ca0b5491c8b83041a22fc17f82710aba20441e78c391c5102c60fe81db08b62eac16a809500220e04058807b12b2437c23983a3024504a602982d508ae0612058c3810a421204195409580a60b54742808b9896009a040c1710b862fba029c7690c02014c1af833d06c20dd43c185cf0baa488c3d885b90b6e0204041835d213e03c415a856b01d20e9c21592db272607dc11280ad05ba27446ae40818c02014c19e85cf0f060d843d885d5066e15ac171808107420e9c291877f17e6025c04580d48103014c300833d0f0615ac17181f70402076c1b087b10baa116c2e785b70b76488c1ba833706be096c19082cb012a02c40bd8181092a02041d784130af60ffc52a82dd08623624091807d02520a0448a412996e20a8c4c789ab12e2182c0e641239ac230e4517409580a6180419e87830ad60b8c0fb81db06c21ec42c885d508b6173c2db85bb24460dd419b835f04b60b5406193930992048c094809501aa08dc91f92050266062c3cc814b09d64dfc365903312d504a61fc8253044a378c5b0829518720bf2091c963092a294c148817907f23bda061c04f0a15022e4b5875100f9014e30082ef04b60bd40fb8053044a048c2b386c11756022c164817902e20604096812901860c7c3e0833f04f618e406a816b0c8615ca0b5c78d117e166420040c38a7e06ec1ba9387274a03d2045c60105ea07dc177825b0d82197c33787b10c86022c0dd8b871009022e300865f0cde1ec419d86430cce034c17782b90b6e2eac17a81f700a60f2c12d822502461b0416a80c301160e841d3946f00da458c085c3e702d5022e22d81db090a042c04587a924720b4a045c51b01150f2e177825b044a048c36082d523f20474241920911ca100c045d3b50115014e16a860105de2eac17a81f700a608dc12d86c1089e134431c833b15aa1e1c1d38d530796146c1db444f8c020b543a5886325021e1c5c2844e89a34ea42e785d51a4a16dc2908ecc80a74ea412d83430c863d7c02985cf1a4a16dc76644cba64a) (ReplayFast.packedGroup 6 0x3a2081c0830292136430e87a901c6377a074cfdb018700ac11580e101ce030c03483a70dfa38e414d8d4a8057002400e8069074e10bc074802b020613dc7ed807b004a05ac6a54103803a002417f80e701c2040c0a489050f520ac4537402b81d201a41d381f9005611120fcc02501d202b403483a7010608040fc820900560482104c0e9040210bc1d380690012079c07280ab015a007420984fb08e600ac8738beb1c2e15a4559420180d20e9c01593ea83f3076c0f78f9f0421079e27b8fdb0241040e00e800905fe020c0a492d3120a46e43d482211ef2080c16b89bc81d30024034922301d2160401440e980120bb200bc5850242186427b4009804a002400b80e90aa615aa074c0e90012005c1e340e9801203a41f681030012007400b89df00d20e9ca164103803a0972074c01700124d7a00bc009003a10bc99c84130b96171400b8591029e03a418883d104ba0dea074c5c5002e053c3378009003a01a404184a700864d8c065883b01c600a47f784748087129c337936d0ab60ada00bc5f70b961a3c0048069074e10bc07a86750052183c308861308f6005c3d1878a802f486415740098ad200240419373003a10bc99c84130746005c03280df26fe17245718a0900864ed42ca832f044e0dea00bc49701060b42004c5f7003a002497b8f89083a22e42ca85ef085e26bc11384df2672104c9da913e801316dc57185f70856197c041866707ea16dc337937300d2005c10183a3001206d407480ab045608846108647087a1612074c01d00d20e9c217808326023df47459027003e124c9da40178bee16dc034808303820d3c00b829081c704b411d409b823a03bc9ca899280a700c41bf401d81c6066c041809b133a0e8c00e930101d23f144e1810305e24bfc32f849700a5040e0cd8083003a026c7e2899d01d2270c1d1918b00a701a41d3842f18c210d200ec10301360e9c0f38053003a422a0f3d46d05e20b3c00b41039552026e012842b00d20e9c2178083003a4dcc0f3810303f213dc242809b11ca1e1a0fcc3a325fe197c081849103ce197400e851903b6066c04181f926024bac36384c7003a10ac91183be83f3116c03483a7085e08ac472825b26fe26dc2c581a518722dda081c1e725fe198432e808326e6007428c8069020611242238e1703f212c42578585115e089497f865f01064dcc0cd930101d23f141628139036a17020fcc19b074e020c9c988e501d2013c405410381064dcc00e819b074e07e49c988e5020603a4027813883f3007421784f683cf00742ea41e58b42435a0dfc4c3215d026e91187830776026c6ca411796aa21ba07bc3a11ec103ce4248ac480cf1d2c0014043a6fe037c61d8a08805f000c94a8357000f00940c340038006001c2aa856b008600bc3a2824f0d5100be2f9800300860af40dd80670f6a03cc02780f7225e00ba07bc50704160c3443d402f8be638d4003809700060e9466681eb127607e404b8003000e0e9466681eb05aa3d5c2a4802f03461b8438486e30d6a0b4c296826f1cd612e417040f380060b547ab8097000e0e946668dcb01e638d40f58549265e4e9c49d8e010dc209bc73587091f220a8417081f881e7009404b8003000e0e9466682bd1e1251b40f7904f1a89019e00182d51eae025c1d28ccd00aa0e640338e6b03ca03cc6e580710d5e1b7c0f381bf1c6903ce02a800305aa3d5c1d28ccd004a045c78480f71c69016e0278adc800f07e40018043074a333404b82cb040207d471a82b9000e1aa416980d11a8a089402d40078006010c1d28ccd012e0b2c10081f51c6a0ae418586dd0dde421c16980d11256351400380f304120c3400a863a8413000c02183a5199a025c0fa8e3505720c2c36e86ef047e155415e81bb038e1514126856d04123a1a100c00300860e942aa82bd0376080c3a28507041606d42a2830d037f0b54021820b0a0e000c2aa84ad0442306a021c097057a07e410084a9037e010a100c1bf1c6a07e414d8297051a372c7978b211dbd06fe0df81f9804a3c220dfc003074a333415e809703de311404b8003074a33340f782d51eae07d47358057037e3cbc115821f1a8a404474380d10fd506fe14c81171b95000e00182e8808738d414b828d1e5e3b7c065881680070ebc00182011e11000e1d7800303fe38d428482cb057a025c14d8dcb009e4a4408c856923262502001c02500060af404b8f09037e51b46a28043199a07bc8274043837e010c00141bf800646c411f8f49012e076c0fa81ff1cd6082c666805724c61bb437586b50de606fc1108ff9060906fe04b8d4520224892079c23f041e024c74380f31e99000e1748e35047e025c16a8f570a92000c784820103b63d24666830b03ee1b749998e6a800738d4001805b852e3cba001ce3505aa3d5c2a482e903b60b7c11f8f49012e0894743856f05ee33340fc8e6b0a9e016c0df80030ca50bde03583ae85d301e41d742dfa3620b5425e42b98a920ae215ec2bd1c6a033404b8083199a01a416985491ead0b768b18fff0b810b4e0f58ad8857b020c076822b05a60af4744851885a7020ca3680ec857b07d404180ed04563cbc1108e87012e39ac97d824103fa3c241a9894485730b547ab42b58106009410142b38832453a153c32325ed0a8e4d792f7044e22e436d8a56822322f44cc82b31e26))))) (q (q (q (ReplayFast.packedGroup 6 0x38e66280e301cf0b546648cc507be47f466340e387c6317a070c2d918090336520910a817b064437b815f06660f5c87f40b58012020c11580ec81471cc4000409f85aa08e201dc2d50076076c04f403b807633f416a807918ca345c0f5809f813e00ec67e837d18721eec2368ff30f1e356c1448cec8143455c156403b804a00ec2ab81f5014233b4696809f012e11b49658c6503de24cc16a8d5f1fd606ba01dc0a119da34b4683809703c600ec9658c648077027c23680970076015c03886ad0d6e1b9c396837f0a4a151c9338d5f0446342a050cd2d2596319404f912f05ca341c6ad82d5175a117c0948d5e813f351405183ab18ca0284676809f005e009404b8d531f3a489c356869f0dce075405a81f51a0e02ee7e09263090e08fc07e40b59a8a06dc051c0a119da33f4012829b1a5902863a58d44813f00b41d58c64813b029c1594055814e089a00fc4b309ed001e0c1827701de0a741498e06800706d40e1821a800300240348083003a02b40008007190e08ac662801f0006058402a91f918f1015674282991971007e00e91fd010600040048007190e007c66c80a10919007e04180010012001c02a8c86800f007400480010156020c03481b1000e007c0ed802f030e1cfc05a8160803f001c00e8009015a007c2288002803f00040418009000e06c40348c390e7e058422d8e73095e007c11a842d24e9001e0d880090106001c04180010012335c3dd80030e9631e414d8025197100060008009013a028c04f80bb0006020c03480cd075e02f45918bd90a961e7462940bd8012020c00083af0aaa028c04f801d017602f405586bf0246030e35d856a817b00240419163012e0074055806903f605dc05f8fcf04860a1c05e812306d902f6004810a81772f2400e40b590524b7a04fc0a3013a007400480970106458c03480b5004a061c0b481af04ba456c04f40b5804a027400480830336028c8b1900110be00749b580ab015a049c6888337097d028e04e8009010600742b48567004a02d40518fcf03364af41b880bb05ba488c41a40b5813a076c00e8009012e000400180ad00d247ac75e80091c96391c13c845f0902043a051c09d056a020c01285670ad200248b1936b012e000400e80ab015a01dc1d78aaf0fea2b8c6148bbf2769027600e82210456002404b808326d6000400180ab015a01a4742851900aa3e7c0fa856925f602747c4870d24820b040979493132e03ec9da409d801203347918e831cca151c1208057246a116c5ea811d03b9015600e80ad143500060008009010601548b1936b012e007405691fd070611dc04e822b0442028c1d08025159207d46fd851925f609ea051c055003a00240419163000247f4056838308ee0274050c01d044208ac00491fd080602b41c18477012e020c8b1936b074215a40128ac903ea0f9c28c92fb028e4eba04ec0690012392c72483d30742042c71f40018012025c1be802f003a01a4066874b013a02846f0846b021e2b6400085290a4a1ab423b80f70d3e1d1c7b6848924c10156004837d005e0074246805501430024034809d23fa3dba04ec00906fa00bc06693a680ab007400480551372020c8b1900106fa00bc04e809f891a002405e8369031a24ec04f890f035e24bc49c92a50e0224b43ab876080ab002402a80a1036e1d2c6b940a180aa0274004837d005e06bc24692bd22b60974497893906820a64855409d80d200240db8e4a80ab00241be802f00d2033402a809d2782152414d80251e450276004837d005e01a4066805900ae4e9c050405580120df40178069019a02749e08055211a0e8473740a19ec2158473a409d8a921d2c6f0401d810603b4004c01d0bee007433780090cbe1ec2030c5350aae40fa015c33f05fe09c200ec061085e002427d83a700d2007401580a108e60272050c01d001200ac034842b1f5208e4030842f03e602842de85cf016a17f44ae409d89ee0aac87389d480c300ac03483a70f0e0184015801d01860384051809d01c6129c03483a71d15038e041802b2602355204ec0090a6a173c92c809d0056020c980801d0bfe0bac0718b3b059229fc1fa40e38ab6073c7e4821c814714d400485cf0146174a070c0c30a6a00ac034823704720074004833f01c218746ef806101064c042e780e305ce3d02071cf9f002210ac1df40e180c210ac1dd40c380c201a401593a901064bac004801d0a8a16ec6ca925902b208e2030c02b00120074217806101862084301869a818701a41d3878680c300ac03483a70f0e018401580690186085411b81b501064bac1b793a901c20ee48eb8ddf021a0eca070c02b00c2030c10a808325d60dbc034823720960024217801d10421a6c2f981db074e033432c845b090a405424384a5086d030e034802b00120074061833f0471030e29d806115c6002400e842f0afa085c89086750ad21a6a030c02b0012007403483a70f5e3e7c030833f0f0e160c11c40618026003c29d8533010600ac9759301042a0dbc05a9175050900ae012801d001200ac19f822501c2039c071853b087e14fc30d8b731046018491180c30bfa2082030c01d00120cfc217808309ee07cc0a482bf148a01849dc40e38056089400e8009067e0384073842f010603a427b81f3029213643d480e314dd03a60158225003a002419f8103004a) (ReplayFast.packedGroup 6 0x77a02dc9a100b501d62f1807502b205e42628346808306ac02080bf04c2043a020c26d04be2542013c02704ba02e40d54027804a009c10581630d2e02e41b58fed02e205cc12c855102c205a42864027849e009c1b580b921062af43548a2117d5009e02085570bee022c1278027067e05fc0618243029e04048248179041e26440774041849e1aa42ab85f7011617f40138015067e487c0bf81eb0f4201042cd8116804f0b54073400f8ad20b54007802703fe0d3c07e924103aa50741d08110801f0b5404880af036a003c11a409185aa15a406a945d0122024c4d0834f01fa49040cd81d504260e848348491130e1cc42388e44801f009c16a85670032080c057800f009607641d7813728aa148c1168391026217bc6958240849b141c3cf830d036a17e20e3cbcf164506260c481c71c460a6471641c7853a0a6c78041899b9e35dc0c480ee807b09340e3403988de00f401c40bba57e2d24138401d874e025c1ef8c108003000405d4003803a000a045c01d011503ce00e80f284f7000415340b1803a02c20a5c01d029509e60008c4a84ef000415140fd800203f2116c001045909d600083b684d300042654263800237b2121c01d09850906000843a83bf00040ef423b803a12ea111c0011db9087600e83d884370074145421780020f0a109c00107e508460008f62841f0004251420980021182103c00117e5080600083ee83fb00742204117803a045a0fdc00106f107e600e821281ff000407f41f3803a385a0f7c01d17d907ae00e899a83d3000439741e5803a25a20f1c01d0931064e000819283bb00746e341d780023d6a0eac0011281073e0008b00837f00044c240b7800202da0ddc001120506ae0008c448353000436a41a5800248220d0c0011541067600e88be833700745dd418b803a20220c3c01d0551060e00086ca82ff00745f4417780022b3a0bac01d10f505ae00086a082d300741cb4163800209a20b0c01d09a5057e000946e82b300743554147800223320a2c00114ad04e60009204826f000491c412f803a20ca096c001247d04ae00e882e8253007440d4127803a2032057c001015d04560008892821f000444d410d80022232085c01d0a89041600088a08207000446b40fb8002234207bc001112103c6000889e81db000447740eb8002229a072c00111c5038e00088de818f000447440c58002221a05fc001111102d60008898815b000444a40ab8002222a051c0011139026e000888481070004469407d8002223a034c00111cd01760008430808b0004476402b8002225a00fc001026d00760dd8001804a0002004ce951bf207b464f4001803a00ac000808300123f3c05f8730803b00ac0008069008a007405680ab003e02d4110807d013625f450280b5035201a40048d47036e15a402e409b8842259453b8e9280fb00ac000807d1cfa257a03ec02b0146026c1ea86a91d31007e00e804500fa00ac04d80010ad21cc405580ad094e0f546128421127600240639139018a06ac0158083194a13ec00f838e818b01a401580010106002404d8569184a1cc4210893b03de07a464583db04ba2d94642409b87ba000203ec01d008a01a40158001001201f404d80c5172e038c11a8d471f5229c40f2825c81c702ac112834904b9031603e80690012354204dc07d003a02ac022802b0ad21a6c0348009172e026c09187b08137020c00483ae80fb007405580ad00d200ac0008083001201f40ed83a10ad2026c26087308137326c7508df51d2e152402c945080fb002403e8b65013636cc0158001010629d45108a1f065e3dd483a8d4d044a06fa04dc02b0002020c16b8745144101f6034800104ba3a841ef91fd1d3d0116022802b00020f742b4868f0056000400484a70e6217949b1807d017e0a1c063882110a501de48c811513050176015800100124dfc0958730808b00ac00080450136108418840458b92172c0158001008a0c8468980e500ba0cbc53a820701bd017630980e50002020c00480e3143e0bec0eb828704fe41ac1ca905910464302022c5c90b9601a40158009008a11dc051948f100a0e840eb40459a8e190c64b402b8056020c00483af00564c5c041855500ed00ae06281b7018a4c5c1a783a103b603140289317016a40e40d4819d01060024834936b01e2159c201915b213a11fc23881390cbe197413f805d05fe00ac7318eff1df205fc02240c5803a03ac062819d01060024a13915b21de02ac16e8d0d0cb6173a075c0c5033a020c0049163145a217a03ed36300f9031600e8009018a47f420140c58012203c0418ceb08a501f6041800905860b1c096810501d5019603280c500ca10a4287836b00fa03b41d4839f0e96058c0d040ed81ee409a03ec539001203b4467826f132a09d424e807c81ef3a8474a835907ca402c7fc8e9f09da28e2076c145112503a65a2818b0349038e00080bf143d02ee0ba88cd04c60454322404581c6002405d8c8301d20094658829b04e201144d090de81d303a407140bb81c6002405d920901d3317c1d382d501d2330205dc0ed01ee038c1d18cc305aa33240fe8271193a07d464981db00120e9c6608ed508da151c1bf87250d3e1b9c05d40f78ad203b60db946d1982317c16a80e987d23322073c24f0051038e0718cc1198a0b541ed8cc881c7039c0718a0b1991)) (q (ReplayFast.packedGroup 6 0x111404b81bf018601ce2e4812e80e3002c27883d31d51005e007812d0092088405c8001045e01c401480170b921d8a00bc0d50b92005a038c221009204b429a87630ace010200bc1290b0a042a007c00f002e51b41108049025a07d46ae4017a8da08ac3e2813700f5003e03d946d0442012400780170006021409b401783e20b8c13e8136801f01247428091011e003c024822b045e01cc00b80a90b164c8c03840a99f123c0a039c091011e003c024822b045e01c4991858b045e08ac024800f011e01c40d28271017201cc1478ed88123023c0078049045608bc7448071010a0b32038c0b927d5005e047807b001e51b41108049045608bc8178071015e0354049801703cd023e03d8049045602bc04782ff018206a2047ce89010b08ac1b2865f06c605c403d822128da01c43e280d5205e0124057808d0172003c0fa8263058e0994109407b845e003c024822b01da08bc007801b80920694742801b017201ba00dc29901720d62007c22f001e002c00d8031001e0e9c04b84230842043a01ac091130100c64d8858b1359006e1d3822b205e08bc007800b28da0884024809702be02bc047801b063a447c30b81f280370bfc1e48ea4801f51b400d804904563a141d3800e803751b40008221009208ac0d286a900e2006c74281f5074e112c3cf80d70416095412985350cc205cc0c08c8f03c605847d78274803f049c160400180f60884024822b045e069405780b9025a023c042801f005202a4a3685d10b7616dc2dc800107da122c06a902f1aba070c01a40018c8e40dc7c58000803f41a440a86fb05fe40bc27d80310176007a042c049017201ec8348221045608bc0d28271078a048405b902f041d01ee02480b901d63dd4042822f0442012403d80b789f613cc623862d00ba04b409c81dd016e2cb42dd812f030d03ae7ba822f12b102a60149044810b08ac0758029102a02a48178221009208bc0428319064e41a4076c0b90889021611580eb005202a4817822f044201248fe808481d702a41158221009208bc2ea9069027202e4460840b088902a60d280a920d204fa054c1a5045647f481780491d0a397c7cf8405014207d40e085690cde16f47b94085817213e477e844480e31ee40f88b9e80b315a40134035841e10e2018c7c50baa1a4c15d400b80160064653400b801600c40d283a7212e346c04b83e11d9500c60128019194e002c01883a11d7100c66cb8ea100620a6c70240318032329c00592950032329c02c83851b2e01c4356869f006247c47e0854d1cba07d41a78a81126900c624384891d923a846cb847708aa0a3c748400b9d6a002c702854b006a365c970872d0dca38142a58031034607b40128ea0806b02140b58959006a01ea042d1f90655002e75a800b034a35e421a832b0062406c0ed82891d920e8c8978eb9010a3972005ceb5001603ac6bc400d884202d2005c0a91b2e3ad423681151b2e0e8c75c800b1a360cac00684731d9102a675a8d9701520e8c75c800b1a3610d4195800d1d9216ec7398473251208e2005c00b1d42365c11582991d5502a605480eb80862cda050c797014200a42e940e3836625ca02ac055028901ae67a806b01c60e9c01d82d51a66152406c8d0e80d70734a0e83a300d60e342a0406b80d60eb403140e58032018a071c3ab00c502ee35480408087024c02140b9812602ba05bc5990b09022630992a5041a05040478075846a010e02480ae80531a3c01482d5008605643234043804a17dc00c802900ea17142e5868f019618bc07a83f5029e02742b4802726da074c044813f008606dc16b409d804a2af2021c315008603ba014c5c50b9604042e2809d0c7e190c2e5857d038200a204ec62d0d7501d605d86bb0b9617144ca8165016e03940978a73029e051c4ee80e30992107c04e86bd0e7a18541d880b9070a02ec03a905b09aa29e204ec165013a039205bc5cb022a172c07184c90b8a0b5405d868f0c8e0c844ca814f129202cc05b8425081102de2e2812f05aa02ec34780e30992191c19085cb132a05944f280b707d61892071c5cb02ca17140a78147132a04bc2c8816901c61bfc4c9903303d1038e07581690b9605942e2814f028e26544a4812f01c60394539818f0166107c07680dd0da21af409d813d0e7a298453c861509da09aa076c5cb02ca038c07280a701d5038e07581690b9605942e2814f028e26544a4812f032242d438f87170da640240bc80ed048e081408e817704e2055c83f80cb026a1784071417981d605a42e585c5132a05940a78147216a1c7c09780a704223f9a075c1690b9605942e2814f028e265409780eb13ba279405b81950d160d6c312871f0e860f5c30a41698b96246c19085cb02ca17140a78147132a252409782d5065e0394539841f02f205a44c9417981ca05b453c8ddb013905a681a8878817705a438587170c2618bc2e58165023a03fc05d8995064a1a2c138820f06b505a630886130c5e181433385cb02ca047405d832504e2259c0b4830304e60a3c4ad8025049102ee08e80ba82d308648c889f0817b135405e409d831e027204ac5a10129018e01280628037006c0de413185aa2932005c2d50015035606a8040822f086c1da411183c2126a080c1fd0ba1039e209820081871cc402e8096817325248758a728123162c4be408b828a) (ReplayFast.packedGroup 6 0x3404f82d500ee03c419e801324b2001404d81930122043c05a87010ebe1d540159083081a043487980f6805f001403b80f10136027c0c98091021e02d438087650ee6108416a800d018a00bc1be8029010a028c007834d1ab200dc05f400580920014051404980ee00a40784005800a01f404d809f021e02d421085f3010d001603b80f105aa00a40518005021a012419c4005813e017404d81930122043c05a87010ebe1d543b38689001a00ac30590cb26b20ec4219807b000a025405f404980ee03c404f80b5010a1a4c02e82d50c2601240398387011f0fd40ce4077821e027c05a84210136064c16a8091001a00ac30f858b0126133427b8609064231440869083011e01da04fc02101e2024c0cf86991f5e0084078809328720084078810f001a00ac04d90bd085203da049c10f0b160244006802b013601f419980bd217a04dc04980f6810b00340158115010a03c4303810f0cfa026c09e81a109cd02160108029010a02d2048c00d0056026c26784d7016a00840784077801a00ac30381a1021e1a2404d874d09561d7c21980f900f6028c03b913e80f7176c2ec80ab1f6a02b2006c10f013e003404d809101e20cd4087867d00f6028408a804300fa04dc889858b0e321db49a640a181360244078809f0826043c27591850ae201f434080a2813f026c04880f1066a027c05a810f00f602fc021807d0b16436204fc09b012203c419a9199021d02460878021016a108404881150052021625080a280f701ec0788085021a026c0108193016a043c21084df0e0202443b084db0229024601080b50136172c028807d010f0514324407b812202d403d814d010e02840864087812202d403d814d05aa043c2c5809f030a05dc08e85eb0746378203dc2d5021e162c04880b50c3e01ec2758115014204340c2811d08aa021c48e40a181360cb408a810f09c61e4c36984e9008601f40bb907e80f7043c04880b50b16026c274809f00f603dc2c9919d00fa03fc199940302c602842b480a28143026c340810e813f026c08781fb0b1613a4049c5a10192043c33e809b0d5243541028947021902460878421013602440ae809300f90246049809100f9024e04d908326520432048c09b06a2118c0b185690289023e2ca80be811b277c1a0408b841a004a040c0a7063501de3e2802680a3184427781308037162c00d4043833e1a640128fec8043014402185172616008201fc01d08690086021803f004a00a4321802104e100fe03b802500a20e8c02184c9007e00a432180212072052c0404077804a014402183a700ee00a432180210e0901de01f802923e5008601f903901160144214804309da01dc9d880ef044e038c1978021151101de01f903901160144214804309da01dc077822701c6008416d897880ef00fc81c808b00a210a495f82db173249b403b4065804e0072021c2d500861a446508029007e21da009c0130471010e16a8029233a010c03281f705e90196014919d00861a4401f82ef0a3e05c48ab80cb03dd010e014869100a210a4021803f00ca02340d38f8880cb00fc028839f233a052c7c4806480871a44486804301960b12046d1571a963fe40d640438bca17a42e8803f80a2104c2788029048a1e349c082d5031a05c401f82cb1f1205144ef805501c6010c31780cb1e9e2fd416281b9038619bc45c81370b2e1af41594043a70200a401f89df1f120b2c3c6817105aa13c40a991331e8204a201fc025007e0e9c028403f8d220b549c0811f048a172401484f108b601442338d4b035a184496d80430fee3ea401f83f50be244240ed81371829014616a9437145251a40468f750c860142040c997132a03fc08a853912361094137808080b3016400e408da8d20b540248d5928d218b40248643005250dc8ab8691023a28a400c82d500020f340e3808d01a60094554823511fe2f1406a4051847a41a40288d58811b0a746eb408582924a9203dc2d508523dba03cc37d026605ac14140758f5a05ba038c01d1af101ae2678392809700741954049809613bc01491570c6e190c25a80490c5a18fc00c85d101a616f403586630e2a4e8a035d1fd0126048c1d7404ba4b2190c31f804b047100de92c80368097024c0254051a4b2027a024c0510092190c31f82350b060792028c04300a2190c31f823880a3012431b925909de0282025c075047101261fd89cf09da017200ec01b003a425c1d3809707c647f466f804919e60a6c012806a80930144558401d874e007404b83e307be057c68c401b85aa002a007c00f067a000403c802905ea2a4c007833d02c6003c19e802913be0bd4321801a807f003c19e8225000200a403c82f51526277c17a84f100360104095814304ad006e2468e9e8027000411a400f801e011c025801b05aa00a400080130c2213bc899903710d60bd44ef80ef031202640a88bb68027003c023804b007e004c00d8001004a2af401480ff13be058c00393d508a6088c20992ad01be060c04c84c9065e0202007c2d5001d006e16a84f10d2200a40b69133001e004402583c1205e0bd44ef8d4a801f09e4000d46d0456003c000822f0036054c2e4860f03e5006e117822b009200040078017017204b4057808d00e2006c04b873100e61dba00dc049017202bc046805d00e6073c00d40719d4a01c4752800b0792))) (q (q (ReplayFast.packedGroup 6 0x11c13c400d801a076c01282d5034a00a600b8023003200a4146802b17c2493c37186b50a96006400b92450046489c5fb8f6901b234841d1803a8057008c17e4029803206c40048290801b06c400c802503b6005c16a8023005200b407480390a92068c00286e30e5600ac01992e118720f6c0778d9f07ca116c4ff92db001a08747e840338052008c3388ece805715240d880190072068c371872b005a00a4011802b25c200ca015c02d004606c401580d1061100ce0198ce0805b00a4011801900c60a6c6384029851a0a540774023802e009401a81b1005200b400c820303863dfc9ea8023021100b60128035005200b441f817a805b06c4014801905aa080c2ab81db0b7a2db418b92cd00b6008c0e2802c805300940144035803206c4007803185ae002483a402d826e00ae6c7829b1d2900a606585bd0012173a011c2970045003e49d802b12721a24007801d121e420c496813b15ce0012007c00f005200b2007c163001e24ec002802b1272109c246808c805700ac8178021005b058c0078281005900ae01083210056003c0b1802d800a065449f893b035e123421282308057008449f800512760cdc48781d1125900760218011003a010449c802b005224f401684a102c900b649d800500a224dc035890e80570074020893b008624e40d080110b2a1cdc49f4027935a26d4002896d16e2248c870873115224dfa00ec011000a02cc02182d5003a0cf403f8013031a05cc1028027084a099c816800b0df21d9c36180dd07d6029c8128920804f00a4008800501660d444d689b31246108c34284a10102137c4ba80d50a2601443af9259134e1cf4894849f13161e944cf401d800a0b5400e89ad136a108c013833712da4ca44914027802608143e289b3136a001421181a104521d84367875f201219fc26e87e70fc602cc49180db066a009c01680cd014a044c328811b00ae092a00ec00505aa099c00580310b161b6c4934011803a00448cb8034804f029c274833502b500460088944803b00ac00e894e802300444a883511172001409b8953004e253c01089550b16123a00ec011003900d64a1803512aa25440028043129e2bcc4884035804200ae4a78029004d004600885691251009e0158953004e2512015c95106a2244445c886c803b00744aa4027803a25543498685017e0b5419e8013040a254448884a1084e2524028894d0e9a1d7c38580271286184c10a808e804f0ca4866401d817e24440cb842304521d843b6895112a6162c270860c802300140ed804112a23b6c005858b12aa0274007801d00422544008895521f2244200ec00f12520b64008801d149e108c00780411802273200ec04105aa002c2c589550022109400782d51252010416c801d13960a941a089490992012200ec00f0022010449482d9084a30044a74011801e24a4020808305aa002c2c58103004203ec082842110a9002600c801102ea00740158008802300442b4802705aa002c00b80350052171c2dd85bd035e14ac7088e54806b0694015c01105aa08dc067811c803b05d40d28009802215a401382d50016005c2fe85f7005220840d7806f06b2002414d93f88023158c2b482d50bee51b40138f9f002217f40388117007d005e01a8569008a0c8401283a1074e0eac1be801d0a462af419b802b012e019c02c918b097e005c1a7807503aa00da02cc1bb01324dfc4db917d233225aa015c3ab074e0e840128045006a15a400e8abd066e148c16a80e7068a0be40af8237069e00dc134802b040d007602c81370039016601280350ad20eac02a8f89008a0e841d3806d068600dc1128bd1175e041c249820704ea025a02ac3fd047500d601282d507420e9c1d5803500ca41d47a98041012e002c02a800f01c206dc0318df51d2e394c5498549022224ea02ac0650ad6009455e8782806b01941d58025008a087c2b5822505aa0a4454182cf02fa0c1c01a404580b200941d582d5008a08f41a783a1074e00dc02a836b06ca0d8c595865f0cc205c40b98497081e03f4061405580aa09ec01d405d9f12000c13b40458002085a01bc70f000900d62a9825100c100be002895704de258200dc01d204d003e007802f003600dc497859d12fa00d42d5400f801e009c01b802f003624bc0eb804502aa2602022c1970d1a34d428989e113c6162c88387371392194482a832125a60bfa00dc037008a031c00d800e805f00bc4bd40378052003e007802f26a9003e4be802f001e25ec002816312e6017495a400f805e25ec017897f0d0e25f44979339006e001402e87010b56441c007894480bb137c48b400f82c60014017897f0d0e25f499c8037006a003c02e8a91072241dc1798e7f0762245c26f8081014e44f40b38d310ca20e6c440405d805e037a024c00f009500de017803703ae2a3201bc1d7005e1094034401b804e006a017c02105aa25f44c0858b02c6002a015c2e32481007e8259281003d008e14d8270801b0034147829b1c2500366d2828d1aed001603b80f1021e027c05a868905aa00340158005005e012401b840d01ee164c011810d06760222024c05d00fa026c04f810f016a108409b8c01009209da02ec00500ee03c404d809f0326024408780b50e021d7c39e842105aa00340158029067a01fc0b980970026496402e80bf01aa4f1c3b780f680bb) (ReplayFast.packedGroup 4 0x94004803f007601640b986611ebe147c13a4023801600940048029008e058c011820280530094017801f802e0b54006c00d0071002e017800b05aa44bc00080250012006c7c4804d003d002e01780250012005c16a88631ebe096c0058029005600dc09280310a8e014c392874700920e8c04b85111f12072c4d7402f805e00cc10f8035036a0094004834f008e0164028827500420cfa01ac02500120104031402f80660c840128009002e0b5412d80e902c6011c1018055004611e401780e50072082402185470332014c1128725006a1bbca33403380660094004834f05aa00040328643009501960128009002e0b54058806480670094004825b006600a2033c4790ea225aa019ce77006500f6023803c8047277c0118f8880cb00a400090268023022c00840639ea6004200ec23f0039015602a8010801b003403c406180ea004202dc00d1349010611f804080b30934008403d807a0042001c0030021015e11f83f080a308cc0084049801a283a023c23f026d01168be80108087003414f403f84a6004201dc255002100e60068e18806f00346fc4035801a37c2019c00d1acd00c60068e02805b00346fb402b801a31fa014c00d1be9008e0e18010801b00340078025001a00640d88030801b076c01181b1004a003400382d50052)) (q (ReplayFast.packedGroup 3 0x422a000c0190006003480d802500120d3c000804f05aa002c0098017001e3e2497b814500aa07e41338056801f0094004800d069e000400182d50016004c00b904b115a3df2006c003009e002c012800905aa2684549800f040600347c481c90e1a017c2e888d50b9d003600182d5004a005c006400385aa0094004801500020d3c01180030162008402e400385aa009400580150002008c00b80e501de006c0028c0d008e034414980030022479c68e40238012005c4ef899d26be422c0f28e8a802b0b540058013004a0024549800f0406005402d802c802b001c2de803c801700bc0058023002a3e7c10f912f008e) (q (ReplayFast.packedGroup 2 0x240008abd0b9e16e41018005009e04644ed921f250216dc02f933b0b76175424080f303160dac003800b04d2019a005c025003e0012003c91f0061001600180250012000455e85d50b9e05ec0ed836b000e001400e8337008a009c4b58427097e0e8c3bf8751136e0264579896e800700940008abd0012) (ReplayFast.packedGroup 0 0x1900020094004800303b600141a7801d00c100160018567004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30332 : (runProg 6 (evenMask 217) (s30332,get4 s30332 0) p30332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h12 h26 h38 h44 h76 h78 h86 h88 h90 h100 h102 h108 h116 h120 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u116 (R u113 Z2569 113) 116) 122)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4173 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1016 116),(R (R Z5187 u78 78) u120 120),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2015,Z6512,Z2015,Z2015⟩,⟨(R u122 (R u116 Z3112 116) 122),(R Z7209 u88 88),(R u122 (R u116 Z3112 116) 122),(R u122 (R u116 Z3112 116) 122)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4722 u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1282 u90 90),Z5737,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u122 Z2181 122),Z6752,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3268 63),Z7421,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4890,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1469,Z6052,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6913,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3572,Z7639,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5011 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1753 100),Z6212,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2744 113),Z7066,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4368,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1108 86),Z5288,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u38 Z2044 38),Z6564,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3198 u58 58),Z7232,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z249,(R Z4753 u78 78),Z249,Z249⟩,⟨Z1341,(R Z5832 u120 120),Z1341,Z1341⟩,⟨(R u44 Z2254 44),(R Z6798 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3319,(R Z7510 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4917 u12 12) u76 76) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1500,Z6088,Z1500,Z1500⟩,⟨Z2504,Z6962,Z2504,Z2504⟩,⟨Z3619,Z7669,Z3619,Z3619⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5045 u12 12) u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6311,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 Z2852 127),Z7100,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,Z5458,Z1130,Z1130⟩,⟨Z2110,Z6631,Z2110,Z2110⟩,⟨(R u122 Z3221 122),Z7266,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4781 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,Z5955,Z1388,Z1388⟩,⟨Z2343,Z6829,Z2343,Z2343⟩,⟨Z3395,(R Z7546 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4953 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6126,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6992,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3684,Z7714,Z3684,Z3684⟩⟩,⟨⟨Z941,(R Z5068 u78 78),Z941,Z941⟩,⟨(R Z1922 u102 102),(R Z6394 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2956 113),Z7122,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4658,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1189,Z5656,Z1189,Z1189⟩,⟨(R u44 Z2140 44),Z6721,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3250 127),Z7322,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z383,(R Z4846 u120 120),Z383,Z383⟩,⟨(R Z1419 u12 12),Z6007,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2364,Z6888,Z2364,Z2364⟩,⟨Z3493,Z7591,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4988 u12 12) u76 76) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1645,Z6172,Z1645,Z1645⟩,⟨(R u113 Z2636 113),Z7025,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3759,Z7780,Z3759,Z3759⟩⟩,⟨⟨Z973,(R (R Z5145 u78 78) u120 120),Z973,Z973⟩,⟨(R u38 Z1939 38),Z6454,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z3049 127),Z7156,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4108 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4180 u78 78) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1046 u22 22),Z5210,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2024,Z6534,Z2024,Z2024⟩,⟨(R u63 Z3128 63),Z7216,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4736 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,Z5745,Z1287,Z1287⟩,⟨(R u44 Z2191 44),Z6760,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3272 63),(R Z7489 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4898 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,Z6062,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6930,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3585,Z7645,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5032 u12 12) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R Z6240 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2765 38),(R Z7082 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R Z4458 u120 120),Z35,Z35⟩,⟨(R u86 Z1112 86),Z5299,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u100 Z2061 100),Z6586,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z3203 u58 58),Z7240,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4764 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1363,(R Z5847 u120 120),Z1363,Z1363⟩,⟨Z2317,Z6806,Z2317,Z2317⟩,⟨Z3325,(R Z7518 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4922 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1506 26),Z6102,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2511 49),Z6973,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3637,Z7683,Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5049 u12 12) u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1857 100),(R Z6354 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2881 u52 52),Z7107,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4542 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z5463,Z1154,Z1154⟩,⟨Z2116,Z6648,Z2116,Z2116⟩,⟨(R u63 Z3232 63),Z7274,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4801,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,Z5964,Z1393,Z1393⟩,⟨Z2348,Z6837,Z2348,Z2348⟩,⟨Z3417,(R Z7555 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4959 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6132,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6997,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3699,Z7734,Z3699,Z3699⟩⟩,⟨⟨Z951,(R Z5091 u78 78),Z951,Z951⟩,⟨(R u38 Z1927 38),Z6408,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u122 Z2997 122),Z7129,(R u122 Z2997 122),(R u122 Z2997 122)⟩,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4682 u120 120),Z139,Z139⟩,⟨Z1199,Z5689,Z1199,Z1199⟩,⟨(R u44 Z2147 44),Z6729,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3254 127),Z7351,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4856 u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1438,Z6022,Z1438,Z1438⟩,⟨(R u38 Z2368 38),Z6892,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3500,Z7603,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4996 u12 12) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1656 u88 88),Z6184,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z7040,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3763,Z7813,Z3763,Z3763⟩⟩,⟨⟨Z981,(R Z5167 u78 78),Z981,Z981⟩,⟨(R u38 Z1943 38),Z6464,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3057 127),Z7176,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4112 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4202,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1053 86),(R Z5219 u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2029,Z6540,Z2029,Z2029⟩,⟨(R u127 Z3153 127),Z7221,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4743 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1293 26),(R Z5750 u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2236 u108 108),Z6767,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3293 127),(R Z7499 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z459,(R (R (R Z4906 u12 12) u76 76) u78 78),Z459,Z459⟩,⟨Z1490,Z6070,Z1490,Z1490⟩,⟨(R u44 Z2465 44),(R Z6948 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3595,Z7652,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5036 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1796 100),Z6255,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2806,(R Z7087 u88 88),Z2806,Z2806⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4484,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1122 86),Z5431,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6604,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3211,Z7248,Z3211,Z3211⟩⟩,⟨⟨Z300,Z4771,Z300,Z300⟩,⟨Z1370,(R Z5857 u120 120),Z1370,Z1370⟩,⟨Z2328,Z6818,Z2328,Z2328⟩,⟨Z3353,(R Z7525 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4929 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1513 26),Z6110,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2522 49),Z6978,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3644,Z7691,Z3644,Z3644⟩⟩,⟨⟨Z864,(R (R Z5053 u12 12) u76 76),Z864,Z864⟩,⟨Z1871,(R Z6363 u88 88),Z1871,Z1871⟩,⟨(R Z2885 u52 52),Z7111,(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4552,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1171,(R Z5506 u120 120),Z1171,Z1171⟩,⟨Z2128,Z6693,Z2128,Z2128⟩,⟨(R u63 Z3238 63),(R Z7293 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z365,Z4809,Z365,Z365⟩,⟨(R u26 Z1398 26),Z5982,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u38 Z2353 38),Z6846,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3455,Z7571,Z3455,Z3455⟩⟩,⟨⟨Z690,(R (R (R Z4963 u12 12) u76 76) u120 120),Z690,Z690⟩,⟨Z1606,Z6143,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7007,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3726,Z7744,Z3726,Z3726⟩⟩,⟨⟨Z964,(R Z5127 u78 78),Z964,Z964⟩,⟨(R u38 Z1931 38),Z6416,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),Z7135,(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩,(R (R Z4080 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4700 u120 120),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1205 u22 22),Z5704,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2167,Z6735,Z2167,Z2167⟩,⟨(R u127 Z3258 127),Z7370,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4877,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6032,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2386,Z6899,Z2386,Z2386⟩,⟨Z3519,Z7616,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5001 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z7044,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3827⟩,⟨⟨Z998,(R Z5173 u78 78),Z998,Z998⟩,⟨Z1989,Z6479,Z1989,Z1989⟩,⟨Z3068,Z7190,Z3068,Z3068⟩,(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4250,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,Z5261,Z1063,Z1063⟩,⟨(R u38 Z2034 38),Z6555,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3164 127),Z7228,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4747 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1300 26),(R Z5820 u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2241,Z6777,Z2241,Z2241⟩,⟨(R u127 Z3300 127),(R Z7504 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z4913 u12 12) u76 76) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1495,Z6076,Z1495,Z1495⟩,⟨Z2496,(R Z6955 u88 88),Z2496,Z2496⟩,⟨Z3615,Z7661,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5041 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),(R Z6296 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2846 127),Z7095,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4500,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5441,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2105,Z6616,Z2105,Z2105⟩,⟨(R u122 Z3216 122),Z7253,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u79 Z328 79),Z4777,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1377,Z5864,Z1377,Z1377⟩,⟨Z2338,Z6822,Z2338,Z2338⟩,⟨Z3375,(R Z7537 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4933 u12 12) u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1530,Z6118,Z1530,Z1530⟩,⟨(R u113 Z2533 113),Z6984,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3651,Z7705,Z3651,Z3651⟩⟩,⟨⟨Z917,(R Z5058 u78 78),Z917,Z917⟩,⟨Z1917,(R Z6376 u88 88),Z1917,Z1917⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7118,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4638 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1180 u88 88),Z5607,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,Z6715,Z2135,Z2135⟩,⟨(R u63 Z3244 63),(R Z7311 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z372,Z4827,Z372,Z372⟩,⟨(R u26 Z1405 26),Z5998,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u38 Z2359 38),Z6865,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3465,Z7586,Z3465,Z3465⟩⟩,⟨⟨Z695,(R (R Z4983 u12 12) u76 76),Z695,Z695⟩,⟨Z1629,Z6155,Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z7014,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3738,Z7757,Z3738,Z3738⟩⟩,⟨⟨Z969,(R Z5136 u78 78),Z969,Z969⟩,⟨(R u38 Z1935 38),Z6435,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z3024 63),Z7146,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4712 u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1273,Z5733,Z1273,Z1273⟩,⟨Z2171,Z6741,Z2171,Z2171⟩,⟨(R u127 Z3263 127),(R Z7404 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4883,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z6039,Z1452,Z1452⟩,⟨(R (R Z2399 u78 78) u102 102),Z6908,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3542,Z7634,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5007 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6199,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z7051,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3832⟩,⟨⟨(R u116 Z1006 116),(R Z5178 u78 78),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2004,Z6495,Z2004,Z2004⟩,⟨(R u122 Z3101 122),(R Z7205 u88 88),(R u122 Z3101 122),(R u122 Z3101 122)⟩,(R Z4148 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4174 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1017 u88 88),(R Z5189 u78 78),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2016,Z6518,Z2016,Z2016⟩,⟨(R u116 Z3115 116),(R Z7211 u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4724 u120 120),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1283 u90 90),Z5738,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u122 Z2182 122),Z6753,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3269 63),Z7427,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4891 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,Z6054,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6915,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3575,Z7641,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5029 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6218,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2745 113),Z7070,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4426,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1109 86),(R Z5289 u120 120),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u38 Z2045 38),Z6572,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3199 u58 58),Z7234,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4756 u78 78),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1343,Z5839,Z1343,Z1343⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R Z6799 u88 88),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3320,(R Z7512 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R (R Z4918 u12 12) u76 76) u78 78) u120 120),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1501 26),Z6094,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2505 u108 108),Z6969,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3620,Z7671,Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5046 u12 12) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6327,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2855 u120 120),Z7101,(R Z2855 u120 120),(R Z2855 u120 120)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1132,Z5460,Z1132,Z1132⟩,⟨Z2112,Z6639,Z2112,Z2112⟩,⟨(R u122 Z3222 122),Z7268,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4782,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,Z5959,Z1389,Z1389⟩,⟨Z2344,Z6830,Z2344,Z2344⟩,⟨Z3397,(R Z7548 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4954 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6128,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6993,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3686,Z7716,Z3686,Z3686⟩⟩,⟨⟨Z948,(R (R Z5070 u78 78) u120 120),Z948,Z948⟩,⟨Z1923,Z6402,Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z7124,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,Z5659,Z1190,Z1190⟩,⟨Z2141,Z6723,Z2141,Z2141⟩,⟨(R u127 Z3251 127),Z7332,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z390,Z4852,Z390,Z390⟩,⟨Z1425,Z6014,Z1425,Z1425⟩,⟨(R u38 Z2365 38),Z6889,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3495,Z7593,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4989 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),Z6174,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z7032,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3760,Z7799,Z3760,Z3760⟩⟩,⟨⟨Z975,(R Z5147 u78 78),Z975,Z975⟩,⟨(R u38 Z1940 38),Z6456,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z3050 127),Z7161,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4109 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4186 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),Z5211,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2025,Z6535,Z2025,Z2025⟩,⟨(R u63 Z3140 63),Z7217,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4738 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1289 26),Z5746,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 Z2193 44),Z6762,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3273 63),(R Z7490 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4900,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,Z6063,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6939,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3589,Z7646,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5033 u12 12) u76 76) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),Z6242,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2767 38),(R Z7083 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4470,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1119 86),(R Z5307 u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u100 Z2063 100),Z6588,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u122 Z3208 122),Z7241,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4765 u78 78) u120 120),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1364,Z5853,Z1364,Z1364⟩,⟨Z2318,Z6808,Z2318,Z2318⟩,⟨Z3327,(R Z7520 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4924 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1507 26),Z6104,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2513 49),Z6974,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3639,Z7688,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5050 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6358 u88 88),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2882 u52 52),Z7108,(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4544 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,(R Z5491 u120 120),Z1155,Z1155⟩,⟨Z2119,Z6658,Z2119,Z2119⟩,⟨(R u63 Z3234 63),Z7276,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z349,Z4802,Z349,Z349⟩,⟨Z1394,(R Z5976 u88 88),Z1394,Z1394⟩,⟨(R u38 Z2350 38),Z6840,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3420,(R Z7562 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4960 u12 12) u76 76),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6999,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3703,Z7739,Z3703,Z3703⟩⟩,⟨⟨Z952,(R Z5098 u78 78),Z952,Z952⟩,⟨(R u38 Z1928 38),Z6410,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u122 Z3003 122),Z7130,(R u122 Z3003 122),(R u122 Z3003 122)⟩,(R (R Z4072 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4692,Z141,Z141⟩,⟨Z1200,(R Z5690 u120 120),Z1200,Z1200⟩,⟨(R u44 Z2149 44),Z6731,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3255 127),Z7355,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z401,Z4857,Z401,Z401⟩,⟨(R (R Z1441 u76 76) u90 90),Z6023,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2375,Z6893,Z2375,Z2375⟩,⟨Z3501,Z7610,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4998 u12 12) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1657 u88 88),Z6186,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u120 120),Z7041,(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R u116 (R Z2695 u114 114) 116) u120 120)⟩,⟨Z3764,Z7819,Z3764,Z3764⟩⟩,⟨⟨Z982,(R Z5168 u78 78),Z982,Z982⟩,⟨(R u38 Z1944 38),Z6466,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3061 127),Z7181,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4114 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4206,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),Z5243,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2030,Z6543,Z2030,Z2030⟩,⟨(R u127 Z3154 127),Z7223,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4744 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1294 26),(R Z5751 u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2237 u108 108),Z6768,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3294 127),(R Z7501 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u26 Z465 26),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1491,Z6071,Z1491,Z1491⟩,⟨Z2478,(R Z6949 u88 88),Z2478,Z2478⟩,⟨Z3596,Z7653,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5038 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1797 100),Z6263,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2814 63),(R Z7088 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4492,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5432,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2083,Z6607,Z2083,Z2083⟩,⟨Z3213,Z7249,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z308 15),Z4772,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,Z5858,Z1371,Z1371⟩,⟨Z2329,Z6819,Z2329,Z2329⟩,⟨Z3355,(R Z7527 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4930 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1516,Z6112,Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6980,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3645,Z7693,Z3645,Z3645⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5054 u12 12) u76 76) u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1873 38),(R Z6370 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2912,Z7112,Z2912,Z2912⟩,Z4030⟩⟩,⟨⟨⟨Z87,Z4630,Z87,Z87⟩,⟨(R Z1176 u88 88),(R Z5507 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2130,Z6694,Z2130,Z2130⟩,⟨(R u63 Z3239 63),(R Z7308 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z366,(R Z4810 u120 120),Z366,Z366⟩,⟨Z1399,Z5988,Z1399,Z1399⟩,⟨(R u38 Z2356 38),Z6856,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3456,Z7576,Z3456,Z3456⟩⟩,⟨⟨Z691,(R (R Z4964 u12 12) u76 76),Z691,Z691⟩,⟨Z1617,Z6147,Z1617,Z1617⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7009,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3729,Z7746,Z3729,Z3729⟩⟩,⟨⟨Z965,(R Z5131 u78 78),Z965,Z965⟩,⟨(R u38 Z1932 38),Z6423,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u122 (R (R Z3016 u90 90) u114 114) 122),Z7137,(R u122 (R (R Z3016 u90 90) u114 114) 122),(R u122 (R (R Z3016 u90 90) u114 114) 122)⟩,(R (R Z4090 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4704,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1235,Z5725,Z1235,Z1235⟩,⟨(R u122 Z2168 122),Z6736,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3259 127),Z7375,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4879,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1445 u76 76),Z6034,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6903 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3521,Z7621,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5004 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6194,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z7046,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3829⟩,⟨⟨Z999,(R Z5174 u78 78),Z999,Z999⟩,⟨Z1998,Z6486,Z1998,Z1998⟩,⟨Z3071,(R Z7202 u88 88),Z3071,Z3071⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4326,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,Z5264,Z1064,Z1064⟩,⟨Z2038,Z6556,Z2038,Z2038⟩,⟨(R u127 Z3165 127),Z7229,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1302 26),Z5823,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 Z2243 44),(R Z6794 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3316 u120 120),(R Z7505 u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4914 u12 12) u76 76) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1496,Z6079,Z1496,Z1496⟩,⟨(R Z2501 u108 108),(R Z6957 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3616,Z7663,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5042 u12 12) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,Z6298,Z1808,Z1808⟩,⟨(R u127 Z2847 127),Z7097,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4502 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1127 86),Z5443,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2107,Z6622,Z2107,Z2107⟩,⟨Z3217,Z7255,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z331 79),Z4778,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,Z5915,Z1381,Z1381⟩,⟨Z2339,Z6823,Z2339,Z2339⟩,⟨Z3376,(R Z7539 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4934 u12 12) u76 76) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),Z6120,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2534 113),Z6985,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3665,Z7706,Z3665,Z3665⟩⟩,⟨⟨Z922,(R Z5061 u78 78),Z922,Z922⟩,⟨(R Z1918 u102 102),(R Z6380 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7119,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,Z5636,Z1181,Z1181⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,⟨(R u63 Z3247 63),(R Z7313 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z375,(R Z4835 u120 120),Z375,Z375⟩,⟨(R u26 Z1407 26),Z5999,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2361,Z6867,Z2361,Z2361⟩,⟨Z3467,Z7588,Z3467,Z3467⟩⟩,⟨⟨Z696,(R (R Z4984 u12 12) u76 76),Z696,Z696⟩,⟨Z1630,Z6162,Z1630,Z1630⟩,⟨(R u113 Z2633 113),Z7016,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3739,Z7764,Z3739,Z3739⟩⟩,⟨⟨Z970,(R Z5137 u78 78),Z970,Z970⟩,⟨(R u38 Z1936 38),Z6442,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z3025 63),Z7148,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4714,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1274,Z5734,Z1274,Z1274⟩,⟨(R u122 Z2172 122),Z6746,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3265 63),(R Z7409 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4885,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,(R Z6046 u88 88),Z1464,Z1464⟩,⟨(R (R Z2400 u78 78) u102 102),Z6909,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3547,Z7635,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5008 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6200,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7054 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3854⟩,⟨⟨Z1010,(R Z5179 u78 78),Z1010,Z1010⟩,⟨Z2006,Z6496,Z2006,Z2006⟩,⟨(R u116 Z3106 116),(R Z7206 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4158 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4176 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5191 u78 78) u120 120),Z1023,Z1023⟩,⟨Z2019,Z6519,Z2019,Z2019⟩,⟨Z3124,(R Z7213 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z4733 u12 12) u76 76) u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1285 u90 90),Z5739,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2184 u108 108),Z6754,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3270 63),Z7440,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4893,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,Z6058,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6922,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3578,Z7643,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5030 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z6220,Z1765,Z1765⟩,⟨Z2750,Z7071,Z2750,Z2750⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4438,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1110 86),(R Z5295 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u38 Z2046 38),Z6575,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3200 u58 58),Z7236,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4757 u78 78),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1355,(R Z5840 u120 120),Z1355,Z1355⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z6802 u88 88),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨Z3323,(R Z7514 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z512,(R (R (R Z4919 u12 12) u76 76) u78 78),Z512,Z512⟩,⟨Z1503,Z6095,Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6971,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3632,Z7674,Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5047 u12 12) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6350 u88 88),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2875,Z7103,Z2875,Z2875⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4538,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1141,(R Z5461 u120 120),Z1141,Z1141⟩,⟨Z2113,Z6640,Z2113,Z2113⟩,⟨Z3223,Z7270,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z343 79),Z4783,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,Z5960,Z1390,Z1390⟩,⟨Z2345,Z6832,Z2345,Z2345⟩,⟨Z3399,(R Z7550 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4955 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6130,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6994,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3688,Z7728,Z3688,Z3688⟩⟩,⟨⟨Z949,(R Z5072 u78 78),Z949,Z949⟩,⟨(R u38 Z1925 38),Z6404,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u122 Z2992 122),Z7126,(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4678,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1191,(R Z5660 u120 120),Z1191,Z1191⟩,⟨Z2143,Z6724,Z2143,Z2143⟩,⟨(R u127 Z3252 127),Z7336,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z392,Z4853,Z392,Z392⟩,⟨Z1427,Z6015,Z1427,Z1427⟩,⟨(R u38 Z2366 38),Z6890,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3496,Z7595,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4991 u12 12) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),(R Z6178 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 Z2682 116),Z7037,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3761,Z7801,Z3761,Z3761⟩⟩,⟨⟨Z976,(R Z5165 u78 78),Z976,Z976⟩,⟨(R u38 Z1941 38),Z6458,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3051 127),Z7168,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4110 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4188 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1051 86),Z5215,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2027,Z6538,Z2027,Z2027⟩,⟨(R u127 Z3151 127),Z7218,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4739 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1290 26),(R Z5747 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2229,(R Z6765 u88 88),Z2229,Z2229⟩,⟨(R u63 Z3274 63),(R Z7491 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4901 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,Z6064,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6946 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3591,Z7648,Z3591,Z3591⟩⟩,⟨⟨Z758,(R (R Z5034 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1789 u36 36),Z6246,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2788 86),(R Z7084 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4472,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1120 86),Z5308,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2065,Z6595,Z2065,Z2065⟩,⟨(R u122 Z3209 122),Z7244,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4767 u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1367,(R Z5854 u120 120),Z1367,Z1367⟩,⟨Z2319,Z6811,Z2319,Z2319⟩,⟨Z3351,(R Z7523 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4925 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z6106,Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z6975,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3641,Z7689,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5051 u12 12) u76 76) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z6360 u88 88),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2883,Z7109,Z2883,Z2883⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R Z5496 u120 120),Z1167,Z1167⟩,⟨Z2122,Z6659,Z2122,Z2122⟩,⟨(R u63 Z3235 63),Z7279,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z353,Z4806,Z353,Z353⟩,⟨(R u26 Z1395 26),Z5978,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2351,Z6841,Z2351,Z2351⟩,⟨Z3451,Z7567,Z3451,Z3451⟩⟩,⟨⟨Z688,(R (R Z4961 u12 12) u76 76),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z7001,Z2594,Z2594⟩,⟨Z3706,Z7741,Z3706,Z3706⟩⟩,⟨⟨Z960,(R (R Z5099 u78 78) u120 120),Z960,Z960⟩,⟨(R u38 Z1929 38),Z6411,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u122 (R Z3012 u114 114) 122),Z7131,(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩,(R (R Z4076 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4694,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1201,Z5692,Z1201,Z1201⟩,⟨(R u44 Z2151 44),Z6732,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3256 127),Z7360,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4858,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1442 u90 90),Z6030,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2377,Z6894,Z2377,Z2377⟩,⟨Z3505,Z7612,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4999 u12 12) u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6188,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z7042,Z2700,Z2700⟩,⟨Z3823,Z7821,Z3823,Z3823⟩⟩,⟨⟨Z984,(R (R Z5169 u78 78) u120 120),Z984,Z984⟩,⟨Z1977,Z6467,Z1977,Z1977⟩,⟨(R u127 Z3062 127),Z7186,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4116 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4210,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1058 86),Z5253,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z2032 38),Z6544,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3162 127),Z7225,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4745 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1296 26),Z5752,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2238 u108 108),Z6769,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3296 127),(R Z7502 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1492,Z6072,Z1492,Z1492⟩,⟨Z2494,(R Z6951 u88 88),Z2494,Z2494⟩,⟨Z3613,Z7658,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5039 u12 12) u76 76) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),Z6279,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2815 63),(R Z7091 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u86 Z1124 86) u88 88),Z5436,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2084,Z6614,Z2084,Z2084⟩,⟨(R u122 Z3214 122),Z7250,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4773,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,Z5859,Z1375,Z1375⟩,⟨Z2330,Z6820,Z2330,Z2330⟩,⟨Z3357,(R Z7529 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z618,(R (R Z4931 u12 12) u76 76),Z618,Z618⟩,⟨(R u26 Z1519 26),(R Z6114 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2531 113),Z6982,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3647,Z7695,Z3647,Z3647⟩⟩,⟨⟨(R u86 Z902 86),(R (R (R Z5055 u12 12) u76 76) u120 120),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1897,(R Z6374 u88 88),Z1897,Z1897⟩,⟨(R u49 Z2932 49),Z7114,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4034⟩⟩,⟨⟨⟨Z88,Z4634,Z88,Z88⟩,⟨(R Z1177 u88 88),Z5601,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2133,Z6695,Z2133,Z2133⟩,⟨(R u63 Z3241 63),(R Z7309 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z369,Z4811,Z369,Z369⟩,⟨Z1401,Z5990,Z1401,Z1401⟩,⟨(R u38 Z2357 38),Z6861,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3458,Z7578,Z3458,Z3458⟩⟩,⟨⟨Z693,(R (R Z4965 u12 12) u76 76),Z693,Z693⟩,⟨Z1627,Z6148,Z1627,Z1627⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7010,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3733,Z7750,Z3733,Z3733⟩⟩,⟨⟨Z966,(R Z5134 u78 78),Z966,Z966⟩,⟨(R u38 Z1933 38),Z6428,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u122 (R (R Z3017 u90 90) u114 114) 122),Z7143,(R u122 (R (R Z3017 u90 90) u114 114) 122),(R u122 (R (R Z3017 u90 90) u114 114) 122)⟩,(R (R Z4092 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4708,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u26 Z1236 26),Z5728,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2169,Z6737,Z2169,Z2169⟩,⟨(R u127 Z3260 127),Z7381,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z406,(R Z4880 u120 120),Z406,Z406⟩,⟨(R (R Z1446 u76 76) u90 90),Z6035,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2397 u78 78),Z6905,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3524,Z7628,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5005 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6195,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z7047,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3830⟩,⟨⟨(R u116 Z1000 116),(R (R Z5175 u78 78) u120 120),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2001,Z6488,Z2001,Z2001⟩,⟨(R (R Z3093 u52 52) u58 58),(R Z7203 u88 88),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4362,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,(R Z5265 u120 120),Z1075,Z1075⟩,⟨Z2039,Z6562,Z2039,Z2039⟩,⟨(R u127 Z3166 127),Z7230,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4749 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1305 26),Z5824,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u44 Z2245 44),(R Z6795 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3317,(R Z7506 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z4915 u12 12) u76 76) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1497,Z6086,Z1497,Z1497⟩,⟨(R Z2502 u108 108),Z6959,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5043 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,Z6302,Z1817,Z1817⟩,⟨(R u127 Z2849 127),Z7098,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4522,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u86 Z1128 86) u88 88),(R Z5451 u120 120),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2108,Z6623,Z2108,Z2108⟩,⟨Z3219,Z7257,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z334 79),Z4779,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1382,Z5947,Z1382,Z1382⟩,⟨Z2341,Z6825,Z2341,Z2341⟩,⟨Z3392,(R Z7542 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4935 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1541 86),Z6122,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2535 113),Z6986,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3680,Z7708,Z3680,Z3680⟩⟩,⟨⟨Z938,(R Z5062 u78 78),Z938,Z938⟩,⟨(R Z1919 u102 102),(R Z6386 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7120,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4646,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1187,Z5639,Z1187,Z1187⟩,⟨(R u44 Z2137 44),Z6719,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3248 127),(R Z7318 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z377,Z4838,Z377,Z377⟩,⟨(R u26 Z1409 26),Z6000,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u38 Z2362 38),Z6879,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3488,Z7589,Z3488,Z3488⟩⟩,⟨⟨Z697,(R (R Z4985 u12 12) u76 76),Z697,Z697⟩,⟨Z1631,Z6163,Z1631,Z1631⟩,⟨(R u113 Z2634 113),Z7018,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3756,Z7774,Z3756,Z3756⟩⟩,⟨⟨Z971,(R Z5141 u78 78),Z971,Z971⟩,⟨(R u38 Z1937 38),Z6450,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z3037 63),Z7150,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4104 u12 12) u76 76)⟩⟩,⟨⟨⟨Z179,Z4716,Z179,Z179⟩,⟨Z1277,(R Z5735 u120 120),Z1277,Z1277⟩,⟨(R u122 Z2179 122),Z6748,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3266 63),Z7412,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4886 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,(R Z6048 u88 88),Z1465,Z1465⟩,⟨Z2401,Z6910,Z2401,Z2401⟩,⟨Z3563,Z7636,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5009 u12 12) u76 76) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z6204,Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z7056,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3858⟩,⟨⟨(R u116 Z1011 116),(R Z5183 u78 78),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2007,Z6500,Z2007,Z2007⟩,⟨(R u122 (R u116 Z3108 116) 122),(R Z7207 u88 88),(R u122 (R u116 Z3108 116) 122),(R u122 (R u116 Z3108 116) 122)⟩,(R Z4160 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4178 u78 78) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1045 u22 22),Z5209,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2022,Z6526,Z2022,Z2022⟩,⟨(R u63 Z3127 63),Z7215,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4734 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1286 u90 90),(R Z5740 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨(R u63 Z3271 63),Z7446,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4894,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z6061,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6925,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3579,Z7644,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5031 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),Z6228,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z7080,Z2753,Z2753⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4454,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1111 86),Z5298,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2050,Z6579,Z2050,Z2050⟩,⟨Z3201,Z7238,Z3201,Z3201⟩⟩,⟨⟨(R u38 Z262 38),(R Z4761 u78 78),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1356,Z5843,Z1356,Z1356⟩,⟨Z2295,(R Z6804 u88 88),Z2295,Z2295⟩,⟨Z3324,(R Z7515 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z6096,Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6972,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3633,Z7676,Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5048 u12 12) u76 76) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z6352 u88 88),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2880 u52 52),Z7105,(R Z2880 u52 52),(R Z2880 u52 52)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4540,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1153,Z5462,Z1153,Z1153⟩,⟨Z2115,Z6647,Z2115,Z2115⟩,⟨Z3227,Z7272,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z344 79),Z4800,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨Z2347,Z6835,Z2347,Z2347⟩,⟨Z3412,(R Z7553 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4958 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6131,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6995,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3697,Z7733,Z3697,Z3697⟩⟩,⟨⟨Z950,(R Z5090 u78 78),Z950,Z950⟩,⟨(R u38 Z1926 38),Z6406,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u122 Z2994 122),Z7128,(R u122 Z2994 122),(R u122 Z2994 122)⟩,(R (R Z4064 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,Z5662,Z1192,Z1192⟩,⟨Z2145,Z6727,Z2145,Z2145⟩,⟨(R u127 Z3253 127),Z7341,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z394,Z4855,Z394,Z394⟩,⟨Z1429,Z6016,Z1429,Z1429⟩,⟨Z2367,Z6891,Z2367,Z2367⟩,⟨Z3498,Z7598,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4995 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1655,Z6182,Z1655,Z1655⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z7039 u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3762,Z7806,Z3762,Z3762⟩⟩,⟨⟨Z978,(R Z5166 u78 78),Z978,Z978⟩,⟨(R u38 Z1942 38),Z6463,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3056 127),(R Z7174 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4111 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4194,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1052 86),Z5218,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2028,Z6539,Z2028,Z2028⟩,⟨(R u127 Z3152 127),Z7220,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4740 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1291 26),Z5749,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2230,Z6766,Z2230,Z2230⟩,⟨(R u127 Z3291 127),(R Z7494 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z455,(R (R (R Z4904 u12 12) u76 76) u78 78),Z455,Z455⟩,⟨Z1483,Z6067,Z1483,Z1483⟩,⟨Z2454,(R Z6947 u88 88),Z2454,Z2454⟩,⟨Z3593,Z7650,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5035 u12 12) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z6252,Z1791,Z1791⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),(R Z7085 u88 88),(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4482,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1121 86),Z5309,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u100 Z2074 100),Z6603,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u122 Z3210 122),Z7246,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4769,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1369,Z5856,Z1369,Z1369⟩,⟨Z2326,Z6816,Z2326,Z2326⟩,⟨Z3352,(R Z7524 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4926 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),Z6108,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2515 49),Z6976,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3642,Z7690,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5052 u12 12) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z6362 u88 88),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2884 u52 52),Z7110,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4550,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1168,(R Z5503 u120 120),Z1168,Z1168⟩,⟨Z2125,Z6667,Z2125,Z2125⟩,⟨(R u63 Z3237 63),Z7288,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z359,Z4807,Z359,Z359⟩,⟨(R u26 Z1396 26),Z5980,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2352,Z6844,Z2352,Z2352⟩,⟨Z3452,Z7568,Z3452,Z3452⟩⟩,⟨⟨Z689,(R (R Z4962 u12 12) u76 76),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6139,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z7002,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3725,Z7742,Z3725,Z3725⟩⟩,⟨⟨Z961,(R Z5101 u78 78),Z961,Z961⟩,⟨(R u38 Z1930 38),Z6412,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u122 (R (R Z3013 u90 90) u114 114) 122),Z7133,(R u122 (R (R Z3013 u90 90) u114 114) 122),(R u122 (R (R Z3013 u90 90) u114 114) 122)⟩,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4696,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1202,Z5694,Z1202,Z1202⟩,⟨Z2154,(R Z6734 u88 88),Z2154,Z2154⟩,⟨(R u127 Z3257 127),Z7363,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4876,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6031,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2380,Z6895,Z2380,Z2380⟩,⟨Z3517,Z7614,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5000 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6190,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z7043,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3826,Z7828,Z3826,Z3826⟩⟩,⟨⟨Z987,(R Z5171 u78 78),Z987,Z987⟩,⟨Z1978,Z6472,Z1978,Z1978⟩,⟨(R u127 Z3063 127),(R Z7188 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4120 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4242 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1059 86),Z5254,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u38 Z2033 38),Z6547,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3163 127),Z7227,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4746 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1299 26),Z5819,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2240 u108 108),Z6771,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3297 127),(R Z7503 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4910 u12 12) u76 76) u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1494,Z6075,Z1494,Z1494⟩,⟨Z2495,(R Z6952 u88 88),Z2495,Z2495⟩,⟨Z3614,Z7660,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5040 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),Z6280,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),(R Z7093 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5440 u120 120),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2104,Z6615,Z2104,Z2104⟩,⟨(R u122 Z3215 122),Z7251,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4776,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,(R Z5861 u120 120),Z1376,Z1376⟩,⟨Z2331,Z6821,Z2331,Z2331⟩,⟨Z3359,(R Z7532 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4932 u12 12) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1528 86),(R Z6116 u88 88),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2532 113),Z6983,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3649,Z7697,Z3649,Z3649⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5056 u12 12) u76 76),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1911,(R Z6375 u88 88),Z1911,Z1911⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7116,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4636,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1179 u88 88),(R Z5605 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2134,Z6696,Z2134,Z2134⟩,⟨(R u63 Z3242 63),(R Z7310 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z370,Z4812,Z370,Z370⟩,⟨Z1403,Z5991,Z1403,Z1403⟩,⟨Z2358,Z6863,Z2358,Z2358⟩,⟨Z3462,Z7581,Z3462,Z3462⟩⟩,⟨⟨Z694,(R (R Z4980 u12 12) u76 76),Z694,Z694⟩,⟨Z1628,Z6154,Z1628,Z1628⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7012,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3735,Z7752,Z3735,Z3735⟩⟩,⟨⟨Z967,(R (R Z5135 u78 78) u120 120),Z967,Z967⟩,⟨(R u38 Z1934 38),Z6434,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3018,Z7145,Z3018,Z3018⟩,(R (R Z4096 u12 12) u76 76)⟩⟩,⟨⟨⟨Z173,(R Z4710 u120 120),Z173,Z173⟩,⟨(R u26 Z1238 26),(R Z5729 u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u122 Z2170 122),Z6738,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3261 127),(R Z7400 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z6036,Z1447,Z1447⟩,⟨(R (R Z2398 u78 78) u102 102),Z6907,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3536,Z7633,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5006 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6196,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z7049,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3831⟩,⟨⟨(R u116 Z1005 116),(R Z5177 u78 78),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2002,Z6494,Z2002,Z2002⟩,⟨(R u122 (R u116 Z3099 116) 122),(R Z7204 u88 88),(R u122 (R u116 Z3099 116) 122),(R u122 (R u116 Z3099 116) 122)⟩,(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4364,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1107 86),Z5267,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2040,Z6563,Z2040,Z2040⟩,⟨Z3177,Z7231,Z3177,Z3177⟩⟩,⟨⟨Z247,(R (R Z4750 u12 12) u76 76),Z247,Z247⟩,⟨(R (R u26 Z1310 26) u58 58),Z5828,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R u44 Z2248 44),(R Z6796 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3318,(R Z7508 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4916 u12 12) u76 76) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1499,Z6087,Z1499,Z1499⟩,⟨(R Z2503 u108 108),Z6961,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3618,Z7667,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5044 u12 12) u76 76) u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1845 100),Z6310,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2850 127),Z7099,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z5457,Z1129,Z1129⟩,⟨Z2109,Z6624,Z2109,Z2109⟩,⟨(R u122 Z3220 122),Z7265,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z335 79),Z4780,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1383,Z5954,Z1383,Z1383⟩,⟨Z2342,Z6827,Z2342,Z2342⟩,⟨Z3393,(R Z7544 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4936 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1549 u78 78) u90 90),Z6124,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2536 113),Z6990,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3682,Z7710,Z3682,Z3682⟩⟩,⟨⟨Z940,(R Z5065 u78 78),Z940,Z940⟩,⟨(R Z1920 u102 102),(R Z6388 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2953 113),Z7121,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R (R Z4052 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4648,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,Z5652,Z1188,Z1188⟩,⟨(R u44 Z2138 44),Z6720,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3249 127),Z7321,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z380,Z4842,Z380,Z380⟩,⟨Z1412,Z6003,Z1412,Z1412⟩,⟨(R u38 Z2363 38),(R Z6887 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3489,Z7590,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4987 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1644,Z6170,Z1644,Z1644⟩,⟨(R u113 Z2635 113),Z7020,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3758,Z7778,Z3758,Z3758⟩⟩,⟨⟨Z972,(R Z5144 u78 78),Z972,Z972⟩,⟨(R u38 Z1938 38),Z6452,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z3045 127),Z7154,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4106 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4718,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1280,Z5736,Z1280,Z1280⟩,⟨Z2180,(R Z6750 u88 88),Z2180,Z2180⟩,⟨(R u63 Z3267 63),Z7413,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4889,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1468,Z6050,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6911,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3564,Z7637,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5010 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u36 36),Z6207,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),Z7057,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3859⟩,⟨⟨(R u116 Z1012 116),(R Z5186 u78 78),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2013,Z6507,Z2013,Z2013⟩,⟨(R u122 Z3110 122),(R Z7208 u88 88),(R u122 Z3110 122),(R u122 Z3110 122)⟩,(R Z4172 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30332 ok30332)
