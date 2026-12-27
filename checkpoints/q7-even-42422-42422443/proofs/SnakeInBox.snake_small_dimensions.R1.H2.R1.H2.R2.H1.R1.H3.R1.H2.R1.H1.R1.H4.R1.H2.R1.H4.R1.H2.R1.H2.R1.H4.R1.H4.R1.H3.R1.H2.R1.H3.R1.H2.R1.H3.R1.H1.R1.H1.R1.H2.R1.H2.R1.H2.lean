import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s16187 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1008923970718318676) (lf 155655) (lf 155655)) (lf 7852171315) (lf 16443547845) (lf 3293509)) (node (node (lf 3154255887) (lf 1004410480452206634) (lf 3154255887) (lf 3154255887)) (lf 11806492703664705568800) (lf 1990771) (lf 123156241842220)) (node (node (lf 14564139145) (lf 9002893888271801679880) (lf 14564139145) (lf 14564139145)) (lf 15034073292) (lf 141303956054201) (lf 13690830888)) (node (node (lf 1368227) (lf 1098959680724238356) (lf 1368227) (lf 1368227)) (lf 999919527894007962) (lf 3227907) (lf 16643981364))) (node (node (node (lf 1409392645) (lf 122608700391487) (lf 1409392645) (lf 1409392645)) (lf 9076653869361651925142) (lf 9076870068535266164902) (lf 3318163)) (node (node (lf 1224996691971784716) (lf 1004418177973239864) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 11953940561512599404548) (lf 68727597867061) (lf 918813493921480720)) (node (node (lf 14698111123) (lf 909828284765110284) (lf 14698111123) (lf 14698111123)) (lf 8929206034056095482002) (lf 16846119099) (lf 1008926169741606952)) (node (node (lf 2751782921) (lf 7969822200036403380274) (lf 2751782921) (lf 2751782921)) (lf 51132995575837) (lf 3490065) (lf 864793388674187322))) (node (node (node (lf 4765048839) (lf 122606686879756) (lf 4765048839) (lf 4765048839)) (lf 16711622839) (lf 8255266891) (lf 3457393)) (node (node (lf 12013756563) (lf 1099000917913403462) (lf 12013756563) (lf 12013756563)) (lf 8486466157489704943750) (lf 16712130803) (lf 10469900316)) (node (node (lf 87971467575444) (lf 7231871355800711905300) (lf 87971467575444) (lf 87971467575444)) (lf 64327403610133) (lf 1056879) (lf 1116998268757737516)) (node (node (lf 1053944579064422562) (lf 9002920936257845018680) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15101272225) (lf 3309861) (lf 13691125836))) (node (node (node (lf 79174032212100) (lf 1004418175557320724) (lf 79174032212100) (lf 79174032212100)) (lf 16980123835) (lf 16913350860) (lf 3391869)) (node (node (lf 1499287) (lf 828737101985054728) (lf 1499287) (lf 1499287)) (lf 51132458639373) (lf 66527500640313) (lf 5637505064)) (node (node (lf 1564823) (lf 8560117993903508357140) (lf 1564823) (lf 1564823)) (lf 9076798001593970114710) (lf 8658067553) (lf 1135026961187029036)) (node (node (lf 1573038) (lf 9003056050843736145988) (lf 1573038) (lf 1573038)) (lf 1990891) (lf 3359035) (lf 136354475212896)))) (node (node (node (node (lf 1138821) (lf 1135026961187029076) (lf 1138821) (lf 1138821)) (lf 64325255864341) (lf 7047274567) (lf 3260747)) (node (node (lf 9731956875) (lf 1004411580500721714) (lf 9731956875) (lf 9731956875)) (lf 2105537) (lf 16577896691) (lf 12886237248)) (node (node (lf 972878684649324680) (lf 9002983960264349253640) (lf 972878684649324680) (lf 972878684649324680)) (lf 1728595) (lf 9445854497302812229816) (lf 15033172008)) (node (node (lf 1315106069726691332) (lf 9002812839971183280166) (lf 1315106069726691332) (lf 1315106069726691332)) (lf 53332555817037) (lf 3326211) (lf 119852807913524))) (node (node (node (lf 4630683653) (lf 122604673400840) (lf 4630683653) (lf 4630683653)) (lf 35737953558581) (lf 66528037642281) (lf 3473761)) (node (node (lf 1204243) (lf 1099000916973879352) (lf 1204243) (lf 1204243)) (lf 112163408068740) (lf 112434528969722038816768052) (lf 9664593936)) (node (node (lf 8043618171440365453450) (lf 945863679390810124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 48933972369429) (lf 70926889558109) (lf 426028)) (node (node (lf 3825541129) (lf 9002902918560800620594) (lf 3825541129) (lf 3825541129)) (lf 778331) (lf 3293461) (lf 981886980865081402))) (node (node (node (lf 13355786375) (lf 122608834625548) (lf 13355786375) (lf 13355786375)) (lf 11585104751532957909018) (lf 1958123) (lf 3178869)) (node (node (lf 46732801187861) (lf 1044957722653294666) (lf 46732801187861) (lf 46732801187861)) (lf 99740291179273090748661770) (lf 16577880279) (lf 7896125283639350624284)) (node (node (lf 221199) (lf 9002776801278559600660) (lf 221199) (lf 221199)) (lf 64327135043605) (lf 2105591) (lf 917548)) (node (node (lf 164929764409356) (lf 9002983986652628320312) (lf 164929764409356) (lf 164929764409356)) (lf 876647) (lf 3424553) (lf 14362001492))) (node (node (node (lf 11476787339) (lf 1098983322371915796) (lf 11476787339) (lf 11476787339)) (lf 16913006778) (lf 7584211023) (lf 3359103)) (node (node (lf 10134659209) (lf 6789068426640514777096) (lf 10134659209) (lf 10134659209)) (lf 1679557) (lf 136905775554777) (lf 426024)) (node (node (lf 6509830173) (lf 882786896999645204) (lf 6509830173) (lf 6509830173)) (lf 66526963769431) (lf 8657969249) (lf 11677630510)) (node (node (lf 1573008) (lf 9002984000946279481426) (lf 1573008) (lf 1573008)) (lf 8929278100447367282850) (lf 3350935) (lf 138555109113976)))) (node (node (node (node (lf 1204359) (lf 1135043453861691476) (lf 1204359) (lf 1204359)) (lf 93696104730989123407855654) (lf 16577798375) (lf 3162451)) (node (node (lf 13892706443) (lf 1044957721042681906) (lf 13892706443) (lf 13892706443)) (lf 680003) (lf 16577880275) (lf 702640712344371216)) (node (node (lf 3959660571) (lf 882786895388639244) (lf 3959660571) (lf 3959660571)) (lf 50033618214931) (lf 8389615707) (lf 117653516222504)) (node (node (lf 10847144907794660253702) (lf 9002956955159259398182) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 68725718605909) (lf 3293449) (lf 1008926169741606964))) (node (node (node (lf 13221666949) (lf 1004410478170505224) (lf 13221666949) (lf 13221666949)) (lf 66524816023607) (lf 136355080093924) (lf 3162467)) (node (node (lf 5570256915) (lf 1004421477313478724) (lf 5570256915) (lf 5570256915)) (lf 1630279) (lf 1135043461982863588) (lf 85767544438812)) (node (node (lf 51129237020685) (lf 1044946171204288524) (lf 51129237020685) (lf 51129237020685)) (lf 64327135158341) (lf 1711438235534524508) (lf 864791188308672556)) (node (node (lf 10920940896786378440712) (lf 1098976173398655026) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1827035) (lf 3522845) (lf 136352327729216))) (node (node (node (lf 13355901063) (lf 14966030348) (lf 13355901063) (lf 13355901063)) (lf 16845856947) (lf 16040943819) (lf 3342709)) (node (node (lf 10182981059645553156100) (lf 1044957723190165586) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 8634058124478226456770) (lf 16577650871) (lf 981870486714220572)) (node (node (lf 1319055) (lf 7969795161945964691476) (lf 1319055) (lf 1319055)) (lf 103367511432038939215151126) (lf 2056415) (lf 1117004865827602476)) (node (node (lf 11745452175) (lf 8560199085085080240196) (lf 11745452175) (lf 11745452175)) (lf 1892581) (lf 3457325) (lf 16643981396))) (node (node (node (lf 24740957921293) (lf 1004410480183771174) (lf 24740957921293) (lf 24740957921293)) (lf 532543) (lf 16040911023) (lf 3539327)) (node (node (lf 14564139159) (lf 8560036922513145774088) (lf 14564139159) (lf 14564139159)) (lf 13893198023) (lf 136905775325369) (lf 12214255656)) (node (node (lf 1319069) (lf 9002920916466635718676) (lf 1319069) (lf 1319069)) (lf 16711885015) (lf 17249050849) (lf 12885426228)) (node (node (lf 11289920815357093109778) (lf 1098997064119582808) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 7852564549) (lf 3473729) (lf 1117004865827668044)))) (node (node (node (node (lf 872488965) (lf 9298276029010826690656) (lf 872488965) (lf 872488965)) (lf 100617327796375) (lf 16040911015) (lf 3490135)) (node (node (lf 7600842263877932630150) (lf 1099000916571226162) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1728707) (lf 16309182643) (lf 79168327221264)) (node (node (lf 10537361547) (lf 1044926379994693644) (lf 10537361547) (lf 10537361547)) (lf 1089990970954113218) (lf 16980599027) (lf 136347495596072)) (node (node (lf 1035927981531652258) (lf 9002812842170206535722) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 68725987057749) (lf 3293453) (lf 12214730806))) (node (node (node (lf 1543577607) (lf 1004421473286946824) (lf 1543577607) (lf 1543577607)) (lf 66524279119913) (lf 16644907236) (lf 3309929)) (node (node (lf 12013707411) (lf 1004413780866187334) (lf 12013707411) (lf 12013707411)) (lf 1035945575865442498) (lf 138555110105316) (lf 112160655638556)) (node (node (lf 10478164980977407000588) (lf 127550328897548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 64327672078421) (lf 17249050869) (lf 12885426220)) (node (node (lf 10994736874783114616842) (lf 882806688208945208) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 106390194929471084095537184) (lf 3178789) (lf 1135012667535818816))) (node (node (node (lf 9740061023700435124228) (lf 1004400583371014164) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 138001260109979) (lf 16980467917) (lf 3473785)) (node (node (lf 5838659603) (lf 127558314950748) (lf 5838659603) (lf 5838659603)) (lf 1679437) (lf 66528440295481) (lf 8265105201110486532124)) (node (node (lf 1269903) (lf 7453313349478921994260) (lf 1269903) (lf 1269903)) (lf 135804250415255) (lf 2023615) (lf 138546787287084)) (node (node (lf 16040452239) (lf 9002956971651933814852) (lf 16040452239) (lf 16040452239)) (lf 1876131) (lf 3309875) (lf 123159932829786))) (node (node (node (lf 80999653353768227677749252) (lf 1004421475300212774) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1581247) (lf 202317723713640) (lf 1597480)) (node (node (lf 14563844233) (lf 828737104401334280) (lf 14563844233) (lf 14563844233)) (lf 15101190349) (lf 136905641238713) (lf 102260219002920)) (node (node (lf 1581217) (lf 972858889547218964) (lf 1581217) (lf 1581217)) (lf 51133398278171) (lf 17248821441) (lf 688180)) (node (lf 1089973376418857106) (lf 16443580645) (lf 3178821) (lf 981897974504915022))))) (node (node (node (node (node (lf 155659) (lf 1135024762163740756) (lf 155659) (lf 155659)) (lf 64324987412501) (lf 1892455) (lf 3342661)) (node (node (lf 5301739535) (lf 1004418177033715754) (lf 5301739535) (lf 5301739535)) (lf 1441222253865320480) (lf 7852679251) (lf 11678277678)) (node (node (lf 828750302433935496) (lf 945830694713180168) (lf 828750302433935496) (lf 828750302433935496)) (lf 13826097296) (lf 136904835801273) (lf 13825065000)) (node (node (lf 1400995) (lf 9003056024455457079316) (lf 1400995) (lf 1400995)) (lf 1126021967331868826) (lf 3285391) (lf 16912449588))) (node (node (node (lf 106501) (lf 122608834625599) (lf 106501) (lf 106501)) (lf 9076653869361651826838) (lf 1908841) (lf 3375457)) (node (node (lf 1224996691971784712) (lf 1004421476508172344) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 11953940565910645915652) (lf 66528305913909) (lf 79170474770448)) (node (node (lf 12550627467) (lf 101161244229644) (lf 12550627467) (lf 12550627467)) (lf 51133264076883) (lf 9298289549712696230074) (lf 1135043453861691432)) (node (node (lf 7046766631) (lf 9002839868166017318962) (lf 7046766631) (lf 7046766631)) (lf 105181121517887267174711324) (lf 3522833) (lf 12483166266))) (node (node (node (lf 9597689991) (lf 122607492284428) (lf 9597689991) (lf 9597689991)) (lf 16711688377) (lf 8255266859) (lf 3482023)) (node (node (lf 14161240211) (lf 1004418179181199434) (lf 14161240211) (lf 14161240211)) (lf 58829979639883) (lf 16712130791) (lf 136349911810076)) (node (node (lf 270363) (lf 7748380189865518874644) (lf 270363) (lf 270363)) (lf 64327672045637) (lf 1007727) (lf 13690830892)) (node (node (lf 1053937981793255562) (lf 945857082992246840) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 17248821409) (lf 3326245) (lf 136353133035596))) (node (node (node (lf 2885787659) (lf 1004421474092253204) (lf 2885787659) (lf 2885787659)) (lf 16980074653) (lf 138554170441932) (lf 3416479)) (node (node (lf 1761431) (lf 972852292208394248) (lf 1761431) (lf 1761431)) (lf 13758980293) (lf 113643749955258445950812216) (lf 123151745122344)) (node (node (lf 1826967) (lf 9002839851673342902292) (lf 1826967) (lf 1826967)) (lf 1777753) (lf 8658034801) (lf 1117015860944044076)) (node (node (lf 1425552) (lf 1044946171204436042) (lf 1425552) (lf 1425552)) (lf 1925315) (lf 3391803) (lf 138553498501216)))) (node (node (node (node (lf 1204357) (lf 1117015860944044116) (lf 1204357) (lf 1204357)) (lf 7852171285) (lf 7047274535) (lf 3293515)) (node (node (lf 9731956871) (lf 1004413779524010034) (lf 9731956871) (lf 9731956871)) (lf 565315) (lf 16846332147) (lf 1335408)) (node (node (lf 972878685320429704) (lf 1044909887320719368) (lf 972878685320429704) (lf 972878685320429704)) (lf 50033618231379) (lf 9187586568371679461560) (lf 917544)) (node (node (lf 1315106070263562244) (lf 8560118003799113007142) (lf 1315106070263562244) (lf 1315106070263562244)) (lf 68725987057755) (lf 3416479) (lf 123151745450036))) (node (node (node (lf 565253) (lf 1004393985495842824) (lf 565253) (lf 565253)) (lf 31339772813353) (lf 13282160193960349040680) (lf 3490145)) (node (node (lf 3422724115) (lf 1004411581708681284) (lf 3422724115) (lf 3422724115)) (lf 1026932878448541828) (lf 112434676543674628493180980) (lf 918813494458548240)) (node (node (lf 1286173) (lf 107758314094604) (lf 1286173) (lf 1286173)) (lf 51132995625029) (lf 1711438235534573684) (lf 112155286732844)) (node (node (lf 7046897705) (lf 9002920932959310135346) (lf 7046897705) (lf 7046897705)) (lf 778327) (lf 3326229) (lf 112163071557696))) (node (node (node (lf 11208351879) (lf 122609103093772) (lf 11208351879) (lf 11208351879)) (lf 11585104751532957843482) (lf 2056427) (lf 3195253)) (node (node (lf 10182981046450943836164) (lf 1099000918181838922) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 99740291233316286277107722) (lf 16577880247) (lf 8043699236229295472668)) (node (node (lf 86441664369572614215221262) (lf 6789203541226405904404) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 48934106587207) (lf 2105583) (lf 16643981356)) (node (node (lf 1433647) (lf 1044936275599786040) (lf 1433647) (lf 1433647)) (lf 942183) (lf 3457321) (lf 14630469716))) (node (node (node (lf 11476885643) (lf 1099000914557960212) (lf 11476885643) (lf 11476885643)) (lf 138551351525532) (lf 7584210991) (lf 3383707)) (node (node (lf 12416376981) (lf 9002677715489687502856) (lf 12416376981) (lf 12416376981)) (lf 1695823) (lf 136905775554745) (lf 5637570600)) (node (node (lf 4362346513) (lf 8560172037099036901396) (lf 4362346513) (lf 4362346513)) (lf 66526963769429) (lf 8657969217) (lf 100061195714612)) (node (node (lf 1466419) (lf 1044950569250947154) (lf 1466419) (lf 1466419)) (lf 7852597349) (lf 3375425) (lf 927853679062138956)))) (node (node (node (node (lf 1335431) (lf 8265123247394833252438) (lf 1335431) (lf 1335431)) (lf 93696104730989123407855638) (lf 15638257863) (lf 3277139)) (node (node (lf 11745222791) (lf 1098976173398417458) (lf 11745222791) (lf 11745222791)) (lf 1614019) (lf 16577880243) (lf 79168327188496)) (node (node (lf 6107144219) (lf 945837291111350284) (lf 6107144219) (lf 6107144219)) (lf 102158438020456222141603906) (lf 8389615675) (lf 119852807913512)) (node (node (lf 10847144912192706764806) (lf 8560262118987189125158) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 51133398294557) (lf 3326217) (lf 1135030259721961524))) (node (node (node (lf 107762072748165) (lf 1004411577682149384) (lf 107762072748165) (lf 107762072748165)) (lf 66524279136297) (lf 15638249700) (lf 3260771)) (node (node (lf 5570453523) (lf 122608700588100) (lf 5570453523) (lf 5570453523)) (lf 47834057990151) (lf 138555110105330) (lf 10469343260)) (node (node (lf 10477894764999764770828) (lf 115454895603724) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 46734814781461) (lf 16980599029) (lf 100061195714604)) (node (node (lf 1400875) (lf 9003056040948131495986) (lf 1400875) (lf 1400875)) (lf 1827031) (lf 3440927) (lf 981890277923520576))) (node (node (node (lf 13356032135) (lf 127558314950668) (lf 13356032135) (lf 13356032135)) (lf 12550758555) (lf 16040943787) (lf 3252619)) (node (node (lf 10537312403) (lf 1099000918718709842) (lf 10537312403) (lf 10537312403)) (lf 8043708269824413548682) (lf 9150697582724241866934) (lf 1116978477548601372)) (node (node (lf 1564833) (lf 8560090972305744085012) (lf 1564833) (lf 1564833)) (lf 103367511432038939215052822) (lf 2056383) (lf 117653516222508)) (node (node (lf 16040452267) (lf 7969939303522319876164) (lf 16040452267) (lf 16040452267)) (lf 1925349) (lf 3408175) (lf 123159664394326))) (node (node (node (lf 42333143965709) (lf 1004411579695415334) (lf 42333143965709) (lf 42333143965709)) (lf 516155) (lf 16040714415) (lf 10939924496)) (node (node (lf 10805747849) (lf 801715506637062152) (lf 10805747849) (lf 10805747849)) (lf 13893197967) (lf 141303956283625) (lf 100061195714600)) (node (node (lf 10805813393) (lf 7969939277134040809492) (lf 10805813393) (lf 10805813393)) (lf 16711950553) (lf 17249050817) (lf 105558753935412)) (node (node (lf 837769598262853778) (lf 9003056061838852423768) (lf 837769598262853778) (lf 837769598262853778)) (lf 958565) (lf 3506497) (lf 8043744298613848326220)))) (node (node (node (node (lf 1409359877) (lf 122605479125012) (lf 1409359877) (lf 1409359877)) (lf 135801968418983) (lf 16577781959) (lf 3293529)) (node (node (lf 1187857) (lf 1004410481391730744) (lf 1187857) (lf 1187857)) (lf 1613893) (lf 9224480056519836713138) (lf 9664036880)) (node (node (lf 12550643867) (lf 828760191729549324) (lf 12550643867) (lf 12550643867)) (lf 981902380672499858) (lf 16980599019) (lf 138546787287080)) (node (node (lf 1035923583015338118) (lf 9002839863767970807850) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332555767837) (lf 3326221) (lf 136351656640566))) (node (node (node (lf 2617319431) (lf 122604674056200) (lf 2617319431) (lf 2617319431)) (lf 66524816023593) (lf 1925227) (lf 3506539)) (node (node (lf 14161191059) (lf 1004418178912763974) (lf 14161191059) (lf 14161191059)) (lf 963883583311200390) (lf 8121147479) (lf 10469670940)) (node (node (lf 10478164982626875768844) (lf 134148203970572) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 51133264076821) (lf 17249050869) (lf 105558753935404)) (node (node (lf 10994736881380318601226) (lf 8560172056890246201400) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 12987084341976450695200) (lf 3195173) (lf 13690896460))) (node (node (node (lf 1188972292462395396) (lf 1004410478975811604) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 138001260044443) (lf 16980418765) (lf 3539321)) (node (node (lf 5838921751) (lf 134155384815708) (lf 5838921751) (lf 5838921751)) (lf 51132458688581) (lf 70926621122665) (lf 3490021416)) (node (node (lf 1564827) (lf 7748461254658811691028) (lf 1564827) (lf 1564827)) (lf 135804116066455) (lf 9445859000902036996286) (lf 981902372551442476)) (node (node (lf 131403384938639) (lf 9002983993249698086980) (lf 131403384938639) (lf 131403384938639)) (lf 1925351) (lf 3424567) (lf 14630649946))) (node (node (node (lf 81000833945388945089052676) (lf 122606687322150) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1564859) (lf 202318730371182) (lf 123156241842216)) (node (node (lf 14564139157) (lf 8560117987306438590472) (lf 14564139157) (lf 14564139157)) (lf 13893214353) (lf 136905641107641) (lf 102262098051112)) (node (node (lf 1843361) (lf 8560262109091584475156) (lf 1843361) (lf 1843361)) (lf 67626206978123) (lf 3162371) (lf 14630469684)) (node (lf 3825639475) (lf 15638241477) (lf 3195205) (lf 1135020364117213262))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 1008926169741606996) (lf 9518817189505810874372) (lf 9518817189505810874372)) (lf 3825639445) (lf 7449944167) (lf 3162439)) (node (node (lf 5301723147) (lf 122606955757610) (lf 5301723147) (lf 5301723147)) (lf 1581241) (lf 7852679219) (lf 1597492)) (node (node (lf 972865490509791368) (lf 9002956938666584981512) (lf 972865490509791368) (lf 972865490509791368)) (lf 15034073232) (lf 9445854497302812360920) (lf 688168)) (node (node (lf 1466531) (lf 7231925408891845099558) (lf 1466531) (lf 1466531)) (lf 1126021967331803290) (lf 3293443) (lf 113255335444532))) (node (node (node (lf 4630618117) (lf 122609103093823) (lf 4630618117) (lf 4630618117)) (lf 9076653868811560468630) (lf 66527500754985) (lf 3408225)) (node (node (lf 1187983) (lf 122607895281720) (lf 1187983) (lf 1187983)) (lf 97926681115943859833552900) (lf 68727329169461) (lf 112159850332176)) (node (node (lf 14698111115) (lf 1044936275599491084) (lf 14698111115) (lf 14698111115)) (lf 48933972369477) (lf 2072701) (lf 100059182432300)) (node (node (lf 57728185999399) (lf 882803389674061874) (lf 57728185999399) (lf 57728185999399)) (lf 1826911) (lf 3178773) (lf 102262098264122))) (node (node (node (lf 10134560903) (lf 122607894986764) (lf 10134560903) (lf 10134560903)) (lf 136352328261814) (lf 7181262891) (lf 3506545)) (node (node (lf 14161436819) (lf 1004421477716131914) (lf 14161436819) (lf 14161436819)) (lf 58829174300683) (lf 16712130775) (lf 138548935098396)) (node (node (lf 270351) (lf 9002758786880050085908) (lf 270351) (lf 270351)) (lf 51132995510293) (lf 115457138689183988937637950) (lf 688172)) (node (node (lf 1053944578863022218) (lf 8560235107285029503032) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1153045214564909216) (lf 3162407) (lf 13825114190))) (node (node (node (lf 5033271307) (lf 122605479362580) (lf 5033271307) (lf 5033271307)) (lf 16980123805) (lf 16913301708) (lf 3506557)) (node (node (lf 12282159239) (lf 1044909887320064008) (lf 12282159239) (lf 12282159239)) (lf 1679563) (lf 113643749955258445145505848) (lf 11677319208)) (node (node (lf 8191210140627507527822) (lf 7748515297854340235284) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 53332287348821) (lf 8658034785) (lf 1135030259721961516)) (node (node (lf 12886327440) (lf 9003056054142271029322) (lf 12886327440) (lf 12886327440)) (lf 1925283) (lf 3473723) (lf 16643981424)))) (node (node (node (node (lf 1335429) (lf 1135030259721961556) (lf 1335429) (lf 1335429)) (lf 1499191) (lf 6912794663) (lf 3490127)) (node (node (lf 11745239183) (lf 1004418177570586674) (lf 11745239183) (lf 11745239183)) (lf 581699) (lf 16443662547) (lf 702640710196887568)) (node (node (lf 972878685320413320) (lf 1098953083654471688) (lf 972878685320413320) (lf 972878685320413320)) (lf 63228026200147) (lf 9445854497302006923448) (lf 16643981352)) (node (node (lf 1315106070263595012) (lf 7748515307749944885286) (lf 1315106070263595012) (lf 1315106070263595012)) (lf 53332555816989) (lf 3178761) (lf 7516880948))) (node (node (node (lf 10000343173) (lf 1004400582565707784) (lf 10000343173) (lf 10000343173)) (lf 66524279136309) (lf 13282196222757368004648) (lf 3514795)) (node (node (lf 5570207763) (lf 1004413780731969604) (lf 5570207763) (lf 5570207763)) (lf 125357547602052) (lf 139104933028083) (lf 1134986279256752144)) (node (node (lf 51129237069837) (lf 1044942872669356044) (lf 51129237069837) (lf 51129237069837)) (lf 64327672045651) (lf 14020102025499227619420) (lf 5637570604)) (node (node (lf 7046766601) (lf 9002956961756329164850) (lf 7046766601) (lf 7046766601)) (lf 778319) (lf 3391773) (lf 12885590080))) (node (node (node (lf 13355835527) (lf 122609640030220) (lf 13355835527) (lf 13355835527)) (lf 12550824107) (lf 1925323) (lf 3277173)) (node (node (lf 10182981059645083369476) (lf 1004421478253002834) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 120410416455883) (lf 16577781975) (lf 7896134290838605381660)) (node (node (lf 1319067) (lf 7231925398996240449556) (lf 1319067) (lf 1319067)) (lf 48934106587159) (lf 2105567) (lf 112155823800364)) (node (node (lf 11142328850567594852366) (lf 1098979471933538360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 942187) (lf 3162411) (lf 15033172052))) (node (node (node (lf 13624500363) (lf 1004400584578973734) (lf 13624500363) (lf 13624500363)) (lf 16912957596) (lf 7449960527) (lf 3441023)) (node (node (lf 14563860629) (lf 6789149491433807593480) (lf 14563860629) (lf 14563860629)) (lf 12322848423038629232654) (lf 136905775456473) (lf 119852807651368)) (node (node (lf 6509830161) (lf 9002893894868871446548) (lf 6509830161) (lf 6509830161)) (lf 1549304248486510676) (lf 8657838145) (lf 963870381587218484)) (node (node (lf 32439284441139) (lf 1098993765584699474) (lf 32439284441139) (lf 32439284441139)) (lf 7047258181) (lf 3408193) (lf 963882476215369804)))) (node (node (node (node (lf 1204363) (lf 9298167937122211463254) (lf 1204363) (lf 1204363)) (lf 101717107957927) (lf 15638257831) (lf 3342675)) (node (node (lf 13892706439) (lf 1098983324385181746) (lf 13892706439) (lf 13892706439)) (lf 1630403) (lf 16846315731) (lf 9664004112)) (node (node (lf 6107389979) (lf 1098959680723648524) (lf 6107389979) (lf 6107389979)) (lf 102158438002440724053245970) (lf 8255266907) (lf 123151745450024)) (node (node (lf 100617059360903) (lf 9002983976757023670310) (lf 100617059360903) (lf 100617059360903)) (lf 51133398229021) (lf 3178765) (lf 105565330604086))) (node (node (node (lf 1105927) (lf 1004413776705437704) (lf 1105927) (lf 1105927)) (lf 35737953542185) (lf 136355080093924) (lf 3309923)) (node (node (lf 10134659219) (lf 1044957722250641476) (lf 10134659219) (lf 10134659219)) (lf 12027736546106338197510) (lf 136355885498596) (lf 10469408796)) (node (node (lf 10478164982626875818004) (lf 1098993765584617484) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 64327135158293) (lf 16980599029) (lf 1116992771199516716)) (node (node (lf 32438747504683) (lf 7453367412465659838520) (lf 32438747504683) (lf 32438747504683)) (lf 1827023) (lf 3490079) (lf 105560633147456))) (node (node (node (lf 7305658333200028598407) (lf 134155384815628) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16845856939) (lf 16846250155) (lf 3424633)) (node (node (lf 10537312389) (lf 122610042765400) (lf 10537312389) (lf 10537312389)) (lf 8634004080183119200394) (lf 2039929) (lf 1134992876326518812)) (node (node (lf 1826977) (lf 9002812830075578630164) (lf 1826977) (lf 1826977)) (lf 119311441748167) (lf 2023663) (lf 123151745450028)) (node (node (lf 11745419407) (lf 945863680062013508) (lf 11745419407) (lf 11745419407)) (lf 1990885) (lf 3162419) (lf 14362214486))) (node (node (node (lf 42334217707533) (lf 1004413778718703654) (lf 42334217707533) (lf 42334217707533)) (lf 516151) (lf 1076488969238724782) (lf 10940022812)) (node (node (lf 14563942549) (lf 9002812823478508863496) (lf 14563942549) (lf 14563942549)) (lf 16040714439) (lf 141303956283609) (lf 100063074762792)) (node (node (lf 15100813469) (lf 945837291782946836) (lf 15100813469) (lf 15100813469)) (lf 136354476007638) (lf 17249018081) (lf 13690830900)) (node (node (lf 1089973376620322978) (lf 1099005860212703324) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 827461) (lf 3522881) (lf 8265105227498765598796)))) (node (node (node (node (lf 73733) (lf 122606687084582) (lf 73733) (lf 73733)) (lf 7010591510958326464662) (lf 16577781927) (lf 3244381)) (node (node (lf 9346855575561) (lf 1004411580903374904) (lf 9346855575561) (lf 9346855575561)) (lf 11953940565911115702338) (lf 2007157) (lf 79170474704912)) (node (node (lf 14698127515) (lf 1098976173398310924) (lf 14698127515) (lf 14698127515)) (lf 1089988771729391762) (lf 16980599003) (lf 1008923970718318632)) (node (node (lf 1035927981061849222) (lf 8560262121186212380714) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 53332555702301) (lf 3408145) (lf 1116992771199762486))) (node (node (node (lf 4764803079) (lf 1099000913752653832) (lf 4764803079) (lf 4764803079)) (lf 12953526455) (lf 7449960523) (lf 3285391)) (node (node (lf 12013723795) (lf 1004421477447696454) (lf 12013723795) (lf 12013723795)) (lf 1035941177349128326) (lf 8121147447) (lf 119857237147676)) (node (node (lf 10537361557) (lf 6567788569145960087572) (lf 10537361557) (lf 10537361557)) (lf 64327403610181) (lf 2105597) (lf 981890277923356716)) (node (node (lf 102816082649227) (lf 9002893914660080746552) (lf 102816082649227) (lf 102816082649227)) (lf 12987084341976450662432) (lf 3227941) (lf 119860458373196))) (node (node (node (lf 1188972292932182020) (lf 1004411578487455764) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 9224227823600260169882) (lf 16913350884) (lf 3187075)) (node (node (lf 1237139) (lf 1099005867393450088) (lf 1237139) (lf 1237139)) (lf 42336231399437) (lf 66528306077785) (lf 360488)) (node (node (lf 1826971) (lf 7969822183543728963604) (lf 1826971) (lf 1826971)) (lf 9076798002144061571222) (lf 8658067577) (lf 1008923970718318636)) (node (node (lf 8781505959233624260750) (lf 1044942872669552708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990887) (lf 3506487) (lf 138553095848026))) (node (node (node (lf 81000834017446539126980612) (lf 1099000915765919782) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1564855) (lf 1657395039200723048) (lf 1335340)) (node (node (lf 14563942537) (lf 7748515291257270468616) (lf 14563942537) (lf 14563942537)) (lf 15101190289) (lf 141303956185305) (lf 12885426216)) (node (node (lf 15100813457) (lf 9002983966861419020308) (lf 15100813457) (lf 15100813457)) (lf 138003407855771) (lf 3187075) (lf 15033172020)) (node (lf 31339638579221) (lf 2007269) (lf 3227973) (lf 8265105228598277226574))))) (node (node (node (node (node (lf 1106053) (lf 1117012562409111636) (lf 1106053) (lf 1106053)) (lf 7852204085) (lf 7986815079) (lf 3162443)) (node (node (lf 5301723143) (lf 1004410480989077554) (lf 5301723143) (lf 5301723143)) (lf 1581217) (lf 7718199347) (lf 123156241842228)) (node (node (lf 972878685320429716) (lf 8560262102494514708488) (lf 972878685320429716) (lf 972878685320429716)) (lf 15034056848) (lf 9445854497302812360888) (lf 14630469672)) (node (node (lf 3557138473) (lf 7748434242956652068902) (lf 3557138473) (lf 3557138473)) (lf 53332555817045) (lf 3318163) (lf 117653516222516))) (node (node (node (lf 172037) (lf 122609640030271) (lf 172037) (lf 172037)) (lf 1515577) (lf 66528037642341) (lf 3440993)) (node (node (lf 1187977) (lf 1044957721445335096) (lf 1187977) (lf 1187977)) (lf 125358017388738) (lf 112434676557187077582389332) (lf 9664364560)) (node (node (lf 14698373275) (lf 1098979471933243404) (lf 14698373275) (lf 14698373275)) (lf 64327403610195) (lf 68727732084829) (lf 105557411659820)) (node (node (lf 57727112241161) (lf 9002893911361545863218) (lf 57727112241161) (lf 57727112241161)) (lf 794719) (lf 3277077) (lf 1135009369000935482))) (node (node (node (lf 11208302727) (lf 122608700391436) (lf 11208302727) (lf 11208302727)) (lf 1531963) (lf 13355992209000575352874) (lf 3539313)) (node (node (lf 1220629) (lf 122609103241290) (lf 1220629) (lf 1220629)) (lf 99739700883462732043010058) (lf 16712130743) (lf 918820091528314908)) (node (node (lf 221207) (lf 6789167512429386874900) (lf 221207) (lf 221207)) (lf 64327672045589) (lf 2105595) (lf 15033172012)) (node (node (lf 3020251149) (lf 9002956965054864048184) (lf 3020251149) (lf 3020251149)) (lf 843877) (lf 3309863) (lf 119860592590926))) (node (node (node (lf 5033517067) (lf 1044957719029415956) (lf 5033517067) (lf 5033517067)) (lf 12886425756) (lf 1957999) (lf 3539325)) (node (node (lf 14429905047) (lf 6567707497755597504520) (lf 14429905047) (lf 14429905047)) (lf 13758980293) (lf 136905775554793) (lf 100059182432296)) (node (node (lf 2214830097) (lf 7969876226739257507860) (lf 2214830097) (lf 2214830097)) (lf 66526426882133) (lf 8658034753) (lf 95663149187118)) (node (node (lf 12886327440) (lf 972892974407680082) (lf 12886327440) (lf 12886327440)) (lf 1990819) (lf 3522875) (lf 16912449648)))) (node (node (node (node (lf 1138823) (lf 138546787516500) (lf 1138823) (lf 1138823)) (lf 31339772796967) (lf 16040927463) (lf 3539279)) (node (node (lf 11745222795) (lf 122607492628530) (lf 11745222795) (lf 11745222795)) (lf 614467) (lf 16443662515) (lf 85771570872336)) (node (node (lf 1269787) (lf 828743699054886924) (lf 1269787) (lf 1269787)) (lf 50033483997203) (lf 9445854496202495295672) (lf 16912449576)) (node (node (lf 1368103) (lf 9002893904764476096550) (lf 1368103) (lf 1368103)) (lf 51133398294605) (lf 3211529) (lf 138546787287092))) (node (node (node (lf 13221568645) (lf 1004403881100640264) (lf 13221568645) (lf 13221568645)) (lf 35737953558569) (lf 136355080093924) (lf 3539297)) (node (node (lf 5570224147) (lf 1004418178778546244) (lf 5570224147) (lf 5570224147)) (lf 1026932878448541828) (lf 139104933028069) (lf 10469310492)) (node (node (lf 51129505521677) (lf 1098986069003108364) (lf 51129505521677) (lf 51129505521677)) (lf 51132995624981) (lf 1711438235534573660) (lf 123151745187884)) (node (node (lf 57728185999369) (lf 9002983983354093436978) (lf 57728185999369) (lf 57728185999369)) (lf 1843423) (lf 3490077) (lf 12885819456))) (node (node (node (lf 11208417415) (lf 122610042732556) (lf 11208417415) (lf 11208417415)) (lf 12550824091) (lf 1925291) (lf 3309941)) (node (node (lf 83418980840616371454885892) (lf 122609640112210) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 120410282221707) (lf 16577781943) (lf 963856087936303132)) (node (node (lf 1319063) (lf 7748434233061047418900) (lf 1319063) (lf 1319063)) (lf 103367511432038939215151174) (lf 2056439) (lf 112157702848556)) (node (node (lf 11745452199) (lf 9003056044246666379320) (lf 11745452199) (lf 11745452199)) (lf 13060808272824844976194) (lf 3309867) (lf 917588))) (node (node (node (lf 909820593553129611) (lf 1004403883113906214) (lf 909820593553129611) (lf 909820593553129611)) (lf 16913006748) (lf 16040943791) (lf 3506559)) (node (node (lf 14563860617) (lf 7969741112153366380552) (lf 14563860617) (lf 14563860617)) (lf 12322920488879339945998) (lf 136905775456441) (lf 138546787024936)) (node (node (lf 6510092321) (lf 9002902902068126203924) (lf 6510092321) (lf 6510092321)) (lf 15101272279) (lf 17249050873) (lf 102260219002932)) (node (node (lf 11289920813158069854226) (lf 9003056058540317540434) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 860261) (lf 3440961) (lf 981896874993287244)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298167939321234718810) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 135802102669479) (lf 16040911047) (lf 3424599)) (node (node (lf 13892968591) (lf 1098976173398679602) (lf 13892968591) (lf 13892968591)) (lf 1663171) (lf 16846315699) (lf 79170474672144)) (node (node (lf 10537361555) (lf 828753594659684364) (lf 10537361555) (lf 10537361555)) (lf 102158438020455122562727954) (lf 8255135803) (lf 7516880936)) (node (node (lf 819750800901554310) (lf 1098969576328888358) (lf 819750800901554310) (lf 819750800901554310)) (lf 68725718605853) (lf 3244301) (lf 864791189650931766))) (node (node (node (lf 1006706695) (lf 1004418174752014344) (lf 1006706695) (lf 1006706695)) (lf 66524816023605) (lf 16644907238) (lf 3211625)) (node (node (lf 10403094675) (lf 1099000917779185732) (lf 10403094675) (lf 10403094675)) (lf 127008023109831) (lf 138554908754148) (lf 85767544537116)) (node (node (lf 10478164982626875817996) (lf 1044953867785797644) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 51133264076869) (lf 2072827) (lf 102260219002924)) (node (node (lf 10994520702001000833034) (lf 7748515317645549535288) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 53332555800609) (lf 3522847) (lf 1116998268757901376))) (node (node (node (lf 1122313) (lf 1004393986301149204) (lf 1122313) (lf 1122313)) (lf 16845856923) (lf 15772246187) (lf 3449251)) (node (node (lf 85771907383428) (lf 1099000919121363032) (lf 85771907383428) (lf 85771907383428)) (lf 8634058124478159274122) (lf 66528440393833) (lf 8043744272225569259548)) (node (node (lf 1269911) (lf 7231952420594004721684) (lf 1269911) (lf 1269911)) (lf 135804250415303) (lf 2023647) (lf 136347495596076)) (node (node (lf 16040452263) (lf 8560235113882099269700) (lf 16040452263) (lf 16040452263)) (lf 1876163) (lf 3277107) (lf 136353804124246))) (node (node (node (lf 42334217805837) (lf 1004418176765280294) (lf 42334217805837) (lf 42334217805837)) (lf 516143) (lf 1657395039200723048) (lf 1335336)) (node (node (lf 12416360585) (lf 7231952413996934955016) (lf 12416360585) (lf 12416360585)) (lf 8781650092016033906830) (lf 136905641238745) (lf 12482723880)) (node (node (lf 1319057) (lf 9002956945263654748180) (lf 1319057) (lf 1319057)) (lf 51133398278219) (lf 17249018049) (lf 13825065012)) (node (lf 1089971177395601554) (lf 1908965) (lf 3547567) (lf 963883575726997582)))) (node (node (node (node (lf 4630585349) (lf 122607492390962) (lf 4630585349) (lf 4630585349)) (lf 9076653869361651925158) (lf 15503777959) (lf 3277149)) (node (node (lf 18143082815497) (lf 1004413779926663224) (lf 18143082815497) (lf 18143082815497)) (lf 11953868503918561476612) (lf 68727597867093) (lf 9664102416)) (node (node (lf 12550627475) (lf 882806686598234124) (lf 12550627475) (lf 12550627475)) (lf 1089990970752647314) (lf 16980598971) (lf 117655261069352)) (node (node (lf 3825541159) (lf 1098971775352143914) (lf 3825541159) (lf 3825541159)) (lf 68725987057693) (lf 3457297) (lf 1135007169977679926))) (node (node (node (lf 4764917767) (lf 122605478772748) (lf 4764917767) (lf 4764917767)) (lf 136902151184567) (lf 7449960491) (lf 3375473)) (node (node (lf 14161207443) (lf 122608834805830) (lf 14161207443) (lf 14161207443)) (lf 1035945575395639430) (lf 7986667575) (lf 123155772080156)) (node (node (lf 10805813397) (lf 6789149498030877360148) (lf 10805813397) (lf 10805813397)) (lf 48933972254741) (lf 2072821) (lf 1008911876090232876)) (node (node (lf 837765199679471754) (lf 909828285973217336) (lf 837765199679471754) (lf 837765199679471754)) (lf 17248821465) (lf 3260709) (lf 123158993305676))) (node (node (node (lf 9731907719) (lf 1004413777510744084) (lf 9731907719) (lf 9731907719)) (lf 12953542813) (lf 15705342156) (lf 3219847)) (node (node (lf 1237127) (lf 747672307484426248) (lf 1237127) (lf 1237127)) (lf 51132458688525) (lf 66528306077753) (lf 112155286667304)) (node (node (lf 1237135) (lf 828743701471100948) (lf 1237135) (lf 1237135)) (lf 9076798002144061472918) (lf 8658067569) (lf 1008926169741606956)) (node (node (lf 12953444497) (lf 1098986069003305028) (lf 12953444497) (lf 12953444497)) (lf 1892515) (lf 3522871) (lf 15033303136))) (node (node (node (lf 81000834017453136196747268) (lf 1004403883382341674) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1564847) (lf 202318730371176) (lf 1597484)) (node (node (lf 14564139169) (lf 882780299929878536) (lf 14564139169) (lf 14564139169)) (lf 15101173905) (lf 141303956185273) (lf 105558753935400)) (node (node (lf 15101075617) (lf 1044916484390486036) (lf 15101075617) (lf 15101075617)) (lf 1126021967331868874) (lf 3219847) (lf 917556)) (node (lf 3557187605) (lf 1876165) (lf 3260741) (lf 981902372551442516))))))
set_option maxRecDepth 524288 in
private def p16187 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9c451845f7803e295a2eac18114ed07360c081cc87770a2c52043ad805228a21d3c4450ba90b261d383ba84eb0a3c164421184ea0842140c27105010a8614582a0853b0a2c14e42a585160a9218ac29106290ad614682b486270a4418942ef875a0bba2d9c5f70b6517d62fb85f48bcf17dc2f345df8bee177a2d1c5f70b45052e316814a8b5f18b42d745e98c5a18322d0c62d0b4100162f480048b8717a42e1459b8bd2166a2c9c5e90b25161631085848c37188430d45998c421662320c6430c81174632185d08b97190c2e546178cae185a31ec6630cc1178e33185e28c6319ac31845e18cd6178231dc63d0c99187e31e861e8c3b194c30e45978ca6165a2dbc65d0b6d15ee32e857a8c23197430845458ce2151231ac66f0a8918ce33685448c6319a42a244478c76111a1e7c633079d16de31883ce8b6b18d41e7414b8b6a052a2d9c5b7029516262d9814a800b162400245858b0a00122c0c581000915ee2bd8004849309cc124424b84e6092a1a7c3ab069d0d461d5835086a70eac1a942ed875a0bb2163c28f058d0b2e14782ca862f0a4418b43b9874e0ee20e8c18303a10b061d882c0855b0a4c1564a498302299a1aec3b306b928fe0b68a4893ef15b44fb4297852e28fa521c499148528561458a14944301245104a2b84e628aa155c293055512e61fd8a04855300c415441dd84fe077217bc3b505ed06fe0c181be8387060c0e141c1830607021bfc3b106fd0a9e14982a685af0a5c16b42d3852e0b4a168c29705a10c860c284b8843f09f410f422384fa088a112c27d04490c6614c831884bb09ec12e419d830206720ccc181033107160c181c483e706140f941f7830a07da18dc29906410afe14c831a832f06040cb4295852a0afa1b0c3b306c10d7e1d9835e844309f411041f5830a07d20fcc18503f10af614a82bc85730a5415c42bb852a0aea16ac29705a90c7e14c831e878b0ebc1e2438187620e021c2c3b10709024e14a809294cb0a645324a5b8306296a508c3b31421287e13e8a1e8b1700c42c5419b883e066a542c13d02c929be1fc843107ba12c22e4c6570b9129b60718a6f0209186631686188bb7195c2ed49d389520a8c4c6c6010c9d25ce05589029287250c53641d183a201a40e149678b52193a1c1c41d082a141a160c1250705076e2ad81db02c9024e029841f0581023e049808f002d0a8e14582a2867b259c1938341067a25924b3c973066a0cc44b3497392e60d244e94943950a250c1a4898c950b0cd4198894095070e6c53549d5866a2752540c3f7086929fe2b2836b073629ec317c1690c5e04d42d8c5f70b6129ae0b78a6a877b0e9c1de471d86d60d9c38e42ad805e0ab253ec3b3075e0dd210ec27d01c2087232ac6570ca929ee1d3816907360ee253cc415086129de0e781c094eb075c0f04a7392da276c19489d894e326044ef833313d9240e1458029019a240c1514a6f876627fc53384cd06bd29b64a289910666263a535c3a70ada0ee45178282829b05340ab810294d305540b1810294cf011c0ce4a6587620ecc18c4a63883a10642ad431d853202ec18e4a6185320c7252fc409007a10b402d86390b2318842c84a5d82ee042a52dc45700da071252cc3ed085906de03181b686db0d2c1b6429f85160a7a352c6a50d7201c43a14a5787da0a8a52ac5cd0b29294e2a785470a190d76071835c94a309ec245848f04b9293e0a68157020918063108600949b05340ab810a8b5318842d44a4b87fa14fc2584a2985160b840988a151452240e30185ab8bd216aa47fc903121a0cc447f452387a60f5429149ff883e27fa13bc0c9026907361fb84150a350206235827701020732524c3a70ad20eea523c10d0b49291628d856f0ab513fe14a83b507660b02277c4ef09fe156a2eac0670371043632e85d4821304240a7810c94870314190421384ea084a2c7c58f0bf527de13889f69483007c150419b8302014c0eb819a947f047408c82d2947b18942d6c6630b5928ee0bc8a3981c6042a28dc51b0a320fa251bc181033527fe0c089fe946b0fe427c843094670fdc226845e94630e9c0b789f7077628be2f9862b8c5a18aa516c0e102f208f40854a2b8a2e045412442ab80620aaa514c203069202ac0674a2780b2197e2dd858f8cbe163a512c1cb0a1f026c0f1450b8a1e15242854a23835a0622510c3d707a20af250fc4d101ce088250ec0a700c1181e303865d0bf1286e007800900c1286601281c7142f0fd40c440f381e603a40b24a1587e200a41a482a494270cd405680ce94231344073835c941f033c506c5bf0b4f18f42d343838a3a0e0a505c42f141313b427e855a816f0a5c22b806d05a902d605b80b502c9184e1498612937f0ed423982f68c6f06144df46058cba181a157c293055d15f62be86048b170a4c2c545cd8cba1732309c2e907fe0aba154c2930551160e2c186128aff15fc31b45d78b06175a503c5870b9d162e20082ae8267162c2d681328c1702e406b45878b0e182a502c2930559171632e85c49407102c216459f8c521196321859e88c311941e984609403037c06e801693ff014c0ce428384e20a0a25cc0b903ed12ce25c83d5096526fe05c848f03ed26d64da89b905ba26fa4dac2df05c226d24fec17101c2042a4fdc3430656271a4fcc04b009e05924fbc16f0501) (q (ReplayFast.packedGroup 6 0x2cdc46e8b2d11a20cb4464855101a30ba418440cf966e23241d9815502ba0ec4433814102620d1c1d688b505260fcc10580cf01a223442d385a9148616fc3278891031612145238ad30956091c4538525050a09aa1d6c34702622cdc46482df075a28544488603165e16ac46880ad01950636152862903191b561d783b10daa20241c6880c967b0ec41da806d08ae0b5a59dc0b91673123c0fc4b3785ca2c92043c2e3010d0b4659688d0810f0ec41da82d305a200241e982ae810b0214043857a965f0ecc1d88b2696530b84152496792ce12aa58fc15502ba0502533c3af076a0c02322c3af07661f4a2f8c5f1050111f6322847c94970a140f445f194ce17c231cc3b3076a214c1f68b1f109e292c5978b310c721384422802b0546180c2c980f710522ccc5944b358076016a599c6030b262bf231ccb1f109e292c5988b2f10a60fb431c4b31864a2cb44264b2f965e214a501c0bb063518e650186390c0200ac1514b2f835621140d680f71051292e58f884f10a615342ab883f1496215428284dd04161e02525c83f10a62c7c427833f0a9a155c525850d00520fb415186030b562cbc29f828504de04ac0654a4b907e00a41f6884f067e0a8c30185ab107e2cbc0668a4b091e07fc4214b1f963e214a597c3b3076202a405680ab109a210c24c831a965b0ecc1d88b2a891b12345324b2b81760afa593c29914852c7e58f81ab108a06b40808828963f2c7c01583ed0542180c2fd85c30afe280c26a8b27107e2b5c42a820b03152c9e01583ed0542180c2c98b2a90932c9c4244b2b87660ed407c882915fa2ca602d884900762c9e0498840963f0b645928b1f10a12c961d883b5164711341684b2180920aea501c3ed07660ed452c88490126280c4204b1f85b60b8442545318ac214c255fc571157d18f6029863c948f02ac2428203019a291c0f841a587da13840d2842c95c30fac5704b0580820642473c06505be2c122d2c2010416239a067c065015a04c416f8377019e1694302861105960f3418b4b1b850a09a2184c30916352c7628e837e96370dfc1bb82df0fdd2c662278462962f113c22f4b15839e2a5a16ac44d05a92c4e0e78a3681ff03fc0788164962309340fc4b0f881200f415a4b0d842a0672557c4d1155d2c2e1e983d105e20af400782d4831b00ac0c6466f8cde0a92584c0b3090e0c5a32dc5f50cb510d61ee83d508692c1e151866f06292c161bb82ca9607001c5024af995f2062a57bc01f0546163c02c41af835e007c57b479d845e1e72580c4df0f012bfe29f84b695fb00f402d4afb80c601f257cc5c10c020a8257bc6030b26016a32fc65f03112bd6222827495e70f6c16a4af186ee1b2a577c3eb04062bba32fc65f00b52bbe2428ae095db0ffc575c2e905552ba603285c10b3201fa573c35515cb012414a4ae380ce11141654ae189ba0d042544adf87f60a9a25cc03109712b7613d827f15292b4e24280ab15a608cc56dc0cd12ce12a256cc06300fd16f62cb85bc95af14fc2594a0d819a28340c54a598812296256ac18d095218ec2df4ad383de17642d480cc95a30d8c0824acf88020ab2566c48509512b2e13c827f03c12b261fd82ac958f011c0cb46678ad605ac333429d80560a74562c62903112a6e24b8a9a958705ec07183c50a920d7a560c0e302090a7e01d801f00b6163c14f452d8ac214b255fc17507892af60b683bc955f039c1b044e38976138a05fc0c3017e05923d4c5130a221ea22f6c27b02360592167c0db059d0a0e14185e38bc617b254fcaaf05412a5e22781c294e705bc53940818a2e020221cc631153d10de21b83d10871167e54b859f01412aee04b8302957311540e2466b82d22a5a297c5110a5d19a60f68a2a8757036c1d545d3817207ca296c3b90cd214b21d5c3ab04e612fc0f682130bbe15120dac5610cd502060da80810ba6092a55bc48f14950b3e25f8212824b0b3c09283848cbb01c432e4ab58b66183a2d8c5b1026d174e2f185d2956701f4558c59b0c052abe216857f0bf52ab60168045002d2aae33483b89553106c14a4aa78c2e189a552c62905452a8e24984d29543045c08c8016953f18fc23d4a9d8992156a54dc4930ab518ae2f9862b07792a662aa81dc952f0e7c2b082c8952b113c0e04a9388022812548c0d501a6005a547c6330c2e0d4a51fc36f1471198e0b786628c53170c301454182f60f12232c16900e228fc2a08629029211940504a7781c20882333c28314ee02822d8c5b10ccd2a360a8815f02092a2e0708222951310542eec047146d16be2d785dc8cd719ac1644a79882a28da51ec3ff054d190608e83848c7b107c14a454182d228f2290c55f0c7a28fa23fc1270a420e1223cc47f0a8211e231ec6250c5218f43208a78950f15ac1414a798a5e150c23d4a778b4217ca539c56d050528f651f8a3d026d198e2b6866294db03841224a678c8211f252bc111026d290628e8384946317d43234a298af617e2338c2c90c8b18ac32245a3882a2922051c0a30b4611f2337c5830bfd11de23484768cdb057c085466b8a5e19a631e86248cc70a0c2f9862b05910116021804502c919860a586348cbb028423d85a38b46191a32bc3f113a5194e1fb8a788c9b020c0514643818a12640fc462d800e004406b41db84fe076a310c18114d9183619e8a7284e3) (ReplayFast.packedGroup 6 0x180c2cd809f0bf615fc41383a500f604b40d6844715ee135c26d80390cc1000e1f68037013900061e68275003203dc06c82e1004a033c1f683a506560a942fc86030c22166c18488251196149c41a8005062e000c00080af01620214236809f025e027604e81ad15ed04be55a82ee813f0b84012812f013e01ea042c3b1076a1f1a002c2e1004a0fb419582a50bf215f41d983b5000a2c3c45c809310ea069c14f40058a2a2094170802507da0cac15285f90c060a2c1b183a5028a19141888005010a018c1bc400587660ed418882b3000a22e401d809310e90516236851505c200941f6832b054a17fc31d83cd0716129c26b84db0c6218d431184a9028a0ef2293c0f901ed0de62368378895317a417742b386220acc2bd444787da06b42164309803209d407b830901b3033c45688b701b2137c07d889a86270ecc1da840b081221c404988aa81b322dc59688af065a120c06783eb10420d8c1d28447110e03641e4844511020c4c325857f085a068c0d681ab10e220c444d8047042a073c0cb4313894e12a429282071136093458d40d9865a0ddc24183eb051e239c30485870c76160c2da84a706260c5c20284070812149c29480d9151d111e1968483142a1844324843b840212a207bc2750032033c2a685570a0a03dc45688b71162137419c843b06ee2cb4457443b8762201a07bc557003215342828275019e0ebc1da83ed0c1e111c21d84df09ba228c36880f71072069c01d86648da3033c30f80f7107206b401e83ed075e0ed4332c30501362bda30fc3b3076a21e404988bc888f033c46b802507da183c59488cb0c06164c2ab854d0a0a10ec27088a90c3e111c1ee866501ee20f40d68afc8ccb0ecc1da82b91181187e46b83af07660ec4469861586ee20141b487fe8c1f0d0c19b88d68b2b0ecc1da887d0126230221dc43b1196235c19b8b2d0762234c24ec377100d111e1d983b1140510ee01283ed075e0ec41a18b290bfe18ec21d880710160e2c1c684a710221b4c24084850906098c46e888c88770d0c1f683b3076202ec18d848107c20f5424e84a684eb006413a430f814e0c12186c83b0c9e22fa13ac02311b62cb44678483019e0fac4638065061a0aa4459833105ba0ecc1d883b50fda1fbc3f582a506220b0c13a85f8861b236c18680ce85a315342ab82d0861b0c3417488b2861b0b6459688cf09060bb41f588c700ca0a3c0b183af0aae0ec419882a50bf218442db843b088a0c34442880516120c5c44780a90cc609343d985d503e60a14111430d965a233c14783b3076a165416187f685db0ecc1da840b08120b2e43d8093117d0066067848d0da2214c176828f00ca006446788b307da009416e8615054217e4302860f05960c3418785b70af6102422388be8c1f0ff43074615819e1b4442982ed003222cc16e802507da12344678065054a17e430286110c2a0b2c5848445111e23444424615891a233c147859507661f222cac3110af6111c45f834b007a235407c883a888f00d41d983b5057509d6302828f04ea15ec2db80350566284a0a5c53f1631006617682df00ca052c30a844706560c8c458861f01f2202441880190656187c16f80650b2a01fa30fc3fd038e16cc440459587fa165430288e70c1f10ec46c4447891a22bc30783ed004a2024223461585be01942468377072622bc30783ed004a111e03f859b0c060a820a5c2ed05be0194246814b06ee22bc1f680251652180c2cd860f00fe04ac1cb84468c1f0ff40e388830b6714fc295c44f08b9052e1fe82ed05be0194246814b115e0fb40128b290bf217fc302861f059610ec2d983a3093b149422e414b85da052c1d883b30ffe0ed43fc83fd00ca0a3c29f84b700460f742478887142a02cc30a8005006a0acc27f88aa82970ed41d887f9075e20141fe82ed05be019424e83a507da009459485f90c0617fc30286110b36187c4738a15079a110418b80af016216cc1d1807b0a4a1584041816d0a5612dc332848f103e052a2d9c3af07622014095839f088f14fc36a42ed891a230c46388ad07da00941958b290bf218441fe82ed1612222c1dbc48f15fd0bb6463848d11860cac01283ed165217e4176834c86f30bbc2f48446869b0ebc3e642ed891a230c463837907fa0a4441283b3074a0ed41c5853f10061fec18880850f1e12dc259848f111607ec44f84fb118a0d341a583b70b66183c1764809875e0ec452346d1891a05540ae83b110ca217c0a0886106ee202457886d09013217c432848d10c20ddc1d783b1162220141cf853f10112c46246886115e30cac191885b10c6229e20082ad114d291e1cd875e942b0ddc5844a138806259e27f88be91bb02e40fc48d98a7e117230bc48312ce284a2c4c6170b11234624780b91621232602484fe916b0ecc1d882bf14ca002c1ea8a04914f29a4448c4fb14f9214e2008aea8c9f0ecc1da8b20819f214c59b88c9019e236432788b5091a2344184c37706560c22327c3fd166e2324174864e90cf05540ae83b1018e04c40a08377065e1b42327c8d905be0ecc0aa815d07620abc2c5800b10ce050415f813115e22342067c0cf11b116fe16e82a485a303ec149c50714f9033e0678021004a219c14988b4819f237406782930b7e0b42314c28504dd16fe59b88c906ee237445a83ad86860c261d887ca8527))) (q (q (ReplayFast.packedGroup 6 0x6c43e88a9113208540808505013f0a14122401b840a006c56781011135006e0ff8205000600dc1d883b500362b3c438889b110e011c10a8b0d165e123c0fb81f5032e0f6c4578015048e09340e582d7110222b40338445050a06ec12285cf09aa186c1b6401b959e22c2001c0030036027c24683450666233a04fc48d013e22ba00dc02707de000c01b828d00360ecc1d883b5019a21c445b820b066a22bc14c8a43057e299444380a9002a00441ee848107c20b5c45680cb106229241068a3703de175c1e781cf088a2202066c349068a236a065c3ef051a00f417685b90afa15ec2db82c5161d027e19788b28007000c1ea8a650802032a001c0c7013e000c45380cb8196236c19a88ce81970d1c19788d280070ecc1d88003057d027e04f848d0196236c1a088d481970d1c19d88d6813f027c19d832f1199027e467832911a900e624680c706760cbc45388cc806f108c09783b3076a00dc01c82b5066a0ccc1978595117e024c438840116060aea01cc3b30762123415f8a650b2a00441ee834712cd00de01b805b032200740d683ef013e283201bc0ad015600dc15a84990071027e04f861f041608142ca88910289027e02d80c702aa058c568405b814e0ebc1da8304806f0ecc1d880a9015a0c6c15a401b8846100c2058409006e0644464812f0816102401b81910036100c43981ff040a00e41848144806f00dc1b1805702c6055415980c7020900de204840b084604bc204840b006e03342ca403987660ed417740378812102c30f827501f6027c1088313003e0d3c20383c707960e9424682b5066602b415185f90c0618442d58593062a0c5c0658113035a017402d8167007200dc2c4835284eb0acc02b82c28423006c204840b0422051410282b28423108c188840304ea006c204840b019a165427d8401096a123c0ff8888819b082c00dc4090816108c14982d10c3e04040c883110812102c1088595080609d44398293078e0f2c1d983b100360bb42dc85c1021a16a41a880cd056a0de415f40cd815a0cd406642ed835a062a108c40904220c4c063840b05a2229c30f42118812102c193821106920ccc176859484230c9c204840b078e0ecc1da8211012625cc4368b2f056a02b44814211864e00a41e382930812102c1088595054617e408683cb080621cc1a889731112123c0fb8379802206721a8c20d042a222405581ee84230c9c014840908160a4c2038405078e0f2c20189d30546136c21286030b26084443984ff0c9e00d402d8190842300a415185ff0c7612ac113834f07660e941da809306a218cc2ed89731112084410a86e686a30ec428886ec869f0ecc1da882301262072193c40908160b4430f829308460c4607d80b08613011c58642ed891a0ad2168c7790812102c17682d10b290bb6204840b08460c9c1a0830905690b46204840b091a0bb415a42938812102c149861f05a20ad418882ed86460bb2188c40b0812051421181ab0526187c27085570a9a143438c42d188460b44184cb2d01610bbe444809310d90b460b181550526031c083429385260acc161c0c714d10ad61d983b510ee024c45d42b388161024211812e853f06ac0c54293853e2cbc204864f117603e404f82b3004e02b41e38423019a169c2ff829305460c4a149c54d0aae2b3c14942b38812102c199833506262b3c2ca429f853e058c2ab82210812102c2018a690c9e2924439429f82c6155c110840b081205141e38403035603e40c8801d031617042c8827510e6016c01a819c84eb0ecc1da82b883230ecc1da8833012620aa097c001025d05161d983b5113a024c437412f87660ed4424412d8b8a163207bc1a3035a20aa057c0b1000203dc42380af0b1503de000863881b318e442340d183ee0972058c001107d02be31c82e9108d000659b8000813b0ff41db407f854a2ac403f4085881600ec0d3819080f70fbc511403f805a287200cc44f03890006067815502ba0064000886510be050403d808510d6219442d815502ba05041b1803f10d621941d6885a807f027c1a183eb004a2ca42ff863b0bf215f4147881b07660e941d8837706f6218414c8a4310b2121404e84d709b616dc21e82c30c6a1864057834f06a200fc15a40af875e0ecc1da87fd071a1b3204fc3b3076a102c20488570126217204ec48508750216435886510b60d0c067854d075e155c1d888630a0a1374403880b071a1b4a03dc2df076222d4430837705d21ef2001c00b1409000600c82750002000c03d82d105be2cb42a6855707621414042809d06ee0c8c403409d91a60ce417487f0810b0ec446b88cd065a127203dc275003200040018b2d05a20ebc1d983b100f6235c46983230c2901ee067855109ba233419680d08007033c465807b0006137c26e889f01f6231203dc54d0aae0b44282400391962cb4461832d0fa1000613a8019019e03dc59680d905160fb401282e10002000c46188cb0656120c15285f90b6e0ecc1da840b081221d404988b880070b8401280cf07da0a2c59683b3076a01ec4698003068617dc3018593035a2bf445d8093053e21da03dc2e1004a0cac47386070549000e596807a800309d400c80f701b2033c59683c90002230c4698065087a1104001807b81f220da001cb2d075e0ed4001800581360c12001c2e10686000c01283ed054a) (ReplayFast.packedGroup 6 0x1c122d4c6fd06f21c222d3c7050e120e6c35745a59402042a02ec3bb003e0172062c49901891656081810901c60dd22c8c0bf057d15164ba833112d114b61fa840287db15ac23d43bd82de15b41de8a2f14e50ad60e383ec84e71294296406f82ae057c0378a00849309cc25e822d03da15142ef85e7056a051e0a382488b1f127c1b583990a5916363218aae832701040c9458b8cb6138a062c0c5063d162616d82e11261161e2b582808b070e341cd87ca8afb105c15c417d82fa0f122a8c3d107a611d225dc4bb0ed91536060824f03e5114e22981c2859f07b4167453180d60592297c1eb145514a633f867d07d1149e20784328a2b0f741f0847484ef044413b44ff8892117226fc44908bd136e070824114b9135e08e81408963128c250871a895301a40e1449d849a0702243c0730d6511b6073822488a32aac29842c98c5e0b22223c23f0a0d110613081f8887b05a452b4121870a0dfc0908a60887715a41de4425824e047c18f4409803a01ec01e8a26880f039c11144038056100a202c40d16090ede06083b688072b1417743ed80462bec2de81888287044c2d8852e8277169447581ff11e904e60648139028604ea1f5c0c914fd0f3e027819c879b090c21b43cb80a628da02ec58f00b9016601d8058878f049c08e826c876f093c0fc43ad92d609c44c1437b86f61cd4114874086f305bc1bc43a586de0ae21c4c25303890dee11682370e610de62b6862b13ed0db605f831a80b3007c02c858f07750d4630082d6825b007c01d8085025a01621a7c04905790d2e00781c2864f0fb454f420984122b4a149c40f052507be06081ee831b05a40c640af87ea02ba07bc02701ed0c5e1fe88d8862b00942df41a588160692189c02516510bbe1fa82ee80f7007403d431186de2b0a184c17b147d0bbe01582a085db09a4137811b04b90b5e1f683ba80430cd401042d1816a035a14fc3ed00560a7a162c40f0822156a161c41516250ad625e82128567014415d414f82ae053c0a0429988a20b5a149c44907ee0fa2146c417057909d6026816484e30d0c1a4897e842b08544d9820b12a5085610081ff1305084653189f9033907be0ae815b03232a6c0fc418d871a0ee2014c3690051032e2b68270816305fc2bc83c4815f00ac0c6409f8ade1412014c56509c50086013820b0c2d006e0aa815d0762108c0108029091a006c42788cd0002031c0a088d50262027c0578b25118902be1bb82df0d95027e211800111aa219c17188c48037123405788cf015e108c00d80c7006f0004428401b806e0d2c21180b100060084014829b0766006c04f40af806e00a41d783b302aa05741d8842301960d2c057858b028206440f787f5072a204a0f7c3b307620e741c687f283230ebc1d983b10d921b5c1c486d8815f0c8c1a583b302aa05740c886cf0282031c00080af06ee0b8c425419186460d2c1d783b3015e0e3440040cb82aa0574211848d109a000406381410042058c08382850a7e09ba057c3b307620d2c19187fe8053008421180af0002213c0658423015e02c4596800100520fb401b8843109a2cc424380b3069600ac58340cb884602bc05880210002032c31b82150aae108c2a6850d109e0644270884483230ebc1d987d70fc20d943e840af80b602ba066c23d020d02be0638021013f05540b18104805300840b18155019a031c0828029091a22ba014c0cd00060084458803707660d2c00dc01b0f0d008621180af013e00841fe83ef091a22bc0148003015a211c29f819103de08140ff889b110e13ec24784b083df009c507818a832304c4459412f840a1b6a066c4230002211a04fc09f0802108c57580b0813f031c4534029804206ac01480c7114e06ac44d81ad020220c2014c423000202c407d88448043027c21180cd025e00840c880cd013e0fb400180290546180c2e180f6832303e4058412f884602bc00f803707da04ba010c3ed084620a4000802101ee000c55240cd8356027e06683ed0196108c0c881ef09f603ec0588003015a027c0808903035a07fc41641ef88462114000802107da000c15185f90b9a064406581ad105e011c0f7420d839e09342ee83db038107be1fe853f08ba0f6c226844f146e227c43f81cb038e0e9a0c8c3ed084600ac0c888450002000c15186030b86286443f81bb87fa16ca0c8c02b07da108c27d80fb0162000c15186030b86062c0ff819102022adc416419180560fb401b842301f602c4097c00316660a8a066c3ed091a032c211884d0002008400182a30c06170c09788a109f606442118001004203340c54191891a06b40808836825f108c000802107da000c15186030b8606ac01080f7840a062a066c1ff013e2232065c4230322032c43c8037000604bc066887107da00ac15186030b26240c102886f020220ac07b8afc819b031c0658879114e21f41f580cb10f200dc2a683af0766155c211884106ea008426a8507020220ac07b8a5e8197058c0aa842306c603344388191018e032c08240cd884603340c8c0011081033601583ed006e0ecc00182a30bfe18ec0668877028b0d2c3e440cd87660ec4066412f87660ec405680ab10ee2c9c43640cd8532290c246886d15de21f2065c02f00060d8c2a6855708462a4c28287d110fa137443c409f842a027a00dc54d0aae108c105820503fe)) (q (ReplayFast.packedGroup 6 0x88a018c645134e07fc4b6402183060082002c4f706e9000e1da800310760ebc187400390a2008c01a83b30762010401888db07e601f44638b3d110a018c00181890b721704300808711660a2c151857b066202a415f88ce8007008c01a8003000a22cc17183fb07620ed41698009055d001659e888500c60fcc0118035000a00dc55983ba800b0ed41d7800480fb00c446d83f310a2008c01a80650156000c0d081a910f6229420a80b311660b741dd86030b3601f404d8a4a81670fec21940ab80ca0a3c0208023006a0ebc1da8189016616e42e088b30af61664055886500020fec002807d05b20aaa018c041006102ce01a83f50c1d01061d983b5007600f41654031875e0ed401882d9060100de16c8b248063214402088c7167a221403180371166100424688cf0522040405480ab016600c4432404190a20a3c03280371166040405580408063223c0188b3b091e035c13184b68203008c01a83af076a16042cb800500f901062008aeb10c900de011803507ea100c00181a103520b0a01ac037020222cc145802b07ea052c41d818b118e0104428810d0002019416e80ab077600d451442c390f6229420a8a34806b00d401d801b058621ea0c5cb3d0081052e1da814b117e0ecc590414b808200dc0a5801b019e068c08088b303160bbc2fc85c5080a072c0f8c0a703c5062e59e88c705ba21420a5c851021b00dc1fc81c70b662212080c037080221440e3888505d2052a01bc037008322140e38850806f236c36483f3167a231c01b80ab004e082c4288065089e01044598349062a17e430185ff021a170c31d81f1031612ac2ea852510f61254049c1a3019d0106227820b004e02ac59e88c7051e1b241f981630766155c1da80410b7219240c5830d10f6024c2ea81cf162a22fc12681f1001e176416181970b0a033c110803d15c2040441d430d834606840678ac91075010659e88c7051e04342bd81f10baa21ec020803b061907c6123824d03e2223a01bc8db006e033c1fb844f10ca2cf446383f3092a117c292885105d222cc26e8201111e093446e83dd0865137626e8b2d119d13761988315131a16f201bc423006d12561fb845c815702b4055867c8007033c0d581ad0346229441d801b11b61b2401b80030416125426e810182022352364c485090619f64478b2f119d11462b084508ce319c44aa8331129d19c61a48333135919960bd810688e309fc238855a8827104c57242a788020a9a330c1cf079519761ed845e8cb706ac07b40bb8176005a02fc05f14b906be01d81ae8877135424f84b313e50f8e1b883e286a710ec55383528c9709f4263855a8c67014c3194645841608044a6448780ea121a319c41f0579187e12a8ab88c2b2a6c0fa449587e62b52248c4950922156a264c4c90ab612541b0458b882a0672244c48b0912156a2b3c16b0ace162c140413782ce01c409b45fd8a3e09722bac1670cb9144626184c107d112c61208a8a894b15a455e409f895a027a1f1c4c506bd0e8e2fe83a287af106c2ad43ab858a10ba124c4b104910ea65278140857715d41b983c485330cac1a189ee82330354069827f011e059408c8a9084931e0438c84a50e45004e17f8012804306040ee40138c8a05d409583af03d215e4058826506e60dbc17c843709660f5c12f82850cb605040a78103023a046408b86330032004c38787e90f0608e415d89cf12c200844e2401382b212cc21b80130492075c02381ef00c20ea4017864b0942085411c8429137a27344fd87ce849307742aa8299044607cc12483a98f02061c3a5424984921dfc3bc877b0852127c1f142498942085411c8615085227044e383770fb5004e0ac80130966011c030870d005e1c1430f8706802707742aa846704461c3437480130aba1bec37a871f0f5208b41d540138dd2157c38386f70de20ea42888248801b003400980608cb710dc13f80d301da035407c813d02ca075404785d70ced193e54c82248c971de430f877a857710a43f3404d809a0aea322c2ff03c50f8e4f289f506ee27ba1ebc3e307ae117231cc0e1020518d631e81dc8c6709fc15f8319017e125424881d90ab518c623483288c5f02c40f4462b87a20f6c22e461f8722127c53845db809201820a1c16700e2050a109c44b08b9051e2f785eb0bb617840a382128037006c067461d879a07a22d8c413086510c61fb83db089613bc218402187e60082203c4d1080d0f2e20f83ca881f103c2d887e106ca1f5a30dc47303c108be117823304761e52117c79b045e1ec2146c2f5051916c6207836b0b61103e3e687d106d21f2219fc40f08e90c96306833d067e0c944bb42ad87fe0ab220cc047083117f630e85fc8c330fd40158af88c2f0cd4494461593ea068c4cb461184621bca23dc5690ce211ea307c2dd08050fb61b58a8281971bf406587088677241c0d188ee86530ca454342a586860a92194ca3107d9019e0338af485ab0ca419d89ec85830b0416a460986860cac4824607834224622fbc8df034623922f4c95712c60cc44ad45e7815a0ccc48145d78bce175c0d5819f11e1175e2eb88fa8bcf06a40d681a11315106620c8a368bbf10640eb8a368baf068c476412d834e04b22dfc5bf06920ccc4e345bf937a0cd44db45bd890612aa2dbc40f0b6b0fdc21945b186ce1f4a2d5c70d0e3a) (ReplayFast.packedGroup 6 0x3e44188147019e006c0d3818f044618dc443820f03f61b9a0a3c28101b100e606c848d14ce0b6401c88af068a0cdc43088cd01f6228407c883702de033c00d81af05ad00e606c848d080200e45758860807300e406cc14703da057459681eb068e03620f5ca6710d60d140f541ed94ce0cb419581eb85d222da0aeca6711a60d0c17488ae828f0d341d885830d7600a60aa815d0052050206cc86b065a0d0c43088b510b500a60148aed01b100a60a3802903da0e641c383b10fb900a60a38b2d0256299c16c8029071608a431f86470bc217d4539828304c6099429f87a10ee628ac17282e903d60e8a141c1630aae1e3c24a87b907c2097c14288dd0f4e0884334879e845300a40a3838b08460ed411487fb101e15a423b42298052108c132814708f21e343da82290bc629ca114cb2d0a7e098c0a3838b0256299c16c82e505d211e41d1852f0f4900a601483b10f12061c3894147875e051c014878b075e061c38a4147965a031c0a381ed00022134196853f10a907b60f68323065a0cac11484b9116e0a0627b8a7c845314fc46b41ed965a05bc46683390a7e234a0b7cb2d050229f20a3cb2d018e0ebc0a381ed0f262134000816f114208a45968597091e07ec446428189ee08a625c88d3068622ba0b7c3b3075e20541408283119a140c40c414780520ebc1d883910f22061c3904029963e051c01483af018e2cb40b7826504521cbc39f884d00020c2c45082350dc50c2e1d783b30eba0a0c3b184f90a06234c19c88cc85070d9c07d88cc82df00a40b78391028e0ebc3b2428187660ebc40a83670672206427c88d282df051c1d783b10ebd051e01483b107320e1c0b781470ec2099439e416f87660ec43ad4147882e00a61d887cb05021d64132873b07661d4c39683af0eaa15b413187370a2e05bc0a3873302c6155c014822103d60a0a014c3b30ea61cb42b6851702de051c399822713ee17bc2f586550bc228ac1208757040200a2140c38b069908a61d783b307621d743af830b0ea907b61d783b30762205440b830b1019051e25f822903da051c14040d982aa05740a080d9018e00021d1c3a30402234c45b83e711950e8e421888d1116221c0808377074516fe1f083d508bd16f61b58a7a8b67116422d85108b3f01c42cf422581c208922d2c9270402246a2cec20b1295166e1ef8676826f16b409b459787f212da13ac05104e9050e1cb81428b0b16140a04095812a005a2c7c16d0b1d16361458633080d0afe0b482be8a9715542a58506882f0d941de43d7882a10ca161c41707ad087e10f82c28177087c05d4585843e2a82288c21f0a21046610f81188b03087c2d2406f843e01ba149c21f052515ee10f8a908aeb087c55641cd843e07322b5c21f1489146e10f851a8a53087c5004017843e005a1f4c21f07d1119e0d1896087b30f6423343df801a072c1ef84e3850a07821efc00d0396078c05383d903020f7c21985d688cf0f7c2194451922e068c492440d82b6114213bc16904ed092e11d824a87cf0cac20640e58aee03920c5cacb03150d060158a16854708f4151432987de196a02fc0df00bd027e260809e85ab214c453408f843e072c006808e859305a4164411586820b52040c115010100861b78abe801b008400686810cf6061c343402187ce1a0c0ef86890d060f9c0b7808d0042119c194868a87c7038c1f143e7801a1a0c2718304847f17f4133400d8a0a0bfc2828013001a0f641ef843307ce0f641f283df0ce619d433b852900e208fa0c2c1850302060c0ab81590c9d159e2b18574847f060411f85f68a6305ac318450587ca0f6422f44e3812e11cc01044ad88de0772125c4290959072608a8517049607242e885e4895b05bc23484ac89bb073c0f044d789d213d42ad44b18fc61afc1cb87d8884315542a58504867b130c2104325867a183415d8324895b15ac2f844ab814e07a2252c2f7060909de1cd827685070a0c51544a38aee07921dcc5610771120e25182370acd11f64da892288db277449682df13a10d2e4958933066224ea09ac38d0269044e089834a88af266c0e3892688a305742ad440d80560fd416d866f14290a761fa829c8813268410089c8880b080432b43698a9e151c2844193881a064a192c97d066627a215dc3630649028e2b1808308d210a4051423f835a181a10fc67f0d0a061c33c420382f60aea0c6c097137d039611f84c704fa088410f816301ca177c2ad4135822205a42b28369031a189c31186250caa17842d68a2b026a07f410184e2880705c42f643fb82e2135a1cec0f302810d2e0b4838d059106d61cf816903690b8e20d84c515c9001e1718006862b1124225855a861f25f41008950861b127c22842f18ade1432169c56f096d0b2e2aa854b0a190b0e25684af07d1021e2bb8086857f0e7423d42af81c20f3a155c4d108d90a8e0bc863880db073c0364291890e1a6a0e1c2f10c6501b603684570385001e58582f1055e001c0048af305790a3e26384b08517163450f41bf87a60f8425b41b1835a10220c5c01b0911052e1d98a9c826704cc2ce40ad890602b456d410d816a035c0768a8482030cac1fa8312817700b405d40b38106199a055c199032e0f6c1a540a9837e01a42984087847e131c286407d88d615a423e84a4808316fc2f44037885206c201ac5550832)))) (q (q (ReplayFast.packedGroup 6 0x10d413341ed88e618d40c6405180a20bda0b0c5ab06c1054e1a8815302c2042a0cbc1510cd9017e0cb8acb06fa142c52985d700be29344fe8171021607b416983ce80bf0eec0f0837d0212065c28585d7039e294c1658acb149a07a426d805f0c6e176412e856f04d50df60cb8acb07ee17ac1e9843306d20df424a43bb832e2b2c5268179145a15dc1dd8a5303da175a1ddcacb06a316dc2ea4197949a2b2c0cb81e106a2075c2e383bb0ae9171e0cb81e8846b08d43d882390ee1065e5658a4d02f228b40858351032e0f3c0eb83bb883a0f143154351886e175a15cc8e1035a2492111c2e9147904b620382b90566106c1114085810a04b42e3807506a106be0d783ba8bdb11cc04b81dc8157073c05544d381b20b0c269455f83d2078405281dc8287157c0a144099392102410582610ba62572229c1d308a517ae56583f909e6139c29385e301b117a62bb81e88bab0f4c1fb845d0866104620883c48b7b0d240fc43e187c216f22e5c7b108521eba1f3c0370852172c32c83e68b07277c10089a48ad315a42af880c893307e428a8190869302f42c14209869208241a3849885a70f441ee82d288771e042b686eb08761bba23ec9b508fa175416d89208bcb1b743a584290e91178e1fe83150a6611722f0c77d06f21dc22efc425155d0df62b781ea8183030405e837d03e915b63c086e908521dfa1d6c56f0a0d09c61d682710ad90a0628a82808bb30844265427d84fa131c18a45d5936a247a138c3ad04e20d144fa43b18ade0ec22e8c3d309c9133e13e84ce87a70f6c1e984328b7b0f5422e45b18e021f0c21487c08adb27841a389dc8147059c051456587a2197224ec74f0dbe10a43a84483874e281c571403988b600e21b3c367090504660b8811883b705840ed427f892e15b2046c27f011911262b285bc87d3166c1f440ad866a02b219dc0a706750ea60b883a884531124114402980521e5c11987b689330cbc24e89d8884b126421286428b231c6430886fe8b07030406740d1802a048c068434994e20d244ea82088297052c06c4575855e05dc025808d146d15b612881f48ad7012c51b41a784de069c134423b8e8a1d1c1b5874a846b08d411d878086770cec0d681a1132515761c383b7043908fe11f826e82c72b2c0b1455b8e8e0de439c45578e1e1c241cf86ae8a8b23e40d689ca8a47095c135811d0a4512c61b18a390b550e3612e826c86fb09ec067431f89620e342c186c480b30fd40d0805885a31eb41de87cc8187038413e84d1155e0b4406c80c3063d0d8637e83bd0e110c7e0ab836106fa0c7a00bc195002d14be3d583790f7d14a62238a7689231a5c2488692871301ac1c4451983d610ca28bc3f708a913961fb845e87cf158c27242c587ee2a04315853d0a6e0b12054c3e7015113be29f83fd08ab0c5422e41c188aa07020edc0bd03b513ae22d8459088d070612a81c089af0a0c53040f78aee03da000c0010529065e025819682e705cc0a044cf888e0362266c56f0421132e0b1819c899303640b18447033912d610b80d8893b0d14104434984120d245384491806208240ff86708297052c26683e8891b15740a1433386660d2449a4489850602fe05f8a6088f3244448a8331122511de0b8814088e311c41a28347137911c64dc83491399118e1a1895e888f133c26583e8886b072c006827f037a094c29480ce886315bc0e5800d09d60c2c10f433982e20ce220bc25304cd100e22d83e88803094c035801887cf094c06743c58a6e14f406c43b589e2140406c435b86ae0362028c05106b50ece231851907d10ec62888506875f01dc03a868e81eb03b407a80ce82ab055422e43ab8a9e151c28341558a2205521d1c3ff05d2117a1cec0ef01fa033a1bdc11b028108c61bd87250e4e08c43c0425b889e12720edc1db03ed071612d81c48723090c2bb8508861f0c3c10581ff135d0e361cf838b0d790d6e1ad8aa8870f09f407080ce834f05cc0d3408d82ee0234067432b87ee16c213ac5710789013e04781dc8097013c02580ce8427029c30e42098412084c4bb834312c9084e195832d12d908262a2898081ef131c223402787e607fc0138acd041219442e180f6839b0fdc0e68212837f0ff40df845c8003000413a42c380020b0a1b6c00109ad0d360008614867300041ce431580020c5219bc00108050436000810c8647000450440ff800203fa054c00101510c2e000847085ab00042c842d1800213220c8c00103210b1600083aa8233000408c428380021242140c001091108a6000843084230004325420f80020b42079c00101e507b6000821083d7000416241db80022a6a0d3c0010bd902fe00080be82df00042ba4045800201120b2c00103b5058e0008a6282bb00042774155800215aa0a3c001141502d600080b481b300042ad40cf80020592049c00109220db202dc5110a1100e600081810a6614e422c8a6307d1006e1ee83d50865000e1ee84b480030004001400584ca07a2000c00101b20014049801a805308ec3ce4005800a016c0b18155028e042a002c0d909f20fe425a80d909f210d2000c00100520ebc1d886b10e2a0e34389400181b20ebc1d98039065e0c8c0678001000a1004575886280030364067803906460cbc00082d5109d033e01c832b06460cbc06c81630aae216c45880fb1136) (q (ReplayFast.packedGroup 6 0x71406c4031802e0294006817700620c2417e837305fe02dc56e8b17147a11842df83fd0156023407f83190c7208243dd802908f902ae0ef8261152900c600b80a5159600c4046c40101e900c600b800d0226077c54a803104c21182018c1770c7202ac0ef85d70b2a023412d8030822700340bb80170c72053422783a3014a044c2df8033018208fa089c01703c2074c00681770206038c31c80ab089e2b2c0c182fb0566165419e815508b609ba087c17703be02a202ec7af077a1f7a00bc01706e610dc00b805d01bf0dcc56b405d802e0bfc17e800d061202940bb8acb147a11842df80bf058203fc02e80df0db9017614c805d071e1eea06fc7010e0a1abc1c780770695025656583150129030e27b8436802f005c05acad7011b2b2c27a84e909dd01762ac8544802f2b2c052801701ea0174046843707ae02d456580c303be18b453c40c394ea148c19140b5886e105456580a501ea05dc05a81dd14ea0c8c28e851f02520024107408d9596029400b80f5021e031c0068aed018611841f082e5011a0dc41d5831d024208c414c87cb0f9a1aec3e78569022502361ba805d0186118415e862b002e2b2c05280f5001a09bc0ef808d0331030e00b8aed00ba2b2c006836301860dc42b7854b070612940ee82d105320d82061c01715da017456580a501ea00341b1837501be0bec2b281db03ba14f406141dd83be18b451b40c38c360d84061822f046a14ba0edc37503360d5c1e240df86ea0604565830108b6116421a80958a7a14dc1e281d70129017606f805d07a6125202ec00d00ba0c042f681dc80bb029400680df055e0b640ed81770136175c1f983e10182155c02e42af801a037c56580a5002e03d408780c70972175c118c70f0e121abc2ab82c883b7101c147837481bf005c5658177014a083c00480f5021e02d400681db03be09842b9812901be17440eec5d7057d037e28e817705f60b941bf80df06e210dc2eb86e90e0a1c3438483eb0d5d076e00683630abe076c2db854a83b710dc1be40df817e145426b4017801a05dc08180df07a60f642e883a305ca005a06fc1770b2a040c2a580df0aee15bc2af862b055d037e0bb85950756152c08180df0c722b2c05285d903b607742eb82bf0063026c16c82e900621ba2001c3d1000503fe28e8120811b177c50f406f8462156a00bc03300dd00361428acb014a023417f837303c203fc07880fb147a00cc0e5800d002d0236142808c824f075c25a408d81e207840468267024e093c12b826f039600340bb80a5159613841b884f10a020ed427d82d50616186c237849b08060c02270c0f103c20234133824f082e0294122864f04de07840eb8245042e134e56583c480630fcc018421d847a087454584930ab9017637484e100ba160a018c03100ba04ea15fc7010dca1abc38582bf0e110f1e1bf8537078d0af6029841f05f60af200bc0170489048e31e81dd0bda15f208fc3790b51005e1338253023e048c12780170c9d09762a785470bc508fe0f0825d047d0de626983790b95134e3f084290fbd11ae1ff8b16857f11ac15f4455959611520a7c28309a50156019814f028201542c244e1921a0804479421f843e1444185432789c20c9a2b3c937035a238a2acc1a90356242a2a4ca9504c214aa092c47f0a3a049400c44bf80c62b6452a81b888a7114c06c44bd93f626f223cc26100310a6623c8559053101ce039869c88d3020c2348566881b11cc04b840c897701c4395407580ea1a3211ac2350a8910d62a48434846b08d417082b888e311c447f42c78bf218141634335876e050209fc97913e20cd44f34045827e04f4022428d80920a3220dc41b154510ee2a4843b155111d63e784290fa10e9617e83a4872b12f425d4353897e0d4a1c7c38f0f960e5435d438f871e0e8435e440d84b21034067409588ea0362048c09101290896112824485830b04591447582c611d22b0c1eb1501096606782590b790fce1fa83f307de27822acc1ad08e111e647f81ad08f112c60528aba894b0a0c18e42998532275c19689e088f327d44ee833113d511c630488fd065a240216ec9dd12720b744f1446385ca1292223c77306f21e2a21dc54f0aaa052a06ec32103ee037408244358a9e15542ac814a818303040fb44278bda27fc0c64409827a05321e7c08f03c10eee0b8814d02810cce23c83330c2e24ba014c0290b210ee60b6859e82a7054c36e43af959603d2164c56105910e362238a8a85231a941d782908133004404c834886fb175c1b0435182da0ee2186c47112ae118c4b1405582b2015211ac9bb035a23da0bec2350dfa1ba411b870c80bf017c317817d05fe017a169c2ff03d10b2e165807700ea1a42165c6c700e21aaa124c6950dfa1c0c298870a835f02c40f482ff02fb05f42b8846082a71a5403886ae825b058c2b5410b8c6604b202fc153059606bc52e805f01c616ac0858360835f07a4085c15305a6099408581bf0a15042e08482d304ca12cc02f8a3b0b5603540bc810b01be28b40a9862b08c2067416c8613087609244f9890913b627244ca870d0e16109c0d742d3945a054c0848a4d05a6142c529853f0c6e06ec1c642d3947628b402f82d30a7e16ac38686f10dd208b420442d382f2017c258870d0e12155c357870f0e0a05a418642cb8a1609ae29f81be84bb) (ReplayFast.packedGroup 6 0x97c006859b0122003c078806904c60394068805506d1034606882ed091e124c251850881eb01e402f40e58a16294c52880d080d305c413d811b00f2034c06a80a900d20ce402f40a98b3605bc2c0408b89fa13b428b4079823609ec12f807901a603541e780f480f3046c23b406d83a60cfa033c15702b602a2014c44d0051013e22583b2807b005400481bd009d00be0178a1c80530ffc173845e803b029c2ed400780da2624003819f0342068c4d188f5042626ca003c0290b8216642dc80e501160ba41ff82ad162e23d44cc801d000e026c48e806315da01e44aa81311361001e15688f505d20ffc58b89990116181448e830305d600f44d480071356019c16f89b0807b00f456f89b281cb24744d380290b8218044d882e105dd00a6006802913660fdc03680e50682269c1748303162e17b40f140e5805226cc48e83f7112a071c4cc852b0a7a14dc09d4029923a00a404589a713620b84015806d13120fbc15085fb0afe039447a814f13460ca40d2895501f226ba072c02b07de0a84301859300da2cd44c4408b923a071c4cc82e908d500a61f78029123901b60aa88950302075c03689b3082a03941fb808b1501039609788f500da26cc2d180a7082a2a040f481cd01c904be03689b302aa075c44a805700be10dc0e6832280db05540e7899900da071c48e406d825e23d40aa81cf1332072c03d85b90b9a16ec2bf8177134606b41f788971126247403681b90792110c21f842d02e610aa0bbc91d025e23d40d683ef02aa073c4cc81d7112a071c01485c10c0200f40bb89a913fe085c1e2412f808e05540e78999029e268c0d5812f143905ce2b184d9087104be4d1802d123a25540e3812e807b0fbc008c1ad007a00420aac18103c2055447a85dd158e0f441ed823d0a5105560aa89b3079626a40b9850f036105ce0f0891d112a071c0b9899904a609541438289025905de23082d905ae0ba44d34173838e2a544cc4161898e0eb2036c06500c626ac036899882ab10542da414f814e292a06ec14b01b9053620383cb051500ee01d81a10021045e08b82fd0009045e08b813482770fdc28c4135801a0c0a093c18d0bda11cc1ad863c81031cb435187670f121e34040876e823f099404f41198aca2a02085c10b155d045e13282d28227008c574802880a3057c0284105801a292c082407380e61d32082c00d07a2017c082846105ca06bc182809f02f2078c0c68ae50bb6038c0168106820b003422d862f060d03fe4918207127503c60748118819725744be897b0a162c02052c00d06e60c1a04fc00d03d1022e11481548113187c229406f84521252035ca4108fe09b2030c28512c500a601181888023007432f4001962e018456e852b0a6e14f458b853f0802113c0c18021078a133c00885b3041201ac0c682f908360b0c000840f06ea0a1c014830f088d01ae2278183152e12a4007843b05ed00462958401148214f429b844f15ba060c01083c5099e00442d9814f002a063454b406188e6152417d81e480230a0c0a5831a8017002c008806080631f3c3d687c50a621a9a010c53d0a6e11640a5400d9596029c035805f001a00841ec806b00de05dc01883a880df0034044808b0af62a32035c021001a10dc2818409014a03d40b9405594de165c27982808043029c02a8021014a017c0068177006303ac0184055801a008406a8177014a0432010c00d0752003402a802106e60d8c0068177044e090c12084fb028215342d4806f0bc100860bb8021020a04241428a6c804300340108055829a05ca010c0f106c600340bb80a5050a078419b80cf034e091408b802100260dd402a8b390a7614d409382aa80ab0a14113800d0026047c17d8223050a09c40354021850a07840788177014a033c1228185001a04740d3809f00420bf41df82d5052e032c15380030a6a0e940938054819728f407f82090156044a04fc3750602134430d83c4806304f4067400d9596029c018800d00bd023628582f1096d00c601882e9147a00c2037c13b035a0852018c0a7001a00c421b8177003613e403780eb014a033c1e6800d086e136c316858b082e16dc2af406f95822a3405f83250ef21d140c3870480630a14052800d02ee01bc04680eb019e032c0758177019e0784122841700610236052800d02ee0414527803301c2027c006817714da0412037c0a5001a05dc03780eb019e0234065c4db0c5a032a06ec2c30529032e0f0826704de105c12b856f099612b42af843108410236052817700de03ac067800d0196091450884d1084a089426e808c8197089c0658135081e061c2f0406f844e00340bb8ac1020a293c01980e100de027e137823f013e0372037c161081e01bc19d83790ace13740e3899c8197169c06541358476156a094c1a908e1036e06d835282270b742c4846c821f1abc36184290d8103fe21b85b104e21eea035c06b0e0902de0cf8942815711d4382400d814e0032018c26f04ce15c412b8030812b1bac38886f90e321c5435881350e250236271828504de099c122853d0a6e00c6127803080d71eb43e687d10f9e092c3e24031824e193a00bc53d01290036018800d06e610da006c031002e029403580170062113c24a8add001a05dc2ca84ed0b6e0f12035c0ed086e13b427e806b04f2043a035cacb03c20f4c07a81d300d6))) (q (q (ReplayFast.packedGroup 6 0xa1c14480cf00e6118424a82e5001200f4126825f08fe02241ac80930266175c01981110412124437087170d621c6c0a187128013113c1d1800d03d20234039838900f60a1c00c800904da04340a04073889e0e2403d8287019e00341308019001203bc0f181d314b614dc1c2828909a60d6404982650376073c0d9810d041202541fb845b0bae01cc38986f903921b8204ac265001a078c0e7844f03062c5c2888015028a175c04a408d801a07a4227810500be11741308a1b003100a62b88540800705e40b9810702be03343108a4907ba02fc20e83d10b46015c0c780c1011a103c1e883dd011a000c187878101960e54014876b0f1a1bac11983e682e7011c01f416f933e071c49d40cd82f2038406640bb801a166c0718a3906ba041c0248a1b0175010e02182f68133081404c416782f60e1a0b2c3f1054900ce1d781330065043e1fc810f086503ae0b18a3681d303ac07480ed00bd04b60b2812c82c3004c316415d87a60c5a0adc4ff025e12ca08ec11d02ea0502008c3f708c2159426f801080df153c03782208027004c08b846082b3139c2cb83f909e6122c29380d88097012c09840b3842a1de201dc03b0165055e0ab800103fe001a0abc2010b3902ce34f87710efe02cc3bb415588ae082c4a38153838e243a0a5c451033e06ac48c404f9596013a030cacb00c101e6565807880232b2c00840459596011206ecacb01b9049e565812681132b2c0444147959610320a2cacb0ac104b6565812c827f2b2c12e40bf959602fa09dcacb0bb104ce565839c82632b2c265404b9596012a049cacb012500e65658038825f2b2c1b6412395960c52086cacb0219047e565832282372b2c0c841119596083a087cacb03d5036656580d8819f2b2c067410183ae1062063cacb0911028656584c881231a9c3a280710d75020e166818c802b05fc13a811705fe0054142810105f215e40f1862d01f2031c13084370b3602440a9808281232b2c2eb81d7012214dc27584ca81071abc38186f70d2a059c041811102660282079c34501e50056174853f0af205fc17f811705f20404142811b002a048c10a80ab023e043a091c2e90a7e046c080856d04e21de208fc30d019202661038000802b2b2c130859b002a116422d853701320d240ec84cf06990266565819103e6075c1c640159596126400a80988237040421b41158e9201c4360410182fe0dcc13a40f7805a182a07ac0f701ea2b2c263810081ef2b2c26380f7020314fc1e285b7020103de2bb827d092a06fc07b41018482058407b80f584de015413440f386860002078c00d0521019e56581cf03820784143828900ce04b2072c00d03c501ce16580730d6502a6233893e805300a408a8347065e27a204dc44d05ca117a033c15900cd021e04b81ec810b05e410e406f8aa601ba028c55500a101ee22781d080df125c12c406d8f061a7c35a8729091a1dea030c3230ca50166006830680a71dd43a181870e01013e22d851b029500ee34f80710d6900a608a813e8023146c0a340018002245405388eb0076260c0d680110e0200a4072403b8002245405388eb013600a44b683f510d20fdc03783d712fa251403c81a100760b6417d8459056a2524162853700da0c8a01dc3f70a0a159426f804f028d000648a80010043118408f8290800302a401088eb0352089c0088983122a0b9416c802912da21a402f8079058a116429b8323000225240e3852c80030fdc000806c8023245416c802912da00ec0d680110a5a18640e381fb1292018400340218b3600a44b6802b10d201644c1891500f625bc024828d00a6251420581a300420c1c18282d905ca0bac4c0897100ca292c4b180850c560c9c4be8ae712ee04041bb82c6810b116c22c843b07890086146859b10d2021417c8a21069e2c84010862a810b118408b829080f700a44b68059130601ec0e3894913020b8417785f90c0617ec2e285c30afe292c4b1829f00b2260c014896d030e29640fd822d000e064c106894480f701644c1807b03d2090c2f2407b805225b44b181ab010e14b2030c1cf04b500a6030802912e1018603d806105d21d0a03dc3ff122a071c4a482e9162d0186042891480230fbc01d807b12de00440e3894900c21372043c2e1130101ee33089490796072c02988eb01e2260c0e3807b0b7217341d381c312e1014e078898300a6107c2ee8ae5039e06744a48915038e029c2f281e906e2021a078c86900b20734329819b0646057402f405980b22b244b64059814e03c402c81e281e310dc00d80a7001625f40788437014e0b8c1c881e881e30a6c4b783e314c225dc15d814480b310dc05380a506e20dcc209830505ca063201dc94500b20fbc01d408585be260202cc94501e224540e38949089e0e8c4b68085144a0162078c2d9122a071c4a4846b01cb2604170896c81a307ec003406f86c6015c02f83f710d210cc293841100dd02a652589628123099c13682790789013631e85ed009a048a045c08b097a2732045c08b13860cc44dc408b93f60cb44db407f801a079a012c02500fd01e61fb862b011610ba034c4a709020a4a02ac17106f6015406a80d301d60cdc04784e280ab03540698079023609ec0b8800d0b3602a400780f501e2015414784c71512128c286405584f6046c07a80f302e201e406980d50152) (ReplayFast.packedGroup 6 0x1440fb81f307c2098404f4051817201a405e810900d2199401e40498092150403483c300ce004c07080f7020d0126034803f80be00f6024800b00b201a401c82e5020a027c27f8287051200f422a8051007e041a024c03901ca14dc29e805908b2116c00684730092011a00ec01d0e1d0036239809700b2003403e405b8b36016a001c00d000501962cd806480ef00340484033801a00ca036c00d08c500ee006803a80bb0034040404f8b36013a02ac00d00d9011e2cd80dc8087166c1d84031801a00c2020c00d049100e60068304805b0034351401f801a1a7a00ec00d0d2a1abc38480410db9001600282030039001600f87df001a1aa43e78039000a1b041cd802d0fce0d4431285ad0efe045409c402d8fbe1f3c00286c1073601a400e802d0faa0034354804304c21e8c07a81150efe1e6421e85af059d00163e7801d001a00143f3839900aa1e8c28986a902da00e4139877e80871dfc00e870b045603d43cc402d82f20dc4016403982f2007403487cf06c60d943ea802d898a00e200fc0430f5d00763e787e500ba1b0402387af003a0fb43ef401d8efe017436080470f5e003435487e500d21f3c064823706ce007c3ea8309005a007418840478fca011c3bf82390e15011e02e86c10fca1f3c04487e7008e1f7c22486250b5a09843bf82770f45011e04487e700ba1b043e780150e921f041d08077008d022602e87e500d21f3c292849f001a1aa408a84b3124d01763e787e500261f7c1b580890fce099402e40898f9e1f9400987df06d6003435483990b1e29ac28987af04be1e8a041c0130c5101f617c8462808700343ef807d0d8200143f380430cc501f63ef866307361f3a03dc01304dd01d603183ba80e701a4576826b000101c6034800880870e643e740358252022a015c06900bd008e09f83fd02b5006e02182b88007080c3a2800304ca018c3e7801b0e361c5434b852107160fec389401b830e1de2001c0030d661ac40c386b68007078c011812b040600d43ac86ad0f9e2034232831f00e205a407a879f0e36090c015805f0006006c0a5402b901a1f3c1b183710056200c15880da8047090c011403584061f3401a87ce80df11fc320826680d30034525401189ca0f940084023804616d42db84c309a5008e2b781e30046113c22c8123089a131404383028047166c0f1856f0046141c2d980a50a15008e299802280b715dc02d4041873e0102022c4c10935010e0d581a911c900ce0198043008900060ab82070001019e526819702cd0196149811e80c703a406980d502e2003409e80cf011e078a011c56f0045013e22c804e80c30f1c1c0400b8956053c005404b8512099412f811b03f20f5427f400b801a002c07c80b500ae001c025837306de004c156806114c20824055806308c20be438287d10d761f3c3e280a30d4d018e22080b280c316fc00a83e0800f10dc2db807909da134a000c001000e07f40ab404b801a078c14480ef01fa0c1c18282e50012109c04b806f024d011e1428922804b00942d2404589761a82021c033090e01dc34c4041877219ac0a481370c4900d60b4839f08f6150c0da4023895e087a00dc0650036043c29a81588037029c00d824303d1006e00d83d30b360fdc02d4021814e002c0168a1d008a035a00dc01b014e002c564836301f213dc1b9850301de008c182804708e600d454481f700822a2456480a708461da4021815700421a5c38a807d0e2d011e053837108260dcc18280a503e2025c231404380861da2020c0410042009437440438d461e2c03e878c807b0124021403981c602ec1af40338d7201d4359402b860a020c18340278116009610380d080470dc45304021816e067c21b84d5004226144a08027131d008621b84d5013200ac1fa8021000e24f4056898680430fd404c80210002179c4c84021886e1354019401f921e012c111895f12ae0b8400f802111d1007e4ab852d035a007c4b040218046029c010890e8047008c01283f71592255c16c8009007a251a011c0630072011c16c8022808f019c4a3890f038e04040318961008e0ab4030856508c2112c226819d099a26d424e40398202018c0338947008e01a4487813f07fa25840c78181038e01cc0c58131099e11344ac8039093a0b7c4af4039807212ca039c539096501a609f80470276019605385e880c7029c2d18a890ca607340eb85e904210186030845e807b00ac1fa809b01ca25644af890f0396019422281c70372120c25f85cf07261804189402581520ab401e402380ce251c4878023000225841f7895f004a17e40b28068804b257c02381810b9a0ab44ab802508b6116429e85370142075c0754025838e018c07980af004a055c095826d04de091c1288289036e072c0754069855a255a030c3f712c20f4400680610152177452481cf128e03d40a985e480c30ffc4878021007b0b64172890f12b200f4025c1c70012251a01ec90f12be255c1fa8341053a044c2dc830d072618141fe853f15c614ac4a3401f92ae007c16c8a3312b20b6c4af401f807a00044ab83f5003e015c15085ff0c76012c1ef81a100be01e449f85250a6e194c186806109aa01a2025c957001200f429681550c3100f602b80c300bd00ce242802b0809006613f854d00950026046800d03c6074c0e781e9089e0e8c03d83890376)) (q (ReplayFast.packedGroup 5 0x7d400080330031000e02c800309620392001c0850af2000c002824f03de075c072400582fe000c10c80cf03aa0392001c00f01ca06540098003005e0a8a001c0e503ae075400b817f0af2003c0788005086e057400180c70665001607880e503ae003c0028019001602c200cc01b0dd100160028000802f05fc2bc8a1f01ce134400b8251092e16340a3814c802f287c07384d101b204b40cd824f0515003e02c800d801a03ec0148083001b0084184817b002600341b980ed00a6003c23081350552058407881190b7e159400d831d052a005c0c68b1d00fe0e3c130834b01fe017200bc5bf01e204d417980cf076e0094374400f81be0036010805e800b04fc0024007801e01640038009013e15cc00b800d01c9005e15b82f5009d003e0078008800b00140978ad6801f01a402c853f000e003c04b807f04c2057c0a8803d000a14dc22d8459002e040c1ba8b2b0086019407a85d30089003e003800f08e60392007c5370a7a016422d845900da011c00780e5013e11e4026401780b2039400b8007059a049404340178c560f8402c8069007a16d402f802306ea0eac172812080130014011800708c20be40388009007a0ba4172800500f201a4072800d010e0d5400e801b006a01da004c00708c20be401e806900e9001e00f809d00720014003813505d20b9400f8017002a0f841db801900d609b406282510012009c10480030f9e1e14016872d0d6e11a43c04027803e005c00c8135002a09b4128800907c20edc172806b018a01a4190810b0055006602580b9004d00260028373000a007c09a82e5002e00541f083b7070a0f040348009077e00c40028069001600dc2eb821b003100de38686dd0d5e1c1c38784a1072e05ba018c135002e005400283c1003e0f841db83bf08aa03642a881d9019e03840604017803e00dc24983e1002e00c201bc135000a0efc03d853708b611641f481630063001400580690bae0102013c0050782045c1f08334803f00e40138005003e0dbc015c135002a0f84172802b06320c7423f811d04d900ae09a801505ca0014030801306e601543c040278072007c03d8039022e00ec394401f807204d4172826b003e14dc00a806f00d20004002807306de2cac0138030803f00e41358069000a009403983e100020dbc009831d004e01da002c005086e06bc00283f704d601a419583d300b601fc0068038800b001403f8069016200fa002c26b009201a4015803d000a000403180b1005209ba002c00500d20232002c26b00d2142c3c0802b007a02c4002877102fa007c0b580570b0e17bc2f985c90b4219343bb85ed031e00dc37440498092) (ReplayFast.packedGroup 0 0x70012045c034853f0052027c1308015001a16fc008800b0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16187 : (runProg 6 (evenMask 217) (s16187,get4 s16187 0) p16187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h70 h76 h82 h84 h86 h88 h90 h94 h100 h104 h106 h110 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s16187 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5839 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1297 18),(R u113 Z2575 113),Z3639⟩,⟨⟨(R u15 Z308 15),Z6312,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1629 u30 30),Z2912,(R Z4298 u86 86)⟩,⟨⟨(R u76 Z611 76),Z6847,(R u76 Z611 76),(R u76 Z611 76)⟩,(R (R u104 (R Z2077 u100 100) 104) u120 120),Z3116,(R (R (R Z5268 u36 36) u84 84) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7169 u110 110),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R Z2343 u110 110),Z3321,(R (R (R Z5549 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5914,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1390,Z2645,Z3756⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6472,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R Z1735 u36 36),Z2978,(R Z4817 u90 90)⟩,⟨⟨(R u79 Z657 79),(R Z6974 u70 70),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2135,(R u127 Z3166 127),(R Z5303 u84 84)⟩,⟨⟨(R u18 Z973 18),Z7573,(R u18 Z973 18),(R u18 Z973 18)⟩,Z2366,Z3397,(R Z5656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6040 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u76 Z1430 76),(R u49 Z2717 49),Z3829⟩,⟨⟨(R u65 Z449 65),Z6600,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1817,(R u127 Z3045 127),(R (R (R Z5154 u36 36) u100 100) u120 120)⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z7058,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,Z2152,(R u63 Z3234 63),(R Z5371 u86 86)⟩,⟨⟨(R Z1071 u86 86),Z7666,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u104 Z2498 104),Z3495,(R (R (R Z5758 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6148,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u94 Z1530 94),(R (R u118 (R Z2803 u86 86) 118) u120 120),Z3874⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6719 u70 70),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1942,Z3091,(R (R (R Z5201 u84 84) u86 86) u106 106)⟩,⟨⟨(R u79 Z752 79),Z7115,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2241,(R u63 Z3267 63),(R Z5411 u86 86)⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z7767,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,(R u113 Z2534 113),Z3589,(R (R Z5784 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5846 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1304,(R u49 Z2597 49),Z3666⟩,⟨⟨(R u79 Z328 79),Z6416,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u94 (R u88 Z1647 88) 94),(R u113 Z2940 113),(R (R Z4514 u36 36) u100 100)⟩,⟨⟨(R u76 Z615 76),Z6877,(R u76 Z615 76),(R u76 Z615 76)⟩,Z2083,Z3120,(R (R (R Z5273 u36 36) u84 84) u100 100)⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z7331,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,Z2350,Z3327,(R (R Z5567 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5956 u70 70),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1395,Z2665,Z3761⟩,⟨⟨Z406,Z6492,Z406,Z406⟩,(R (R Z1760 u100 100) u106 106),Z2989,(R (R (R Z4865 u36 36) u100 100) u120 120)⟩,⟨⟨Z669,(R Z6995 u70 70),Z669,Z669⟩,Z2140,Z3189,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100)⟩,⟨⟨(R u18 Z984 18),Z7604,(R u18 Z984 18),(R u18 Z984 18)⟩,(R u63 (R u15 Z2417 15) 63),Z3418,(R Z5699 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6068 u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1470 u30 30),(R u118 (R u113 Z2727 113) 118),Z3842⟩,⟨⟨Z478,Z6620,Z478,Z478⟩,Z1894,(R u127 Z3056 127),Z5159⟩,⟨⟨(R u15 Z732 15),Z7081,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2156,(R u127 Z3249 127),(R (R (R (R Z5379 u36 36) u86 86) u100 100) u120 120)⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z7681,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,(R u49 Z2514 49),Z3510,(R (R (R Z5768 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6166,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u63 Z2814 63),Z3880⟩,⟨⟨(R u76 Z593 76),Z6736,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u118 (R u104 Z1962 104) 118),Z3100,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100)⟩,⟨⟨(R u15 Z762 15),(R Z7133 u110 110),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2248,(R u63 Z3272 63),(R (R (R Z5466 u36 36) u100 100) u106 106)⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z7836,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,(R u113 Z2540 113),Z3613,(R (R Z5788 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5852 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1363,(R u113 Z2622 113),Z3697⟩,⟨⟨(R u79 Z341 79),Z6440,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2952 113),(R Z4761 u106 106)⟩,⟨⟨(R u15 Z621 15),(R Z6891 u70 70),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2096,(R u63 Z3127 63),(R (R Z5292 u84 84) u106 106)⟩,⟨⟨(R Z940 u17 17),Z7387,(R Z940 u17 17),(R Z940 u17 17)⟩,Z2354,Z3357,(R Z5577 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5992,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1401,(R (R Z2695 u84 84) u120 120),Z3765⟩,⟨⟨(R u1 Z424 1),Z6552,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1765,(R Z3013 u90 90),(R (R Z5066 u84 84) u106 106)⟩,⟨⟨Z689,(R Z7013 u70 70),Z689,Z689⟩,Z2144,(R (R Z3203 u30 30) u54 54),(R Z5341 u86 86)⟩,⟨⟨(R Z995 u24 24),(R Z7629 u110 110),(R Z995 u24 24),(R Z995 u24 24)⟩,(R u127 (R u79 Z2443 79) 127),Z3458,(R (R Z5715 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6088 u70 70) u110 110),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 Z1480 94),(R u113 Z2738 113),Z3849⟩,⟨⟨(R Z485 u12 12),Z6664,(R Z485 u12 12),(R Z485 u12 12)⟩,Z1918,(R u127 Z3063 127),(R Z5173 u106 106)⟩,⟨⟨(R u79 Z744 79),Z7102,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2212,(R u127 Z3255 127),(R Z5388 u86 86)⟩,⟨⟨(R u88 Z1158 88),Z7745,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2525 113),Z3531,(R (R (R Z5772 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨Z261,Z6256,Z261,Z261⟩,(R u63 (R u15 Z1563 15) 63),(R u127 Z2850 127),Z3886⟩,⟨⟨(R u76 Z601 76),Z6776,(R u76 Z601 76),(R u76 Z601 76)⟩,(R u104 Z2004 104),Z3107,(R (R (R Z5237 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z7151,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,(R u76 Z2278 76),(R u127 Z3293 127),(R (R (R Z5532 u36 36) u90 90) u100 100)⟩,⟨⟨(R Z1260 u17 17),(R Z7845 u110 110),(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u49 Z2549 49),Z3617,(R Z5800 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5871,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1381,(R u113 Z2633 113),Z3722⟩,⟨⟨Z349,Z6448,Z349,Z349⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2958 113),(R (R Z4785 u86 86) u90 90)⟩,⟨⟨(R u79 Z646 79),(R Z6929 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2130 u106 106),(R u127 Z3151 127),(R (R Z5296 u84 84) u106 106)⟩,⟨⟨(R Z965 u84 84),Z7422,(R Z965 u84 84),(R Z965 u84 84)⟩,Z2360,Z3378,(R (R (R Z5614 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6012,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1409,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3799⟩,⟨⟨(R u65 Z440 65),Z6572,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1812 u100 100),(R (R Z3017 u90 90) u106 106),(R (R Z5148 u36 36) u100 100)⟩,⟨⟨(R Z696 u30 30),(R (R Z7031 u70 70) u110 110),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2148,(R u118 Z3214 118),(R (R (R Z5363 u36 36) u86 86) u100 100)⟩,⟨⟨(R Z1046 u17 17),(R Z7648 u110 110),(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2477,Z3488,(R Z5737 u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6120,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1492,(R u118 Z2787 118),Z3862⟩,⟨⟨(R u15 Z525 15),(R Z6692 u110 110),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1924,Z3080,Z5179⟩,⟨⟨(R u79 Z748 79),Z7110,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2225,(R u127 Z3259 127),(R (R Z5402 u86 86) u106 106)⟩,⟨⟨(R u88 Z1165 88),Z7758,(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u113 Z2529 113),Z3560,(R (R Z5779 u36 36) u100 100)⟩⟩,⟨⟨⟨Z268,Z6276,Z268,Z268⟩,(R u127 (R u79 Z1589 79) 127),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z4216 u36 36) u84 84) u100 100)⟩,⟨⟨(R u76 Z606 76),(R Z6825 u110 110),(R u76 Z606 76),(R u76 Z606 76)⟩,(R u104 Z2058 104),Z3112,(R (R Z5251 u84 84) u106 106)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z7163 u110 110),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2302,(R u127 Z3300 127),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106)⟩,⟨(R Z1286 u90 90),(R u113 Z2569 113),Z3632,(R Z5818 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5842 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1298,Z2594,Z3641⟩,⟨⟨(R u15 Z309 15),Z6328,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1630 u24 24) u30 30),(R u49 Z2920 49),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R u76 Z612 76),(R Z6870 u110 110),(R u76 Z612 76),(R u76 Z612 76)⟩,(R (R u104 (R Z2079 u100 100) 104) u120 120),Z3117,(R (R (R Z5269 u36 36) u84 84) u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7171,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2344 u110 110),Z3324,(R (R (R Z5550 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5918,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,Z1392,Z2647,Z3758⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6476,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R Z1736 u36 36),Z2981,(R (R Z4819 u90 90) u106 106)⟩,⟨⟨(R u79 Z658 79),(R (R Z6978 u70 70) u110 110),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2137,Z3175,(R Z5312 u84 84)⟩,⟨⟨(R u18 Z974 18),Z7577,(R u18 Z974 18),(R u18 Z974 18)⟩,Z2373,Z3399,(R (R (R Z5669 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6052 u70 70),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u76 Z1439 76),(R u49 Z2718 49),Z3830⟩,⟨⟨(R u65 Z450 65),Z6608,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1885,(R u127 Z3049 127),(R (R Z5155 u36 36) u100 100)⟩,⟨⟨(R u15 Z726 15),Z7062,(R u15 Z726 15),(R u15 Z726 15)⟩,Z2153,(R u63 Z3238 63),(R (R (R Z5373 u36 36) u86 86) u100 100)⟩,⟨⟨(R Z1072 u86 86),(R Z7674 u110 110),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u104 Z2500 104),Z3496,(R (R Z5759 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6152,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u94 Z1536 94),(R u118 (R Z2804 u86 86) 118),Z3875⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z6726 u70 70),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u104 Z1951 104),Z3094,(R (R Z5204 u84 84) u86 86)⟩,⟨⟨(R u79 Z753 79),Z7117,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2242,(R u63 Z3269 63),(R Z5413 u86 86)⟩,⟨⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R Z7812 u110 110),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,(R u113 Z2535 113),Z3591,(R (R Z5785 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5848 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u18 Z1308 18),(R u49 Z2598 49),Z3668⟩,⟨⟨(R u79 Z331 79),Z6420,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2943 113),(R (R (R Z4578 u36 36) u100 100) u120 120)⟩,⟨⟨(R u76 Z616 76),(R Z6878 u110 110),(R u76 Z616 76),(R u76 Z616 76)⟩,Z2084,Z3121,(R (R (R (R Z5274 u36 36) u84 84) u100 100) u120 120)⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z7340,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,Z2351,Z3331,(R (R Z5568 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z5968,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,Z1396,(R Z2670 u36 36),Z3762⟩,⟨⟨(R u1 Z414 1),Z6536,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1761 u100 100),Z2990,(R Z4869 u106 106)⟩,⟨⟨Z671,(R (R Z6997 u70 70) u110 110),Z671,Z671⟩,Z2141,(R (R Z3199 u30 30) u54 54),(R (R Z5331 u86 86) u90 90)⟩,⟨⟨(R u18 Z985 18),Z7611,(R u18 Z985 18),(R u18 Z985 18)⟩,(R u63 (R u15 Z2420 15) 63),Z3420,(R (R Z5708 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6072 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1471 u30 30),(R u118 (R u113 Z2731 113) 118),Z3843⟩,⟨⟨(R Z481 u12 12),Z6628,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1896,(R u127 Z3057 127),Z5160⟩,⟨⟨(R u15 Z741 15),Z7095,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2191,(R u127 Z3250 127),(R (R (R Z5380 u36 36) u86 86) u100 100)⟩,⟨⟨Z1129,(R Z7682 u110 110),Z1129,Z1129⟩,(R u49 Z2515 49),Z3512,(R (R (R Z5769 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6168,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u94 (R Z1550 u86 86) 94),(R u63 Z2815 63),Z3881⟩,⟨⟨(R u76 Z594 76),Z6747,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1977,Z3101,(R (R (R Z5228 u84 84) u90 90) u106 106)⟩,⟨⟨(R u15 Z766 15),Z7134,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2254,(R u63 Z3273 63),(R (R Z5514 u90 90) u106 106)⟩,⟨⟨Z1235,(R Z7837 u110 110),Z1235,Z1235⟩,(R u49 Z2543 49),Z3614,(R Z5789 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5853,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1364,(R u113 Z2623 113),Z3703⟩,⟨⟨(R u79 Z343 79),Z6445,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2953 113),(R (R Z4770 u84 84) u90 90)⟩,⟨⟨(R u15 Z622 15),(R Z6895 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2104,(R u63 Z3128 63),(R (R Z5293 u84 84) u106 106)⟩,⟨⟨(R Z941 u17 17),Z7389,(R Z941 u17 17),(R Z941 u17 17)⟩,Z2355,Z3359,(R Z5583 u90 90)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z5996,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,Z1403,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3771⟩,⟨⟨(R u1 Z426 1),(R Z6556 u110 110),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1783,(R (R Z3014 u90 90) u106 106),(R (R (R Z5078 u36 36) u86 86) u100 100)⟩,⟨⟨(R Z692 u30 30),(R (R Z7023 u70 70) u110 110),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2145,(R u118 Z3208 118),(R (R Z5345 u86 86) u106 106)⟩,⟨⟨Z1023,Z7631,Z1023,Z1023⟩,(R u127 (R u79 Z2446 79) 127),Z3463,(R Z5733 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6092 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 Z1481 94),(R u113 Z2739 113),Z3854⟩,⟨⟨(R u76 Z486 76),Z6672,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1919,Z3068,(R Z5176 u106 106)⟩,⟨⟨(R u79 Z745 79),Z7104,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2214,(R u127 Z3256 127),(R (R Z5397 u86 86) u106 106)⟩,⟨⟨(R u88 Z1159 88),Z7754,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2526 113),Z3538,(R (R Z5775 u36 36) u100 100)⟩⟩,⟨⟨⟨Z262,Z6260,Z262,Z262⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z2852 127),(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R u76 Z602 76),(R Z6814 u110 110),(R u76 Z602 76),(R u76 Z602 76)⟩,(R u104 Z2007 104),Z3108,(R (R Z5240 u84 84) u106 106)⟩,⟨⟨(R u79 Z786 79),Z7158,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u76 Z2287 76),(R u127 Z3294 127),(R (R Z5535 u90 90) u106 106)⟩,⟨⟨(R Z1282 u90 90),Z7847,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 (R u18 Z2550 18) 49),Z3618,Z5802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5882,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1382,(R u113 Z2634 113),Z3730⟩,⟨⟨Z353,Z6456,Z353,Z353⟩,Z1712,Z2961,(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z647 79),(R Z6959 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2131 u106 106),(R u127 Z3152 127),(R (R Z5297 u84 84) u106 106)⟩,⟨⟨(R Z966 u84 84),Z7433,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2361,Z3380,(R (R Z5615 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6016 u110 110),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1412,Z2700,Z3808⟩,⟨⟨(R u65 Z441 65),Z6580,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1813 u100 100),(R u63 Z3024 63),(R (R (R Z5150 u36 36) u100 100) u106 106)⟩,⟨⟨(R Z697 u30 30),(R (R Z7033 u70 70) u110 110),(R Z697 u30 30),(R Z697 u30 30)⟩,Z2149,(R u94 Z3216 94),(R (R Z5366 u86 86) u106 106)⟩,⟨⟨(R Z1049 u17 17),Z7649,(R Z1049 u17 17),(R Z1049 u17 17)⟩,(R Z2478 u40 40),Z3489,(R (R (R Z5754 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z6132,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1493,(R u118 Z2796 118),Z3864⟩,⟨⟨(R u15 Z531 15),(R Z6700 u110 110),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1929,Z3082,(R (R (R Z5194 u84 84) u86 86) u90 90)⟩,⟨⟨(R u79 Z749 79),Z7112,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2235,(R u127 Z3263 127),(R Z5403 u86 86)⟩,⟨⟨Z1174,Z7762,Z1174,Z1174⟩,(R u113 Z2530 113),Z3575,(R (R (R Z5780 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z6280 u110 110),Z269,Z269⟩,(R u127 (R u79 Z1595 79) 127),(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z4238 u84 84)⟩,⟨⟨(R u76 Z607 76),Z6826,(R u76 Z607 76),(R u76 Z607 76)⟩,(R u104 Z2060 104),Z3113,(R (R Z5255 u84 84) u120 120)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z7164,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2303,Z3317,(R (R (R Z5546 u36 36) u90 90) u100 100)⟩,⟨(R u18 Z1290 18),(R u113 Z2570 113),Z3633,(R Z5822 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z5843 u106 106),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,(R u18 Z1302 18),(R u49 Z2595 49),Z3642⟩,⟨⟨(R u15 Z315 15),(R Z6336 u110 110),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u94 (R u88 Z1643 88) 94),(R u49 Z2921 49),(R (R (R Z4384 u36 36) u90 90) u100 100)⟩,⟨⟨(R u76 Z613 76),Z6873,(R u76 Z613 76),(R u76 Z613 76)⟩,(R (R u104 (R Z2081 u100 100) 104) u120 120),Z3118,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7322,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2345 u110 110),Z3325,(R (R Z5559 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5922,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1393,Z2656,Z3759⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z6480 u110 110),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,Z1737,Z2984,(R (R Z4859 u36 36) u100 100)⟩,⟨⟨(R u79 Z659 79),(R Z6979 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2138,Z3177,(R (R Z5327 u86 86) u90 90)⟩,⟨⟨Z979,(R Z7593 u110 110),Z979,Z979⟩,Z2401,Z3412,(R (R Z5690 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6056 u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1442 u84 84) u90 90),(R u49 Z2719 49),Z3831⟩,⟨⟨(R u65 Z452 65),Z6612,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1887,(R u127 Z3050 127),(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R u15 Z728 15),Z7067,(R u15 Z728 15),(R u15 Z728 15)⟩,Z2154,(R u63 Z3247 63),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106)⟩,⟨⟨(R Z1074 u86 86),Z7675,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R Z2503 u110 110),Z3498,(R (R (R Z5761 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6156 u110 110),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u94 Z1542 94),(R (R u118 (R Z2805 u86 86) 118) u120 120),Z3878⟩,⟨⟨(R u79 Z555 79),(R Z6728 u70 70),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u118 (R u104 Z1953 104) 118),Z3096,(R (R (R Z5212 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z757 79),Z7131,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2243,(R u63 Z3270 63),(R Z5414 u86 86)⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z7816,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,(R u113 Z2536 113),Z3594,(R (R (R Z5786 u36 36) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5849 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1341,(R u49 Z2610 49),Z3686⟩,⟨⟨(R u79 Z334 79),Z6428,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2946 113),(R Z4754 u90 90)⟩,⟨⟨(R u76 Z617 76),(R Z6880 u110 110),(R u76 Z617 76),(R u76 Z617 76)⟩,Z2089,Z3122,(R (R (R Z5275 u36 36) u84 84) u100 100)⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z7356,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,Z2352,Z3351,(R (R (R Z5569 u90 90) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5980,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1398,(R Z2671 u36 36),Z3763⟩,⟨⟨(R u1 Z415 1),Z6540,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1762 u100 100) u106 106),Z2992,(R Z4888 u106 106)⟩,⟨⟨Z680,(R Z6998 u70 70),Z680,Z680⟩,Z2142,(R Z3200 u30 30),(R (R (R Z5333 u86 86) u90 90) u106 106)⟩,⟨⟨(R u18 Z986 18),Z7622,(R u18 Z986 18),(R u18 Z986 18)⟩,(R u63 (R u15 Z2421 15) 63),Z3452,(R (R (R Z5710 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6080 u70 70),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 Z1478 94),(R u118 (R u113 Z2732 113) 118),Z3847⟩,⟨⟨(R Z483 u12 12),Z6656,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1899,(R u127 Z3061 127),Z5166⟩,⟨⟨(R u79 Z742 79),Z7097,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2193,(R u127 Z3251 127),(R (R Z5383 u86 86) u106 106)⟩,⟨⟨(R Z1153 u24 24),(R Z7684 u110 110),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2518 49),Z3517,(R (R (R Z5770 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6244,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u63 Z2820 63),Z3883⟩,⟨⟨(R u76 Z595 76),Z6767,(R u76 Z595 76),(R u76 Z595 76)⟩,(R Z1999 u40 40),Z3105,(R (R Z5230 u84 84) u90 90)⟩,⟨⟨(R u15 Z767 15),Z7136,(R u15 Z767 15),(R u15 Z767 15)⟩,(R (R Z2266 u12 12) u36 36),(R u63 Z3274 63),(R Z5515 u90 90)⟩,⟨⟨Z1236,(R Z7839 u110 110),Z1236,Z1236⟩,(R u49 Z2544 49),Z3615,(R Z5796 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5859,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1369,(R u113 Z2624 113),Z3706⟩,⟨⟨(R u79 Z344 79),Z6446,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2955 113),(R (R (R Z4774 u36 36) u84 84) u100 100)⟩,⟨⟨(R u15 Z634 15),(R Z6900 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2107,(R u63 Z3138 63),(R (R Z5294 u84 84) u106 106)⟩,⟨⟨Z960,Z7391,Z960,Z960⟩,Z2357,Z3372,(R (R Z5598 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,Z6000,Z88,Z88⟩,Z1405,(R (R Z2697 u84 84) u100 100),Z3773⟩,⟨⟨(R u65 Z434 65),Z6560,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1788 u36 36),(R (R Z3015 u90 90) u106 106),(R (R (R Z5105 u36 36) u90 90) u100 100)⟩,⟨⟨(R Z694 u30 30),(R Z7026 u70 70),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2146,(R u94 Z3210 94),(R Z5350 u86 86)⟩,⟨⟨Z1025,Z7644,Z1025,Z1025⟩,(R u127 (R u79 Z2447 79) 127),Z3465,(R (R Z5735 u106 106) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z6100 u70 70),Z139,Z139⟩,(R u94 Z1482 94),(R u113 Z2744 113),Z3860⟩,⟨⟨(R u76 Z496 76),(R Z6676 u110 110),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1920,Z3071,(R Z5177 u106 106)⟩,⟨⟨(R u79 Z746 79),Z7106,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2217,(R u127 Z3257 127),(R (R Z5399 u86 86) u106 106)⟩,⟨⟨(R u88 Z1161 88),(R Z7755 u110 110),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2527 113),Z3553,(R (R (R Z5776 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨Z263,Z6264,Z263,Z263⟩,(R u63 (R u15 Z1572 15) 63),(R Z2855 u120 120),(R (R Z4150 u36 36) u100 100)⟩,⟨⟨(R u76 Z604 76),Z6817,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u104 Z2009 104),Z3109,(R (R Z5244 u84 84) u120 120)⟩,⟨⟨(R u79 Z788 79),(R Z7159 u110 110),(R u79 Z788 79),(R u79 Z788 79)⟩,(R (R Z2289 u100 100) u106 106),(R u127 Z3296 127),(R (R (R Z5542 u36 36) u90 90) u100 100)⟩,⟨⟨(R Z1283 u90 90),(R Z7850 u110 110),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 (R u18 Z2551 18) 49),Z3619,Z5803⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5890,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,Z1388,(R u113 Z2635 113),Z3745⟩,⟨⟨Z354,Z6460,Z354,Z354⟩,(R Z1733 u36 36),Z2965,(R (R Z4792 u86 86) u106 106)⟩,⟨⟨(R u79 Z648 79),(R Z6970 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z2133 u106 106),(R u127 Z3153 127),(R Z5299 u84 84)⟩,⟨⟨(R Z967 u84 84),Z7480,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2363,Z3393,(R Z5636 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6028,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u76 Z1426 76),(R u49 Z2712 49),Z3823⟩,⟨⟨(R u65 Z446 65),Z6584,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1814 u100 100),(R u63 Z3025 63),(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R u94 Z703 94),Z7055,(R u94 Z703 94),(R u94 Z703 94)⟩,Z2150,(R u118 (R u94 Z3218 94) 118),(R Z5368 u86 86)⟩,⟨⟨Z1063,Z7651,Z1063,Z1063⟩,(R Z2479 u40 40),Z3491,(R (R Z5756 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z6136,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,Z1499,(R (R u118 (R Z2801 u86 86) 118) u120 120),Z3866⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6708,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1931,Z3085,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100)⟩,⟨⟨(R u79 Z750 79),Z7113,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2238,(R u63 Z3265 63),(R Z5404 u86 86)⟩,⟨⟨Z1181,(R Z7763 u110 110),Z1181,Z1181⟩,(R u113 Z2531 113),Z3578,(R (R Z5782 u36 36) u100 100)⟩⟩,⟨⟨⟨Z270,Z6292,Z270,Z270⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z2884 u24 24) u40 40),(R (R (R Z4274 u36 36) u86 86) u100 100)⟩,⟨⟨(R u76 Z609 76),Z6842,(R u76 Z609 76),(R u76 Z609 76)⟩,(R u104 Z2065 104),Z3114,(R (R (R Z5258 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z793 79),Z7166,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2340,Z3318,(R (R (R Z5547 u36 36) u90 90) u100 100)⟩,⟨Z1291,(R u118 (R u113 Z2572 113) 118),Z3635,Z5824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5845 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u18 Z1303 18),(R u49 Z2596 49),Z3661⟩,⟨⟨(R u15 Z318 15),Z6412,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u94 (R u88 Z1646 88) 94),(R u49 Z2932 49),(R Z4406 u90 90)⟩,⟨⟨(R u76 Z614 76),Z6875,(R u76 Z614 76),(R u76 Z614 76)⟩,(R (R u104 (R Z2082 u100 100) 104) u120 120),Z3119,(R (R (R Z5272 u36 36) u84 84) u100 100)⟩,⟨⟨(R u18 Z875 18),Z7326,(R u18 Z875 18),(R u18 Z875 18)⟩,Z2349,Z3326,(R (R Z5566 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5930,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,Z1394,Z2658,Z3760⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z6484,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,(R (R Z1759 u100 100) u106 106),Z2986,(R (R (R Z4861 u36 36) u100 100) u106 106)⟩,⟨⟨(R u79 Z660 79),(R Z6981 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2139,Z3183,(R (R Z5329 u86 86) u90 90)⟩,⟨⟨Z980,Z7596,Z980,Z980⟩,(R u63 (R u15 Z2411 15) 63),Z3417,(R Z5692 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6064 u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1447,(R Z2724 u54 54),Z3832⟩,⟨⟨Z459,(R Z6616 u110 110),Z459,Z459⟩,Z1893,(R u127 Z3051 127),(R Z5158 u106 106)⟩,⟨⟨(R u15 Z731 15),Z7070,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2155,(R u127 Z3248 127),(R (R (R Z5378 u36 36) u86 86) u100 100)⟩,⟨⟨(R u18 Z1082 18),Z7677,(R u18 Z1082 18),(R u18 Z1082 18)⟩,(R u49 Z2509 49),Z3505,(R (R Z5763 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6160,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2806,Z3879⟩,⟨⟨(R u79 Z557 79),Z6735,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u118 Z1956 118),Z3099,(R (R Z5222 u84 84) u90 90)⟩,⟨⟨(R u15 Z760 15),Z7132,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2245,(R u63 Z3271 63),(R (R Z5424 u90 90) u106 106)⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z7833 u110 110),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,(R u113 Z2538 113),Z3596,(R (R (R Z5787 u36 36) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5851 u106 106) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1343,(R u113 Z2621 113),Z3688⟩,⟨⟨(R u79 Z340 79),(R Z6436 u110 110),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2947 113),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨Z618,(R Z6889 u70 70),Z618,Z618⟩,Z2090,Z3123,(R (R (R Z5276 u36 36) u84 84) u100 100)⟩,⟨⟨Z917,Z7361,Z917,Z917⟩,Z2353,Z3352,(R (R Z5571 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5984,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1399,(R (R Z2694 u100 100) u120 120),Z3764⟩,⟨⟨(R u1 Z421 1),Z6548,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1763 u106 106),Z3002,(R (R (R Z5063 u36 36) u84 84) u100 100)⟩,⟨⟨Z686,(R Z7000 u70 70),Z686,Z686⟩,Z2143,(R (R Z3201 u30 30) u54 54),(R (R Z5336 u86 86) u90 90)⟩,⟨⟨Z990,Z7626,Z990,Z990⟩,(R u127 (R u79 Z2437 79) 127),Z3456,(R (R (R Z5714 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6084 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 Z1479 94),(R u118 (R u113 Z2733 113) 118),Z3848⟩,⟨⟨Z484,(R Z6660 u110 110),Z484,Z484⟩,Z1906,(R u127 Z3062 127),(R Z5172 u106 106)⟩,⟨⟨(R u79 Z743 79),Z7101,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2210,(R u127 Z3253 127),(R (R Z5387 u86 86) u120 120)⟩,⟨⟨(R u88 Z1156 88),Z7686,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u49 (R Z2524 u17 17) 49),Z3524,(R (R (R (R Z5771 u36 36) u100 100) u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z6248,(R Z244 u70 70),(R Z244 u70 70)⟩,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u127 Z2847 127),Z3885⟩,⟨⟨(R u76 Z600 76),Z6774,(R u76 Z600 76),(R u76 Z600 76)⟩,(R Z2001 u40 40),Z3106,(R (R Z5234 u84 84) u90 90)⟩,⟨⟨(R u15 Z768 15),Z7144,(R u15 Z768 15),(R u15 Z768 15)⟩,(R u76 Z2275 76),(R u127 Z3291 127),(R (R Z5525 u90 90) u106 106)⟩,⟨⟨(R Z1259 u17 17),Z7841,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u49 (R u18 Z2545 18) 49),Z3616,(R Z5797 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5865,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1376,(R u113 Z2632 113),Z3719⟩,⟨⟨(R u79 Z346 79),Z6447,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2956 113),(R (R Z4777 u84 84) u106 106)⟩,⟨⟨(R u79 Z645 79),(R Z6920 u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2108,(R u63 Z3140 63),(R (R (R Z5295 u84 84) u106 106) u120 120)⟩,⟨⟨(R Z964 u84 84),(R Z7394 u110 110),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2358,Z3375,(R Z5601 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6008,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1407,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3794⟩,⟨⟨(R u65 Z437 65),Z6568,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1808,(R (R Z3016 u90 90) u106 106),(R (R Z5108 u90 90) u106 106)⟩,⟨⟨(R Z695 u30 30),(R Z7028 u70 70),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2147,(R u118 (R u94 Z3212 94) 118),(R (R Z5356 u86 86) u106 106)⟩,⟨⟨(R Z1044 u17 17),Z7646,(R Z1044 u17 17),(R Z1044 u17 17)⟩,Z2467,Z3467,(R Z5736 u106 106)⟩⟩,⟨⟨⟨Z141,Z6108,Z141,Z141⟩,(R u94 Z1483 94),(R u113 Z2745 113),Z3861⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6688,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1923,Z3073,Z5178⟩,⟨⟨(R u79 Z747 79),Z7108,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2223,(R u127 Z3258 127),(R (R Z5401 u86 86) u106 106)⟩,⟨⟨(R u88 Z1162 88),Z7756,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u113 Z2528 113),Z3559,(R (R Z5777 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,Z6272,Z267,Z267⟩,(R u63 (R u15 Z1573 15) 63),(R (R Z2880 u40 40) u54 54),(R (R (R Z4214 u36 36) u84 84) u100 100)⟩,⟨⟨(R u76 Z605 76),Z6819,(R u76 Z605 76),(R u76 Z605 76)⟩,Z2029,Z3111,(R (R (R Z5248 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z7162,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2300,(R u127 Z3297 127),(R (R (R Z5543 u36 36) u90 90) u100 100)⟩,⟨(R Z1285 u90 90),(R u118 (R u113 Z2568 113) 118),Z3620,(R Z5817 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5902,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1389,(R u113 Z2636 113),Z3746⟩,⟨⟨Z364,Z6464,Z364,Z364⟩,(R Z1734 u36 36),Z2977,(R (R (R Z4816 u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z656 79),(R Z6972 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2134 u106 106),(R u127 Z3154 127),(R (R Z5300 u84 84) u120 120)⟩,⟨⟨(R u18 Z972 18),(R Z7485 u110 110),(R u18 Z972 18),(R u18 Z972 18)⟩,Z2364,Z3395,(R Z5637 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6032 u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1427,(R u49 Z2713 49),Z3826⟩,⟨⟨(R u65 Z447 65),(R Z6588 u110 110),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1815 u100 100),(R u63 Z3037 63),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R u94 Z709 94),Z7056,(R u94 Z709 94),(R u94 Z709 94)⟩,Z2151,(R u118 (R u94 Z3221 94) 118),(R Z5369 u86 86)⟩,⟨⟨(R Z1070 u86 86),(R Z7663 u110 110),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u104 Z2497 104),Z3493,(R (R Z5757 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z6140,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u94 Z1529 94),(R (R u118 (R Z2802 u86 86) 118) u120 120),Z3868⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6715 u70 70),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1933,Z3086,(R (R Z5199 u84 84) u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z7114 u110 110),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2240,(R u63 Z3266 63),(R Z5408 u86 86)⟩,⟨⟨(R u88 Z1216 88),(R Z7765 u110 110),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u113 Z2533 113),Z3579,(R (R (R Z5783 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨Z272,Z6304,Z272,Z272⟩,(R u127 (R u79 Z1599 79) 127),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z4276 u36 36) u86 86) u100 100)⟩,⟨⟨(R u76 Z610 76),(R Z6844 u110 110),(R u76 Z610 76),(R u76 Z610 76)⟩,(R u104 Z2071 104),Z3115,(R (R Z5261 u84 84) u106 106)⟩,⟨⟨(R u79 Z794 79),(R Z7167 u110 110),(R u79 Z794 79),(R u79 Z794 79)⟩,(R Z2342 u110 110),Z3320,(R (R (R (R Z5548 u36 36) u90 90) u100 100) u120 120)⟩,⟨(R u18 Z1296 18),(R u118 (R u113 Z2573 113) 118),Z3637,(R Z5838 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16187 ok16187)
