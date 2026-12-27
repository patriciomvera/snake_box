import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s35647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 9003056050843736145988) (lf 57349)) (node (lf 102816082649227) (lf 112155286634512) (lf 102816082649227) (lf 102816082649227)) (node (lf 999912930287337614) (lf 1116998268757901376) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 7748380189865518874644) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171595) (lf 3391869) (lf 1098997064119713880) (lf 1171595)) (node (lf 12148170901) (lf 85767544438812) (lf 12148170901) (lf 12148170901)) (node (lf 8191327264458147414166) (lf 1004400583371014164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955257345633878072) (lf 990873289130475540) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691175955) (lf 107215269134376) (lf 3691175955) (lf 3691175955)) (node (lf 12953542837) (lf 102260219002920) (lf 12953542837) (lf 12953542837)) (node (lf 1827031) (lf 1004413780731969604) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 828755797172748330) (lf 2056439) (lf 2056439))) (node (node (lf 14832345237) (lf 927848738104918074) (lf 14832345237) (lf 14832345237)) (node (lf 14430036103) (lf 918833285667848244) (lf 14430036103) (lf 14430036103)) (node (lf 13282196222757368004648) (lf 8560036922513145774088) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260709) (lf 8117450199120411656248) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3244381) (lf 990900776921169990) (lf 1597575)) (node (lf 11745452175) (lf 963869282075574288) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 9150666036628746534988) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329169461) (lf 7748434233061047418900) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13691486340) (lf 107214061027344) (lf 13691486340) (lf 13691486340)) (node (lf 101717107957911) (lf 9297969746852769595420) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978123) (lf 1004403883113906214) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360888) (lf 8560090982201348735014) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14563860617) (lf 837765199141748782) (lf 14563860617) (lf 14563860617)) (node (lf 532543) (lf 981896874993221672) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 122609103142986) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 1098971775352045610) (lf 1056889) (lf 1056889))) (node (node (lf 1269911) (lf 981891934036115520) (lf 1269911) (lf 1269911)) (node (lf 127557845958792) (lf 1135006070466052148) (lf 127557845958792) (lf 127557845958792)) (node (lf 16040943787) (lf 9002812823478508863496) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 1044936275599687736) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 990902975944425546) (lf 13221568645)) (node (lf 1466419) (lf 918839882200645648) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 981902372551442516) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117027414004498612) (lf 7453367392674450538516) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10035389081661512728584) (lf 119857706909712) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558569) (lf 1080949679992766492) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 1004413778987139114) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 891803991053746214) (lf 16846250203) (lf 16846250203))) (node (node (lf 972878685320429704) (lf 1135014320159031342) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 17248559289) (lf 1117010363385823272) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 1044957723190165586) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 8117396152626348228658) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 1117005968225271886) (lf 1319069) (lf 1319069)) (node (lf 129206375243915) (lf 918834385179476022) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449927759) (lf 8117450172732132589576) (lf 7449927759) (lf 7449927759)) (node (lf 3440955) (lf 9003056044246666379320) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3195253) (lf 127550597431376) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 119852807913488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632900) (lf 1004393985495842824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577650871) (lf 945837291111841812) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 927848736091652124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 98961684070440) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 1044957721042681906) (lf 6241820701) (lf 6241820701)) (node (lf 17249050869) (lf 990883184735125542) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 1135006073083625524) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 1116988373153251374) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 7231790284410349322248) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 7969939293626715226162) (lf 3293461) (lf 3293461))) (node (node (lf 1035923583015338118) (lf 1117024662070427760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625501773) (lf 1080966172667183162) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722695761) (lf 8117513223126915891208) (lf 62129722695761) (lf 62129722695761)) (node (lf 3293509) (lf 1044942872669454404) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 90119) (lf 3424597) (lf 945864778902536262) (lf 90119)) (node (lf 1053944579064422562) (lf 131948911853584) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436465229) (lf 927853679062138956) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 6567806583544469602324) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 3506557) (lf 1099005860212736104) (lf 11476787339)) (node (lf 16443187381) (lf 1116978477548240924) (lf 16443187381) (lf 16443187381)) (node (lf 1777753) (lf 1004413777510744084) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 6789167522324991524902) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237127) (lf 117660831105064) (lf 1237127) (lf 1237127)) (node (lf 16980074677) (lf 1116994970222805032) (lf 16980074677) (lf 16980074677)) (node (lf 1585337443753328720) (lf 1004423676336767044) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 2023647) (lf 8560172049193664806954) (lf 2023647) (lf 2023647))) (node (node (lf 270359) (lf 1080971125435793466) (lf 270359) (lf 270359)) (node (lf 13356277897) (lf 9150503893848021368884) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 7231889363602151653384) (lf 16175145191) (lf 16175145191)) (node (lf 3211559) (lf 891813886658396216) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3408225) (lf 945866977925791818) (lf 1335443)) (node (lf 16040452239) (lf 1135006070465789968) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 1080977167783460942) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676543674628493180980) (lf 9002812830075578630164) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 107214597963792) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 864776895999770652) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765561280206010400794) (lf 122606687223846) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9445854496202495295672) (lf 828753596270444582) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14563942549) (lf 927848737299611694) (lf 14563942549) (lf 14563942549)) (node (lf 1581247) (lf 113255335444520) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1044957722653294666) (lf 1925351) (lf 1925351)) (node (lf 1056833) (lf 8560262121186212380714) (lf 1056833) (lf 1056833))) (node (node (lf 1237135) (lf 1135014321366990912) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 8855419039062914973748) (lf 58829979639883) (lf 58829979639883)) (node (lf 1126030764498567338) (lf 828737103596027912) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3326259) (lf 8117513249515194957880) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3309929) (lf 972892974139195472) (lf 1105927)) (node (lf 11289920815357093109778) (lf 1135012667535654928) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 46734814781461) (lf 1080983764853276756) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 8117450179329202356244) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 136352529055760) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 8855419025868775440412) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 1004423674591936554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 972868784883367974) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 878304193998700596) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 1135026961187029032) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1004423677678944344) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 882803388868755506) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 117660831105108) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 7896134305132256542774) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 891787498379329544) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3252619) (lf 972892975481421906) (lf 1122313)) (node (lf 64325255864371) (lf 1080981565829988368) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587159) (lf 1004410478170505224) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 81371108868116) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182981046450943836164) (lf 1080971123422527516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909034) (lf 1135006070465789992) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725718556749) (lf 1004410481391730744) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 1098969576329019430) (lf 1056891) (lf 1056891))) (node (node (lf 1279072873855819802) (lf 878307492667850806) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1026932878448541828) (lf 7896026217641687826484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257863) (lf 7748299118475156291592) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 9002956961756329164850) (lf 3473693) (lf 3473693))) (node (node (lf 2751782921) (lf 810733698323546128) (lf 2751782921) (lf 2751782921)) (node (lf 14832738507) (lf 9298239979323086733370) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161132188991568) (lf 8117540244724680163336) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3227975) (lf 8117513256112264724548) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 108858899562566) (lf 1106053)) (node (lf 892971) (lf 95663149137936) (lf 892971) (lf 892971)) (node (lf 7583965261) (lf 963882476215369804) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867123) (lf 765693305882492948) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1004423673115541524) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283577) (lf 8117333095634495160358) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 136350381572136) (lf 14429642899) (lf 14429642899)) (node (lf 16980123805) (lf 963875879145439272) (lf 16980123805) (lf 16980123805)) (node (lf 1585337443484827680) (lf 1004413780866187334) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 1827007) (lf 7748524317148222898218) (lf 1827007) (lf 1827007))) (node (node (lf 188431) (lf 918839888039215168) (lf 188431) (lf 188431)) (node (lf 15638143173) (lf 8043708256622689763380) (lf 15638143173) (lf 15638143173)) (node (lf 16712016101) (lf 8560054936911655288840) (lf 16712016101) (lf 16712016101)) (node (lf 3457321) (lf 909828285167910968) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 111057922818122) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 963870381587218448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 8855401038958056620110) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664576181) (lf 828743700665794580) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892706439) (lf 107215269134352) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 8043699236229295472668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 1044957720237375526) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 828753598149492774) (lf 8255332443) (lf 8255332443))) (node (node (lf 12416458889) (lf 963877534318641198) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 1117005965339246632) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 122609640030288) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 990885383758381098) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 1117004870861127756) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385855918146) (lf 9298239976024551850036) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389533805) (lf 8560117987306438590472) (lf 8389533805) (lf 8389533805)) (node (lf 3506487) (lf 8117540271112959230008) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 1098993765584617552) (lf 4764803079)) (node (lf 102816485367955) (lf 1080976068271767568) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076821) (lf 1135039055815114836) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130803) (lf 891794095449096212) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 107212853018652) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364200) (lf 9298239962830412316700) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369947) (lf 1004403883919212594) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619420) (lf 1098969576328790054) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550643867) (lf 927848737702264884) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 810743596075876398) (lf 1663171) (lf 1663171)) (node (lf 827461) (lf 1044957723861254236) (lf 827461) (lf 827461)) (node (lf 3375377) (lf 8117459203021131530290) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 138551552344148) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1116992771199762486) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 9002920909869565952008) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 909834882237677636) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 1044950569519480914) (lf 9740061023700435124228)) (node (lf 3825639445) (lf 1117024657037197328) (lf 3825639445) (lf 3825639445)) (node (lf 12618104419557713788998) (lf 1004418174752014344) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528306077753) (lf 8560235087493820203028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981059645553156100) (lf 107214061027368) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12550824091) (lf 927841584031383592) (lf 12550824091) (lf 12550824091)) (node (lf 121510733389981) (lf 1004418177973239864) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007727) (lf 801734199408476202) (lf 1007727) (lf 1007727))) (node (node (lf 10537361557) (lf 107214598209590) (lf 10537361557) (lf 10537361557)) (node (lf 12027664488512300269574) (lf 9150422829054728552500) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 666607518889443336) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 8560280139982768406578) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241161) (lf 85767544340496) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 9150503900445091135552) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 990866692060708872) (lf 1990771) (lf 1990771)) (node (lf 3195211) (lf 8117540277710028996676) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 9002956972751445442630) (lf 1597573)) (node (lf 11142328850567594852390) (lf 864790088797028368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 1135019264605585484) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 9002776801278559600660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112160656146564) (lf 107212852920336) (lf 112160656146564) (lf 112160656146564)) (node (lf 93696104730989123407855654) (lf 810733700471226396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885015) (lf 1099000914557960212) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185305) (lf 801731998506172454) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10134659209) (lf 810743601377476654) (lf 10134659209) (lf 10134659209)) (node (lf 1135012671697354908) (lf 1135012667535654952) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 942183) (lf 1004423676470984774) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 945849385739747370) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 105564055699520) (lf 1319063) (lf 1319063)) (node (lf 127557845958852) (lf 963869282075836468) (lf 127557845958852) (lf 127557845958852)) (node (lf 7315742795) (lf 801715505831755784) (lf 7315742795) (lf 7315742795)) (node (lf 3408175) (lf 909828287046959160) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 8117540281008563880010) (lf 4630683653)) (node (lf 1966254) (lf 102260219002896) (lf 1966254) (lf 1966254)) (node (lf 51133264076883) (lf 9298140911126400680014) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104664461493) (lf 8560117993903508357140) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44532435656713) (lf 10939432976) (lf 44532435656713) (lf 44532435656713)) (node (lf 1515577) (lf 8855364982673246896156) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 1004400584847409194) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 7969876236634862157862) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302433935496) (lf 1080971124630487086) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581241) (lf 131948912214056) (lf 1581241) (lf 1581241)) (node (lf 1597603) (lf 14966161488) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 7231952437086679138354) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 963883580894396494) (lf 270365) (lf 270365)) (node (lf 129206509478091) (lf 7600923349557583544374) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 7453367386077380771848) (lf 1957999) (lf 1957999)) (node (lf 3277113) (lf 8560280143281303289912) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 1098997064119550032) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 1080977167783411728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045637) (lf 122606687084582) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 909808493958610964) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 819754091852234792) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 122607492530226) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 8560262118987189125158) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 1080962877555081268) (lf 12550627467) (lf 12550627467)) (node (lf 46734412128261) (lf 864786791604420654) (lf 46734412128261) (lf 46734412128261)) (node (lf 134155989721284) (lf 1099005867393450088) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490065) (lf 972875381953134642) (lf 3490065) (lf 3490065))) (node (node (lf 10847144912192706764806) (lf 1135024766928781398) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59928551710789) (lf 8855355991966666555450) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 1044909887320621064) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 9002920942854914785348) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122437) (lf 3539321) (lf 990910672525819992) (lf 1122437)) (node (lf 11363716797751741530132) (lf 819740897712603164) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804250415315) (lf 122604674187272) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943288) (lf 8560262109091584475156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147990677) (lf 107214597963816) (lf 12147990677) (lf 12147990677)) (node (lf 16845856923) (lf 1116992771199516712) (lf 16845856923) (lf 16845856923)) (node (lf 121510666272924) (lf 1044957721445335096) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105591) (lf 828755795293700138) (lf 2105591) (lf 2105591))) (node (node (lf 10805813397) (lf 1135014320695902262) (lf 10805813397) (lf 10805813397)) (node (lf 14430101703) (lf 7896071253637961613364) (lf 14430101703) (lf 14430101703)) (node (lf 66527500754985) (lf 7231871349203642138632) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522847) (lf 7453367412465659838520) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999369) (lf 1134992876326060048) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322785372643846045710) (lf 9150512907644345892928) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7718199347) (lf 1098953083654602760) (lf 7718199347) (lf 7718199347)) (node (lf 3359055) (lf 8560280149878373056580) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90117) (lf 3227987) (lf 1098986069003436100) (lf 90117)) (node (lf 129205167055019) (lf 113254932480016) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998050958) (lf 1135012667535818816) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 7969741118750436147220) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269899) (lf 3416479) (lf 1044956067077619804) (lf 1269899)) (node (lf 16443154611) (lf 963856087935942684) (lf 16443154611) (lf 16443154611)) (node (lf 9076798002144061571222) (lf 1004403881905946644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 9003001981259928535060) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659603) (lf 113260637044776) (lf 5838659603) (lf 5838659603)) (node (lf 12953542813) (lf 963872580610506792) (lf 12953542813) (lf 12953542813)) (node (lf 1827023) (lf 122608700489796) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 9002839863767970807850) (lf 2056431) (lf 2056431))) (node (node (lf 14832345237) (lf 107214866645050) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 7896125296833490157620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044840) (lf 747672312182259720) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309861) (lf 8560172056890246201400) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3293533) (lf 9003002008747719229510) (lf 1204363)) (node (lf 16040452267) (lf 981883680853491728) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 9298276018015710412876) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389332) (lf 7969795161945964691476) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 98966985670672) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 819740899725983772) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 1004410480183771174) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812229816) (lf 9002812839971183280166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139159) (lf 878307492130979886) (lf 14564139159) (lf 14564139159)) (node (lf 516155) (lf 1080976068271767592) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 8117513241818613563434) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 1080971125838446656) (lf 1269903) (lf 1269903)) (node (lf 127557845942408) (lf 8043744285419708792884) (lf 127557845942408) (lf 127557845942408)) (node (lf 16846250187) (lf 7231952413996934955016) (lf 16846250187) (lf 16846250187)) (node (lf 3195187) (lf 101162318168120) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1220741) (lf 3211625) (lf 9003002010946742485066) (lf 1220741)) (node (lf 32439284441139) (lf 927847081589604368) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 1080981565829988436) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980596) (lf 882786896194338836) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1225023081257508872) (lf 119859854393360) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 66524816023607) (lf 1116978477548601372) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 122606955659306) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 8117459196424061763622) (lf 16846250171) (lf 16846250171))) (node (node (lf 972878685320413320) (lf 819754099167117364) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1597507) (lf 1135024762163740712) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 122609640243282) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 8560118010396182773810) (lf 3326211) (lf 3326211))) (node (node (lf 12953329821) (lf 1117005970372755534) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 8855355989767643299894) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 8560172030501967134728) (lf 7449731119) (lf 7449731119)) (node (lf 3473723) (lf 1098979471933669432) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 1099005860212703312) (lf 13355901063)) (node (lf 1482805) (lf 131948912214032) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1004396184519131144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150697582724241866934) (lf 972858889278717972) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 107212853379100) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 963869282075574312) (lf 16711688377) (lf 16711688377)) (node (lf 8389369933) (lf 122607492759602) (lf 8389369933) (lf 8389369933)) (node (lf 17249050845) (lf 9003001991155533185062) (lf 17249050845) (lf 17249050845))) (node (node (lf 1279039888305635348) (lf 1135006070465912884) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681115943859833552900) (lf 1135002771931168814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 7305577260705321746440) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 8117513246216660074546) (lf 3326229) (lf 3326229))) (node (node (lf 1035927981061849222) (lf 1135039060579942512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468997) (lf 1135009369000935482) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577312605488510992464) (lf 8560235080896750436360) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3342661) (lf 107759387934788) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3490133) (lf 972886377069412422) (lf 155655)) (node (lf 1053937981793255562) (lf 136347495235600) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583965263) (lf 7896134317226884448332) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 6789167512429386874900) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 1134992876326158364) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 122605479264276) (lf 5973401685) (lf 5973401685)) (node (lf 136905775456441) (lf 7231889380094826070054) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1499287) (lf 119859854393384) (lf 1499287) (lf 1499287)) (node (lf 16980074653) (lf 918839882200645672) (lf 16980074653) (lf 16980074653)) (node (lf 1585317652275527712) (lf 1044957722250641476) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 2023615) (lf 882798992701292586) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 1116999922454822970) (lf 270351) (lf 270351)) (node (lf 15638143175) (lf 9298077846437966217268) (lf 15638143175) (lf 15638143175)) (node (lf 16712016103) (lf 765686708812726280) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 7969885253729721565240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3440993) (lf 972888576092667978) (lf 1597587)) (node (lf 96218744414351) (lf 864791188308672528) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 1117005965339295822) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187076642734132) (lf 7231952420594004721684) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222795) (lf 102265520603152) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 8043645193033766928412) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696388745191374874) (lf 1004418176765280294) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056315) (lf 7969822193439333613606) (lf 2056315) (lf 2056315))) (node (node (lf 12416360585) (lf 95668451049518) (lf 12416360585) (lf 12416360585)) (node (lf 1564859) (lf 963883575726948392) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 122609103372362) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 972870985248866346) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564823) (lf 112161125466188) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 9150566944242804670516) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584194667) (lf 7748461248061741924360) (lf 7584194667) (lf 7584194667)) (node (lf 3375413) (lf 8560235107285029503032) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 990907372917112912) (lf 1006706695)) (node (lf 102816619602099) (lf 927853678659469328) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158293) (lf 1117012562409111636) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 8560172037099036901396) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 138549404860432) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119913) (lf 9150566931048665137180) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 1044957720505810986) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 990883183661285414) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 878307492533633076) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1117024657037197352) (lf 680003) (lf 680003)) (node (lf 893029) (lf 1044957723592818776) (lf 893029) (lf 893029)) (node (lf 3211529) (lf 7969876243231931924530) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 119859854393428) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 9150512902146787754038) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194287) (lf 9002902895471056437256) (lf 16175194287) (lf 16175194287)) (node (lf 3375425) (lf 8117459212916736180292) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541129293831) (lf 3277175) (lf 9002984000946279481426) (lf 22541129293831)) (node (lf 3557187605) (lf 1117010363385823248) (lf 3557187605) (lf 3557187605)) (node (lf 65426915254343) (lf 1004411577682149384) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295481) (lf 1098959680724140052) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182981059645553156114) (lf 1116999920441557020) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11585104751532957909018) (lf 837769590141796392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 1004411580903374904) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 6789203553321033809962) (lf 1056887) (lf 1056887))) (node (node (lf 1279072873654468628) (lf 918841538581725238) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630279) (lf 9150404814656219037748) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 7969660047360073564168) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 8117540267814424346674) (lf 3490077) (lf 3490077))) (node (node (lf 7046766631) (lf 837755296490422288) (lf 7046766631) (lf 7046766631)) (node (lf 14832738501) (lf 7600977398250670227520) (lf 14832738501) (lf 14832738501)) (node (lf 16175194345) (lf 8560262102494514708488) (lf 16175194345) (lf 16175194345)) (node (lf 3293511) (lf 8560235113882099269700) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1098987168514834502) (lf 1138821)) (node (lf 20133543978) (lf 1135002771930857488) (lf 20133543978) (lf 20133543978)) (node (lf 5436448785) (lf 981896874993287244) (lf 5436448785) (lf 5436448785)) (node (lf 66528306159701) (lf 7969759133148945661972) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13758603403) (lf 3473791) (lf 13758603403) (lf 13758603403)) (node (lf 31339772796967) (lf 6862999529118679597084) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486510676) (lf 1044957719029415956) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905641238745) (lf 8560054953404329705510) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159239) (lf 136352529055784) (lf 12282159239) (lf 12282159239)) (node (lf 16980025501) (lf 981890277923356712) (lf 16980025501) (lf 16980025501)) (node (lf 843877) (lf 122608834707526) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 8117459198623085019178) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516111) (lf 918841539252813888) (lf 516111) (lf 516111)) (node (lf 14564237449) (lf 8855364995867386429492) (lf 14564237449) (lf 14564237449)) (node (lf 16712081641) (lf 9002776794681489833992) (lf 16712081641) (lf 16712081641)) (node (lf 3391789) (lf 7969903268128231079992) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73733) (lf 3539297) (lf 1098989367538090058) (lf 73733)) (node (lf 16174817455) (lf 1116992771199516688) (lf 16174817455) (lf 16174817455)) (node (lf 1089988771729391762) (lf 9150548944137946316878) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028069) (lf 7748461254658811691028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 112163272884240) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 9298077833243826683932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 105014501408806) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 9002839861568947552294) (lf 8255135803) (lf 8255135803))) (node (node (lf 14563942537) (lf 981880387217866798) (lf 14563942537) (lf 14563942537)) (node (lf 11806492703664705568800) (lf 1135020364117164072) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 122610042732624) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 9003001993354556440618) (lf 17249018049) (lf 17249018049))) (node (node (lf 8191210140627507527822) (lf 1135019269370642508) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291179273090748661770) (lf 9298276004821570879540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 828737105475076104) (lf 7584194637) (lf 7584194637)) (node (lf 3522871) (lf 8560262128882793775160) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 990910671452045392) (lf 4765048839)) (node (lf 102816619585683) (lf 1117004865827602448) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610181) (lf 1135043453861691476) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130791) (lf 7748524305053594992660) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242388008) (lf 9298275991627431346204) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6241869853) (lf 1004410480989077554) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227553884) (lf 7969939287029645459494) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698127515) (lf 107214463991860) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 9150395804158429397038) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 122610311331932) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 9002902918560800620594) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 981902379597906006) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140427) (lf 7600923351756606799930) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911023) (lf 945830694042075144) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 7748542345840383574084) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188972292462395396) (lf 3449251) (lf 9003056058540317540434) (lf 1188972292462395396)) (node (lf 7852204085) (lf 1135039055815114768) (lf 7852204085) (lf 7852204085)) (node (lf 12618104419557713788950) (lf 1004421473286946824) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305946681) (lf 945837292856688660) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312403) (lf 98966985670696) (lf 10537312403) (lf 10537312403)) (node (lf 16845856947) (lf 100061195714600) (lf 16845856947) (lf 16845856947)) (node (lf 139103053766813) (lf 972882535221231672) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 9002812842170206535722) (lf 974959) (lf 974959))) (node (node (lf 1286299) (lf 963877534855512118) (lf 1286299) (lf 1286299)) (node (lf 12027736546106338197510) (lf 9297996781644673400884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 9002677715489687502856) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 9003001997752602951730) (lf 3440927) (lf 3440927))) (node (node (lf 3825541129) (lf 963856087935844368) (lf 3825541129) (lf 3825541129)) (node (lf 61028331806791) (lf 927847081992372288) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679251) (lf 9003001974662858768392) (lf 7852679251) (lf 7852679251)) (node (lf 3244363) (lf 8560262135479863541828) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 8117540278809540624454) (lf 1138823)) (node (lf 11142328850567594852366) (lf 918833285130780688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 8855401037858544992332) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 6789203541226405904404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13691338884) (lf 10939072528) (lf 13691338884) (lf 13691338884)) (node (lf 93696104730989123407855638) (lf 8043591149838238384156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040025) (lf 860280998456541222) (lf 2040025) (lf 2040025)) (node (lf 141303956185273) (lf 7748434242956652068902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416376981) (lf 878300895061114926) (lf 12416376981) (lf 12416376981)) (node (lf 138551351525532) (lf 927853678659469352) (lf 138551351525532) (lf 138551351525532)) (node (lf 942187) (lf 1044957722384859206) (lf 942187) (lf 942187)) (node (lf 1056893) (lf 972870983906623530) (lf 1056893) (lf 1056893))) (node (node (lf 1319055) (lf 107215269298240) (lf 1319055) (lf 1319055)) (node (lf 118760544960648) (lf 981883680853753908) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315742763) (lf 7748434226463977652232) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 945857082321141816) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3260771) (lf 972888577434910794) (lf 565253)) (node (lf 16107700398) (lf 1080966172666970128) (lf 16107700398) (lf 16107700398)) (node (lf 48933972369477) (lf 9150666037728258162766) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982863588) (lf 828743702544842772) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784712) (lf 13086916624) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558581) (lf 9298086840443081441308) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 1004403883382341674) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 8560172046994641551398) (lf 16980598971) (lf 16980598971))) (node (node (lf 972865490509791368) (lf 1116988376039227438) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581217) (lf 136347495596072) (lf 1581217) (lf 1581217)) (node (lf 8929278100447367282850) (lf 134155384815696) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 828760193340211250) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 963883583041880142) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455051) (lf 9150449851752004452406) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 882780299124572168) (lf 7584211023) (lf 7584211023)) (node (lf 3326265) (lf 990893080339775544) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 1044956066809086032) (lf 13355786375)) (node (lf 8929061901273753084066) (lf 1117005965339246608) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995510293) (lf 122608834625599) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 7748542319452104507412) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 878304192388087836) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 864790088797028392) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 1004418177570586674) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 972868786225610790) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698111115) (lf 1080971125033140276) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565911115702338) (lf 918829987132964910) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892455) (lf 134155384815724) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 1044932977064804402) (lf 3522833) (lf 3522833))) (node (node (lf 127005875364007) (lf 1080983770423492698) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625469003) (lf 927843783457488954) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 74774039101448) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 945863679390908484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 3187075) (lf 9003002018643323879512) (lf 1138699)) (node (lf 12416622771) (lf 837755296490520604) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748119) (lf 1099000913752653832) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 972858890620960788) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147925125) (lf 102265520603176) (lf 12147925125) (lf 12147925125)) (node (lf 102816351084699) (lf 1135007169977434152) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944732) (lf 122607895412792) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 7969822195638356869162) (lf 2105583) (lf 2105583))) (node (node (lf 1319069) (lf 864793393975787578) (lf 1319069) (lf 1319069)) (node (lf 15503843527) (lf 8043645206227906461748) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 747672310303211528) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 882806687403638840) (lf 3178789) (lf 3178789))) (node (node (lf 10920940896786378440712) (lf 98959536488464) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920481182758551566) (lf 9298086860234290741312) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577896691) (lf 6789149498030877360148) (lf 16577896691) (lf 16577896691)) (node (lf 3440975) (lf 990899677409542212) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 909835981749305414) (lf 155653)) (node (lf 129204361715851) (lf 5637472272) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998018190) (lf 9298140903429819285568) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 8560036929110215540756) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400971) (lf 3441021) (lf 9003056064037875679324) (lf 1400971)) (node (lf 134702322573461) (lf 981870486713860124) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 1004410478975811604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 9003056024455457079316) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838921751) (lf 113262784528424) (lf 5838921751) (lf 5838921751)) (node (lf 16980123835) (lf 981886979388424232) (lf 16980123835) (lf 16980123835)) (node (lf 6241853521) (lf 1004418178778546244) (lf 6241853521) (lf 6241853521)) (node (lf 2056415) (lf 882798990822244394) (lf 2056415) (lf 2056415))) (node (node (lf 1810589) (lf 963877535123947578) (lf 1810589) (lf 1810589)) (node (lf 14564253893) (lf 8043699249423435006004) (lf 14564253893) (lf 14564253893)) (node (lf 13282196226605860028456) (lf 9002758780282980319240) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326245) (lf 882806689282687032) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3318163) (lf 9003056051943247773766) (lf 1335435)) (node (lf 11745419407) (lf 1080962874132037648) (lf 11745419407) (lf 11745419407)) (node (lf 102158438002440724053245970) (lf 963883575726997582) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582258228) (lf 8117369114535909539860) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3154255887) (lf 107214463729680) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 837755298235498524) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 1004411579695415334) (lf 67626072694859) (lf 67626072694859)) (node (lf 9187586568371679461560) (lf 7231952430489609371686) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805747849) (lf 918829992434565166) (lf 10805747849) (lf 10805747849)) (node (lf 516151) (lf 1117004865827602472) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1004421477716131914) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 9002956957358282653738) (lf 1056881) (lf 1056881))) (node (node (lf 1564827) (lf 1116999922857476160) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 8855401024664405458996) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 7305739390291907379208) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 1098979471933440056) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1613957) (lf 3228009) (lf 9003056054142271029322) (lf 1613957)) (node (lf 11289920815357227335731) (lf 105558753935376) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 51132995624981) (lf 1117010363385823316) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748852) (lf 7748515297854340235284) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1204243) (lf 131954482479120) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 1134992876326518812) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 1004418177033715754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 891803992932794406) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 878301994975412276) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1080983764853276712) (lf 565315) (lf 565315)) (node (lf 860261) (lf 1098993770618060882) (lf 860261) (lf 860261)) (node (lf 3350935) (lf 828760195219259442) (lf 3350935) (lf 3350935))) (node (node (lf 1581217) (lf 1135020366734786638) (lf 1581217) (lf 1581217)) (node (lf 8634058124478226456770) (lf 9150503894947532996662) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194347) (lf 882780301003620360) (lf 16175194347) (lf 16175194347)) (node (lf 3506491) (lf 891820483728162884) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 134148204101712) (lf 13356032135)) (node (lf 3825639475) (lf 136347495596048) (lf 3825639475) (lf 3825639475)) (node (lf 1761367) (lf 1004400582565707784) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 990873288056635412) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 1116998273120780468) (lf 1080962874132037672) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6241755165) (lf 1098983324385181746) (lf 6241755165) (lf 6241755165)) (node (lf 16980549853) (lf 1044926380263669798) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875818004) (lf 1135014320561684532) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15369609413) (lf 7084369478396991160372) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 7453151213295266594824) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 8560235103986494619698) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707295297670) (lf 1135043458626453624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 8855401027962940342330) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132323242064) (lf 945830695786921992) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3162439) (lf 1098986069003206724) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 990900775847329862) (lf 155659)) (node (lf 1053944578863022218) (lf 138546786926608) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465169) (lf 8855365009061525962828) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 7231889370199221420052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 16443154581) (lf 6641611578635998052380) (lf 16443154581) (lf 16443154581)) (node (lf 66526426882133) (lf 1004418175557320724) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283625) (lf 765703201487142950) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1761431) (lf 131952334995496) (lf 1761431) (lf 1761431)) (node (lf 12953493661) (lf 927847081589604392) (lf 12953493661) (lf 12953493661)) (node (lf 1585337443753328672) (lf 122608700719172) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1958111) (lf 9002893906963499352106) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 1135009371618508858) (lf 221207) (lf 221207)) (node (lf 14564253833) (lf 927840484922605620) (lf 14564253833) (lf 14564253833)) (node (lf 136905372803301) (lf 7969759126551875895304) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 8117459206319666413624) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 990902974870585418) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 918834384642424848) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 1135020364117213262) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 7305739396888977145876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 107214866432016) (lf 13892706443) (lf 13892706443)) (node (lf 135801968320663) (lf 9150449837458353291292) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388745191309338) (lf 1004421475300212774) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389615707) (lf 8117396146029278461990) (lf 8389615707) (lf 8389615707))) (node (node (lf 14563844233) (lf 107214061338670) (lf 14563844233) (lf 14563844233)) (node (lf 1564855) (lf 981897974504865832) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 1099000918181838922) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 9002983978956046925866) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 112163272949836) (lf 1826967) (lf 1826967)) (node (lf 58829174300683) (lf 9298140896832749518900) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584194661) (lf 7969822176946659196936) (lf 7584194661) (lf 7584194661)) (node (lf 3359031) (lf 945857084065988664) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1044950569250865232) (lf 1543577607)) (node (lf 100617462112403) (lf 112155823800336) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076869) (lf 1135026961187029076) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 882786898073387028) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 138551552344080) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 9298140883638609985564) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241869909) (lf 122606955888682) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658419804) (lf 1044926379995037734) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 918841538447507508) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 1135039055815114792) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 122610042896472) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 9002893911361545863218) (lf 3293449) (lf 3293449))) (node (node (lf 434217) (lf 131954482479188) (lf 434217) (lf 434217)) (node (lf 8634058124478159274122) (lf 9298086854736732602422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 909801896888844296) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 891820485607211076) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 8560280157574954451026) (lf 9740061023700435124228)) (node (lf 7852171315) (lf 1135024762163740688) (lf 7852171315) (lf 7852171315)) (node (lf 65426781003847) (lf 1004413776705437704) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122617) (lf 7969939277134040809492) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10182981059645083369476) (lf 1135014318951071772) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104751532957843482) (lf 864791188308672552) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105181121517887267174711324) (lf 1004413779926663224) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056879) (lf 7231925411090868355114) (lf 1056879) (lf 1056879))) (node (node (lf 1279072873855819796) (lf 927841589735833654) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 56630687948871) (lf 7084387492795500675124) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 8117233999950018412552) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 8560262125584258891826) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174537) (lf 864776894657298448) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960038027460) (lf 918839882737614912) (lf 120960038027460) (lf 120960038027460)) (node (lf 17248952553) (lf 9002983960264349253640) (lf 17248952553) (lf 17248952553)) (node (lf 3342663) (lf 945863681135755332) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 7969939304621831503942) (lf 1204357)) (node (lf 1433647) (lf 819754091852234768) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 1080976068271833164) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329415253) (lf 8117333085738890510356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13758603397) (lf 3506559) (lf 13758603397) (lf 13758603397)) (node (lf 65424767508519) (lf 7527082315773431414812) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885015) (lf 122605479493652) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238713) (lf 9002776811174164250662) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 138549404860456) (lf 14429642887) (lf 14429642887)) (node (lf 105565599989916) (lf 1080969471201902632) (lf 105565599989916) (lf 105565599989916)) (node (lf 942181) (lf 1004418178912763974) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 909820588586516522) (lf 2105473) (lf 2105473))) (node (node (lf 10551816850932691550222) (lf 927847087293972544) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15637979273) (lf 9150512901047276126260) (lf 15637979273) (lf 15637979273)) (node (lf 1117024664621465828) (lf 6789203534629336137736) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457325) (lf 8117477220718175928376) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 8117513259410799607882) (lf 4630585349)) (node (lf 1573038) (lf 1135007169977434128) (lf 1573038) (lf 1573038)) (node (lf 1089990970752647314) (lf 9298122896727891165262) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028021) (lf 7969822183543728963604) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837190347636870) (lf 113260637044752) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9076653869361651826838) (lf 927827290783072284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 122606687453222) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 882796791798988838) (lf 16980599027) (lf 16980599027))) (node (node (lf 14564139169) (lf 981891932828155950) (lf 14564139169) (lf 14564139169)) (node (lf 1441222253865320480) (lf 117653516222504) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990851) (lf 122610311200848) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 9003056036550084984874) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 113260637093966) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 8855274924974350483510) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8389501005) (lf 9002839845076273135624) (lf 8389501005) (lf 8389501005)) (node (lf 3178809) (lf 972878681830260792) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 1044953867785797712) (lf 9597689991)) (node (lf 133602945163411) (lf 113255335444496) (lf 133602945163411) (lf 133602945163411)) (node (lf 48933972254741) (lf 8855419057754612645974) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 8117459186528457113620) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 95663149137960) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398294605) (lf 1004411580500721714) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020088513050675347548) (lf 9002956955159259398182) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627475) (lf 963877534721294388) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 819750795330633774) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1099000919389798492) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 9002920932959310135346) (lf 3440913) (lf 3440913))) (node (node (lf 56628540153895) (lf 1080981571400237142) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162635) (lf 864793388674187322) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040714415) (lf 972852292208951304) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 7969903274725300846660) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188972292932182020) (lf 3473785) (lf 1098993765584830546) (lf 1188972292932182020)) (node (lf 64325255864341) (lf 1135043453861691408) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419557713690646) (lf 1004423672310235144) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66527500640313) (lf 9002956945263654748180) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147925139) (lf 107214463729704) (lf 12147925139) (lf 12147925139)) (node (lf 12550758555) (lf 963870381587218472) (lf 12550758555) (lf 12550758555)) (node (lf 139103053652125) (lf 1004421476508172344) (lf 139103053652125) (lf 139103053652125)) (node (lf 14093889000144529899582) (lf 7231952432688632627242) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14832345243) (lf 981891933365026870) (lf 14832345243) (lf 14832345243)) (node (lf 12027736550504384708614) (lf 7527136372163099492404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 6272640657369000624136) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 9003056040948131495986) (lf 3473695) (lf 3473695))) (node (node (lf 7046897705) (lf 1080949679992307728) (lf 7046897705) (lf 7046897705)) (node (lf 61028197556295) (lf 7896134310629814681664) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 1044909887589253128) (lf 7852679219) (lf 7852679219)) (node (lf 3293515) (lf 972885278900027460) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 972886378411655238) (lf 1204359)) (node (lf 11142328850567594819598) (lf 927840484519739408) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 9150548943038434689100) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306045013) (lf 7231925398996240449556) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13691486346) (lf 13086556176) (lf 13691486346) (lf 13691486346)) (node (lf 93696104730989123407757334) (lf 8855247889082935050268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 1004396186532397094) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 7969795171841569341478) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563860629) (lf 819750800632234030) (lf 14563860629) (lf 14563860629)) (node (lf 138550948823196) (lf 112155823800360) (lf 138550948823196) (lf 138550948823196)) (node (lf 13060808272824844976194) (lf 122608834936902) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067521) (lf 990885382684540970) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 963877535526600768) (lf 1564833) (lf 1564833)) (node (lf 127556637982856) (lf 1080962874132299828) (lf 127556637982856) (lf 127556637982856)) (node (lf 7181262891) (lf 7969795155348894924808) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 972878680488017976) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122437) (lf 3309923) (lf 9002983996548232970314) (lf 1122437)) (node (lf 16107700398) (lf 1116994970222805008) (lf 16107700398) (lf 16107700398)) (node (lf 64327403610195) (lf 9298239990318203011150) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040563618513076) (lf 9002839851673342902292) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1225023080250851336) (lf 117658683621392) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772813353) (lf 963856087936303132) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407855771) (lf 1004410480452206634) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 882796793678037030) (lf 16846315739) (lf 16846315739))) (node (node (lf 972878685320429716) (lf 1116999921649516590) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 2105537) (lf 138546787287080) (lf 2105537) (lf 2105537)) (node (lf 1876069) (lf 1004421478253002834) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7748461271151486107698) (lf 3285391) (lf 3285391))) (node (node (lf 270353) (lf 981897981551394894) (lf 270353) (lf 270353)) (node (lf 129207314784459) (lf 9298023804341949300790) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584210991) (lf 7748515291257270468616) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 9003002001051137835064) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 120953527566416) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 1135020364117164048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045589) (lf 127558314950719) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 909808495837659156) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 878307490923020316) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 918833285130780712) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 1004421476105519154) (lf 6241820749) (lf 6241820749)) (node (lf 16980599005) (lf 9002983976757023670310) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698373275) (lf 1116991674574110772) (lf 14698373275) (lf 14698373275)) (node (lf 11953868503918561476612) (lf 927837186387722286) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986815079) (lf 6567707497755597504520) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 97863783284786) (lf 3178773) (lf 3178773))) (node (node (lf 819750800901554310) (lf 1117012567442522202) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140421) (lf 8855364999165921312826) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856946257) (lf 1098953083654373384) (lf 62129856946257) (lf 62129856946257)) (node (lf 3227973) (lf 972885277557784644) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033385995) (lf 3219847) (lf 1044953868054364248) (lf 5033385995)) (node (lf 101716973740181) (lf 864776894657396764) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 1004393986301149204) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643491687329514818043960) (lf 9002983966861419020308) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810733704834072708) (lf 107214866432040) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109995) (lf 864793387331960872) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297830044) (lf 1099000916973879352) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105567) (lf 8117396148228301717546) (lf 2105567) (lf 2105567))) (node (node (lf 14832378013) (lf 878307492936286266) (lf 14832378013) (lf 14832378013)) (node (lf 13893165191) (lf 9150449850652492824628) (lf 13893165191) (lf 13893165191)) (node (lf 13282196226605860044900) (lf 7969741112153366380552) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195173) (lf 7748515317645549535288) (lf 3195173) (lf 3195173))) (node (node (lf 1400875) (lf 100059182333968) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758518798) (lf 981890277923520576) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16846332147) (lf 7231871355800711905300) (lf 16846332147) (lf 16846332147)) (node (lf 3457359) (lf 9003002007648207601732) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 8117477228414757322822) (lf 548869)) (node (lf 837765199679471754) (lf 119852807553040) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 9298276011418640646208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 9002758786880050085908) (lf 16846315731) (lf 16846315731))) (node (node (lf 1663115) (lf 3473789) (lf 1098999263142969436) (lf 1663115)) (node (lf 12416622741) (lf 1080949679992406044) (lf 12416622741) (lf 12416622741)) (node (lf 9076798001593970114710) (lf 1004411578487455764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 1098959680724369428) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237139) (lf 13086916648) (lf 1237139) (lf 1237139)) (node (lf 12550840477) (lf 1080966172666970152) (lf 12550840477) (lf 12550840477)) (node (lf 6241853473) (lf 1004421477313478724) (lf 6241853473) (lf 6241853473)) (node (lf 2023663) (lf 8117450191423830261802) (lf 2023663) (lf 2023663))) (node (node (lf 270363) (lf 981891933633462330) (lf 270363) (lf 270363)) (node (lf 15637995717) (lf 8855355988668131672116) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803303) (lf 6789167505832317108232) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 9002893914660080746552) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1098987168515063878) (lf 1597579)) (node (lf 16040452263) (lf 1116991671687872528) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020455122562727954) (lf 981897974504915022) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 801722104780570644) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301739535) (lf 100066497314832) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 8855274910680699322396) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191374922) (lf 1004413778718703654) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445854497302006923448) (lf 7453313359374526644262) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12416458901) (lf 927837191689322542) (lf 12416458901) (lf 12416458901)) (node (lf 516143) (lf 1135019264605519912) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1004423676739420234) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 8117540263416377835562) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 1135012670153392192) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 9150548929844295155764) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 7453313342881852227592) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 7969939296925250109496) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221666949) (lf 3260777) (lf 1098989367538319434) (lf 13221666949)) (node (lf 11289920813158069854226) (lf 1116998268757737488) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327135158341) (lf 1135024762163740756) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 7969876226739257507860) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 136350381572112) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542185) (lf 9150548916650155622428) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029609626) (lf 1004421475568648234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 945847186716491814) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 837768497676632116) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 1117012562409111592) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1099000918718709842) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 9002839868166017318962) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 1135020368882270286) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 927841584434233398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 9002893888271801679880) (lf 16175194343) (lf 16175194343)) (node (lf 3522875) (lf 7748524331441874059332) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 8117540285406610391122) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 138546787287056) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 1004403881100640264) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393785) (lf 1044916484390387732) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182836931262867980292) (lf 981891931620196380) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 1116991671687872552) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 1099000916571226162) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975708) (lf 9003056034351061729318) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478164982626875818004) (lf 878304194132918326) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13758931077) (lf 819754093865517108) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 666607517010395144) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 945853785531105330) (lf 3391773) (lf 3391773))) (node (node (lf 3825541159) (lf 85764591550480) (lf 3825541159) (lf 3825541159)) (node (lf 13758980293) (lf 8855419042361449857082) (lf 13758980293) (lf 13758980293)) (node (lf 13577380161132323209296) (lf 9002956938666584981512) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3211591) (lf 7969939303522319876164) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 9518817189505810874372) (lf 3408215) (lf 1044943972181082182) (lf 9518817189505810874372)) (node (lf 8633913991695749628042) (lf 810743593928343568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434513) (lf 9150512914241415659596) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 7453250299084138692628) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296319124) (lf 783712102706954268) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901719) (lf 1004421474092253204) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283609) (lf 7969759143044550311974) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159251) (lf 131954482479144) (lf 12282159251) (lf 12282159251)) (node (lf 16980123829) (lf 105558753935400) (lf 16980123829) (lf 16980123829)) (node (lf 1585337443753263136) (lf 1099000917779185732) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 1958079) (lf 891806190077001770) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 1135014320964337722) (lf 221199) (lf 221199)) (node (lf 15637995657) (lf 7896134304032744914996) (lf 15637995657) (lf 15637995657)) (node (lf 16175145189) (lf 8117333079141820743688) (lf 16175145189) (lf 16175145189)) (node (lf 3424553) (lf 891813888537444408) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1044946171204337738) (lf 1089541)) (node (lf 131403384938639) (lf 100061195714576) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970954113218) (lf 8043744299713359953998) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641320629) (lf 7453313349478921994260) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 105564055535632) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 918820091528314908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 1004423674323501094) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 8560118003799113007142) (lf 8389615675) (lf 8389615675))) (node (node (lf 14564139157) (lf 963865988708352046) (lf 14564139157) (lf 14564139157)) (node (lf 1564847) (lf 1080977167783411752) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 115454224498751) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 8560280135584721895466) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 981896882039767116) (lf 1564815) (lf 1564815)) (node (lf 58829979607051) (lf 9150666023434607001652) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930637) (lf 8117396129536604045320) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 9002956965054864048184) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 115455969345616) (lf 2617319431)) (node (lf 133602945179827) (lf 963882476215304208) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672078421) (lf 1117024657037197396) (lf 64327672078421) (lf 64327672078421)) (node (lf 113038991888536552793096246) (lf 9002893894868871446548) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10134659219) (lf 89620666974236) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242404404) (lf 9150666010240467468316) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6241869901) (lf 1099000916034355242) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025499227619436) (lf 91266713518118) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361547) (lf 927840490224205876) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 1135043453861691432) (lf 1630403) (lf 1630403)) (node (lf 958565) (lf 1099000919121363032) (lf 958565) (lf 958565)) (node (lf 3326217) (lf 891810588123512882) (lf 3326217) (lf 3326217))) (node (node (lf 1315106070263562244) (lf 136352529055828) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1679437) (lf 1080963973643927606) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 909801898767892488) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 9002902928456405270596) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188959098322862084) (lf 3408249) (lf 9003002015344788996178) (lf 1188959098322862084)) (node (lf 64324987412501) (lf 1135026961187029008) (lf 64324987412501) (lf 64324987412501)) (node (lf 47834326425623) (lf 122604673957896) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 8117513229723985657876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 83418980840616371454885892) (lf 95668450738216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824107) (lf 918834384642424872) (lf 12550824107) (lf 12550824107)) (node (lf 139103053766861) (lf 122607895183416) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007735) (lf 801734197529428010) (lf 1007735) (lf 1007735))) (node (node (lf 10537361557) (lf 927848737836482614) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504854511682) (lf 8855274923874838855732) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 8559955857719852957704) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 9002983983354093436978) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999399) (lf 927827290380009488) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 7896125303430559924288) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 8560280116893024223240) (lf 140753663541480) (lf 140753663541480)) (node (lf 3162443) (lf 9002956971651933814852) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 8117513257211776352326) (lf 1335429)) (node (lf 11142112669538808283150) (lf 837768490630152208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583965201) (lf 1117004865827668044) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867109) (lf 765693307761541140) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10470113412) (lf 3539327) (lf 10470113412) (lf 10470113412)) (node (lf 65424633258007) (lf 7600869292068403839004) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777879) (lf 1098983322371915796) (lf 1777879) (lf 1777879)) (node (lf 136905641107641) (lf 6789203551122010554406) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429905047) (lf 138551552344104) (lf 14429905047) (lf 14429905047)) (node (lf 138551351525556) (lf 1116998268757737512) (lf 138551351525556) (lf 138551351525556)) (node (lf 876647) (lf 1004421477447696454) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 9002920928561263624234) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 927848738507571264) (lf 1319067) (lf 1319067)) (node (lf 15638143113) (lf 9298086853637220974644) (lf 15638143113) (lf 15638143113)) (node (lf 1925227) (lf 7231925392399170682888) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 8560199078488010473528) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3195235) (lf 9002956974950468698186) (lf 172037)) (node (lf 16107700398) (lf 864793387331960848) (lf 16107700398) (lf 16107700398)) (node (lf 8929206034056095482002) (lf 8855419053356566134862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205941) (lf 8117396136133673811988) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 44531361898505) (lf 113262784528400) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 8043708243428550230044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 1099000915765919782) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 7748515307749944885286) (lf 16980599019) (lf 16980599019))) (node (node (lf 14564139145) (lf 1080959579020197934) (lf 14564139145) (lf 14564139145)) (node (lf 11806492703664705568800) (lf 119852807913512) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 127558314950736) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1098971775352274986) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 113262784577614) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 7527136373262611120182) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824881924623630630988) (lf 7305793433487435923464) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3211577) (lf 9002983986652628320312) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 118754504278096) (lf 10134560903)) (node (lf 133603213598867) (lf 963883575726948368) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610133) (lf 9298276037806919712880) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130743) (lf 9002902902068126203924) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 878300893853155356) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 1116988373152940072) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605909) (lf 1004413779524010034) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824900700) (lf 8117540261217354580006) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14698111123) (lf 981891933230809140) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 837765193840148526) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 127558314983528) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 945853783786258482) (lf 3457297) (lf 3457297))) (node (node (lf 10847144907794660253702) (lf 1117010368419266646) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132458688581) (lf 9150449853951027707962) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855513644349823500462) (lf 990866690986868744) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 8117477227315245695044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3506553) (lf 8560280160873489334360) (lf 1122439)) (node (lf 7852171285) (lf 810733698323644444) (lf 7852171285) (lf 7852171285)) (node (lf 119311441748167) (lf 1044957718224109576) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943320) (lf 8117540251321749930004) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537312389) (lf 100066497314856) (lf 10537312389) (lf 10537312389)) (node (lf 16845856939) (lf 981884780365135912) (lf 16845856939) (lf 16845856939)) (node (lf 138553297944780) (lf 1004423675531460664) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105595) (lf 7453313361573549899818) (lf 2105595) (lf 2105595))) (node (node (lf 14832345243) (lf 1080971125167358006) (lf 14832345243) (lf 14832345243)) (node (lf 98531217821735768159698950) (lf 864790090139303988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 1098976173398786098) (lf 3490079) (lf 3490079))) (node (node (lf 7046766601) (lf 1116978477548142608) (lf 7046766601) (lf 7046766601)) (node (lf 43435743043599) (lf 8043708263219759530048) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896947) (lf 9003056017858387312648) (lf 7986896947) (lf 7986896947)) (node (lf 3342667) (lf 9002983993249698086980) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 9002983994349209714758) (lf 1335431)) (node (lf 11745452199) (lf 98961684070416) (lf 11745452199) (lf 11745452199)) (node (lf 63228026200147) (lf 9298140910026889052236) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528305913909) (lf 801722102901522452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112160656146564) (lf 95668450738192) (lf 112160656146564) (lf 112160656146564)) (node (lf 101717107957927) (lf 9150395794262824747036) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 1004400584578973734) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360920) (lf 8117369124431514189862) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12416376969) (lf 878301994572759086) (lf 12416376969) (lf 12416376969)) (node (lf 138551351476380) (lf 963882476215304232) (lf 138551351476380) (lf 138551351476380)) (node (lf 1892581) (lf 1099000917913403462) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 1044928579018293290) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 981890282822516800) (lf 1826977) (lf 1826977)) (node (lf 1044953874094915720) (lf 1116991671688134708) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040943819) (lf 8117369107938839773192) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 990893079265935416) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 8560280153176907939914) (lf 10000343173)) (node (lf 1966272) (lf 1135009369000722448) (lf 1966272) (lf 1966272)) (node (lf 48933972369429) (lf 9298276019115222040654) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863540) (lf 7305793440084505690132) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1225023081257508878) (lf 117660831105040) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 66524279136309) (lf 981870486714220572) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407790235) (lf 1004411579963850794) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 9002893904764476096550) (lf 16846315707) (lf 16846315707))) (node (node (lf 972878684649324680) (lf 1135002774548742190) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526433) (lf 1080981565829988392) (lf 12953526433) (lf 12953526433)) (node (lf 7315726437) (lf 1004423677276291154) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 7969822200036403380274) (lf 3293443) (lf 3293443))) (node (node (lf 532513) (lf 1080977173353726030) (lf 532513) (lf 532513)) (node (lf 120410282221707) (lf 7600977392753112088630) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449960527) (lf 7969876220142187741192) (lf 7449960527) (lf 7449960527)) (node (lf 3391803) (lf 1044936275868319800) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 1098999263142838352) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 117653516222480) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135043605) (lf 1004384089891045384) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 9002920916466635718676) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 927831143905607708) (lf 14161436819) (lf 14161436819)) (node (lf 12953526453) (lf 927840484519739432) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1004423675128807474) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719069) (lf 8560280133385698639910) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 1116999922052169780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940561512599404548) (lf 963865983540953134) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 1098976173398556722) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981531652258) (lf 1135026965952036954) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928820162629) (lf 981886979388637242) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913489) (lf 7969939270536971042824) (lf 62129856913489) (lf 62129856913489)) (node (lf 3260741) (lf 990899676335702084) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033517067) (lf 3375485) (lf 9003056061838852423768) (lf 5033517067)) (node (lf 134702591025331) (lf 918820090991149084) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 1004396185324437524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 8560280123490093989908) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 105564055535656) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 918836583665713192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 1004411581708681284) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 8560118005998136262698) (lf 2105535) (lf 2105535))) (node (node (lf 1286293) (lf 918841538850160698) (lf 1286293) (lf 1286293)) (node (lf 15503909063) (lf 7600977391653600460852) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040680) (lf 8117315064743311228936) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227941) (lf 7969876246530466807864) (lf 3227941) (lf 3227941))) (node (node (lf 3959808043) (lf 105557411561488) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998051014) (lf 1080969471202066496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 747678907372978196) (lf 16443662547) (lf 16443662547)) (node (lf 3490127) (lf 1044942872938086468) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p35647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6840a05181904a1d828bfc5ed0bd61c4a8bec1cb0212035c0f1852b04b945ee372863ea2f31f8c3b1c7c90ec545de8bb845d088a379a8bbcde1089637ca851c575214545d60728166a2e7124428651718b7a0c9c052821a90ab22044418854866b0c840df8334a2df16f42d885e4a2db1c74199516b8e4a105c2875169868a0f7c2a4835ea2cf17d422b80c922cb03b412387a10eb9458e050872b0e2545861a785030a020e0a8afc68b0d361c4a8aec45701d91e8643d87a0a2b707cc0f48ea4a2b3153c2a590028287050c7f1854d20c9050e2a385491fc904fe09f81990285455e06f843685370c9414d5155806a0d7c037873d8e7a1f6a19bc321066d454e01a835ea2a30d3c02f80b3070507860e38065044e07828a7c29f214545367ee83e320a5452e04383c69497105c2058a4aa293223c3cb51478a1e45160b2914390521d9e4418766a283071489fc10d028144f686287f881431adc35a853a813b027400980a0a277071c0f05139810e0f22851c1c7214544de6dd8ddb07b2373289ac5530d2a1652899c18f017d44c60a484aca25f16f42f3512d8b7a074c10e44038a0602cc201512b810e0f2a894c1bf066e449e28791238fa620be418882ea2370c941608337837e0cda887c043019e00b2886c10b038a0b640a051098d66052c175510786561b0c882c5c50e2543e627f832b0d8a1c4a874c60b01be0972869c26f08be0324077478d8a8a073a3a5c56300a60dd23a0c77d0e7b21f43a547399f6a1ce439e85270a4a14846798cf5042243e4869911b1df63aac10582f503d208846d6803d22221e3239cc7391f6615547bf8fb521d21ce47d987830e821f842aa8f7f068a00ec29e835ea207034c87dc0430f0f05fc07e473d8e723ecc2aa8f7f0076154c7db8fb50a7a149c29081cf042243e488347399f6a1cf46d690fb1d56013c2b081f70066149c290821121f23bec886820b0ef6085439c878703ad43f60288072a1f73ed4869c5270a42084487c90d31df51aa635d87128d4b1aa437c86a49f4f061404f48058e5a1b9a3afc7e50fb11cf67da90f922063edc29e85270a4a148488791230ebe3dfc0208fb5005a442471a80371f4e43ec7558561221a1dec3c087390e7a20d443191251f6220141a485990a3943ee8818fb7221e149c292875f1efe01040168fa71f6a43ec87e9104900b3e4c1f288049f4f17cc2fa8fa701be3cfa87dd1091c6a00dc8818fb7221e448c29e81cf0f021cf4431875f1efe3ed487d912507d63ec2892c6cb08ba18a287dd1091c6a00dc8818fb7221e448c29e81cf0ef61ce441a87810e7a1d7c7bf8fb521f63bec2cd91271f260d2428e855f2249449e29e85250a42201640283caa1f7443c293851f21f544961c48f8aa2131d7c7bf80412211446e29385210422446a891c5270a4a09dc1368e351e7e00fc069802c8ebf1d7c1e7911f807a026a3afc03d0076443c8818fb70a7a149c292802d223e1f7c39e875f007603148848e35012e09dc22f912182c203ba88fc34521ea0d8c71a844701aa3e9a88ec1c10279446e1068efaa233025c0b781790365445e3ee884f90d2213a88ac2152227176411c510f80ae01540088cf319ea443a888c17b012d443e04b817b02e606ca886d1031f6e14f429385211f6a07ac0e78211220f09b48838efaa20b084477d51039f6a440c88285571efe00ec7da853d0a4e14841088efb0416083410f82ef1d563cfc0f581cf04d638d4885c043221305fc04b5107841a0bbc79f50fd8a4e147c0f590fca20b43e47da51038f061d043f085571efe00ec1a2853d06be43a61ef8f9c900b201422e844b1f6212bc7d34805900a218c87486290d963ec2880c73d10c618a287fc661022e0aca3f7c7ef10f61f6287eceab21f7087c0f050f98422021477d50f7824a04640d950f58a9a00e422f8362a1e714d429190f187d60da2877c6090d8a097a876c44b019603ba875c661022e120a874c49d095e3e9c1a585f30196109a873c0ef21cb1e04871c8510ebd4386341868d0e25437e35c84c4a1bb021404b400787aa001a344c6890d321c4a86dc56b054a01840f150d9824e435e08d81b2a1ab0214869c21f0415033e06880cf0365100e2ea8402a16f140c2ea8406a12b072c1429094800f001c00190b6a1a317d412350cf82160b5c09c50cd8a06100a3c6d0a703651d163a2878ca1971e2c3f5c8250fd5432610f8238a18f1bd42f3888d218b223c42950c390f61fba860c34d06d11f9639c87e4a16b0d3485a50bf8fce1fc285ec10d03651eee3a287baa1771cf440250b9800e0004421c55f06e51cee39d88428f4b1cf43d247e78e761f9a85bc59907651e2643e8788a16b155c1b450b381a603f23fac7410fe942c643d8786a15f035407e50ad818642ae416875790b21d5a08ac111022a00b2854c113021e00b2853c109020e00b2852c6b902a61312851c06503c5428627f83b70805064e0c9818f0d5e0bb4369909f8f7a223c43f509d86420cd284dc0a5213306f42878bbb905a1d1e3a38757017d191613e80d304b918fe32285230c7d2be65dd82c905760b1c57c4bbba1322eec15e8b16a1330afc1658aec8457071c1158206a12f29942478a5ea12b034c300825ca12707040858140a123017403081b2a1170114845508f808603f2846c43b089a39ba845c3e706d1) (ReplayFast.packedGroup 6 0x10c88c5155838e47128a9c64923c944a624891d6a24b0cb48cd511b838e46ba888c34522a944160e391f8a1ab12448ec50d39d6e473a44bc03122b92256390917291271c648b748918a8e4492447c321225122360da80ba910700d48c848818d6e44121b4c35106d121f6193919690f7042c8be4873864245b2434c345230921661a2915290870d1c42148318e52446a412c03d2221207e01c90d28faf072486a421b864e086a1b7c34706dd0dd61a38374853b0c9414e421d864e087210bc327042d0ece1a483b285330c9414c42e986460ba210cc32704310cce190833286bf0d141af435b868a0d6a1b1c34506c510961a5842486e30d1c1b84373868e0dca1bbc34706ed1dce3eb87728fab1f5c3ea47c78fae1f1a3d9c7d70f651e7e3eb879e8eb71f5c3ad419590620652405c83110151dae418876a8fff20c43ff47c99062207a3acc8310eb1003e3e4800e8f0b1f243c2474f8f921d3a3d4c7c90f511cfe412873e90472094411485790b2215a3fec8590ff91e6e42c879a8f2b21643ca479190b21e42404c87310112046439881090a3220c440481d91062072403c883100d1efe44187be8f27220c3c9483b911e20ea3a1c88f0e85206e447881a901b223c40647f9911e1fe23dec88f0f791eb644787ac8c9f2144327486390a2218a40cc85110311ee642887b8904321a441047f390d21fca3dbc87d0f6d20d643d88348e6f21ec39b480190f6200237ac8930de921ae44b86f4907f224437a483d912a1bd241dc88d0de9193e435864e8a3b20ec28e48399072147241bc8370a3920d641a851c8ef320fc28e4777907a14720cac77703291dd63ba81948ee71de40ca476f8ee606523a1c76f0329003e3a1800e8e7f1cfc00747378e6e003a90dc04721810bae19182ea85db0c8c17643b586920ed21d8c3490761109e1a58426a11b115484651fd839247f27f3c1bf1fcd437e27f90dea35b071c8d650f1869a43c28c5c501231546ee0e491baa3630d4c8d8514f8aea453a8b5c1bd22d548663948336a2970d448a551578c16455a895c351225543d61a290f4a1df072c87751098646442289cc35122711d2e1a3874aa1e7011487950a589e64292118c32f0461101e2818406840f0724103420b8392082a104c1c90411422e1a8908a898313fc26043cd86a20f321e3c351078d0f161a883c48c8b072c32244018a0610021ffc50307fd1016281840485630cb415842b5865a0ad215bc32d056d10be1a9842e85ff0cac17f41e3838e078a0efc1c703bd07960e381e4841b0724106422b811208aa12cc1cb04b109760e5825c886f0d4c21b443186a610c20eec1c703b9121e2808486890b140424244838a02120a157c32d055d0ace19682b284c3072c130425b8396096a12fc1cb04bd083e0e4820e87070d3c1c143c986a20f221e5c351079510d61a9843488ff140423f44818a0212028fac5c92141132627f84c8898b13fc26244c389fe130a263c4ff098d47be1a791f4a3d70b748f751b7892e47aa8d5c353235546560e491948a7314e48db50eb8a0243aa874c1cb21d143fe19690fea1b7071c86d5217808e42d25b5c0ff021604345b58ba70c9a0a720f0c57503c11dc63b88194a42b380c7038edd08aa3afa909c4df237d48460b881b2a41f00e41b0520da2f20d82905c0cb23911d86412876101d948262a98595240f14ac31e478f90e61e3a8e2c10d238a04ea902c7b1102720c440947af90e61eba901c62724030d843f08864a3ff03248e44ed59c023b528fec2210112082a8fdd18110c947e602e91f3227547de02c8065073d08be389822f036547d60328575070547ce05780ab00590d861a28360a3e314b4010913aa3df0cb432b810b05653f9e394850c949710445254eb9a3ba17ba75bceb7087a115c2298e449d6f3adc22584471c8d3ade736845f1fcd10ce1a984329c073adc75c845f1c053ade22b84531bf938068f78e0108be3ada8f7c44b088e37f28f6c4e1237d47ae08691c6a3d3112c7f451e788be112c7f551e58e42478420d881b103a223c4418827101e45cc0c48472a3c71c8424884e123a606e48a2476d8fae1db28dfc1bf237d47860a586b323bf106c25551dd8b8e171429d51db865a042c15751d9837213848ebc72122e619dc8eac82b10e321cc43851d38372138428651d18ad616528e7ce4f1fee10fc7f751cd9d063ff4224906ea3971be438086e6a3930d1401c80ed22f20d82219c60b0865471e280865d06fe12128e2c501214646b432e84849dab381c76a84491d7d470e64c8d470892343a219c0df086547063969105235214ea8dfc7290a1a448c84e51bd8292106c25451bb86a2169c29d51b9808643728dbc52d0042078a878c04521e146d60cb81a102710da61f28368a367067c0d68138a363035421a51afa35246b602c81e2a35713fc280842ea35315cc2b78712a34f10fc2248dbea34b070409c51a386a6035421951058e5a44128d0c3530865467e2af80510b02467603988490e9b20943a6519b82160ad28cccfcf1fb20fc47f250c5838e15ac0ef4797a18a1e5a8cbc0a5043946562d380910419464e2e985cf0a75124e233849286bb0d141ae51918a860d828c7c7010dee1a9a8c6c7190da1462e0868482a3130cac2fe860105fd461e0cb81a1027546162a483628fc320943f05183832e)) (q (ReplayFast.packedGroup 6 0x487c28652738d7249ca961c37d08014b0685183a0a57f042c09e52bd8a4214c432052bb902220aa95cc37d08094ade6ec81eb1af54ad62a98640a56702fc3ab882d25094ac640e8828a55f42740b492ad8ed61f4a955c0a7017d4aa68e08360a54f16ec053885ca54b0e94201480d901a209c28852a3905e143a0a6c14d029e00b2950c5ff23454a7e0d982a904611dd63ab877490a7214c2f2529d8aae190294dc0a517754a6632c8712a52f0e9c94ac5c307f54a4e3028712a523170c10d528f8b024a3639d877ca5171f4c4178510a5131fd43bb5287814a02fa942c4e70e36143a938c1470d5e0bb285ec5012179497642887cca4af03dc942525183fe0bb2924c6b902a649ca893c1bf224d490e91e85e4a4531c94910916aa423073c8e0c7850fc5465e85585109be345243a84bb3835204e25d7d0a905692eae05483fc974f139c3a34b7d836e139c5be4b958d8a13223a3c1b9082e45ac928882d031e1d1a5c4c64d020a11d25bec417224d2dae08582b296a716ec9244ae7814a289a54fc0430131289e84e9259017d095e35f815504ae0bfa4afc81b0ec925763b387708f631db444544a795ce2ebc25387b1153e0c445be83210e5206fc92a87cf0fa61ebc417875912ba14442448a27046a0cbc06180bf00d207cc0f480a3014e2dac5ca81c10a06484409d495d89ea1cb44af895d16a52dc60a586b305d92d4e5138235081a172c5ca85ef0b1e1624050925d0dcd2a7e54f924316e22a7c0dc912716fa2d4c5134b71953e289c9218baf0f6210345ca81b916a62df492a91bf0fa612243ac876b174e47025a9c1b9175e129c573830504662dc45a98147014a07fc0b487650ed245243ab821703d202ea3d8c4a717121ec41888b7d037e37c492b47b19712129c5d78a9f037213943d8912716fa0c141198b71144e2d4c0a380a5173f05a491480be8f6337c45c444a797661ec45be81bf24e22ecc8cb8a27081a2e546f88b890f622df40df92550f9a21443e987c917661c6c8df84a7080608d2253c3a5076e2eac35684a70da210f45cf528581e600b2748c183027537c62098a26974f01a40b4816d0292038c5d591f5111b066c0d4813a8f632ecc5d78ae70f6222341818b710d5e0ce41198a2716a606f40ff928117122e9c77c81f503e6079c78f8d8b1d1a363e2b591ce911b1ec45d98a9f24fa289a3d8cbaf1766289c19c82330f620c0c8cb8b5316e207fc2098b89037a2b9c4468df1174e3bf46c781f503ce3cbc7488589239f016489d4df183e63bf45d3c093040d2236357871b09e22eac5cf814b05da1f143de882f0f9221fc28684ab087a1b423d8ca27175e08cc5a980a506760ce42068b9508262e240de8bb3153e0c742738ba70f6201a444687530ece05a40a2814917561b1493947b196a6029457387b1111a36bc3a881e72292085c1088df08f632d4c19385c915ce07cc0fb81e91f723ab43d88589071644ec0588404974f2ebc5138a9f1766139c1198b53014a0cec19c840d172a104c5c481bd0e362e9c034888d239e1d4c3ab80e30ece20b40b4850d029212245d591f5250706a409e4ba7975e289c54f8bb309ce0c741198b53014a0c9c19d8339081a2e542e48413171206f439a871b15ce2e9c44691cf0eae038c416850d091204fa5d3cbb3153e139c0de871b03e607a43d88489092e143427d8ba710561b140ae83b721f2132440883ff0c8e10641b584708f6304fc0a080e316d605b43b587b0a5031c6c27185b524ff4884287527d837a1c6c273850f105220b43b38757226744cc0b4527b8b9617ba93cc56b227549de0a984c6a4eb052426d926f8d5a12b2935c1f71bb52ebe9378baf24d30c4411f4baf975e2a7c9358b7d036e49a49219126a4e70edc263526b953e49ac9395253876e494a928c1b924a149ce5d7926f060a2dc492181b90e4a051c91f5271a32e449a937cbaf176616c49348a27232e48ea936c3b70805497e1b5839aa4771c6492f916a91271abc44985bd03fe214c8a487bd2476086a0c9c6af0da6064c43f9149043549ae5d79269882e289a933c3b724cb057436284c68ddb0de420045e986f2101438384848bc717a437685e2a4c706e42875261836e498292fc829105a214442b925ea4c31c9c84e525f8da61bc42f2525d865e140c2018713077217ec29d525b83fe086a92cc7590fa5495e89384dd173d4956394909ca4a7100c11c5251a2d6493e8a18168a49b038c09d51278e52449c84e524b827e042c1725249814e0fea923c8570bcd49160a38168a48713845cf5241810e027a91fc1692286143a91ed2350a2148ee0c782eca3bf052435691dea47316ec2f352378a1e48d6417885aa4671fe43a8523186720c7a917c56b235948b6060922b8eb6179a914c7570ed1489e35684aa90ab21543695225902211ca911c1a902814886369921f90a220a290ed16b23f342ac06051e586be1f843bb51d99076209a856c1bd082642b4287405780aa015c0d9473f8e7e1dda8ebc417215a45aa8e7c1b902da1da43b38757105222348b580a5175e08cc5a9485d817e17943adc75b10b947162e48404a38322340c78168a35f1534901519b90c614728cbc4df173d46462e485eea30b0de4242517d814e03028b9c71b09ce14328b7c0df0c16097a8b6c011003a03f28aec1c7238108be197822ea233) (q (ReplayFast.packedGroup 6 0x11c145939f22c200743c3539f8516013ca218d291aae16641a4852b0ab6190416e909519c2152c01981e90bf24e7c3bc5101a2021f7aa23c40b189151162988436a887355ca1f82111995510627f8ac509a63132a1fc4ff0a0650f604885a7079950ee300825e878b0f941e254398dca13eaa1bc01b012d0f1e1f88d36878b13fc28183c7078a004c29090c0a86b140427f941ea8670bbc18a543183d24cda8fdd1fb0c51289e20681bd014e289aa17c6010c854a460549290a85b06e4534850ea85350a4a138c92a85304bca1094291a95295e52b942b8e1a1bf42f7542988763502a13c45f08923564923d4231a8148d6923833298ab1c9420b916b14d348d42f3483f8d6620fc9784a579a6e14042818a690816105c52b4a698a02140c618840d14d130be28084ff0a0631542058c2ea48f491c3e8525d837e1ca435684d110e64974368542581aa10daa10c50109fe5082a11c5ff2355508606a8430a83f0d4c8ab541d84ee073a36bc71b0dad506e562941989a22afaa0bc4df0c3222548ea867aa82b1cc435346a98e5a1aa2a09d2cb0afd504698e91a0a81f0b9c106540d80a6075aa05c56b27c9357613682771ab95026298820ca80f0bbc8ca54058e621a7ca01c7070bdd500619c8316a7ff0bbc10653fd8d7213029fdc49f18254fe6337857ca7ef14a489d53f5843e44ea9f9c135024606ca9f8c4f702a613f29f7c15309914fb60058072a7d70bbc12f53e984da387a9f3c55f00a20dca85cc55f21714f9614f81e2a7c7158497d53e18abe16029efc29f04b94f760868480a647198499153db8706016c1d15305850a4c129ecc54f0bea073c12387a10ef54f5e144863ea7ab0a249e9c69722f54f460db8723255d4f3e0db92aea79b03342fc8426a797032407353c985260b429e3c6970c7d4f163ea88788f5309243d48778a7871c8c19953c18fc61d8c07453bf8a4214c431d53bd893e109a3a2c7450fc54eee3f1876301d94ee600a802301354ede00d809aa76b00540118098a6970cbc194823ca173014485c4c9b8e1e1bfc64d934aa767157c85fc5e10afd42e61f88372800f0fc400390bf21714ec62af857ea75f42fc1d953ad8bfe46829b8d371039d4eae0bf809ea75309cc0e753a78fd61dda9d2c1f9274700d49d0c7e3273f1d3c039537584124dd4103539d8e9a43f29cdc8630c4d4e66257842ea72f117c8ff539180a24e429cac671094d4e4e01b81f326754e460fb933aa71f014499d538d8a6218f2954d2a9039d4e2e01a938980a24df29c3c5a70122083a9c2c03304da1e329c1d35111214dee946857e99374dec64d53818b3a0eca9bfc77b039d4a3e2a2928f0f194df63a08072a1cb032413590e4a6f70cb419790c4a6f300dc13890e4a6ef164c34f53758a52006c0f25373803602629b8c7830fc20d7a956d2ad02cd4dbe33784570c4d4db62ab90f0a6970cbc194934a996706ac0ce813899374d6c64d821119654dae2ff863aa6d300dc076536781be182c1305365808a43029adc32b065e4d6a8b2c5f501924594162936381da47ec31353618c02096a9afc181211d4816902829ca6bb19bc253535b810a081a872c0ed21ca1e329acc03726af03b487281cea6ab17e40668424a6a7189c9a8c8630f014d3e244813aa69b17d4313534b8bde08da9a4c32d065e4d1e02c81dca68b0c8c357883a85770414326824305760a6c43987ad0f954d0e0dd8a26a68310b424352938c124a4a369c6af0da54cfe71882771f494b7e96f839ea52b02a494a52e589a21ab438d81b925ca4a1297ac1bd014e4bd4288533d806607cc2a78273267701cc99cc741039d4cde027803500e61cf41ae533582ba1b1426252e78e364b9a92cd25906654cce0a386af05d54cc638d84d10a1d4aae0de840d25550a76326810505394cbe2738168907f1efc41f532d89ce2cf2995c55106c1443e04281c9221d4ca60dc814909a6493e927850ca5b306e496c5327a64e3efc3399088a64f19bc33a8fc2a64b09345b552398af648e2991c117090d4c86356927ea63f192433d531d81ba03640d9531b96d6042c140813ca633138c27284dd15894c5e209840914b54c56195815103654ae605885c925714c4e0a983bd098d4c46615840d14c94c3e2068bf8987f103461f530d8e4a16c435684d10da54c2e1358e0aa6134c24538840d18754c2620b840b14b54b8e2ea80b30809495608292e296e307fc5b847cd837e07fc359814b24aa0bb43df87cca60f06fc92a524989de4922982c6010c814c0e0a484d922e945c63599170a5b3051c35984d305da4b640b448539076214a899c1b50eb21dac8995301836a104c95952ff814e06d420692b2a54f1c940de92a68eeb1dd405f52fd807a025a97dc04f03b14be62d2820ca1df097c877860b09894bde38090ef05654bd61fd87fd8ffa20b2979c2af0cb6097a978c24322114bbe0698258a5db045c24252eb821a1212974c4df24754b9e28692e5a43e1b420c9c1ff032549fe38d927ea5af0d4c1a884c2a2e307fc8b892d705d94b8e326829aa5c30efc0ad84c6a5bb0edc96e52df80d2030296ec6f70df64b6e26381a321994b663b587c4a5af1efc3cc523b8b62105c91d52d58086025a969c10d23094b460a484aaa59f068c26352cd8e7620da965c73b0fb54b2601f805700594b1e1bc83fea58b) (ReplayFast.packedGroup 6 0x51fc6709423232e513421d8d4aa8ff157c2b08577087a115ca45944ca32f157c2b09423289a10e4a3f4c778abe15848cb8d1b29025134a468439087610f463b8d4b26da3382a46c5610abe51cc2bb81f5232e346c33a87090dfa1a9c59d54818aee5204a45d4211a6d522601d9202a90733548f78c9ea90306b40cf919701c604f28cbd483290e465aa3dc385290151362808503195647bc68a5197a32e51ec2bb8d3701a60a1487d51978ac2157ca39948328ee07e467086710066465ca26548781c646caa42c1f5039d520ea3d94350abe0e3468a812d284a520c01b80cb0a2603b487187df07260d846a5548388920e4c6a554818abe508c68a8449088a352ca3fd36d18ed51eea3d81ad0e120acc2af85610ab646cc1c6947da35a3292a3dc1ad0e120acc2b0855f28e6144c2ad81f5025a51dc01981cf0f061d34a3c8ca500e601240f15479a2c2012403954778a02140c63591ef18c1465e2af8513039e1e0c3be87e10e7616142f091971a960e1468951978a2613fc281835f079e0f648a59196a6bb183c2af85610dfa1c242bb869f26ba346aa3acd3701a6098c87d54738a02140c67591ef194151c60fb9384a8df42c43a4546d83d607dc63052a980764aa2a32c0850415518e1319421025e33c4132910319b530e661384df18714fee22083d727f54cee027933aa8c304b41ce4d379a6e3252a2dc29f04b534dea328d3700061514645945b284a3264a3083491072213c41b873b07aa17842be85b728c61b2c64280b9192134dea2d8d36a8d713fc28180870799516e2cc859b191250fc63f4d379a6e516aa34c339043e08d269bc0030e1a1bf427f85031a6e32149b68c9128ce322424f85ef1916178461b83f10a0a321c1c28c8ea8cf13fc28183e7229534de69b9465991250fc1088c7e9a6f1514a12834b00760f641af87d9106a17e464087db0e76322c2f0857f042231fc0fa81eb03ee320c63e8d3718bd518e41c8777109e1f842db861906b5518628084ff0be617d4646941f19014b2e0fc8859259642fa8ebc1bd23ad517e12e82fea8bb34ac24f8d42a8b7508c64654598c3e3142a2bc5f30c4d513628085030ac2157ca26545587e21dbaa29c12b19d551462b0804f03e2075aa27c54306bd513668e91ef1969512e07c84faa893060c27f9438a88f0ce4143831ea88706fc394833322463f9aa14c339047d509e1c2813aa84b140428185610abe31f48f78c86a73f312c2698ac2a71f14146985247a48e19c43378cf4a48f353c33a8cfca3f70fc461351978a02140c2b0855f194e47bc6884d59825a31c26abc00b0849354620680a7037a465c0604d4b8a02140c2b0855f1a83328c8f78cfe9a6f016414f821f03b934a6a108d049a3714042818cad23de345a685c1f721f933e62478c4099c314042818cb723de347a665c50109fe5092649c0d304bd31de28085030ac2157c65791ef1a31317624d863e94af1804069828504bd1fde1f4914a8edf014c2b1837288df17cc8fd90ec88471b2c53343c78a0213fc21891ab003a14ac8b0407da3aa19fa037c8110edd000ea218d291aae16640378d0b07b201f46a883c71a82127c2208003084635642f98427001a00141da87ef10d1108e1e38d4100fa3544a218d29093e01bc68584411aae000c9e68ce10846324c142846e80070f642cc880321761fcc3ef83b5000621a2237c423192601bc685807d1aa20f1c6a08441288634a424f8d5707b2166401d88690fb2430c40083b5279a01fc6708ccb0c02034c9f5442380de342c03e8d51078e350422094431a52127c6ab83d90b3200e406588690fb21f8c86188010ec60ed49e6842701d203b403f8ce10be205841318ccb05de0c5412d82d904e233e21e3c07d1aa2355ca218d2900de342c1ec850109fe0d4c8ab8ce12842324c01c845b019221a43f1876304d603b21d5c05b22c101f62658d5700de342c2a4870d0dfa140427f8d370bde0f1c03e83ab084635041a99157284650842188ce11ab2324c062846d84de4722211cd5700de342c2a494431a520f6452b8423084211b463b846f0bbb1f641ad446f9aae01bc6858549288634a41ec85990692430c1d983f11a36016c8b0855b106911b66ab806f1a161524a218d2907b216641a485010a0600d442c87d921860ecc1f88d1b23de32c4027873687570f1c6ab94431a52140c1d58c290bba315452a43c79aae01bc6858549288634a41ec859914ae50a4a138cf9192650846a0841b0876352c0968c77006a21640f987d90fc6430c3a783b5001201ca037c06f017313fc1f580b7830a13e203ec50309fe309c38686fd1a6e17bca23406f80fa35040378d591aae510c69487050dfa13fc6a886e70886127c3658c4c80fb508464994431a52140427f843123560074295852322c2346c1e3806f1ab2355c38286fd0a0643c46a886e708ba1b2c616406fa48e183ca218d290692295c62e870d0dfa140c9cf8d4b072631dc9c78c932366032c01882b90d2e0e1469b85ef1a3611bc236805128921fdc3a7806f017202dc984800f0cfa01f4438876ea8934e7c6a58d37288634a41c28d1b07e2355c1ea85990762127c9b68d50a71f155c1c98c771aae04bc67c849b070a4c1468d8ce103e6152c0198265271d4e7e2ab8a57035a14040cf85030912119c68d91ef19620e2463b813b0282)))) (q (q (ReplayFast.packedGroup 6 0x50ac90191ef070a32bc65485051a35480e27f8d1d24063444689849f0bc23122441c437185e01bca3b81f70a8a012c280850311061f6c39d916723de347485f8d12a2cf01bca3b81f70a8a012c65a90bf1951350628085031a8143ce0bf90b2985f15dc69b854500de51dc025850109fe140ca10944d21e647bc6178cff0876110468d8d191a3a04bc0c0947309f20f3c9658d12985f15dc69b9421289a140c280854521e647bc8b3834b00de51dc0fb804b06aa519c9018d1d1a2250ac24f8d130b3230bc85f841d2599459e6708443088e346405c8cfea1e715dc69b9421289a32948798ce1087a111c9268d1aa1e715dc69b9421289a01bca3b804b09fe43cc651843b0882346c6578cb5025e0604a3984f9079e4b2c65450f3994a155c8788caf070a10e468d44378a02140c8b38d1b086e43cca26844b08921114670920323de49361c28ca2a40733fc9b68d18a1e7140427f9423086246ac670801d0a56117422f91611a3243cc67f4437886e01bca3b803303ee15149019356886f032c0648437289a182c0265203a2ce346c131827704e209ac6709473009a180434b833923fe32d46528211193a0214177820d04be14a400e9160a3ff0a7c172519783ee1514138937900164e4a8b3c06f1a97038c0cf81ad269d0eae9bd81ce80df0eac652806f0a521f5c2ad4ccb8f06460407344378a0213fc06280cb086e51321d5c3ab2846332c281850123de016c037852f0a5a14a46a58c9d042232d26a5c03d035a069c042802d041a0bbc0704ccb8a0614048f78cb50422327442fc08522150eae037852d0dfa140438485030aee338442f83ab23de0e341c48d1b0d3e328c33784531952316e281931090bf140427f85f30bea51348ab804c87573294670854100de14ac294804b0aee0eac42f8d37199651aca268d11069620d462cc59d0fae32fa42fcce10a821bf4384857701c600dc13b885f28e61a8433881f5094e073c1478781286a218c63b944c90bf329402c8ce107561e8413b8c5b03ba087c2adccbf042234721d5c5410ef6217c1d5803704ee4dbc0e78d1b03ea04dca3943ab9082150402585771a6e0eac09594730ce216021d5c5771a6e07d48ff406f8ab601341d58ca50aee352c131806f18b1352e2ad804d1a9651cc1d586fd0e1215dc8cb8cff22ce34dc9018ce10d4219c414084a6a4071bf438483930aae1a9c98251978ab601346a5947303ea151401d81cf0f061f8401d83ab09fe140ca2783cf229634441e88d12a2cf156c0269435289a352ca39803703ea15140e787832302459c1c98d1aa2cf032c21f80ec98ef112c313455b8756329402c81ad0e1209042ad82b303c515e63d088350492165ca07455b875632948d6855b006e09ac14885771a2604dc68d839922ce33849b685051a31156e2bb948c809715dc2ad85610abe012ca3b83ab0af234dc8cb804d18ee47fe0959472a32f156c2b0855f009651dc1d585791a964d74a394d4b875652422bcc5610abe012ca3b85790ab63294037c26b04e20134a479472809715e42af856100de0134135855b0ac2157c0258ca522c200742bc82630aee43ec69b404b8096122403485010a0615dc8f783a098ef09942bc406f8096122403481ad033e49340374c59a20634da037c57728ea15e2025c55f0ac215dc68d91ff2406157c2b0804b18ee3382026c5010a06520a025c55f0ac2346c8ff812f284a465c6a5803518b2157428985192846513422480cb06c21f643f188010ec61d3c212842701d205240fb807500e606d4026804b00de11d28ffc55f0ac215e40d685010e12140c2bb947323fe3384a3c8d3704ca4d748f782b528f7425464f547980d2521a8cbc5790abe15841c2919728e609c49aec57904c6157c2bb8d3704ca440c66a51ff84e615e28cbc57724060e142bc82630abe158463b8ce10d2e155c320860104d6335263bc2770af3157c2b0857718ee465c68d813728ee480c2af856123fe33842ad91971a3615e46a58385194a31dc28985190a0213fc01892110ef61e0c3d0918118b651e4a26935d086151e6065844b01d947fe2bc8d4b0abe15848cb8d1b0a26508c1c9944d28ee032c01891ff01da438c3c0921183ee073a8ffc55f0af2352c2b0919728f6346a2bcc55f0ac248442bc845f089251fc6704579a422157c2b085130a02140c2bc91ef23fe327ca1a920b289915e690880390a2631dc2af85610af233841b087d90f4214642ad8ca518b647fc66a860104fe09749aec01d03c5316e148829f19aa03241234579a42200e42bc4c598a02140c62d91ef18b115e628985190af148462af8561232e346c63b8577240704bc69b4579a4060d842bc9210a6a34d440e751978abe15848cb947919c24d74a448d4aa6bb157c2b0947919c219bc24487090aee1bf434f919718ee4d7469b812b167607dca3b535d8abe1584a3c8ce109124d7463b855b01c606b40cf813b05ae0e24a3e5491994a523e02c93e4a91319bc2898519291151e62af856128f251fea11944ca8f351fc8cb948f0ac2157ca3b84890a26156c2bb803303ee073c3c1874d28f20e82a47cc770abe158428c855b0aee0e2465291ad00b24f941488cd5019a091c3d3918126d252360958d36a8ff352c8cb8c770a2615dca3f548b8fba520642785b6a8ff12249058d3702560e8a8cbc55f0ac2) (ReplayFast.packedGroup 6 0x334a038c437001e01bc38686fd0a0615dc441805108da0eb40188ba30a7e17bc65593b30bc22124614874d081a01c2655c031232e33bc34b8c2f21ca33625d1c46d0aae508c69c83ad00de13fc28190f128ce354c695945d23f511b6037888300a2155c21b942309fe140c2bb942b08da34e401990f128ce354c695945d07e24f9c61b87ed082e1d3c038446d8aee34dc0978883086e003c23685570422330c3eb828d0a62126c320446d8a7e01bc00793b31082212c3f2878527ce0fc429f946719da00cc908821104ca33042368cd69107155c1c9942300de13fc281857718e243c4a33942b18f231d46368c6f0bc20fc424f8c36886f10740fa888303ee10dc634488383ea32aca11800f28ce4db41c988830d2e0a24617806f09fe140c0fb8ba318ea31b46378c65093e0fc41358b90995715dc69b812f1107220c67d4c9f85de295a2c0c2ef056510760378543083a16041d6803906c21f8c3c28c9f03ea32a613881ce993f01bc20e85810072150c1d683610fc61e14007942319e21a5c5d1921104c609ac3d28cda974733c409b8c708b03150c2bb8d37284204bc678803b28c607d40e7938b1ab110760378577083a327c2c08d37025e33ec0fa8ca904ca440c6714581993e10742a1800f0aee0eb401c83610fc61d8c2c081f703ea2e8c67d45818096150c01c83ad06c21f6c39d85810cca1f8c3c2800f039e09c41358cfb0f4a338a654c5430aee34dc01d81cf0f061d3409690fd18f1327e2bb8c9f051a34da64fc2630a860eb49054bc78e424ca220ec577083a04bc69b80390a860eb41b087e30ec6003c5e38ba2985f09fc3d24bc780de00e42a183ad06c21f8c3a78d0a974704dc0978d3701961a5c9b4826304d61e94632441d883a07d4441c70d0dfa140c2bb81f718ce04b42f78cef1a6e17841d6841f98521034531441d80de150c0078577083a107c69b803906c21f8c3c281cf04e209ac1088cd1197611b617780850843087c103441f86aa0dac2bb9460883b01bc2bb83ad088234dc021803b083a098ca248cf704ca43cc66f441d8a860d1c025842126fe1f9441a804b0a0213fc20e841f0bf20dd45d18051050a04b463244218a86165c2cc946b039e4e2c0968c6c801f01bc1a3804b035a1c242bb8883195a003c69b94210a8a32ac210846d178e04bc65082b503ea425464f85f91952328c01d81cf196a1dec6178834995315dc0078883195a34dca108cab08da2f1c0978ca103ea1c3437e84ff28ce4db46538ca90bde32bc65a849f0bc22d125e3ccb7088e110c6888ca288db15dc0078883195a34dc0978ca103ea1c3437e8ca90bde32d42f08b388843108465b8273025e3282210c1ad0e1204bc65082b504ca51ea007c883195a01bc1d69167001e328c2a1803b06c21f8c3a791c904e2328409b8c6128da43f21d7c2ef0639003e2368cab22ce0eb44418cad00de0e4c6308ca90062519c653800f0a7e32d2007c051068e012c28084ff0a060fc46128c2727ce10843f687e7001e0ebc41b446d875a038c4418cad00de06b4280870909fe140c1a9841922ae0adc2368ca3072632a48d58431236614c401182b9079a329c1f88c25178e1934082920508e511b628084ff06a6455c64f9167075a150ca11846d196d459e28084ff01960324655941f193d220e441806f06d615dc24483989107220c688c0b9195d220e2828ca88f4b0a7c39bc33905c910de1c9813719d10eb60378437075a508c39b826304e2220c6828ce90f4a10fc09b8d069107508c22a845b089234f469f93d319e11e96a1180370a8a3414634844503ee467c684866522f51cde1d680370a8a10dc03787370f4a4e4463447a5a84600dc2a28449272231c239bc3ad284600dc2a2804b0a061cdc22a84491a7a04dc67881f5039e1e0c3be87e10e760d7c2bf83cf149634c239bc3ad284600dc2a284371a0a10fc683813719d207d40e7877d0e76012c2bf8d030bc234321d6c0370a8a10dc03783470096140427f85030e6e328c6878277089634141a99157086246ac66980c50046007429585f10a620f3468083ad18d246b4148913b048e1e9428e821f0b3a32f239bc545086e038c03783470096140427f850308be470c65b835322ae10c48d58ce7018a008c00e852b0be214c413583cd1a5a220c123829103c50eb62a2834700a248443bd87e50e6e20d41d693e691071e9428e85991ab510de21b85232356155c05c9166886f10dc1c990f1110510de03790f11a2210dc2228c711a6215140fb803300a201cc3a7884b2766350a21bcc751a6a15140fb84370e9e212c9d98d52a2cf459c6aa844b1a7d459e22e84451a8d34461a6850109fe140c8ab9423086246ac0118531079a459c22e8c7b19ce34b469d854503ee00cc13583f11a22073a8b3cd5518ea34d46938cdf03ee0fc49c28d11a7ce1fac3c148839106508c6708d5508ae3522670c45d08a2353a441c88318b311442228d3c910734fc21f8d48886f31d401890fc869706b40cf942680df15dc21b8d3700de5084a26406f8aee10dc037947700661514025834b110633842f99167194a316441a877b242251c4a3a804c98b3165ca358c591a21459e280850323de220c67085f3069615140258cb5185e20d44209166985f165c2cc946b194d220e1a58437185e15dc2808503110635042ab946721e2)) (q (ReplayFast.packedGroup 6 0x4fec8294b698c922da21e4c59f0791518604180810365280ea309531140554ce0228096aa631024500552f81b60bc412c552d8b42082aa95c39d0746125c1c15529811a06caa93c49725d554962709442aa2b429ca8a802ca44b20ac20c9224a6e700449b955238ce241eaa48d49121cd548627184d11709547e1a9933513bd536e27394db265d54760de94a6aa37168410455198b6216cc5c5551787260fb29edd3db0731545607a8138849f0b5c1275513837a103428855118592510aa86c52b0a62175a8aec70f0e061c3438391dd22ba07240e5950caa1f0acc158811322755436a8682b682cf13ac0b35175828e45d2a86c1a105fd47560e381cb056119f68ea867caa1715942ca45cd8ba21732a84c7170c3219eaa83ce7308763932a82c019004e027aa81c15d063552361a9834f08fd1bae161948c849f093c5b546818bfe190233ec6810dd619f2a80c153086953de38d94f6a9ff186436854fd816a06ca4f6c1b913d953ee27784c6a9f318840728462a9ef138c28454d9a9b2142a96cc1ff25b153d620c84c8a9a31214a68847ea9e702241054c23a34213223d8cc230c3e2e2a0b3c6d10f62059aa78c621094d53be35782e8a58b4b14369429b8f5e0a6aa76c0cb08d953ae20d9050a9d3054c27884c689e713cc93b54e785de0822a72c64b107d538e3908510a9c3008c00e80b4822f045c15b546188265182a6fd2c50dad53760828472907f0c9441f54dba2861432a6cd1432205535e1808261051d535638d84df0a19534e2739442a9a3044421a54cf89ca53360dc92449877131c26081572341308661d84091841532e3248474a6731c94288519ba33618a2036d33900d953262af928e84a30a3c128831aa98f045c15a54a58076073aa06c563281921ce06d94a4836f06dc4394d5d9aba35cc1358da082db0bbc147416b82d6061c0b654c59726103451254c385de0c6aa60c185063d52fe504840b140552f603081e2a7d70a0c9f554a181065282a5dc18507d952e61f6809aa96f482c18190dca96b0c0c97e54b3982a16c460c54b189de1b9a60dcc21091e306aa57c15d05fd52b6032913aa93b0184a4e54ab8b6216cc5934a5994b2102452854a986664f1433f54598c365162a53c64b27155296178825ea6bb392c9ae8e84a9471c5c30d867aa86f0044a1b549b8022526aa50c173012d527e1ec8858a93b0a940f1528b837e4a2aa4dc08302e6027aa4cc7d90fca0dd2a4bc0d304b952560c2809ca5171ca49459218a92719c484054918d664762a47c023012d01f603e8510a91b192c33f5489a3aa144289cc3e92271521e042809aa90b035c12e5483964616d45a6547f842a5192a3ec5f501920922a09d41306bd1d163a29450a8f7032486854178036082aa08d4232821459613a9164a7b31964a0b519f899a467a85fc53f217d4e4e13693d8a7171c5c9c5532189a24c82872c03721c94bd620692f4a69309c49c952a7881e4a9a997c1b9265d4c6e16b931a95cf06ec5735153891e454a88dd349223551e62299426a1cf06e48734bbb837a2eea8fdc4d323f548462a29210995300dc6544d59888a3562a3ac543241d1aa619586a8a76714fc9d9529781524a5a8efc4d923bd46f626c91bca25b0c9c89653e38aa251d29a0c1f127c54c4e32c9340a50b13c4989527383724a12852c4ef24e532c627f90a4801f003c658547580760d7aa39c31728e30c7c0a882fea8c7150c42c5241808a0f9c920446f889611baa30c40d1635513622a8360a84f15341b05425895e0f2aa0bc5370a6a045401683810909503e06780fca7eb0eec0568400a7d3150c01d9484a5db198497653d38aca159c38953c98c0209fc32053bd83ce09949e453918ad64fd29c5c491282d4e16325829a8ffb143c3fe83fca6ff054c26253798b3e0f329b7c4f10869017e02f81b287f3029c20683f8a6bb116422f8e7ea6af03242365355a6aa09ac13b8f5ea6ab4fa4735534fa35242440f15331a526097a873c4d30a19208624790e6900713b4410880284f3090c13c45cd8b9a14ea5ddc0a5082e2eec8b552af83721ca4957488f8e52223a966c5b10e321792965c0a7081e16ec1fe524d8c0218ea905c08504194816395869ea4070b8409e4437887e115c22a84371a1d47ee0a49102a33f122c8f092b10a15459e0dc8166a2af06f42069330a20706e40b450e78e424c7a618c3d507e23032237c03704ee11ba20ecd2d287e333a038c41d284601c4037936d186130de2ab93649863519c38686fd0a02140c2bb85ef186e34d469f8d271aa617841f88467186130de38686fd0aee17bc61b945d271e14042338439093e310c2f08d20986f4e3c28084ff08ce10e46204071883a4db4a33942300e201bc27f85030aee34946a48d3d093e50ac6a68d330bc20fc461b4d5981964ef2688d14b1a49338e233935499871c140d3885f05fd32b613f825c9957032c0648cda993f032413591c8985f134c5304ba385b204f259ac48f166910dea118d04883b01c4037836b0aee0e62038c41d00e210dc68648838c0218f2236c03721ce073a21bc41d00e2340c20e8071086e01bc2bb846d1a6e04bc6748883000e3404a1f82111979220e2a293b310961e143c6821104ca32f464f8cd288db1074038854500de10dc9d9884b0f0a003c01b8ca90f1a33a41358697185e) (q (ReplayFast.packedGroup 6 0x4612b22c3992c8a0e82963d65b076e4b1ab2ec5530c75596e38392d2abf71bec37c95faacb30b8c11e565786f24b4c38383fe82af055c016565585c204fab29c72b2b154b3e1de92ceaca3120423f81a90e0e1012b27c37b0ba21012b26c3ff08021c1c0d48486a59f13bc1f64b9587fe100438192ce8d8305745ca46bd8d7a1b0429d564b8b924332b24c5670cb214eab23c21f2671591602090c0ac8707dc85f56418e6217bab1fc7310caa1a7ab1ec087223d01d63c1874d00e94ea60fa93a8ac77021c04d563984ee4842b1bc18125a909162fa826d048958d610a8238ac6701649c85631810e00b240bc801102d58be3c28ca8ac5b020404390ccac5707d4654562981aa00b28e3c34d06ca471ab13c551274300d49d0835eac4b17e41235623896610d4218865925d558862cc83b4a74b013c9d2561f8b761384205942ca70f546c9c390cc8b1b0cb432b87128b0f16342c3853aac3b005c012809aa12342440f24e1d84ee09b470e4847908e15f2b0dc65d09094be617b92f8ac334a4c12d5617ac2e27444f2861f12c9585ea7889cf0c36254aa78c61929e1585630386030e25584e13b846cac2330645c0861b182d583e2b581e2a13f427c176560d8bfa17ec389560b85121a548bd53c583761c8c9e28332ac1306d40b456078d760bfab02c5930bdd33d628084ff0a062e3c5c8841b171933ce67a8cf3036521f62e181d310f9580e32986510a7558061b58474abff16ec20785e4abfb0b7489255fb86f246140d48404abf3164ca0a55ef8476534605985d52bde100a902c58b2bf11ad635c86b50e021254902863329a20dfc05055f78e4a57daafcc591014144be39586e6a25b0de497147978af61c7c052912f0f2e44b2379c71f082e57dc415882d10e2215c33b86f30bcd57de0de84170a213ede31692049e7f3cfc1368fb6abeb195424255f38ae21c4a0a7c0f701e60cbc8f981b3029e495a9aed5e323ce4d72af8c1c7046157be8ca8230abdb06ec84e55eb89ae106c83755e9821604e2665c0371996073a7fccff9088a3faaaf3c351069a0fb2af2c5ff085d578eae09000abc31c0c37b85eeabbf16242c780a0ab6f16342c380a0ab534a4494a87ff0f3903c6038800281d7154422480cb26b10016078800501d550b6392942c955713842668aaa959313842668ac8a98f1384ad4544d80625132237c54f08dd454e26691529757170c5d55479806a51e2908c0332421093e32d824e89e71ae427954ad8cc2531a99cc57529594c4e0889312a50b1b04942476181961d8294fc32f253d2edeadb9339176e2fc299cc2c1059a2f125dbc2c5176d29a65349338abbb3ecc0f58eaaabb707d40f38ed8abb33e840f58ea8abaf1c8428655d58b6e445c1ad55d387aa3de2ae8c1eb1d65573e75681eb1f711e3e0fd878f0f9d57364ea89db08362732ae5cec903d64152ae4c11f0365175e2b285d6ab8f0de497655c5a1a63adc22a843b1ce92aa655484d317f9570e02c959ca6e3154401d9370ab8341cc2248e84ab7f40040f58ebeab7b3ad40f58fe0ab770b0c5794b058292051c58255abab5607dc0f48edea46f1c9491b85e4ab73380c76e406d8a8a014403655b7964a2c2c1618aee9b0756dc0f981e71b0556de6d981e91d6156d66f581eb1af956ce76781e91bb537d6ad98ee503d237d2ad9c1f703d6360a9c0c07f270156c621f845120dd56be22b844f087a39baad6c4571ac156ae6bf81eb1bdd56a62668a84ab4f07cc0f48eb2ab4b07a476a4e339c5638f42238e32ab47032c22491c8ab43111c8d755998a8a42226c0ceaf2b3207d40f38d80ab3356646d84eaf83e607dc0f48eae9b9f44dc1e883df1b9d567e2a2854b0aa23ffaacec56f2275566e2b78227227556660f58d76ab2f565c22f84491f5d565e7c3844b1ef91cfe029807f0e7d5656aca8d611ad2111c6b95595ab2a117c2248de6ab2b371c2258dbcab2717d43144d919b2207ac6ba55918be618a23f7c7ef0765563e145813aab1b1394a6cc1b929b118e66d681e91d5518c631c863123b9562e17086a2ab07560cac4c1f32b11560e75481e91b514adeac192b6ab13079c6bd5587850e04eaac2c1f703d23a4aac1c1f703d23b32036c03300d9560685381409d8b01440278ec4aaff00e422f91aeaa8f182caa3557d806e3582abdc54b039d01d60198074aaf308446c34ef584223bd2abbc051009e3b02534c72514d154fe0dc953eaaeb125c89f557389a6304a9e7c147279d55c698e8430aadf07fc948556d9cde111c724556ba1621dec3c655698e4e0cca921c7252485559e0df95658e5214448919306aac718d4351556186d61064238c64908e1557e1a7834d07355576356814909b612aaa9bd537184153d60a294f4a9131c8424794891041556e191864b057e090c43587b30f8e55669c2818d05d548fe0de923eaaaf186424884df25cd48fe272923eaaab014c0ec51c7a38e14eaaa9c76310954f169e2931eaaa33e843378fa4aa9f3e74aa6d0590ce24152aa5c1bf0a21552642886cc80fb1c84324848f00f94b4e24b92d2aa8f037c21a554581f24692aa1c61b0c3e299aaa0c649146140ae7ee905707b240aaa9fc14729b14b1627392c4aa7b15b41c1553b8b5e4c82a9cc60104b954de208840b181d54d62a59348aa63396473483d91c854fee8158fdd2092) (ReplayFast.packedGroup 6 0x238a8ebd6970b96475ab50c3532a755a7e1a783530c9619244b4932313395a5eb4b969d804e006404d569786a20d34b4b83ecad3720b43ab92aaad335a144d05697ad2a475cb4b96058e625812b4bc4f5135222c42038997081a13c44d0899b0a6a14944d2863b0c320d4cb4994eb13395a560138019012d059e072862102cd5a4e1a783532d23043424b8480a3af475cb44c34d069e557c1ce849b18e9475e4d188b1080e265c20780a700d25a244d491d7134206f40608757105a45ac266899aa3af0d441a986b90982132c8eb568f89e25a12b44c0691346101cb448996880f1754203568d92fa1ab4b45c6c113415a26053840f037a03043ab882d22d6455c93984cb13425a1446e4407869e0d440598406ad0f0d341a99686a0db41b42248e7ead0f419c7f8844720f55a160a992d689ab13a426a89dead0717241ff4df1a55637c494850b7816642daacdc9712646272286fd43b22de036c86f411385b6195c19682b3056206b4089959b0e2558fe2c984952c7d5a0616e92bea62b070498a5203821a1264901567f802a004c0bb815e89731c4c25c9392a49f1384927567d9fba416422f8e62a28f06e42699146a99703fca65567b89ce06e493f567989c6137459e567789be2c9aa7ed46129f9388e73e826d1c4559d639586a68ab318dc2ac567388061fba9c6c521271959c62068b2eacdf0f647c8566d84e2115495455978222565ab35c5ff086959a6044808b0b51599e38386fb0d4d594e31686330a75590e2098a24a927524c83e56298382053c09e5625865e02ac04781b2ac2312442458b40abfb3df421e8f86abe3393c2278e48a403480473d84531d0d480622a845f210118a69008628ab2f195424155919c96115c8004bef891e2fba216c03906bd0dfe1a7837f0222120c216853aaab7150c2b09412aab327fc16189fc8ec310fc3b052a98aa24aa2aa9c5c92a7954ee08686550932120aa94c1b909a6143aa83c56b2945538e2d9841109ca48daa6fc2c516c952e60de94e2a947042ca5e520da41a001208bc661022d527e0e295e8a88f1b0c17f53a3809e4e8a3f7c7ef23dd4fde0f5940ca74707b4039539b8122169c1055393ac2a10d29c3c5ff270b12bc21a53638cae57f29a8c207015a4e1a96dc5210a62190a90dc3eb24354a8e0628434a53300e49dd523f8a024a62875d29304c141a62f980cb26c54056112913a831700fcb1440c3843e4fdc3eb40bd817a062c0614fed882254ea403c807105112b628792b1095938ce1db84ef0b924b6a70ec413247d355628f852b0c85354e0ef81dd0a52505a6a5c7252545352610380892a5134fe16692189a6b57dc20b929a9a4f12c42174993ab2e38ca3d8d61129e21ec24c8c993132200b20fdc57b03f5346606696249a1303349c94cf78e0e570c15a4cdf9c3a3d341358e4e999315242a1854d211132be2d985b518a1324629485210b290a6614c8fc898eb14b429285948a5f14bc2938594912f0724af847efa1d6428a126c24d055d1eb62b0857e8f570cac196827d04b11b3e3678e7b1fea112483446cfaa0e115421f8fec884318d4b29434b955e139c60c409f9a6a027c3678c750842354c3f787ab1a4e0d2c68483d90a02140c1f687ad039a07a40f98caf19ee47bc1448d1907e22dfa3f7c049009e03c49c88cae8f5b0d2c68487ab1a4e354c2a886cf18ea4e8ca4f47aba87e1082367cd53007a0d2c1088cc9287e0214a5c434b9a6a027c6a982111992021436787ab1a32217c1a547ab813e354c1088cc9010a1b3ca338d270a960fc43d5885f19211eae63a8051284634fc2ab934919ee0a246a58d490d2e33d49e4826b19bd1b3ea338d27284634fc280850307120e4c97e8d191a9205fc1f884671922176e21f8c24813f027c210c7ab199109261e887ef27c5027e6aa809f04ee176ca1f8d2706921b3c2a78085202a1eb466f88970f4215e4124935105ce1084657489784ee00dc2a7877b039e225c9c287d7195d225e2a78277006e1dec0e7875d0bb614a49c28caf043e473c63a889703ee35241c88002a70b07ac0f48003072a31d23d6c08504ee00dca1f8d2706921b3c2a7943505de34fc10682070b2e087c6579351106a1d743bd90ed039e05840f487aca6a3012c2b18003070e346280acd55013e09dc01b85db287e349c684845f1aa60f6443487e30ec64da2436c54f26a2564204fcd5510da000c648943f0d9e153c38286fd1aa61b9c042804302fe4bf4a23809f18ea33dc1f6803304e607cca1083912af634fc6a48781087a19cc9cd486d992250fc69383490d9e153c025808502fe354c2cc883525fa210463a96431a691eb697e8c748f5708446a945db819603242ed46cf8bea17cc2edccdf286a34fa213c71b29bd0a6680f8447202909e6065844b020317cc21340e9857e090c35787170c361eb443f86cf01d21f0410882e881d3186c357871704860afc3d6887f0d9e1b44325886d0cf214fc3d58279294600dc3d78299270a07ac2b081012ab6176c22884e701d2554c2bf47ad8f5a1ef4aac556989ce06e49735303abee448cab452d189b24b4240ec4d92606257c8f0480f903a203a2e9c32f0ba61c4ab32c28d051204f2927c1b9249d598e14190fe82af056c0ab5631807a58c2b30c6552a4d597e086965b838204ea84ec88b0faa42728c2c655092a))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c015801901c603f418780bf228a3f9a30ac9dd0a6a149431d89e50c2a13ea729c0f91ca53fb61a683531fb6117c828461586a6273c2668899138623242069157105620247f690e720a222644e188c9081a273c30a8621069a0d4c730957f1fb5439e4e7829b01c647e42314fed9132270c20681811132270c4e7834d069e0d447f6844b089246627f6c9cf069a3d4673584471c8538fe1a6834f1cae111c71f4e53869e0d441a98e5b1cc20fc47294ed98816490a72ac72121cd21f61a783530c9221f269ac1bd1a69275e164921892af0d441a986af0d5a2524360895693530d3c1a986490c9626a24c8c71b2bda448ca89496f859a534a48fc34f06a625bc99189ba914b0d3c1a988a4921f1b044c749098e420a6c1a783530cf6208443ec64b10f9241e1a78353123e4c8c49847c1869e0d4c484932311f10aeeaa488288537122476c92290916123c4e792290916275c47182bb09a60a6c0dc922909164c3494b92ad139a3fb4af389ac853748a4245930d09120d3c1a9890705360b84487830f0cae02fc4b882c11f52119c7c6429ba452122c24489070e564c3404f89d70a6a00ac00c80fd12a60a6c35d89910f82097416e86570b1a57e435385b9117627342bb8c5493234c341a783531322119c1358e6e932309ac72a47c1a61a0d3c1a98f6308ce3d4214dc9530a6a00ac12f898323d625c4082864d25e2090c14d42bb83721f04914848b261a12241a8835313961b04b5284c113064a5c49182e305c20b7405f8953057625c23e0d22909164c343e089912d4a272a3e0d22909164c3424489cb25ae065c0d0966485370af414d87c0a45327244eb88e5261a00ac1a6801906a6138491480fd26ba3fa4229828d20dd4d7600c89d700562394270922901fa4c341a6843b087a0a347fe5229a61a0d341a994a493af4c341a683532d0a275c91489d3139213349ae94a5a11a3924a46c43f1fd14d7624489d7261a48a4b4289d3139213349ae8973121203e44aa82bd291a04acaaf548da61a0d341a98fa908763e029aec90903820b7432b93632d0257e48f880f9080e044c45f89552d520b1c44752298916241c91483132d5548a6986968513964a5c26886ad255a27342d8922911754ab6244922c93af4ab44eb5345887239126a5cd4b10b54c360c29694a56357f4229843b1f5d205e0d0813c884b124c23380cd0bf2205c21252ad89164ab24ebc9c90922275a956c48f139d4a5e24589d0a45b0d341a7897ca3f303e4a7851df880e24b28ebd2ad2bd945ae16c8331022647c48ed509b8d5a1c743684ed9869e0d4c9ee4e01834e1c4a4d4c945264625524d2c2b923b5268e2a894a493430a3418f499b8526266c68c499d822624b24cdc7a30f1224024cbd69b2bed23a600c83cf11d1264629a85250c8525f62c9839892d31c6ca6d495b83d23b624a5c5bd0b76270c203893c92471c0437b86a2921f1cacab149018ac65552470c331047d23761a683531d6e3fdc458ce7d089241aa43ec979264627620b3c4ef2d4902fe089823d1162059c4d48021003200ac013890f1322256c4a584f511ba06d4265899b0226248c0528899132e240405f87510eae4524416887d0a1622544b488e10cae26924adc021003200ac013890f2bce2642487c95b121d259624495c492b722c44a581bd0226248c1a88353250e37c43a881ff0ff225f494b968a920b06f405f416792b624140b388dd09961344b4c495b9162252e20b840d1346243e44c8996920b1c6c0898923213622c2470c489091652344ce4167920a059c4d287172d3e044c491832706a20d4c0dc84e711c21434413882f107a4d14b4649058226248c1a783510b72170c1ff899691c3123cb49899c82cf139c0dc871b022600841a6852d06a20d4c4cd88e10d8225f40a386af02ce252cb50899d09161434973882710521ef43b3933322ce0904071844b08be47ac1708f7d03ca25a41498e0091c3266c1a989a111a254ec4ce48d189ce06e438d848b23be4ac42864899869e0d44b41483fad465a9c4764113880e475c089883f1132238411988d1121e25444ad840f120a216c4ad89510b76009c00c92cd22d62592482c4cb1209243e0e68019004e243c8b5c4f50135243e41f890f099648ec48b48e9804e026a468c8d111c308cc187883f09960c3420388e111d223b2489c71f122531d68fc850e9227029c20785bb0af648b2474c8e9081e16ec966885b120b20bc8b548d7854e078a468c8d7039a234244cc1612d2920fe41f8233118920fe41f88990372101c45b84cb0e4a102c28788290ece214448288ad06a60d4436088c3261a0c14466490589965332454c5b10da522964549323117d22763908509091e5a4c45f483f913a0c340e688a48a730c0c04b4113a3ae044cb4a42958e421c944f04113ad0a101c29a802b0a4a14cc1a6835304660ce41888303061a0cf4363864304be244c08985392d5a05fc4c98ed503ce241448788f5122e242c47c88fd0b761c6414a883e922714d41888525061a190c1819685069a0d3c1a98c752c2e05fcb56899326ba57ac0fa932311ea245c48988f901d223f2b56c9072d5707344a955eb869a0d4c4c9935d03ea245c48595eb121140b61ec902cad53103420b89bead4f134c4ef56a586a20d4c9fe52438b76490ab51c4e709a2239ab4bc4e709be) (ReplayFast.packedGroup 6 0xd0c1a6852d069e0d441a9861909d211d413084d50226083c0f280cd03120f3c054818509f90336821906f1ffa408c7b98f331dc617e4066835706b2158c2ce873e88eb1dcc2f2968508e917963b98189090e05941e780a9005613f42f2881309aa02fa3b9c189090e13a40b286190a6a1494054863b069a0d443b990431ffa0f64843477383120f3c05484f68313062423ac1b702ca121c47186192d2e1c5c35784752aae1b440c3909e88eb06dc0b2848711c6135408981ff11a906260c49685090e059414d87731396134423a897101d2227435589528ee7059424385350a4a02a431d834d06a6186426f817f239906261a883530152062427b93ef02ca121c4d684d5017e00ac3b9881382160c3416c92f68ee706240b28487135a135405f896b01d20c344a64189899613c40c444d58d5e06fcaab4189ad26121c0b2847503121abc26a897301d2555c4aa81bf0d570c3405f418982ca121c38b86af06460a6c14a89cb139225c43e0814b136e06243e9883d0b8624b43b9811288eb059424387170d5e0c8c14d834f06a64c8c3558295139627240a587c1136e062441e85c3125a46fc0894189905e204c3e4850d0a1249bc0c483f108e91f0614d8407113224b445d89cd2bee16f48ec46ab890e059430c834f06a64c8c14887170d5e13544e9814b2aae1b440df887f02261ef4928890689ab121c0b291530d5e555c0de88c2890f06dc0548165069e0d4c4e888ed0f824c8c4ec84871366454cb4789de890f02a41a783530f824c8c4ec816513a2121c8a989de890f02a44e881b711da1354355816510fa0c8c14d888b138e1c842048509104e20cc41d87d50b862504243811289ab132cb4284d48f8302a40b289d111421f044ef48a182ca1c840548979036e23b4355887d13a20c8c14d83432d0a222c26584f1138e26cc20485091056209c419887110761f542e185bb0b7e17044a0811305861bac484861d0c2620dc39d8d3f0afd222e05481b711da0d441a993ef0e060d3c1ff486babce26ca3e0d1532d2627623b9c2c324311aae1a883530d561acc9f789de836f06dc054816513a213840dc829b0e4214343b6c8290ece4912243d219059a245a0dbc1612d2e06e43b681b7136e0a540b28717090e24b408981650e2e4f3a243c6af028e0c8c2e184868edb06dc14a81650e2e1abc0a38323080e226449688bb139a06d42de848790d61db40b441b78a6a1494054863b0d5e059438b86190da221fc3de9333110a21c40b082e70ee606dc18c833102261f041a68353132609048f891db1daa121c14982cb11f11f061988113053623741a68353057204dc33d931f2b2a47c432595a50f8106de38b86af0c321b4444587d511420ae416f81b7017d228630c87170d5e1b4443f87bd2666090414747738d5e059438b86190da222243b580e302d51856b2689c6815302a41a98cb102ce5412243c91b128a074c47a429582ca0d3c1a987728153059405482950e4222644de88c30536544c413883322921f54af681132ade24d214ac2952d390cd620981bd253652e214ac0a902ca0a6c14a912311c6395426988290ece533214ac34d06a20a5427a83ec852b05948a982952d26239214ac29b052a47b40894295899a06e414d81651caa20a43b3917522a6226430a8295061e246a14ac1650e420c8c14d8295123e170ca48830f13510a5614d87210646192ca4885c3061e2542054c165069e0d441a98295015227344ed9153099a27549918977066a121c08989390b8659344df44878536227219ac34f06a6454c4ea932312ee192c35984cd064620ec4138895037a2312054c2950536121c05489bd080e24d469a88c2815322848a4840b0b7602a414d954b10661f5419a40a9822624d4054925a91430a6c41395f7118519ae20d94dc890f0a54243866a913b0b0ca2147738c92192cacd466b8d660c8c0b2834f06a20d4c45d9153099a22fc452864b0cd620ec413889d0816593445b466b8b7616f445b84071141121e0a586b30646059414d81bd082e57dc41384870c92467c3354487853657dc4138165069e0d4c24389c9264625c4325866b907616ec2de91df136d121e14d95f7104e1334243866b0c9620ec2dd85bd1376101c498466b853657dc41381bd125220ec62a866b260634d40898906890f0a6cafb8833104e06f41a78353119224a441d8647090e03fc3b980a5014e23aa494c5bb0b7a23ae48f8407120d232614d95f7104e06f4325883b0b7616f4464811305864c0a464c34f06a20d4cb2689288c2b47b405f4165919205944d88413139e137414d81bd0a1620b43ab9287127a101c95589c28bcb0d441a984c927e213020b2c9cf02ca278430a89dd099a179449e8bbb119117964c58165052a27844a590e7105a215c2f2816513c2262c41987d5022616c44f2912324c223aa891c4f52bcd439e0b289e1082e23224c5c16513c20a6cafb88c88dd3105c2f246158c2a5a3c475461582ce27941a983510d82262c0b28295053618520b2c29b06a20d4c0b286c102ce262c4f2871b2bce13c447586158372051ca6d4165abce277429a85250c2a13d40b291230c81059647581490372273c266889913860a6c8739123094e03940b287650ece206c41491d30a161ba496891311c7f0fc471f5123939e133414d830f237e02fa873c8eb0372)) (q (ReplayFast.packedGroup 6 0xd5e1a78353264602a40b286470c9226a44c2824b16d50aee14d8165004203340f284df041e20ac43880a90576259c3259509058a23f215dc29b02ca008406681e509be083c4158871105e1c840db835106a61b0415d83250c96542416182c502260d5c41e86ad12150d5e2e188f085770d4c1a886c10536059401080cd03ca137c107882910a2040c39089750d5a1b42015c29b02ca008406681e509be083c41987d5105621c408180a906a20d4c4eb80bf00560aec4b386c112ea4b9418188d88577192c15f950880570a6c0b28021019a079426f820f10661f544eb80bf04c614d4015835106a60aec360825f22d50aee14d8165004203340f284df041e20a4428882b10e2040c39086d10dde1ab4a8482cb12150796081816505360084066835306a202a44c786c113be1334107882b10e2242429a85250c760d3c0f28979264653ac4ec41e5858a245a081c1650e4206dc066802101520a6c1a6834f06a20d4c30c861f0c3a184cb0b898f10fa1b044ef84cd041e20ac417881103ca0ea40818979064a0aec22384a51f8a0fd441e42bb86a60d44054898f0d8206dc06680210a6a149431d904b1fda394c27d410386a60d444c786c113be0a6c1a1834f2646092c4ec841b201211cc7ab836d02061ea214cc41b08e6063491341b7819a008429a85250c7602a41a6835106a606dc7f290510882112482f8f5105322604360829485330d3c1a8835308020ffc0d1870309920a560c084fa836f03340b2829b0c32271c20388991282233469a89e2819b02a40b2835106a60a544c189d10d821c5c4e586ad019a06dc3e089b6836f0d44010834d05323f4414c8021053605944e8835306a202a44c186c11396134410788270d5a1c5c14a80cd107617042df88e906860aec01085350a4a18ec0db42998536059401089d106a60d4405489830d82272c268820f0e2e209c3568295019a20ec2e085bf0a6a149431d834f07ea0a64809816511d20d0c15dc6170c2220d42ee4299869a0d3c7e240cd86420c9c4ce4021815205941a8835300420a544c189d10d821c5c4e586ad053203344db4299880e1f04193892c819b103445d4021819a11d4224835906ae008415d85350a4a18ec054816505360d341a7835106a613ec36088db090e26041f882991cae04b4b49839d130a15dc32490d488eb0d641ab8021057614d4292863b01520d3c1a8835320320fc426a43598042059430c835306a202a44c786c109f60d5e01080cd004e0d4c1ac8357088e117c96a8e6e86af008429a85250c760d641a9835720dd0d66054835106a620fcb4b890e86af033415d85350a4a18ec1ac83f101520d441a9844108ea2604360835688eb0d341a991cd05365a1c09688992d110d661a7835306b21164223901686b30d3c1a990190882408a010c8e9004221ac1ac9685057614d4292863b069e0d441a984df204641bc1f8835711325934ae684172bce22ca1abc357083626f21acc0a906b20592010c0a902ca00841acc6192c2e0c1c4c74021819a0aec29a85250c7623a41ac84750072038c1a9829b20d600846f3812103820d3c1a9901907e235146a3853302ea41d40d991690fb2430c8fe93811e4900861a7835320320fc4010834d20ea45a43ec87e521864f9c3b793812b823b549c88f2488eb14d4292863b06a60d640c08e7486b30d6406682bb0a6a149431d844909d20d3c1f881811cad0d6647480a906a20d4c23a40cd91d202a41a8835306b2033423a8359057614d4292863b02ca0d341a783530a5a1864b0b89df0bca3f1c1f889c71132233420b89e28bcb18641a7835106a6112c20d89d92c9a03e471f89c68a5b14d4292863b069a0d4c7f78351069e4664274c52d083613a444c835689d30d5c1a7835106a6593427488be8a5b0d3c1a88353137a2264b2688c309d3105cae640cd86b20aec29a85250c7623a41a683532d0a14b40668ffd1fde127caf389ae86b30aec29a85250c7605941a6834f06a20d4c1ac84e90a5a179430c88ed2a3e13647f48fcb08360fc430a89d88bcb0d341a98ffd1fde127c47384eb2a3d14b629a85250c7602a40b2834d131e261c30c84d71ff913a629a85250c7602a40b2834d069e0d441a986c1172a263c4c0861923310d6629a85250c7602a41a6834f06a20d4c1ac919909ab13ec3608981090f2264456841713110d66054816506a20d4c30c898f0d8213ea15dc5350a4a18ec0548165069a0d441a983591fa63f6430c84432c2e112c4c782bb1c821b04a25447589e21b044bf43598a6a149431d835108ea0d641a9903708820aec22481811cbd11d61ac835106a6585c223845f01f2396a1acc5350a4a18ec1ac848708b211d2243c3590a6a149431d835106a640dc220847589f60aea1acc5350a4a18ec054816505360d341a7835106a61b044c788db0c3213ac81b903d0892397c0dc812d2d260e744c285770c9244a21abd69313750aee1a6835106a63f5c81a84472085083e390850883cb0d341a883531fa2111c81441b786a240ca0c4c64b058619ea066c3072c2d02a606681b711c606240b284870e2e14d429280a90c760a6c27181e52c2e16d435586d3243e3f9a0f2c34d03ca16d480141e58d5e0a6c0f285b506a2411a0f2c4e307a20f6415d94f6819b062424385350a4a02a431d82e702ca00ac01080270a66) (q (ReplayFast.packedGroup 6 0x18c2472c0192a29173600c85cc91c700648ae48df8032495a46ec019221d236e00c919291b3006496448d580324412469c01923b9233600c91628143006405048c9803242a2463c019214d045600c8114805b0064016453b803214ea462c6552406126414686a29187126c407d6672c091c9e2e496048da307ac83045bf8c42137c36845398a72149410a8025002e16fc11a45398a4a08540e58025038e005c46191db046a08e4462880f0a721c9a407c52503a6071c0e482e703fe07344078e89058a164c25348c5839a250a461c525117f085445ec3390469203e29281c70392074c0e6880f1d2607d474448bb89a64aba3d4c0c90bea1ea245cd5851b2122de74481eb1dfd22ce0d28e00911706e444548b1837225a215dc2cd057522b60df9302915315149d4425382aa094a303c6071a4d229635c94fa91430b64a4f489f8a8a58aa126c10f049922763288fb69133021497c47ab81a61eaa44bc019042a14948f9488b8e364b1243ec3551b9d21ae2ff941080db07dc036483f88ae56c2375c7230dd520c674681e91b15204e2a485b6901f14940ff89468f83052c8b841b7882606da3dbc30f04791e56b1a85248ee71fcc9c047718a4a085411a476b82160ada39fc1ff11f51c9e0e689468c2b576caee45e5a3b623da2eec7250b7648ac95545c188d622f2292c5250b8217942ee840d113517962e0889b0c2a1704292853311fe08cc2f283110d57009400b80968bcb243448185e51229185629285c10bba029c36945dd8a66240a2e0c6ab0c2a14942ee85c1038e07242e5823101461b4e39493428b83149419785dd038e072411985cb046206c430a86ab037a14cc29b80290a4e009400b89952c3a025c9558757105a17042f686d3134e13d44cc8727099a267c2798cb10d720c4c8d084b90dce1954320472783921b5682e82111e391b4e0de86d28b8308cc2e585ef0c2e1c542e089a68da71c6c2e0c5c10a1d1aae30a85250bba172c11988af037e1aac46595650e5a17bc2c988c7092222e2355c233115e1ac489346158a4a17742e586152c0a1aaa358c4df11711aae35588cb046622bc0df88c7059a48643e9882f11721244a6a46ab804a005c0e688a30626025a30ac1c7039214942ee85cb046206a405182330a661852335d607062918762bb86168c2b10344ca86150c3a58144e0461d80d206f469f87d30eb202ea30bc72d0bdd18564ca81cb038e185408b82af056e26e415c86571382123c9e282d7129e187c4da4615932a1ca40de896d10621f3c3e98871105e58144e086150aee1bac24889b48c2b25b44e089950582071c6c089b505ca2254a5384e1138a0c4c46f45dd8bba08fc01280170c2a0c4404b46158a4a14cc0128017012e0c340e688a312c2253c2f2c5b1254d177611f8025002e025c18681cd12b1170626f89988b0f3ac40f58fbe8a6702cc2ea88968a5b203c8f04525846a14cc29689210b0e2464187830d127e234c35781470b8249c4997876b1112084429286d48b8314b4490858712320c344698147061e24fc3e2876b265d16fe18680968a6716fc299830d11a514ce299893f061e16fe48c8587839a23ba299c5330a5a24840a3860f03960b8c49584eb0c42246414780e322ce1d943b3876b1036222429a8937113e161cb1f892e8b0f06d427581c726c624740a38323020a478449987710146029c49391f5124a1c6c70e45358e3222a2299c93b0c3224aa296c301060a24fc48c830311a614dc0148527002e24ac32180fd01ca188419c81cb1c52071c70391db123a0a4c71e452589d624aa28bc5cf0461143617182df0c7d0aee2bd82ba84a7094c17f44e982961acc17682130f2a1f0a26ac0390a9a4592255c5a528c90aee0df840b0b760aea252c0190e62164c75c4237843e08da243c6850d1e1c4a23ac181010e2a7a231c5172915101e2488b3487eb116c2248fa886b3172c67b435180720d421abc417143d0d4e0f590e486a34f041b0434f9d6e434c4b288b0869b006435f86c30b0d0d0e0598234864357ec8c842d595022c3ca698b3c85771c9c91a429bab4a5652107c8011ab10796171823e836f137444741678e624dda0b2c2830c85044eabc8db28207193433540cda5120ec205fc55122b1006600c80bf093648b400c40bf8472238408940a98f6e1df2015c7330e6208ea013c71b0a190086052895d2c110066010801902ce02a40b2829b004e14cc1a6834f06a20d4cb4a84f5019a040c4c388ad017e083439084cd037a5a4c81a90171fd23c8c44a89850b3a20ac41386491022206c239818d09561ac4015861f08be252407c8e6e820700841859694819b0084054830b130502fe010801902ce02a44c1898708365a4c4c2402b90e22024474816505360d0c33b846308c2157c01c854323c900660138019013223a4054897f061600860f2802102260a6c90980cc80430aec015829b02ca008406681e509be083c4138721036e02fc190810305720d5c16a89571236170c41d42d582ca0aec08180bf059a02a48f888fd04962692081c0bf053603340f284df288502fe15d802b0536059401080cd03ca137c107882b10e202fc081950913520b541ab4103817e0aec015829b02ca008406681e509be083c415887102061c8429a85250c7602a415c83570cee47c41ac81ef1da10d6647e830111e9) (ReplayFast.packedGroup 6 0x2ada1b6c18709fe139ca0c42eb8b76102c3928b53227a1ba20c3c50311f60bac0c384a307520db45c68a1f081a34821b6c2eb030e0ea4696827706d90ea60c384a305d60db443f8161079e50fca3594670a6246ac1d4841d019633141088d42883b00e42a8835b0fc61d8c0778277083a11be1088d5a8753343c6828d0d0d9611ba0c3c2eb06da508c0c3844508b6348ca338d04830f508c175836d11f621fc04a850310ba0ea43e5818728ba51ac96d8d3906220bb6522840d17e5061e1d485030422061c96d8c0328d652dc660418786160c445ea8a4517e61acc0a5818705d9128e1b6893d19c10bae17584df05d623ec27f84cd0946288c0e68a068947133447d84ff0a06128c5c881cd1659128e053840d0da6133447d84ff0946073458984ff06222d22251cbad06222dea175c85d075221741b688fb0a06128425187cb123e0c0c1888ba1185a299c5f1826b05d6061e0c387c4923f2ddc0e68b0e8f971ca43e58b8d144e287a3e5c27104d648643e987cb0eb21ef4884891f2556299c1858a38923f30b41858bda90bb23ec27f84d1123d0f1e05385bb0b6221721b6c8fb02fe13fc498836d191a0f1c644849f123d0f1ea1f8c7f042232521d4c4ff0a06309c5308c4d014e103418886d317f90db649888fb02fe140427f8503286a579421783c7193217c42988c8728d60d1c64488a317322e6c5c6854f09a20db41d4919a926305fc28084ff12623234af28c99127624d2498cd370872110449c8c8e91f723ec0d6819f2cca05fc47d82830512098c0b0892d000634dc07889310a8a07ac665492d835a067c1cb813891f705fc496831311f6322a496c037127e24b449e826302fe05844a1894107260e44001894521c646043c08865236609ec49788912c7231e24a2c2630009250e131854d24192506681831311f524fe18988fb1a7524f60bf887f0a0213fc49d845d088a116c6a38d0f085e0f1c1f383930be2347c1c88d2d1a76356c63d834700a2000c2cc83f10a7e012c485493b9a6e326422c89398722321249ac44f191d24b6496827b05ae21fc0d3819f02fe005c04a809312560c1c18681ad126a038449bc077005924d638681b10a0213fc21784310a5614c400e81e3241624ce11882349263140427f80c5086232aa497c5f10be617d48d58cda925b067c0bf81ad0279247e5cd81cd166d240e2478c5291ff336c2338cd491f7140c47d84cd09a230b42068a6691f713fc28188f3081a30e2479ca6109be29ba460d4211a0a34f42a8803b06be04bc1c583970fc633c468a8c710e9e01440f98072916b320c69b869d191d2226692849f1a7921fe43f84ff111222bc18984ff10fe230445a84cd039a2c82467c45b266d232e59384d1164123065c284cd170122d60e68b1c915f22bc26f84cd183d22be60c84d1182522aea908b8a914f09dc6a348a3913632641368c80913709dc1358ce6911321fc27f888909c255ca444cab1099a2aba442c011276d220e2f985f51a0a50d4669487f90fe220c1f083db1a41220e69583d31a7121fe27f8503229520ee24891d28fff0b7432b93630d4e15ac8e7913b027e424c8b647c98512598a14cc8890f92221440882988f9b1934a6e45df8e364634442888910fe21c4417883b0cee177c28447bf811a04c4ae4462f8c6e18bc29d479586521cd4b0a477182f64372314d30526c64252240c5510076111c314447f8a9a11641f186cb220221a2088c47f0222120239fc5530d2a220a355c3e92929005e29c80168bcb1decabd411784361bc49284017822e23cc29282150bca009400b8161012d1796467830d0469045e3ca86ab0a720ae408b85e5057e24442c9849b0d491ac620984e3224d1aae3558539022e14943b8833906061cfc358479984ee386a37ac6b9296117960e581c70bc91ac60e581c91dd609b478145c39cee423472445c18e4a179a08bc7950b821c9c08b45c184c614dc2938640822f240c44d840d022e1aaa279c7672c11045e29281cb039213cc1818311061a045c4c685c312c1045e279830d0606045c18683030b8214e447d45c18a4a072c0e485c1129e170e0ff891e8b8314940c3879d2add061e3ac92aa822f149419381cb038e22d445588a30b861c6c35781ff25221e743cc879b105e1ffc3df86f5175653bc9288243030e229c28881170b8113ce29288ff116a22bc98391270fa61ffc94a83a509e61ac446544f38a4a0c2c27988ab0f9a230247fc8ff125a14943948ae6925b14944ca89a7061625ec0ff95a925220e943cc84f30f7e2dc44cf48ff8a4a1c6c57388fe913714e444d49038a72240a495c8c7027524a62a9864280bf018c02f49278b22162c29d49258e4a498a490c49b2bf1247e777891d84ca0ce477c491b83a246a42b580f0923302c4016491785ae4afa48ac1bd2aad243e0a481b90959243620b81bd243911fe23f92ed0cb20972000c001001603b2485d3a706e523fe29c88fe92134cd489c86c08b0b06e4a7145838e0e1bec35045138b0a144c2c14907806201ca2b6c56d2be523f6865940c8a5b14b40814019803258a247cc0192ca5062e00c818a91ef0064b1846bd80321af247ac0192c91055e00c8156829b00640a648f18032481235ac0190d6923be00c95b691db0064b01414f8032053a475c019175d23a600c95de91cf0064ac046318032)))) (q (q (ReplayFast.packedGroup 6 0x4cea3a0c00f000603c4240c74124210a56036809f284233c42f9800f09fe120436482949147320ca108cf10066003c33288a30d260e4467e8ce90be65682451c033001e000c02581f7251d226e2a68940911306b40cf81408f4b06b40cf8489028110e62958640883b003c63491af18f50f16a1a8cb884830d141a38cfe809b098c918400f8872013409789551112003c21c804d04ee34dc1c88241088e04dc1e28949091222d445182630e7a1e9463e400f80da027c05c8955193200dc00788a3009a253c21c82412386154420e869d026e0f141b087e30e9e43f44aa843904c607a43d28cb6883b25544a791c3048232640268439000651d43f1874f083a04dc63d441d801e255464c80371a15003e026894f12aa1404281841d23de0e2c1c6800f1a6e0f1413b83850482470c39e441d92aa256464343c592aa31ec13b8c5e84832554687827719090136036809f035a067c20e813b0306098c27f84f9079e0f143118947113610744a789550482339c66d893919a6013421e94308c4701b405c809e878b01b404f81ad033e107409d81831136253c4aa824104c61404281836b0c460f1402380fd01a6339c66d88ff10ba10f4612462380da027c0d6819f0276060c07188a706d613fc036809f09f20f3c27d86c912aa0904280850319ce336c49c8cd311fe24bc21e854f00a24444a3c8c41184a2af43ef840d0292218c8a387210c45229e036809f035a067c09d8263128d226e120826300da027c66e8957128e323a39ec0330e7a4caa20ec439083a226c0958c8e9137226c20e89550872229c4518889193234dc21e838f12a6321c63e80530ac62574642803b29324caa4aec3951a6d229e0958438913710e4095841d191e25544448d3708ce0e3c643441d929e25544538957083a0e3c44d846712b309dc68f489b92aa253c453843f0a02140c612889b081a297a20ec95712aa1bf4384869f083a1f2a44dc9551135255e4aa82771a9d226e13b8d3a883b1bf44aa87090d3e226c21c8263083a1e94007473d8e7a25423a0c74112a12556036809f09fe1b940c284fa92a70164a0549518066013c0f48072929f1064a1194211111252ea1a8ce6887325241208cd1087233f413b894b19052536011820c887325241208cd104c606b43848601087203c40e882b504b60bbc65d821119f510e64a181ad033e10e2120c26b04822524036809f129a320c69b960b11452536036809f289225244a6826d19f92536120806d013e060c131833919860c523e5c5012c221f2a4a5c0d304c601b49af809e9293098c036809f1292252c372827104ca34dc6408553285d252e1388273193125264a1826504c601b404f827319ce251e069935e928b00fc07e494380da512404f494184de4e5a49fc2c521f924f62b483828947154413884a29277507c68a493998f609b4632493580964fe2498d445079924b629491ce923f00e490640ef807203bc8bc835c9183119c3a5488989fe1404451941f114e3232080d621001a040243fc54f04da564a369c50109fe335ca0f8d2289470d6c8e089a286db17d44484187a53243d2036c06d06da061c078841d83d6000a1d4c9a30aa247041ad4187830e0db420e83a9051a46ca1d4c41d030e0ea40d6819f0da6050220ec36d0aa61a5420e82890c81061e265887f0752061c1f6808725f910e6496813c883b0ea443f84cb09450ea60d6819f075210e409d836d072a000c07881eb00db01b40c384ff08391f2e2808407167510e61b68187008e10e414680fd00464bf221cc04707520db42ab806d2846061c0d68501033e13fc2818141051603f401184390f96190429883cd1112230447dcabd091e2b0a460c4d308711f2e036836d030e1a5400180f10dd2134c5404439830e011c1b683a9035a067c0a0828b01fa007401182b90aae01b427f8abf037210e434a800301e22cdc374c1d128d910e627f8503184e1404620860f0c82312c2958531091e52248b083cd1a2e0fc469243a980da0db40c384ff07260e4407881d1075204bc6c0841d9502134c59b43a986da0e4c0cf8391035a155c24d813927920db40cf81ad02720a2407881d10e120adc39b406d86da061c1d4806d088a10e437487cb07220e1c1ca81ad033e13fc2818c8f1a2e0a3420e802302821a5469992b507e214c41e68d248f970db4374806d087211140c383a909fe000c69b828d008e03f4a1580230f96353469985e115911f2e07881d10e1206b42ab8629056e13fc2818393025e0e1424d8d810c8214c41e687cb10ba0a4c6768cef07e233aa42eccd719b20fc466a47cb8a0213fc57a841b15ed1ba60368441087211141b681ad0e123214683828d025e33a40968c690da6000c07881f103a20ad484a8cd30526099456c46d386da21fc26585530d261904251c53128d60fb2036c36d284621fc1e7806d1a0a116c2268c8d1a7a04bc678812d18e2230400180f1274a518a036c36d2846061c1d484a3191a0a3402380fd01a6336c036938f1a7901b66468393072204bc1c28c71000633c46988d1504ca103403644a386da061c1d4942310fe316469883e71a460fc41c28d14883b0e540d6819f008e0e4407e828b02810db61b684cb0e0a1bf4373436d830e10741b69440883b133427f84e109be2b321d4c3a909b213fc28184e1156d0ea627f8503099a) (ReplayFast.packedGroup 6 0x607680008097003cad14001848202e401c80030842513c3ed873b0a86012c02480011a5617842be806f01e234b43378671075b349409b8cec80df000c0f585028003000c281800103d601ba000c241017200e40018421289e1f8c3b187d90fca012c0079455075a0fc40008372884302e412083df084116066a794231a79140e00780b913461e0c3f08039048245a49b8842187a203b46954295810a188a122c60127d509061208d33017201241cb80030a8604b41224241852a09042338d310172508ca1094351a76336444d8c8a852b0a54001806f0b020fde05c800f03d64aa214ac049071e344a038c0b906aa1c1421d80708483090414a80ed1a410906244800f0a02140c5c782410a02140c619849118490a561fb82950a02160421090968b0302e41aa87050876508c6984421837a0124034806d0a0231143908c74852b02e41b5848906aa003c280824114420a544be8ba4848301b404f81ad033e1c2427f842105c213ec07c813c83074c5c607840d14a502e60c1806d013e0fac0c18049072a1bf405c870904821a7c00780030b021ba469d866f094e01b404f84ff09ee0c4c27c46e98b02060c02483950dfa02e438482410d3e1c342f780030a061ba42f08d5b0cde54da374c581030601241ca86fd01721c24120869f0e1a17bc00183890a0630843378d1f1ab630c4a338d2c8b03060c1208049072a000c38686fd0bde0e242818d171a9a34cc2f08c3128ce3492120c3930091060e02481831a0e0e3467f8d0301da340412080b91a1e220c68685470b01188e0c292fc8b030f542cc83f100920e5c001804b0eee242c3fa800907650a56024806900da0a520c1c0b90e0a12246878883009201a4007806d0dfa140438485030306000c34f85410cde189c61588610e76425c49a8295814e24320c1cd0300920e3c05c8cff0e0a060c1f880ed1a01060e244800f0dfa14043848503171a3094247958b18b502e6024800f035a14040cf8503284602e468280ed1a021604311838f19fe060c2448467027a340c1f88cf5184a0a542488c328307188c05c81831a0d188e05c80490b0233a400180f103de188c683838d19fe34340768d010e1a1bf42818d030bde0fc42f08b2e8c471bf438484890d4e1f2a2c0d42301723414024800f026e04ac6838c85019610dc01b936921c61e042c080b9009204dc683812b190a10dc00794231a0a032c9b4875d10020e3c2a9869519fe338c9e48cd28b03000c07881eb0f190a56036809f09fe18d4a254183872e012205cc06d26da027a024c0b9001e188c63480ed18da01249b883d118dd012605c81830006012415c81ad0e12079c6308c790422318c042821f218a16041034183830602e414a8c7b0092003c025867103ea4a3a0c1c7410173012415c806d013e13fc05c84f9030646ca05cc04903e6003c1e793710c46340c01982951a1e153c0e787830e9a02e43888003071643f467f42959286067c0d68049057204e205cc04905722222038d4231a290126038804901720a5220ed37d242102e6036809f0172340c2a8812f048b322c00795a31a62508ca1a8d3b11363362024c29500e201240768c6d00da027c05c8d01048a0f7c6954245848a01b404f80b901da3404007937103d2329c6958211083a3302122c06d013e02e40768d010aa200d400783cf06be4dc469587d903ee07a43d08003194e084466093d5010a087c1038d2d218a0b9c1778291048a335a076c06d013e13fc28187f6809301b404f80b901da000c025800f0a8a1c441e8803b06be4dc43ec81f70dd251b43f290c328ee0fc41b993810092030c63147118096003c63481f724221df439d90bf1a1903b6038806d013e02e414a838b01da31a467f87a50e22328a3d2c033001e07a4a2a87ed0f0a55ec68647119a1a0844a348cbc81db01c41c5829507a203b4635855100760fc41af87d90fca430ca2a938118c251a463140ed87a201c414a800f006a4dc40f487110b32084400783d127c61f8c3b1838b00da027c3d283f10492003403d9637114651a463e80ed27aa117c65b48a3801e01b404f8c7f27aa03b422f8cce8f4b3294a348cbe8e2301c41c58d1d052a003c1e893e30fb2430c9b881e907e24e0465a9469199910760c29373018501c6038841d0c46341a20ecd3318e6003c1aa839b06d6346c0f4937109fe140c1e783d11a2101c614a8071083a31ec388800f0cca1a5400187a500964a3c3a0c03b0c4631a2388c1ad033e563c3a0441d835a067c09d860f284231c42f9843d0e22188c634803b08391c46a108c71087a0a1c38847a580061ba40784071852a01c43a081ad033e561a3a0c00f094e1244388c00f0a0211be2478b98846f148c2ca407185c2199400780710d2a164c01986230e0a08dc2a7846f1106189c4338785039e07a492f8d4088df199434a8593046e153c019800f26561f7c431862b06721b24036809f035a067c748831e846f003c68792a903d232dc2378339046e333a382c4370e0a343c64c843b2842351a382c43708a610f46948c8480e3199400786fd0e12000c34f804b00e21ba4019928e852b06b40cf829501c604e214acc67001e01b404f87110e0a06c40d686fd033e069c3848c830f4a33cc451862319d2154414a8cfd0e82154c98282b3114e328448d81e3003658da453c03303d2)) (q (ReplayFast.packedGroup 6 0x137c56949d588be11747f849d388aa115c2288ffc93a3197c32d853a84030854292832f04020bd44e7c8c700dd273635e89cb82ae131a4e3ca4b138d27262d18070938f104c52c49c5a16a1a924e1c26b1e8927069008ff4937f14c433149bd8d0e1a4403849bb85ea59fa4dcc45f08ba3fea4dbc74101c126d603882ff06e6198a4d9c3730c8926c617a8314935f0bd403749ad8b9e0c1c1064845a90221124d4c11d025201ba458c1471161269e041809691af15cc46b49a583c60534464806e82fb1c0437b86a082eb05f40ba806e933f126c331499d88aa51341a887e30016241e3a7890686af0d5c5ce4999810a169c8ca8909079926561389358931f032cb09498d88be09dc954498b838242f2454c8a9251a144a4c4c55f1301261e851839c930b231c3844983807615149d8939d109126062a1941292ff04c408f858c92fb04c408f806e92f70484099806e92f3163404d4977829a01ba4bac48b112a4aec2384973834606a4070497181421b9a4b6c6bd0f1d25ae463911c92d30c7ca61828e92cf055c262483990724d9a4b2c54f006e50724b0c70b0dfe1a8a4aec08f011613e24acd05904da3d624abc2771cb525561b9825c8f1f168c1e644bd897a22ca199c78f0665253e35e84c692970cac1a68070929345bc41cd265283d04062a385990692127c2f988390a3a1fcc85d8100928f0b8c39986a29287388c13b826b1edd25064a0827104ca387a4a0ce3104d63cea1dfc3bf098524ee7a080c91c6d24360ac8155005902660218119024a1634486809902de015a49cc19b176524d6196810b00dd1ffe16e865709361cacb3a86a30b16164447c819f0b9e1ffa497c0f501f6225a48dc2d72a89243600b858d0086237c04c48ff89d6012a36bc61909d61b5a1adc55106b5237644b823091b3087c9cd48cd80c2017403748b581be182c9ef48a38aa2327a444d1db110752b4219454d8a9a483a440c26f28f5207e22f881f22f2509a433c16f00dd125695085ff092a1902430c65509321a8a42ec85d10c239d422c8e4490c311042218e4e90bb55b474147f7816647123fac08d00dd1f7e0e2865709364c6a3e5c54f04d600dc9a691652c5e219a3dfc655092a1a9a3d2cb2d09a22cca3cacaf915b2129c1618ada800300043ca405f8002017a2b6c0010ad91dde00087be890f0004243474180025862389c0012c491c4600094fc8973000425c470d80024e4a384c0012629006600080188d130004344470580024fca37ec0011a911ba600090ea8ba700042e946d3800255c2354c0012661053e000814e8b1b0004a304581800258522adc0012c19140e00090908a0300042c644ff8002503a27cc00121ed10de000934e87ef00049e943c5800245fa1d6c0010d510dce000929286e3000446e435d80024c72124c00111b1091e000929e80af000402b422f800208ba120c001223106ce0008880836300048d441ad8002446a0d3c00122bd067e00088cc81e3000487040ed8002441a067c00121b102e600090d6813f0004067407180021c4a037c001036501b6b088b3a80971c5ca7f4049859a1244a21400f91da1a8a001c673235d00060258001048202e402480ed00060e3c0078c89190e0f441f893e30fb21f948619455270231f463f80590185003e024812d00da027c0c091b9001e35341088cc6801f01b404f8181009246e4a108003071e03b412080b9087601c46a18d23198a0fc42cc807f0491000e000806d013e13fc69b818109f20f3c0008d37284202e400183550092003c0d881ad033e069c095812d26e207ac0fa80f1256233ca025c0b90092003c0768551007601bca10804b00060fdc954932b01e207d43ef8863025604b46788cfd248e515a025c049071e03b40379421017200ec01e800f25524cac3ec87a1009634541238ca5038e016491782911a323354069802d010a156a123c049071e079ca29404b817200ec99587d90f421f9400792a901da01bca1080490096348c1238ca703ce23041d64247a84203b46918049007a003c0e38059245e0a4468c8cd701a600b40428cc1042234aa025c0b900764cac3ec90c30fca01b404f80ed00de0604024803d04820f441f894552702012c86e8c9c8097090405c83d100764cac3ec90c30fca0fc41b99381100203b403794210092091c662812d198e119c6ab804a848f58cc024406f817215440008241009234dc644838f07a2321c1ad83f10fb21f948619455270231f4b198c7e800303b405c824100020f7c1e88d2a8003003c05c80390002032c22493bb06b9012e23383f106e10006025804900020e3c05c803904820d54007806f078a15248b487d9218603b412394231a2a348c1f88599076600341cb8581086e4722123c0ed017200e412083c522d21f64025806f1a5a351c123894a878b012c2808d5a848f0324120804b009200041c78d1f07e2003c3f287a1218651541b98cb7078a091a280d4231a850dce28d851906e50f16148922e80df090405c83df07a203b46ad94231a45012e12080b9009601bc1e880ed078a1b4a037c0b90a9a00e422f83610fb2430c0248001071e012c03783c501da090428084ff0da64e0442e83f1127501be05c889b00dd0dce1d9800906e501be025806d013e06140378049084300f486e43c5913602e2025c0b90a9a012a037c3c51989) (q (ReplayFast.packedGroup 6 0x30526acd44314892ae655c840d13e9355ea5f9671082e52fa6a7c5cd080935365918417140135264e888ea8a07363c281494b8e62252a3ffc32d0ffd243e269890e9a2713aca7c429989ae0a622eec40b0bb9231617088c48b7f1c6c2df414f8382053a4eac45713a931060d58c40903f00e440f41898e46062226ac45f09a91ad647886b48c1318246894d47837245ca656c60119590efe0ad83be9237042c48d483b8e4220ea39fc27f0e7d351601d932a88eb0fa423a4b53881e2d4a6a1c4af07ca14841e580230a4610d20d8c1d1036100860da80209a8306d48eb4d3f889641a269ec71f24712b2606e962294832b245204d3b9e4e406c76b90530b3a40e269cc081016934dea518019171d31be63783df2cdd31be7cc83d11f4511362268c6e9a6330242068a4c93a734c44e995f09a67384c22f8f2c9a633fc47fb845d1c8d34a676d903b203a415c2ce8f2a964f34a45934c7f9c063afa5f8c01718fd2fbe5f78bf08eef02243bb4c6f88a631ba68bcff51fba0f847f84c9999324cfa647cf7b1c62117c7d24c078c02345a5decc07058a2ef25bac7210e36301a164cc8f038e0aba163cb751a620b241638b249a632c2c1658bf096eb2b741638b749a5b11145968fee9a5334a41ee83e11f091fbe1c587ee9a5714a400d913a91d747544754d299f463dec1f18f9e9a4f2cecadd8b0e9a4b4a2c58543d987b23e52593cfbb1f020f7c7cf4aff81b601ba0acc02302b2517a577cadd164e2bbc57f80e916492bae07a813c85872bf457582c31611348e29885a5193a01c263fc8d318fd347e2718d1e9a43473459091e910b90d2e98c834a95670d74386434b8696137c2708ab29a3f1c6c91094f6893359840868499071e050268ec8d300e1197632e80709a3723bc0d34d178bfe038268ac0432755344e179825a9a23233489d4d0f8b1e14ea686c3d51b71342e2ad92b4858f0b1c16684a69a0f1ae40384d058c5a18cc46985ee92b756d40fb895a9a071c8c19b4c558e023152680c0fb01ea00b2407c593101d19ae335831e99ff56742f74cfd850257a267dc1e71af133d68ad8da299e73ecc0fb8dac998f0534663466383e6079c6be45838e6217bc2e285c70c5e160a0d8cc9b036103b629485310cc603b2678c7310bd61a2c4a544b5896a13da677c3a100c604ea676c157098533ae9968a8098e758b46394ce988660d3a673cdaf03ee3ee25c7c31f0636092e1258b8e99c7138426f8a8a99a71c8c9e7456d873a15b4a954baf863e0c6c5d78cd299c3156c31d442789ce109a66ecea503d63e0a66dc1f503ce3b9a60cc5cb2b852c3657882c316192abe60c82d517da2abc4b78c1695f30cac037479595f21e5266cc04309fd29f65448a79058629f2602c17f180a0c7a387c6ff0e1e17ba566c4cd1599018e031810d0705335e37c940299ab0c6c18f8cd384960bfa668c03b0ac207ac4c04ccf84223c7a666c17305e20c6a602c2811809331e486831a998b147c295863a98e731cc4734cc387c6449a660c5051ff532fe4b28e6899733c5c13b8e0e8b3b167465c4cbd863e0c6c13d8c3a9977152422c86cb2ba932e603f83f1275e515265bc6db0c7521ce13d8872996b08447f14cb1918e00b404f813c9957385c7788f0b11363cda653d44316e932962d28070994707cc6ed4ca1811a00b264fd56716151e563ca84a7059a537a57dcafb16320b0c5a74c9d8ace198a447c88f17d9326613882731cd532562c6910a991f27441594c8d93a22daa645c1a9033624e41cb813c99133574aca8ae0990f442c08e858c990b436c09d4c8385de320612d85312415140e0e28329221a460c281418788be061a63fc5a90a75316618f8c59063531f61dc85a898f70234106437fa7b20dfc9894c798d861afc4934c7587ee44d2639c043027d31c638f867e8c7b154c2ad863c98df274c74145038ad6140a472c0fb11c931b6125831a98d7021c2d44c6984f60a1c0704c678b624c82632c27326e1318e38386fb0d453186195807115cf03b45734c558b5223d24d7c70118a91bf64d786fc98bf3cd49c0904498b73dec3388fe4896f0be425b967e98b309ec17f4c558b522742620c0d712a930ee36294ae98734374618c0850606081a613cbaf0a011efe39987be98430a8412e471182e6163438880110135307e2c091a0980b0bfc18d4c03877643325fec253062d2fae2ad86410a3e198a036c40700d92f8e46681dc97b71c0417982b68dc71b743714bd5987610ba5ddc54519952ece4e88070975f1c0417982b2975701740f14ba5892e597a5ccc52b2341270e4e18e3a971f0b5c5b54b718362078a5a4c071036227440f14b35854e01c23e4d0a30f9247ba088d0e9022126e64dc9086965b116c42e4b2190ba117c8e64af781c200b2573c6bf0a75197691f865d0a752a562738a9480971abc0254ad993e22914a698a66959310345f546ef837a2454377938a945f299c50f8a65145e03a451c4abf899a137c60248f391e613342688a66956f137c93f4ab184ae0bfc361853a953f071427f4a6f841a26fe29489be94c3102c52a4a5fa0ca19c48304a59a64e524a513c479085d281e2c089e586ba4682371c6e300e1278e0c290dc93c30bd40b9831a93bf277c22d845d1f0d277e7c0845f1f79277622c8e3693b7115c338907693b3314c2738ac293af) (ReplayFast.packedGroup 6 0x164c03143718e0219445f842418392010c042935b118e0902031c063047e018c1b882392a1615548a081c502820424724839a86e3018c88681c502820424b0783711a5208c411c4371838a0504084832f1a520dc409f4063827e0cbc31c85eb1a52018c11a82310a0615aca5181410382005c4d745038ad6528c0a081c1286e583a031c2330a06018a31cc639043e140c11a4d298336488a031c6390bd60cbc09f817f038a05040d48589027e3cfc021910b013a021cb1683cf00c62a7c69482630422152c74788a71b193cfe8a082f700d9262e29d8c9d0b3d1ce6aac8a0a8c733edc11a82210bd617b4197813f05ee460c7fd9093131603cc07c863900da1e544aa8f3f0e713fee8dc813e8c7308842c78589002e17ac2f686390ab6042403383811a4614ea7dbc5eb0bda0cbc09f910d228208cc691903d041653cc180830300262a7a571cae3091e129a679c28128650bde7db82f7046a087c679832f044a08fc7fd81db1a5b424c085813f0482021c04e83a30742335caf08d2d06ca2dac3058bf09ff73edc67992c09f6f33cc6c049af8b1e090404389af078a23a45c74cf39f6e33cc2b594a302820704a1b4fb785ee08fc67992790b96583c2b594a3028207040cd832f038e04fc9c8858f0482021c01189af16d60a048474cf3827e0bdc197823519e6006c0848d7f815e0902679c2f7047e33cc0d4819905ee04fc11a832f0bd63eda31cc5530b1217b42f5863899e70bdc09f82350a7200640a0823f033617ac8dc82308c73156c29d8fc71a02190217bc1c5221a050408482f719e6583c31c47878352248c63186a311da0dc4635462b82fe041c0d48231211e0a3463142f78f0e07140a08109221a583c7fd82f71afe04fa17bc1c502820424886960f1ff60bdc09f8591243618aa7fdc2f7038a0504084910d2c1e164c1978ffb047214e481dc1c502821ccc2c58591021206a48a0839b1c92018c1188fa9080640ec3514ffb838a0504084910d2c1e04fc2c885930a721ccc0d488e5051a318c35188ed04723f1e102823085ef0bdc3c3d10d1f8d0bde0e2814102124434b07813f03520cbc3c3823905ee1554a858fb786e208c217bc1c502820424886960f065e1e1c17b823888df11bc25342f7a282443411b8c9d038a0504084960f03520e6c2b483831c92100c118919505ee3fea3c3c1c5028204240839141027e16242f58fb720860e0c1cd80470f0d410e29c8c729f6f360c0e287350bd6163c2c482330a7205040849141221a04fc4728301207a58b41c1839b1f6e35d60f98d74a07b348c104503b8ca246ea804c405016249e27d9d0091c56115c7c345178c5e3fbc28b4f93a5c6355a331c3f70a7518e633186389f1705fc04e4eab893a4a8a6f5c5d51d5533ce67981f51bd53dfe82b82111e353aae05982308e7317646d68eab0c7200cc39c8fb30a8a48442b0937a8e731ce47da8f9d2af61dec3c187e50fc245a47bf838721163e2ca2a8f929a57087c11a8301041234ac1035039810e1e3a6bac1e7042235d2811c4fb07da0272765c2031d95354e10f8d529aff155490d8d7ea03b4e4410f9416a0374b8c11c4d7fab1214140f981e71afd40662a185491f7d405e9329546a013114c22a8e3c9ffb154c2ca4ffb867a01c27f7c5a10b4a03c2441c88326cd0ab60e1823e84570cf419d84ab26ea546c1158071055a1bf27f6c0d704c13ede878862bab0614147db4625a97a121228ac62b0a2a1892723c3a51c8d3fa611993389fcf3e840fb8da89bd707cc6f54f459f8609dc1368e3b292e3d127ecc20304693f5e0428fd3844654b26a5cd4b0bc53f3e77c82111f453f2e1368fa49f8f4b046c04fa98d1a1a0c7d44fb79b5e07a47564fa9833e156c494432f86520cba709c2111c253cde3998f369ea336bc3658db29e6f1cc411f4f2b81ae097a793d4ab29053c5e2e683fe9e17105c5054acd89c2137c566432f865e08d22e1d08d0b8611449a245c3a11a52342e1444d889a274a77fd19508053bc61358f5a8da31b447674a438826102452143c98bde46441e443ab8a8a07ac2b083aa9dd73bac839843f1d093bae21e84571ce13b8e7868fd91d7e16747e74ecb912e145a638c593047d2bfe57f840b082e29723c8d05b03d63b2a0fdc1fb0af61e4443a8c709db73b440f590629d73153c8444eb78a5246b428b4e919fca09b47a44e759bfe07ac7334e6faaa617ba72dc23524f608fa178c2a105e201ba72aca05167a1ac45874e53846239262ea953c994332840374e47829212a2558c37b077214ea0aac1551561391635e84c49c8305ec0b9806e9a5b59cc99c4d218e0e26ba61ec51f240d2bfe539840d1879035e06b8afe8dff1c2c37f86a690bb348442e845d1a592b6e9458ada9c7f50942989384897b12f45594af9aa72180406dc0db01ae2be412d46a18e561a823afc75f27c5341e3978d06939354342ad459f8b3e2722606cac1082e27c235dc6bb0c852dde1f290b494a3510c5bb4a4b949629442068c0c9c47104c2088a089c37531420b840b1439385e36d869e9c1f14045b84e018b4a16844de4bb3970e105c50d432d865a2eca6e7d339073136462d284869afb197c8e746618cbe19844e883b9070531b6636828e9abb3fcc73c845f20fd1a7e38086f70d3d1d7e3af876e937f26fc03842378a5608da6adca4d082e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c049368a7d05aa531c59e4a7d94fa349c99491ed16252c064cc8b992a552bf60008cb30e6a50dcaf091910ad9222644480010e1e010c4d392d500c602044d44889800232cc49c91b5027e00bc04e943707d25784b2584970ada54ac396852b184613ea434c7210ced207e9b386c52a8d1fd64e891248eff0144a9a42d384661e52126c8c7234907b604487f482db084470840eda9021dfa017c015291d000600085eb002e163c031838b046a0cbc07691db224a042c32d89d1005e57a4069816d1926010c765402f81da476c00082350bd6066c0e082312866018c0768889032e449438080170b1e27442f58001046a066c11885a70992080c7e3838b0216019c0e081290b2e476c24484970bb20934016802f06360a0c36491cb099652541e7881f03da0b4c8df8b13162e2c448a98afc83db33ec0f688691b05207e4c98e6f1fdd0b4e5408b3b1602334c587416d925e03d407d8067194208c2076c32f000208d4031801705a603b408e88e50b1a35fc0a740ed85a6018c1c58001046a4b8c244832f092e163c2c485ed0bd6005c09c8939020e08c460f8d23010a266429d920b118e1b042ad837302da31843ca8993086e207c07691ca903f0c7ca608161012a22bc40f42d380c60e2c000823525c6122419784970b1e16242f685eb002e066c09481c104620274691853b2416156c2c0816d13321e541f6899301db132c7f781cd14a100060e28329000257a40858c948003018c0e28329190e17b403185eb065203b4685838b038a55d42c7858905a608cc00b81391272041c6208405183e000418888e9060a0274402903d079e0fa46ba8c891be23b544a8804f267a1d3c3f193e31dc63f92104c2cb057a2f42000c329038a04e40838c1f0466000404e94950606082442e8d751be1000600b800119b3025404988c681db07140768cfd23b503b6186809d038a08cc2f685eb06020ca4aba903d00c60c3c639830d01da0dcc1478c6f823a23962c692d485a70b4c47283110139239616981c52aea163c19485ed0bd633844729495013a4ee4593817f183e1ec44c98db52b4e2c72472c2d3061a0272169c1c5065217b42f588e5061e0c1416991db2bd2262e06986a885a7018c472830f062217b419481c52aea17ac68586f51a5a005c4748805078a0c141c58233193a50dc1f483ff1a720b4c66c899285a714c41698df091cb071447291db2bd2034c14090fa91cb17b42c785eb038a55d42c4801711ca00040bf80950126231c09c40ed8b1e16242f6801713163edc1f6400184660ca400b831d01da318429d870100020dcc63784fb07da519404389b525aa46d2637cc3b27361b02472c3290bda163c2f58ce1038a55d42c48233002e0c34180903d1ef214ec000837318de0fb4a1b808711ca0a3a637c30d18de13ec1f4828f0992020c96a4f798bda005c298898b1ef10f2621b8087079141a622c86cb10d112e623c84b883db264caca81ed1da9410e3988e5a87b344ac1ec503b8db6121a682c731002e34126f8cad5160207fc6f85023a5162c627e5c68500c50dc632983708b07005c2c14027837a009a4efcd6b08be37b2434cfcb10d123f647e876e93bb277c71589dd1c79345e68b83dd07be41e27a0d44313fd2cf67c08fb91b5e2cf4756481f9f023ef471b881f1e813fee7448fbd04ee38da6c6cfc11d6607c46da43d99ff636341f183d880bf017c0164ffb9f0a3eec1eb8f98967b00d4aad4991967a2c3c5028991165126062f7839d00be554a231c35f08c626027f7d443161d37c656a8a051be22ca27e5d1171025347e2da86af1a3d33ee8ad8cfa9aeb35d46c14e6f9b0633d4ac183df007639ba7dbd49507d206147bcc01717e21af481142d39b06519410882d29e7f3bd47c24e89a6e23e02737cd8319ea560c2a4948b22d139268ce857e9b1b3e041ed8f788117022c05a4d879b6a09dc6af4d2d8b0210ba639c55b2cb9290e63990969483290c5204625a5da1892688c2cd05d930962068c250922122c6194c738922122c5354c25a62210342478c2498df16242c7801711d22fae35e84fa88df129c248846e886f31bc7c295d31ef50b4e74481e91b0d02a616980a9039d0bde0d88d108483060404e41ab9f963cea0cec04709fd018e031817f027d018e0d5823f0472018c17b96671a5206748c1910d231e1ccc0e28437048208c217bc2f7035608fa17bc1c505ee0c3c09f8d29033a336217bc1ab05ee2fac0d58239002e071469685d518e534b609f82f700c645040d5806d1aae34b418e828d2a9d34b609f81c51a52067404f8301211d2fae5448b4b14162e9c5a749bf8db62fac03849af851a18fa120cd29048204fa255c735232108261198735060612ac104951b137d1e1e2ab936a8c7343e418e462b8b9258b496a41ab827e05fc0d54503821a4bb4b0d81e2835704fca1b8d290482018c0d582350b9608c409f8d290482018c0ce83a10aea34b485141aba2821cd473783a080c706ac2818063027e08fc11c81c5221a0504084960f0c55145e0e48fef0c5e3ea20d5c503047e07140a0810900c608e4111821f0e6607240ce8d29027e164428b86a311da3f1c46f81aa8a2f16442c581c9051a3ea20d5c733038a067409f81ab01f6011c81d41ab827e05042c58591021234a40ce809f11ce03f428b8786833b06740d581408a07) (ReplayFast.packedGroup 6 0x1c4151874081b346848d180d90279438e14090b284df09bca3e42a780aa02d2070c1a301c1077e15381dea1c3169410550d99a420ada86bc4d3173537be733827720c52dee6f7908296cb2dec5b24caf995e52ca86ac2a1011a01ba869c78f07d9432e23d89e483b315840ec478f8dea1e3c37350bb8d26272285bc8df027905c60b880b88b5f2e745d085af1701272611b92b492534824494868d139135f61778e8895d7041c5754b6b99d20a3a157c2af1afa2daa63dcc7b046142a61718234a13f1a94b3a86429f0324a436c80f09167167477343cb811e0f2c4594f2f88660a3a77fceff1301211629f85e1108a4eca783cd8b0422376a77ec2111e0d3aee77e82111f7537be1088f2e99cf08447904c6d9f020fd471b4b359bde339a1e5c4bf079510e628f843885f7089c59a408d811a0beca048f2a952b2a54271909e952b2a545c5493198da0c7a496c1e71d75019e0338cc68977037404784bb12610b268ed892d05913b7e76f95cea14f19d4a91469f862e0b94100869f28e1427e2728aa09d73073cabd8eb8a12f333c8304edf83ce3b7a84ac64b2a8103860d480e11231424e47495e0a12308841004b839706129a686cd0d1b8904469768110a11f0de478b4d7f881a30b261aca6d081a30d2683c017005a341c04b49559afe2552444c09d0086222256fc9fb081a2b7a50cd443143142365c6840d143d41e62068b32a07b0b7c11f5017957610344fc4f7d888a3df23d8d1cf0f624d1a7f3c0771255293e2478a4e95ef0a2434a92088e2f0e1420046cd8e2e1b32455c14d15ed133e4559521099e2eb252ac1bb24b202ea204c409082629527e3cfc71702137c5c54fc789ba138c5d0493d927a0e6a497c19b035224bc09e4f959fce07cc0fa8dd89bdf07cc0fa8dee9cab395458e4973846225cc46e4ecb819611142364d4d8f1a15149bd4b998e9a4fb259ecb3d1731348e26784e31899341e0a680e082030f6c08043c78e320f1a590cecb2a991136244844c959b4dcc6a645c38912170a0aacacd164100a60148154959b132c56640b181624b0a194c3291a0d2e7e0558fc6845b168411649b5865626d24d2c1c713490dfe291837e921706d45cf4327868e242a010c327004131563838c549977168469149db88ba276a4d6c9ad2a5904062218100930707dc4c1440f88aa47221e3c40f078d1ea613787a8965b0f8c65d4a9f86522a7a590c35516412b361aa8b2c94b30ae452c4a61959a506a09cd4a30271107e20f841714c13e362ea8ead86fa300a55ccf951f1a3bf42ce8eac86fb0df46c149ef9572105c4f78ab89ff75144019956a9fdf36046ab4fbd9fa601c27dbc30f047d0b4e16980709f6302cc11d42fd85fa07dcaca422d845a53ca7bcc22904752e1632e8b84926f01e449b470b8df21c2a771d54f2aa23b2e339867520c527b60de89ec98b7316c7f04eb39f7a3ec43378fb894570b341628a2a9d13035c12c45d186f617441ff4b83891e2e0a737d01722dd2dee737845d088639825bcc4e513d1292e201933914952db62e690cc96cb39bc825844b1cc914b65b68b7b16ca14b45bc4e6f9cd64144222905e9c9339dc83d844b20cd37c632c918a93a327441724d8d81ba00b26c4c2a305e601c26c1c919080935fe19582589aeb055c02f4c03805a24646014d5b923223dc2004d4d802e4ed447b4b698c962da247ac8f525d52f7620b840d17b933ae4f484171539338e6718cea9a4f06e428849d9969e139c54449d793b213844eb4d1f8e4219ea67ecc17091e304267dc9c90c8127464e8876a949710041ff80b12b39271e4e38a4a999337dc0f48ee69967388c6a64c578e421c6c3928c56923302b448c4ca19bba07a476849ef881627ba3b5c76b05c9322675a81e91b753106431887e984707a46c44bd191920ada5d9ccc90a9e15148004b99974213445cd4b859736133c5c04b3d899a137c5d6465d89ba13345c24483821a120c37c865c8bc715ec2f14b139b8e07a475f465d8e021c1c32e47979ab61e5a53ec64504ba041c09d470b8e021c1c385865c81b7036c12e4981a5c6428c6f5494d9bd6428c85b479796b629345e08c17182a1e5c58e490388222eca467c903188d10462089642919748bc8518398911305e44bc47b18a3e14a42958c9319190006000870f8936018a223c17123690bf6af191e71ce2111c72542d38b4a0bf44a686e880bf1af426440018002222402f831114f90b0e44b823480bf0b0c0008889038203cc07b805f0e1e0e8c08e897880bf005c387839d02de024c02f42c38f6222240e091b5196624e485e95e9058622240e0800113020b4c435c73504690b0e444830d03820c1c09f8017234a336424495e9000221ac6c08afb16260b0a435d5e9176d1ec600b8889234a070459e8cd900025784593886b0c7e1ec46c68f871c7a3acc6da88cf1f7921ae65991b5127242f4131886b1b023fecb3b8b1c90d721ac6c08e89098a232a161cd1f05852cf60c2888896272edc20987389623013c2b08e48961b1cb493d4b0b8d5e24524feca0b13fa0afc4fd4a7f961629fc8f68b1c96032c345984afd837a4aca444c88900864b544d3808100c626a619789a89113000457e888914fb1cb472d488995fa04fc49c9437013a00bc44480010bb2335c1f68e5b046a449438a86fb0462360424483cf092e)) (q (ReplayFast.packedGroup 6 0x38f401d855106be1f6485881e726e22404108826304ca0a4470c8c83000d1bfe7358e0703e2158474390bf10921a463a689508ca3099400346058ac235322e1c8f7000116be2ff90ca856706a41598baa856347bc158432b847e08d42e58230835f044421941ad83ca042600b81c1093604f409f8079118e043408486ff231e1a94b339681005608fc11c87331dfe1a9c2ad81ad0ca64f6c2ab8d088213005c0e0849b06561a5409e813f00f2231c1c783950b165a04a5e8107021206840d7859119b223dc6ad89c7047e08e4188830d1a12525457c85ff0bfa13149fd8941167a170c2d7905c8657126c19581af0b1616440e0849b2d0248bc3028017093625840e0807700f232c411f89470ca2342411c4605802e01e403b814d0382047c9a5806e835f322c1718fb10382068c0d7849b111a015c00b807900565a0464582e105c6181401681a9071e57d434d858b0b2202d411481a70d7a26da302c0ab04790d361718c708657079409f402b80560c0c638402b893600acb339641060608fa161c017007a3364a4340f7844222f2015c02b05c6047c38488bd0452590411f40f3844208d2015c30b093600acb2d81070212223417182e103825a040a880f3195a03dc17f87031aaa078c49940f783ca03cc34882e3046a088c2f740f385c608fc24d9404805703cc07b802b05c6046c161870882b3022411690e1034d00ae07b80f30936054419581c1002e092400d870f029e05649b186571b1e00ac35341598656054438784f90382126c07980f704920c0c00b89190036053c473830b01f23a8c0ac8923069a24a20acc15928e61804302802b0d453a8e352918f23120562473c1c10656054424d80f301ee0214124c0170492239a745c3ff045a1002714c1f519b9175e11185d69c1f0ce40314c2398463a2a6d0c15708690ebe13183ae9b1b078c2958fec832716f42d881929a1314ec46d8b9e99cb1b9435041df8e021be40d881de99531be4151895498ef17cc63b4a418e460b34a5449cfa31e599c7074907843e030c11a805d00c20cec37e4181830231ba45fc73124f522260d4888912f200f4446484b830629041668a028fdb066c94147498016332a39ecf930471153622f854c8d3f0a4468440eb83e609c4075407583ee01d444f427584ea061a23ac54f006609cc0f981ce887f00c413b81f710d90b2616b91ac800f3d7c21f8f7505923a8c0f58561000e36844a8874f109642fc7bb40079eee11d421f8f751ebe00dc714803b1e9a339404c83e71eaa001c1c48f5288eb0b24751843f1eea15840f585451ebe00f47bb85e10afe212c3c2878d0422098c8a28ef30ee2278c44c8339294222f4a148805026e088449a869e887f10fc3f68f52887f11d47a685550e7a36847af803305923a8c21f8f4727461d243f2945521163d5221fc43f19ca44f223ac73d1b420b24751804f03d211d421f47ed85923a8c39e8da1009e07a421f83871e9a11d62a8847527411cf68a3843f05923a8c39e81e702563d1a39ec43f08ea4f8c3ec90b10fca3d7c1648ea3071e3d4ca2a940d1eaa08549cd914c88eb3d7c1ee83d11ee611d47aa443f9c521cf421f8da1072a3d3422a83971edd10fe1648ea303d2013c21f83cf0fda589c7a647ed887e1fb41f58f728fdb38a439e845107223dba21fc73d1c521fb47aa88bf1e9a15548608391002600547b78451087e3dcc71f8f68917f0b24751804f03d23d7cb1383df1eed1fb61648ea3009e07a47af87ed1e9a0f44b1347ed85923a8c02781e91c523d7c1c38f5328aa241c3f6473d917e273c6d0873d070e3d3239ec2c90e7a3a8a4e7c38f117f0b247518f531c523ddc6548f471b1a36840f488bf1e9a3ddc00b8ce5042222f47798045294208840428771139d36367148f771ea6152c01b8f5f05923a8c1ca8f4d06c21f643f294551eaa0844779803d010e20942d3946523fa08041064ca98a960b247518f5300a600dc7af81e719521e0c3f093491b420e546c648bf806e15441b087d9216222fca06515783ce32a28a2c03d19ca3d1c44f94a1228a38a26c6d1691e9931be0948c6e85930b2410f914c9a0f01640e3803d0256047c098897f1a0e36340374b9997321e0a8a6cf7704223bca643c0f3005d0b2645e8f47229a3dd41648da10a8a339499c823500c63d4c19d80512692321c71442c9a39e4d1c45e851f02160b228a6d27900ba01846728e41286d452e2f58d82a28f0e547a65145a216020427c513d82fe049c08d88e4a2731be439a876aa2632334b0746638aa61a4c331965c9af31b7c36c863507ee1652331c6df0db2156c331437786ee01440298d78a2474ee412f49718a52148495e8970a23b237411c49b79a5a26da88dd0cb00dd05f60be86e6a233000411f51178d2e4f22888c03f02793b7eae781f51dbd443e180815e98f7068c0a88c7a829f04640a74d1b9c6a39f473c86a52729252e00b868b1a36252c18b510d9e56097c01182a6956712c455951078bb208fa4dfc9bf0c7d44166ee845f1acd102e392840b247a34f233fc489257215dc2c4838b072e19fc3fb82b92276000249ec93d0745440687080709f7b4be47de50fd98c6542a87cc311046943de19882348bcb42c42f24fd19fc63f441ed8fdea05b0f8c81650f1867238f2875d14d20ad439e85580bc8cfb186433e94d4a1cb) (q (ReplayFast.packedGroup 6 0x446a142c2852165174e53084d309c2139c626420b810a174c97e95330f561f7c10593bf24160c0469591188ba71eac3ef820b277e1686183920a84170cbc04281c90416070466c802b01f226b409e8d910419082e04291b925fa59543478685065e082c2d08ca4841702140e4820b0c5e22642e947df865e021431f92db241600ac8dc92fd027e1a3c3428fbc8f5702743d5863f25b600ac90547ab810a026c0228079013a34ac000830d047d1db627381b90eda49ca350c45b1d09195e13983d08c8b19140f286a08c8b079419796752076005c319862d11b608e2223c03f21650b6e113823485a70b6c9b182d30e66191428081b1088e089c8e788a122da5672322c1c50e66042c8f582dd0e06191424d9680888f0cbc0e2873326c60b7428081b1044e473c22382f68c8b0cbc613898a85b71f7c169c65705ba248411f42a18c324aa213ec32f128d08b63808ae682e30cbc19c828701ee08b4093873702e226c449a422d865e0a1c19c894b047d056619780d304fa32a4116869b02b2077c16981a713160a845ed4159845a088c0ac422d84fa034c6548127045a09f4322834105c908b619782a121aa07b48fe8221045a17b46484159865e09f40e4823502b20b6c19f8e8919e208e2322c6450f5617ac11b4c75865e31d436d8af69ea70cbcb07949b22613d3646389769e8f0cbc0f68cb092ef0cbc0e0897688e30dac2384b6d94ca105c6274ab195622db26b7c45308aa0f421ebc45f1add0df61be903107ae41727a2d2e304693a2e971939b1d153c0e2e492e320113bce1f3963a9d470f7c2f08cd09d0f01a403141df865e4e4410f801b03be4402685c32f1a153a1622c83d09d0715548604e3d865e38f273ec22724f1241e19789069c9f393c1da422d865e08b48804e6b913e1e0443182710ce2117436585149cbf19c41e84c778f02218c63b4b9984ee2e626fec54b114d34261f28d089a3f192c68f447788ee4eb2541cdfd026e07a46b048e394f62a148a98a828e7f32a4300873f195a50ec36f86d900e2238c63a4e57891e575a727c49d086938fe14890a2907f07c4aad46078c0e0d3a348c691107e1174222906a93ab274c4ea844d08b641ea459d025208a3cd445990629c7b25fc88f4d2386ea11949cc432787e21664193416d82da39a242acd23115d1c6696685b10e322152127c52b049e078a70cc3eb2929350e14f8cac82cb180437281649a13350c8608013002a38fa667c283287526ce68489b307aa0f3c0228ccf010a3e9a5ccc03712ca2e649ac47618ec234264d983d507b6416a4d9d02f07aa0f8481f8761879e525225ec783006e09dc3b041a5834a12f21bfc53106fd1eae3d589b2804b009468445d78b42175a637c32f18dd381e197913c83030cbc0c04d738a864ec21bec3df2059007e00f837c9a4713746914099865e0262654c7071951347602e9014973f173c5cf4c9b802e074464d872d1a39219e021809702f305e4197886693db06fc4f644638a7e118a6adc2631e8914de2a98fa8897312e460f44bd832e12f21bfc53706fd0df6008837c91cb0cbc4724c95865e32526a6c3e320d1145e2a9851699cf595c96983b90e16163c66b4c978a760ef45f84b43831e3872581c48f15ea2d0c0748b02936f011c8574961888635a20a0c0690281064e38c81928eb70c3488745c181821d6c2e048e799ce419242cc033006e359a21fc44b087d1e962a285511fc11c261088f0286f7054c1db894f06f62e5237fc41f09be2bfa348c83f1c910f4634887a510b20f44a1480628d23239c4db8e4f1d0e39ac1ef86911d0a35cc64b89611c0d1a467358e87136e393c37f91690fb21f943488e5f0f4a084470c838b1cae51548648e068dff26dc01d8e4e8d231a4437f838b1d091bfe348838d0dfe35ca348ce6b1cae239c6b98e87136e393c1ef82110d22386438488d91c0d325e027854903e24e8237fce870dfe084446c8e18936f3a1c4db885907a235cc1c386911cad2eae1c88062936f21641c883d100c51a4610886911c31216642c88e71ae5216674286ff12c23a1a3d2ce6b11ce1e947278e8707be258442c47a5936e3864022948707d602147438bab07ce397c4738d7325f2201404b92771d0639ac4b086ff1d0a0e1c72b8e8b07e21e925d5c8e71ae62eac0f98e3c9757239c6b98bab03d2381a5d5cbab057243c411a4bab843e2eaa2bec55f0fce1cec1b7848f0af91a4664b8907117a381c10a81e9281a1a443c54bab9c3226de1088e8690b315246b988590fc61d3c4a88e0692c3325c10889071c31251e34481a700c5239e4738e4f07120e4c73e8e6b07a23a144a38e3d0d4a07d433a873d1416258411a92e3081a2cc24b0ce6b0e6a10348c88b30928f0ae48788947108242c44738e4f0712395c1e88e85046a08544b093f71c0d258608f813100ee239c72782350082005c64b89b6928f0f4474288e71c9e010400b8c97128e07d40f58e3d1c0e0164098811f2852258411a89b7844a01bc0a689a692c308cc16c9346928f0f4474288e71c9e0e2472b8e6b0a8a4ec4494c5d90e79239e74383550422386404292fd030a00f404d88e707d90f461ca8e4f0aa200ec735838f1cae24a472f83d107e20d7c3ec87e5218651549c08e072c663862494ce8711cf00f40438211012e38640bd85a7232a47f4100939a8e13) (ReplayFast.packedGroup 6 0x3b62a589650d9603b24b8c017180521b6132899a90271b244094867806655f2400d1f509f508b600b822d136909e601b827889b7110c22283d084f325943c191810ef6200413b886d04f2136c876465784e2195a1bec37d1fa104a608e81290b1a005c637886700ba237a2e6cf2b0c7d170e012823485b71734153425b8c020a0c32041b183620c1411f80b5816a06c40179437060a1b8436d8e5b0c020a0c12e82ef0396154c2f583c5194a0aac69092410b8506c63008283016a00bc12f410f836244ea05ac60103962d7c18886db06261b84372830b21be295c12f825b0046007408782db17b602d417b8d2d05562f14af7897081d7413c7d18e691fc603ac6ed4bc59916335a4b8c97107990b6e30083130616097c12d801d00461b8436d831105b6516c1518d2d1afa0cac05ac229016a3de216dc60106260c2c12d825f021e0c445e282f705b60ad25e2c30b0c020c4c12f802304b6043c5ed820727721b940e58d210aae0fb2103c221040d02d62e480b497070aac2b981e3003a1ba25b1d0ab2bed2d865ae823896bf18b43198b5f16c1234e00b88d296c30c4436d82f70e5618d40788cd7047d2d7e87c8b5d842a149446d4b5b8446546a517c14f0469274e2c98d0485ef1b8436d807081e303c4685422f845e0bda461d22f19091d0e46681e28e23042c4bb463d9f3e3eec2f08fb8889b11344e989d50d4239da128c251063d14ee37b872d28e50cd608283251056209c408874329ea1f32165ccd92cb50af65ed831a8413154c2ad853a830705fc63740558572005c15e839716b2008c1c78055038208e42c985eb0bda43e40c1823506060c34354863d23b602640c28711111204344a3885d145e08240608b8108de0cd425342bd83060ae415e8e85125a0f8c0c28ede857b447c0e082bd0242163215ec239046a1cd48c8830d0382576c4618711021604345c182bd05962f12461c2390572230a5acc07900ee237c4b5418387260e54aed8e8907120ae402a89c719ae248489292eb0306212c16582c5061a2e0c2098a1480ab01548e2823896af54645c385b517612d562a986930b292bde57b86e118e92d468ff8227034d2b560788f550c7d2a3e6c6832a94df1d848304a41abc22012508c4411ce5259e0dd8a409163492cb2d480d8022006c7f347af85c204223b6ca6f1af901560e080170352015405690b685b33b1403941f1821a07044bb9111227d030611c80c10e62164c24d8cd721521a9a060ca11037a43dc5ac8a110182104c2068b5b16ba0ce40f8823921ee2d6439a9191053b0e2c1c88f03072e00020f8c2390a4a172487b8b5915aa07145a8806300f23ab45758966818343dc5ac8ad5018201a40f88a8f00c507c6060806916c21c8487b8b5915aa1db424484970a222d7c415807d0f5e15dc0f8829d16aa0b647ca40c196c21c844588489101a0302458d0f716b207144588b5f021a2d4464a813c96a343dc5ac8ad5151f0b7c4b3c1cd16a122c687b8b590eda2d8424783391f3903065b082390e42284424484970a2235445af882d16ba19243ab80c101460644b0091c48edb2d844b38b6115aa0b2c5a8830d151e08e43b68b6114221494209840d16b62d746738ad516be0b2c2478b51061e0c045b188b116ad259e4b38b588edb2d847ba8b5915aa0b2c5a8830f061a0c045b18a8f0eda2d5a7bac96716c13dce4ae818a92cf0b3456a442b805a10ac4b34a61919a29827b7c5b1246d3da64f8840d15693d7e4f691289eab2724795c72d1a153ae61778d2c9c93392434895af07a139b63c68eb88f331e641e8826b000d1e66136879892c345dc1e889611ad939263488e4907a2110c7364ee5a42200cc9c44e2983da4be266ece892bb124b666e8e2912593a260f381f51d993a160f381f51dc9390688f873f8102020c4bd432f865e1cfa4bec32f12f938061978fec9b1b0cbc6c645af865e16ba124c32f049125fe197897e92bb0cbc4ae41ed865e07b2444c32f11111c461978710937f0cbc4df4ab3865e2aca331c32f0cc535e61978d78939f0cbc4e7422b865e08aa4a5c32f12953646197910c9a0f0cbc6834d89865e44c26bec32f1f7934b619790e485e30cbc1784cfb865e33ea046c32f01190676197819c99e30cbc6be4ce1865e432a65dc32f1f010bee19782fa99630cbc7444ca5865e3622241c32f090512e619784b898e70cbc6964c4d865e31ca4bcc32f12f10bde19782f68a6f0cbc29b4c1f865e307a613c32f1e55145e197851681af0cbc06b4175865e05d25f1c32f1c01279619789e497b70cbc720459f865e167a5b8c32f19751bf619786fc96930cbc670456d865e15b2573c32f19611b8e19786e28c7b0cbc31e497b865e25ea530c32f16e126f619789bc940f0cbc5f148cd865e23324d2c32f13491dde1978776890f0cbc2434741865e1d02386c32f0e191a2619786888e0b0cbc38246e9865e1ba24d8c32f247d1b4e19786d28d530cbc354458d865e16322c0c32f0b01156e197855a89ff0cbc27f49ad865e42f227cc32f09f10fde19783f6878b0cbc1e24373865e0dca1aec32f06b9015e197805683670cbc0d941a7865e069a0cfc32f033d03c619780f0819f0cbc06740b9865e02e204fc32f013d01c6197807080df0cbc037498b844e570a4a3c32f140d22ee0a488ba8fbf0cbc5a447ab865e)))) (q (q (ReplayFast.packedGroup 6 0x4ae458f819b035202b439a848f027a237c53f42c7871227146fd8cd72a4e1a444e280410712335c00b87f10c2a262c2f7873510962edc16393251b0537ee4e383892035379680d89c6938b14bc6f28393008227126f2c49b0d4a485c09f4a53827e0e543524a4f949e294a65ec3391979377e04295329ba3008c04288dc9b7b0e5c40b4dad8a9e152c83242d99d7a3f346e2940d28de0b62124c7f108aa0ec20b7c09312d607040b78c870491324e75a89011f89196e8ed865b1925361e1b283989a1f16246874d6b9f661fc24e0c9c12402393422b90029ad31ba414746518bd608220d5c651035525764ae8d008ca7147c2958653213d2f562ff8bd49abf2d74b2c4d338aae18044694d31a2921ef408b4d179a2e43aa696cda31b660f7c6d44d1b8002044ca1b939099ff0faca1b800119fb49e467f4ced80e2463c28b86a28813102469841678936059a66dc5cb0b92538200dc6932cb9004600d8011104a528402b471d8e3a427484d4cb98b623dbc3788ab683bb0a7c0ee4341847208d41a0919081c33c5c20085ff0c0203820eec07702620774112897d14d23632642c617047d31de1dc8f1697431b2c22e8ba098eb31dc4b2468f8d1e1b7c9b54c278f4242c414981ef21a2002c0ec407d858a01f2610c2d3005e54e2609c2830c0206c4321454188ae1502601c54f04e619cc9a98474974709cc33894c89737413482a8467201d2e16085948496cf07145cc87ed15f129a603b8079121926ce1a0823e92af04bc1d048db8c7e53c41e84843a6aa0a3c25342db802e236c16d47f39eb2402c824899b1d911fc67438dad1f6a005c01e82111df61eae04287178842217c4b5465d8d7a31ca293cc6d07eb0fd47be44db837a29a21e9d38312c90e9e14f827b21d10bc6260937f248109861788c2681bb0374a8040b7816e027402281230fe102de04e804502fe05ec3f881a926ca0e4c85a85210a4602dc183828f2416035c13081a9061a0a3c154832a855b01c417986a8816f02740bf809d055a4d94290912b0a4614f405b8391008a0e140b9817b0fe206a43d5871710860e9c1e984db210e09dc74044dba90e189c10882771e650f4e0b9817b0fe206a43d5816122560f4c1f0865d12c2136c3f989b30a4e255c81b49b3835205ec905820128c91fce26d907308ba39c2293c59903ee084429388450c423c9232ec3e12256521c6098c090cba127c1f885268cbb084465c43d38cba1fcc1e98e5d04ee411a1e9c49f07a6304a32ec4db16cd0e9e9b28521225614f428f8045074e258432e89b296cf41d422e8e72936700cc5b38e6d0ef61df43f2873b17462b741ea89b32766401a1d3c1612256521c5c08b9b171a2e1431383a716ce53b481a48438fe2521c9dc8843170a1b525d1d041204242e484140b7855a02da5b4cdd107e2372a293c2111e210ab6a4a809d02a60e4402293650a46149c2a3809b110a33b493b80812bc20ab43d54b67ab56527459a4a2b84223c92421d355184232623f9d0751ce641c46f2919704ee07dc7d6846d018a03247b3827b18411fc60bd89788e730a04a4b465184e619421eec73914560f72313ce1504223a02165c391072a005c2aa93650596011486e9533286e018c04082df05ae583c19542cb81f20b2a2a3c0451de514562a385150c4e1b2c2f9904a8f7f00bc86e88dc8cc70f446b788a28b8306f42e044d583ce3a6475a8dff09aa3b421eeca0b148e0b0451943b19c620f7471583b10a5f0e545d543b19c720f7471583b107ba198c71543b187ce0fac1d843dd9806382c04281c906aa14bc71c83dd1abe00f497e88252942015c6458f4c8a5f38ec7158ea30a5e37ea1d8ce371c760f3c71783ed076238b42bec3890f7d0ec62f085990a7e0fc41d887e92172210c6af800907260ecc71a857d0fe10ec62cc87f3109e0ec426885b6933f125c4cf46639c760114a4382111c150f7663a83dd120e37ec0f48e3b1c562da45b343dd80d20f740008e3b0a5f08444838e0a87bb154c03480630d2608dca858c910a5e198c71b806900c638ac2a880350d2638c41c583dd06be38b43ec90b1174631d67058c03842238ea5d1c069120e37ec00081e9192251fca064b679c564dc41088b671c152da61ef8e3096cf1e64131801585de482c0428531040e097c61380150ee11dce3b987e88cfb124433e4801900213f2570c6830b3e08224d2cd6f1a6515c632b8d86870715d403289a4856343fc1c18571056127960f38ec8902f018c1c88000822f051c0ff81168f7f0e140314499838a0b8c24c87be8f63065c40b469199fa12442458c1c8c73336cae88fc08adf00fc88594a10877020427c41fb9d2e07ac7a140db81b6469c6de84551bbd036e6b08d6b087635a200cc01900b207145cc813d245e46b4083852b01b60c3ca6b8cc50e66273a06dc1c5003204f40d48b9922aa46b429589e50ade15cc28f922f046601a40e880db213e07ec0368439839a11ba0fdc51f0a56427c21c8943094e346c5b486390d222d9c5ce8ae1058a07ea31cc33d0dc618e427d401980b204b40958119002e2e8c07c801906061ec25d1c12b023201645d18c03055e0772601c059007e04b409581c5002e300c1128ae69807071408c858c974700fc8714b99838a042c5d145418a8207dc5cc4bc593ca0d3a45ccdf5042222e252bd0e72971) (ReplayFast.packedGroup 6 0xf3c1e88637089a0e541c48235044a22ca31bc3cf000a1d7486183ed072a0e24812904520c60fc462f450786a60ccc3b681c1101a0c34183891706e306a408f82c3151e0a3a199c76d00d2005c00981c1101a0c4c18689172cca0a240d48107021a0b0c66c88f713aa0dc431b87f10fa239540348637002e23dc14488670a0e01a419581d1245e0ccc7cb8fbf07b62fba3e8c9b11f7118de1ee8bb710ce104c85684e3017a2bec3ab87d1260e2ef21b8c109124218dc1b849d5a75a42d427989b19ea60caa1a9c9b106a5271633a802093630704b32880d0eda0b0c0d482890aee0c4c1868917047e0cac2c18cc503c5230e86189b086a715dc3b68017002607044068313061a0c1c13183d11186231c016896b12ee031413d800706a602242a28161046a0894665821103d63a521a9d0872102114411a822506a63ba2461c1c1060e245c2c68093010225fc043810d051e20e46c68e490c7239523b6c1c1122e04fc461876c93630f6cb10476d802e004c0e0892b010a2234186832a802701e45d2813f03820b7cb2a8013122e0c1c3b688c391864b023b6c88d047e0cac3b68b5b041a46542f690cd0a5233ba406c017101925567718020924b113c36588ce923b4bcc892465ba27249ea27bc65b056906fe0df81bd148d0f0e1e184f692234c9c52c87f0875b472c1d648898b962372433c72916e9212e4bd81c5135a4f6a41fcb2d0a3611fa134c269184d09e622182788f5f17244b8479d8df22e0a07cc0f90f5d00d601a883e8cb3038c4ea459f8dee1e72115c21f04550f2e2cf83ca834b068c0d2437f8cb20dfa103c0131ba1022604482068f8700ec43346818aae1a022ebc5eb0bad02360d1808c8e3b06a438e401f803a007a3a4c017192d19fe1c8867e86f713c41bd406b80d61d22001c4530005161e74285868337066c444479d8e062aca0a7c017029d05f6395817c855f042c157479b99764ad22d7c1a90b5d02360cb808c8e3b066467045338a663e32361ca05161e2ca43918d5085e70c7c179831a8d7f18e4315845f12590bce179828e8cc3255415582ac8c570ec40fa81e71c09099e1e8800704ce1e6208bc1c70a56045c0f144f389e639fc72584411ce113ce7fc845b20d911a60fa937b113d045e2988601191902ee31f824f0c75029600b8a6900f2424417f40218176045c5a78021162e212c3308b250d62282a010c0bb022e27645a78a891416008457e9273031e13cc4144021822e02ec544871d1696282c4ec823315ae02940108b09299a34c43b24021838a18ac38e8b4b022e2d3c05d8a8914164bfc598873500423a2c8c8838b071e383a010c71d1696045c5a780bb1512282c97f8b310e6a104c592823315ae172438d89d9122230ec5a3814923f64ca4010876510361b0caae86bf136211a45a046c38b92464468786c318f918ae17780bb0e3a2d2c08b8b4f1512282c97f8b310b9258b497e862b0e6a104c592823315ae1c6c4ec879b168e05249948021091203fc09d479b8b9258b497e83b724ca32f467f471d822e2d3c05d8a891e1615f2330c0bb022e27645a78a890e3a27145a3411781762a2464f811689bb2d4c174d2332555045e08b8b4b01762a243a38a0a836f533c8a18924822f282c0db8b25082602ec54484e5224e2c5c899879d0f8a08cc56b80a5022e13720dbca0b01762a240db8b3125561d5c3e88751014e4c1c58b8305161234c467341b7836e24448498e3305d22d1a26ec30516110ba61198ad701762a2418292d9161106de05d8a89162e08d445d926d168d02ee48880bb05d22d2c50581b7082610345928b312572172426e8b4f0c2e08d41859093078a163c33044dd85d22d2c50581b708262c9405d8b7d162d06de1748b4b141606dc05d8b1709ba2d3c3588b7d16490ba688380bb81762c94181831116122d3c3578a0b042f06f42099280817724745058f0b037a10345a58b31036e0c441198303061a2d3c56b8b0926a2129c357809303fe029439a910b163e0ba43e287c30eb21e6c05d821700d207447078dbd23212c7e132930a923b2c7c5a58a0b062208cc181830d037a2d3c56b8b09094e07fc04a8c39250e1d443de891d29dd2c7e58f8311169d2c7e50581bd1676137c65c44dd86222c5cab38311047e282c26e8b47162e1ca4244806300d2350458f90ad164935062668b3a89bb0c4458b81bf14164c1c89395670fa613742448759164a018c924806922fa2cc226ec4dd167506de15c8a0b1a822c9419c8b17036e2cea6a0c339046a172c58b8b3b16fa2d3c3968d41099a2d1c18986f50b9a49ea6a0cb1f06222c5a673c23315ad327e2708b3a96fb2cec26f8b1fa24e2c7c8df46619dfe1fdc3308402963f282c2068b311222339c036471d82921ca450581bd0e3a46fc6a08457167527165059127237e103459885c9076e0ffc1bc806c90972d2c5a78b1715122df4505457d8372139c2d88f6f0de259ea163c2c7109615f446f80628afb212c163857d138a0e541c98cd725d61a4453fd05503ea1fc2425c84b058e27145928b1d09222c7c2f7839514fd2c7e39a8c9e94ff212c5d585ee91bf0e447ca485590aa4dfc04e484b816e0b1c2be89c50bd659142ab8ee3164a337460c8f94858f02dc16340918122592a163c57d0a5e02b61d08389002e27141638b251966280c19091c52322)) (q (ReplayFast.packedGroup 6 0x112482990491af24dac2ff84fd0d2a59840e080d88517098c1cb83951fba044414587f10a164dc2088cf8b022108f65e185c1177d0446088903d047e0e5c3f68111051e0cf419d80d717320c0414794d70dd2148c87e4111871e160c310811125c60ce411e411182562dfc1cb838f072a4d540888ce9181118862c18397071e0e540348577025618849aa811119d230542e08a4c8c432e1c50d85c1814e16ec2e04583872e0e3c1ca8583004616fc64c8b81069e59f404e81af0922042442145bf82fe25122c1c01716b20272285c315098b0e3c6f24315862a01e400b89e50ad648bc68e871101390c5602c89e484b309643a0415d82ba2a1c18a926916990c5618a8b4502ba2a1c59c8a090d5a131448a8b150042042407c82b915ca188492e431582ba2a1c9348b4d098a0c5458a44c5967205745438a0906062c1c357891500420b8c0844315967205745439269169a137c50491bf0d62449c2458b231aae4b1c59f415d862a2cfc59c848b0a1605745728301141505762858b39062a2cfc24581611412160c5a6871b11a218844038b452ad210640ae86c5098a1b0437884fd074a0edc97a8b2e8b07142c59c8315167e122c270830513b1142e59c8315167e122c2708a09036a2c1c2c18ae522ea20743b38b451052142c65992531aad160e5838b39062a2cfc2458a090b062d341878a0a8b0706d46a391430b050c5650481b5167213842df8b4d062a2b9432a86b500422254a888829162a1d9c8ba8305160d1ad650481b5167213842df8b4d0caa12645204655821a2ce45048017092200848c284990d6a1cac32a9661165e355c58a807106d6029c39485b90ff90c562df8b4d16722754248802105c20c524eac5bf169a0c3c52045bf941216fc4ea81b51a8e20a43b38583160e2b941808a419672282e27089d9a37e2c524eacb3909c204342488021230a12646ab9127162916fe38d8b3909c2043450481b513aa0084b30836b230a2cbc6ab80a70ffa49cc378882910a216fa403cd47100e344a4eacb3901ca138450481b5112a20a43b3816a821305fc08449b1963a0b3460b492f96520b34615492994ca29141668a04924f05fc0774925828e493a48bc553217635e43e8425984b2336c65848f992fe4bf2479c17f2cb517f66128a428b9f12442458ac68a6f4eb479740258936018c03c88f30936018c169922f004a318c118856f191500962c5849b00c60b4c00b8025125e3adc31740258b2606b42c8858b0936018c169922f002e14dc01180ab173e0094a9c832b11f217f40e280a5063914de2c981ad0b16126c031807700f2005c0168537124e23e412b831c8a6f173c29b48f38936018c1698f3700ee23bc00b966711ba008c5ac88c091df48bc4e748c180f2126cb3387be835b05fc0d648b3842a14947a38230855f0abc9a348a380422c0c571476f9336001a331c06f06ba3682045c6631f86005c832808b1dd2077468382251179198e2b782b907a2195c331908903ea227c3be873b10ce0e4c1c6900320ca409c9b88d730bb2388a331c0770cae0f441c78397072a42044e080bf200659b420788a32b46079c062800720ea3ba43058503234112ee0fa80208117005c08f8137025604c403b80792102022c05f90031382198c6a280070fb21f9425d9089071e409c2c688c1005a037c83a44bb9a8a1f6c39d81eb0f5a1764a14408ba1020e241ca9027211221840f5808b108224a43d6408b8fca42c43b7874b28aa2304a0683ef08ca411c83a82150976022c037486792222196352802090c3152cacc437f86ce0dfc8e347d18d2633145aa4799892e10ca34cc5ed0d3247423b6cc2f13e119ae27892668c132ac46a743158e5618d443042f9844e1824483866b062a08fc17c85ed12960bec1724609853e18245a890c484cf1e6413982668d4f23b435346c38abe190e2a284688c37186c19c82668c6f1c6c5a193008b07139c922450784c6099432186011eb111fe0228ddf134e0bfa211c017118e01dc1538976875b2d7c40288ef14810dc62c9858286db0c541d6831e86a734845e84341816e0e72199c55f0ac23b0a0c3c18501df1db40e0880d061a0c1c48b80ef0c1e0dc4077876d00d2005c00981c1101a0c4c186830704c604f44bb89790b1a0ae417083cf005a03140c383ed072a0e241998341046a022411283531e6241748208ee10b3a40821a9c0a3046a08fc72d80b32bc21c5493b88f314aa2afc17683528683418483e850521050cce1c48395038204f415c80690666028c11a823f0112396c05995e10e2a49dc84b8b7b11e629542068abf17e50cce0e0813d02c20ccc11a823f0112089466b848506820db449284570c4d0db60f582111d1d0d060368bbb1c250cce05182b900d20d4c19980b306810cce988872106650d4e0518235044a396c059871506a629949a18c0086a719bcae586c2830f07044068013002e163401680c5027a25e41e7827b01de0c1c2a39195030d0cce98882ed0cde29542118d58830f183c2268263030e0ccc1088e691cf6141474043338c1e382470a8e0d195617d401d847e830f05840c380052302219419982111dfa0db477643339fea33047f140ef8eda005c00981c1101a0c34183816104c60d4c19983d10a0e25dc4bc858d079e00b406280890c6e151c22680ef20061d761088f0c8c6f) (q (ReplayFast.packedGroup 6 0x4b1c614841f014e03c41b5838108fa0ff421585b900f20ca4aba8bff05724862078c4ef27fa10a445281a1032e1ae424286f90e0e1b9cb3280f1253a4b7a283c15d061a07345ce44fd82fe469226dc28905ee0c62262d063209a09e482d44b3824e0672224c17f21c50e9e0bf89b686833b448318ffb1bb90cbe6b7967c85fb3f8475a94511b750aee534897c85171b2446d427f8bda1942122c6a928b6008c97c832a847b0d041d041bb83762fb458e809d061a07345c041bb847a26c4198827f081206ec15d9442837709fc2048245047a305c52681bb13624f0c3e78811066214141a588af0382054c11a912d25c602cc608836b299601ba13fc245047a26c4198888f25160d2c244869102fe0704086965f1c7a04f2122c331047e09145e0823d182e29340dd89b127861f4c3ac87cf10e209fc198828b05771a4414ad12d04690a2e2e4861d0dd5091611e8c17149a06ec4d893c30fa620bc3e788710e462c741228c150516122424b94b91822102432485c90cfe185a145cc17149a06ec9e187d30eb209fc3968c17149a06ec9e187cf10e226acae386911822510c41084cb0c1e424c3734245982e0aec4568c090912571c348423d8662091458e823d24321f4c3ac8a4d04ff4aac60442458e4e08fa11ec2c105a62f02117c225126a1d0a0fdc5eb1a1507ce7e985ee8397129c0e6802082cb23dca8b414f8e661a9a06dc733001d001601c87630f0a00149e580e7029e117c22a8449018a036c003816503963d847b593ad2cd612c40f98059131607ec3f890ff27d248bc7b641fb937a235c03886df27ad07ce3b1800508be00e49e580db000e11540e5814f1ed61e1474e85511346455c0f587f12c163db20e5c1650ec6001422f80392796036c00380e70892053c3c280e303960e5c1aa959f134604dc0fd915727d23a820e5c397018a072c2ff93ad2cd61c7423c81f31ee24fa409b893a83e712c42598133026e25ec11782b30a3e1a3a0e5c3971eca4fa409b8f3c82cb1d8c002845f00724f2c06d800701ce03142248455029e1e143a7816503963d846cd81f3047a48447b2423d838e245c2a986930ad617647b38f5722d20f7c3ee86990bd619444278b490b2e204a0f9cd9b12a23a6a0e5c74f0f0a00e43b193cb029e001422a844901ce031406d845f000e05942ff93ad2cd64e1c25881cb08f207cc12282fc83e71d8c002803901ce031422f93cb01b6001c3c284550e9e053c22481650bfe4e1cb3584b1039611dc9d6847903e60d541ce41f3874e006a0e5cd9d134648440f981e91eda1fc474e85530ad61a5489a86411a562fc20b2cf6b1b3e3d8c2ff93ad2cd611e490889511ee23a7c00d85530d26474435c8c9a81b700e43b180e7018a0014224814f0f0a038c11e816501b60a2c197827f1a860a544d18601275a59ac23c86b903962cd41d3c6930aa6326c8e8427f8c02006c13f8b35134509fe13f93c6865f0a2c0b2823d0ec6053c3c2832f0aa656ac4d1432f8ec608f406d80e30f0a00140a7844902ca0a2c88b8799052b0d546f08c6d03e6268a145c0db0f32036c0b2823d00721d8c07380c5000a11243c2828b050654e2145c35505160a5417ec9a327aa360214ac9170aa6445c000428b8c020aac14f89a3051636ac9f482451bc50a2e90881f31f56091648b801b0db20f1206dc165047a00e43b180e7018a001422484550f0a038c1aa824501b6268c0f981e90fe2350c769424582ca08f401c876301ce0314002814f0f0a115412289a300c609fc45a895b0aa60cba122cde9134607cc0f487f11dae072e13f88b482cb08f40e580390ec6039c062800508aa1e14122966b05160594667801111ee49920b2d66b096612c49d681cb007a059402c802d236e043404280810b1a078c0ba81c5013a13bc66a41658c02268c14a855302c90a5630a8e3d26de23e2145c799048b08f401c876301ce03140028449029e1e14071824505160e5c09b8fad27d241c2145c3550d9d091610882451e460a0c8bd8185184108f63b180050892117c0a787850516022c11e906f052a28aa11ec79904790a2e3c28763000a08f4224845f029e038c1aa89a305160bf46f381f31f5d0bf622f89a301c60d54219954708f20bf44ee8db50962569c9088fc1078a08e410f83158e123f0a17ec9a30aa24fa48ab81f31bee37cc6c284b1078a37e410890c91b250a2e3cc829b05fa0a7c862821f145641d211ec45508be038c1aa834f134608f46f6806303d20a2a11ec35501c6117c22a823d0cb10a2e1d38edc847b270410882951e59053e22d8004822331546908c9c80fb00f4262807d072a08fca43809d038638f4442963d12f208e421b8397029e54c4815810d004a09c4186846e81f30314665407d898a04441c7828b01f208f403e92e30f2d08f67fe85670aa647440858af7056901f60888553002e0e5c1c780f9192223d430780690aee08f426d807d15ee0c5203ecc1b149e13f4162871f0c9619e443a88571a7a06f403e44fd8b82303a18ac3150fe101f6605807d181d136e5918a010b822c6a11ec23d14590a2e0888553072e0e3c00b828b01f2324447a869081f3136c07c809c89b704444e481ad01390a2e0888553072e15dc14589c90d2a1a0c3f8850b1646280456e84db0a0e16e417b428b872e0e547ee81110aa60e3c1458e6308b6) (ReplayFast.packedGroup 6 0x854a7343b981423f9423a87830e9a1dec8588033071600847e2893f19250e7e09b8dce8703199c3368671218d0dfe39f92fc869709c41328e26865313147334325851e0c049b34309802e02cc7a38dea85d759f41978fe508ae390a16cccdf1ade250a039c78b0e9a01ca160c0331bfa229c2a88235042a0b62033c1a10346019a13fc087086d082e0428fce83f7011404d419f97960b045fc41699252103419240a181420a340b486e10db60fdc0cf81fb1ff905a60cf801702d1067e104815f0b16164c3468683047200941118cec8143005c104815f0aa604fc03b83950142162c2c9868d0d06042403e820b11de39f42808ae1033e2fac1f6420b82be082409f80a10b2601f42c58079071e01dc3f6801718e2071409e8ae7020e4fd410585d7004a08e2105c517223902860af8209027e01e403b80170aa605a4050820b04fe17b42f585890ab6173418785c30e2d09fe00b81691f6e2722105c20902be04fc03b80790142005c0b487ed0aa6082ca8589c904621eda105c20902be04fc03b80790142005c0b487ed0bd61734118830f046902860af801702d208243f6813f0aa615aca5191d12722045c13f80a112ee2fc404e83c125f9082634a80b9046e40f495a42018b9e23ea05cc2890401023eb3481ed0172023c86c42018d2a162400b92bd04fd06d629883b9211d05a62a98cc5277e09fc2ca41638a4e0ec20afc1630d26154c1c881b526d6057c1f684f509de00bcb35415f8722057c00b86930aa606d49b5838b010a17fc2d391bb1a1e159c0b441b587160e440af8163036a245c1f68e8b133106d62c48017036a14c413f41b58b120e440af8397002e058c34985531a1e234c8dd83ed0f3618ec0d984f51a5646e4100881682bf0e2c0b186930aa6057c48b8b550fa2159c1f680870369057e1c58397002e058c34984890aa6183c2bb85890bd617b413f85cd189a156c63b81b30d6e4b3c2d48647078208240008d1d092e0c3c4cf8c7312360c240af834b04160bac19491bf1ebe291c5eb8aad081a54fa175caab05d60fd41d842eb89c20bac2668aca85d70b34471420b84164e7c554876d12ce1c8c59b93291501082e75d86d51ed24c4417682eb04150d2e34985eb0bda1b946264329a37e2fd45e98bf922a62fda192c92f17e50bae688931082bf26a407a815e84172c149e842098d2617ac2f68c4d002e162413f81b30ab617341cb812f040304d4867899e836b005c0b488e9078905a6a858c91047208fc9718329079901ceabb807282c7058c3e8858902c6005c34981b482c7058c00b8589013a0c4c0b4827e836b4efc13f418dab1236ec75a8f4900660a4c13285e5192505a634992bc8037018c00d83911a360004a8384fc8037018c34982370036018c0b1c6930aa62d542b3950b05ed051689b887d1a1904ee074823e820b0e9417540e985c6042405e80e9038a1ccc4f88c0d04722a04082830f039a2a62082c72505a62a8c1928ac50b6248ec265834b0ba6041418e8aa5118a1abc55e864d10a616e42dd8ab501660edc4a3894d077e4be42604105a4ca499c1d282eb156903a611c80e902c20b8c05e810514ce1d1c1a585d324da30b42ee85770936009410586a4820b126c1698305020a0c3c0b082e30e66018c00c813b060a0c3c16982e30e6602f426586e518c61d040d58747143d04ee09d91cb0d4504ee03186db0c5a18cc5ae8ad51181041677f841e81d302f42be8169083d02f607480bd020903a609d8ac114c63144074927c817b04ec56080bd013904ee283810481d303a4082c8e117fd03c60869184817b03a405e80e9038a0c145f08a6301e230a40538105189e051c19181b5002e1dd4485890501fe134c3a9875718921d9c41686b902c652e497080e30912123c09d880d0702310a082c14706460c3c53181b5002e1ffc24c8bcf188604143ba40f181e205a462740f181d21994390814518921ae496383b701e213046218b95102210642478470828b54a4414876723f503a60a28ac124d206340a28ac102fe107c0b48c4f06062f84074830d173903a662886af14c606f4a2c80e925ce2f3c2448b98831b0514560817f14c6107c0b48c4f082606ec265926918a213446248153073e0edc18684c312922e7431f861a828b107c0b481450996141427384d318a20dfc6244145883e05a4627820114c653345f084130376107c0da910323f606340a28c490d8a0e7c1db8c430992192472b848f244908063b388290eca206c53181b50826107c0dd8169189e575c72b848918860de4b28839f2cae10647238c4882d30714171849b05a608e4031898101663bfc03c8200817b05a40dd8a6309de31248fd876710521da43ab81490996536405e8209091201a462782e300c505a62658169028e0c145f0416994c6104c0da816929b238743b484890e421d5c62780bd05c63a1a1cfd2c7083d0dfe53184130376107c62780f1258e0edc5ca8811188655849fe42098e4254a49348ac081e3313c390882b0ff6298c00b86b909de4b8407883a5076e0ef4614841f014e544c1fc83fb0912123c1b585b918864bac08691b706fe1be43c78209073e01dc1c0c079085503c627793fd0d72313c390882b14c603c4a898c29258e4b745ea86f481e322940cb84ef27fa1ae49708c4f0ff61f3c3aa8a63037a005c244848f1886))))) (q (q (q (ReplayFast.packedGroup 6 0x3b243f890590aae0a341d3862920923d6413282931336346480587a307121e249a08dd48237013c08d812f034d08a640193cc834f069c3078ec920ae25640958dfd1ba9069e143804721e5046e02780470892013c04781830fe2183c7648ee31eb2046c3da93bc8237415476482690fe1023e165852f02361a2c00b808e82370e9c2aa80170236023a04fc04f05de027c17b8555050e0e9c1fc8539011e1a2c08dc11b02fe08a4143808f0672069c63c88f1063108a610487030bd618345b0411b8d161a6c14380d305a20ab411c8229050e033c16e952e811f0ce414382090aaa011c39b817f011e034c6548cf305a2542c88e408f850e0ce408d817f024e011c3b589d10e021c1c047831f23960da40ce80f706a50fe617b809f21b615ac14380471a3a05e409384fe85ef0bdc095809e85ef027c95b82f72672255a17ec17909650bde04f92b7044a0a1c0bf84b283e7418c0fb8ddc813f14bc7ca8cdd02fe0494096809f034634741128a070ae607cc98d8446813f14bc7ca804719ba01640bf8125071214e427c809f02ae25147ca8cdd025a01642818125051a0a043528ee30da629fc17b8fa503ea418a17bc2fd087a0bdc62284671e9d0bf67cd81f520990bde21e8c45084a2e6c0fa8f8885df0bf402782ef07f20bdc1ca83fb1c321e421fdc39507e90fe617b8041072a085429283f91cea089402c897d029a23e21fcc2f7072a085429283f907f609dc9aa81dd1db50fee17b839507ea0bdc1fc84cb026e0e543688edb285223e42e5861701de2e821fcc2f7072a0a241fc83fb285222fc32d43fb8aae304a1fcc11f0672010410a85251316089402c897d11ae25dc53484da87ef425c0fa8fce85ef0e5466e82f700b20e4c4c5821f0f6200941fb8617047e07145cc872f0db629821fbc55701750bde1ca8cdd19320e4c1ca86a51dc6129c4c5821f1c321b540778019190a275a177c04f05de0bda1fac225044e087c19c8e19008a50a4a5095e1117e185c62c8bdb054a0b9438280ee85df0bf417792b7043e0dd410883c1a4d64182177c04f05fa0f0410a852507e909161b9827b05de091475c43f5ab66084441883cd87220114042877112550f0619c823f044e0894a83836c877f541c11282cb17b60be21b6c0a105962f6c70c836c85fb013c17e839503ae22f466e43b99e3e07ac74641d783ae4d1a1becf1f1e4219bc78d42fd85fa013a1bacf1f03ee362a17ec8bd05ef237c09f42d18bd617b415642bb9ace07a46ff427399463e8a0f9c2af19b9077eb208d332809075e1c98b990469063611a80a98e6a07ca027ccb51e0a013c7f080a903ee07d4ade8dbb1ef6591c0acc137073102a665a8f050152098c00a8f4904d609947bd8e071c8502a665a8f051fae013c7f0818d1b7648443bd90b102b2075c05486e5039102a665a8f05031a013c7f08dbb24221dec858815903ae06147eb94950152390c703818100c502a67f28dbb01c6077c65a8f0501520ce47ec831a815336ec019804f0f4a32d47828f7b18b625a419880a883bf013c7f085411fba14c436492cf0dc610fc5138fda83af32d4782818d009e3f846dd92110ef642c40ac85a70f02218c0428fe31fbe0fb468a8e4303ae3f9473588911ef617d47a4827b0029075e65a8f05010a06340278fe11b7648443bd90b102b2169c1f68d151c860df47ef85a51fae06ec0e4844508a20bdc7ed8fdd08f22f520e4c5a5277e2f8c243806282b3013c65a8f0528ca1f5c0ac418d996a3c1442f8e4308420584042911f007a013c3d281c9002220944f1802d1fbe0fb4062939b08da0884222835d1fb5062668187cf10e206220acc21505f9013e65a8f0510be06347a48cb51e0a3f5c02788990d1205647bd866501423f9472182eb0f95063665a8f050142013c0ac890726c63dec75a81e71fca09cc332854f05de00549b382811fb631d47214159809e164c0f2804f81423f940c681d71fba0b447bd815928520aec027415981423f9465a8f0504ee3a440ac8e42809f013c0eb8fdd071e077c976846e857702847f2818d03ae3f741688f7b05ae077e1dc804f0bd632d478285ed01423f940c681d71fba0b447bd81df1d6a17643bb8fe30a9e0e3c15d8fc50b2e2dc41a380530ac611941ba87e90fce213c41b86110b6e0f3c71e43b9809e17ac65a8f050bda02847f2818d03ae3f741688f7b03be3ad43bb854f094e0b5c1c78fc5068e014c2b182bb0b2e2dc423283750fce20dc2fa85f31e923f6c2108e3d250a551a15dc1c923fa0aec10642d1996a3c14139867303ce129c6958eb483af0e5c027418d809e00840508fe5031a3dec33983971fb906360278cb51e0a1ddc7e981371fba02847f2854f02e20ce407b92f91c860bac11f897d12ca09dc25e9359078a3f6c064860310e63d22027c0a11fca32d4782804f0a5215942b4856b1f8a3ad464483bf031a08547bd940d21621dec0b889651c85013e6dd8fe301423f9465a8f05009e17ac0eb8eb5000205c472182771bf9075e65a89071e09013e65a8f050b2a148480e8c892852165429083bf042a36ec65a8f05203a3ad4027852301423f947bd83b904e611d47ee877b0f0219cc85887b905a24ef40eb82911e921464601873905d50efe65a94651e090ee66dd83b91ef5063675a8dbb08ea1dec8588fe3196a3c147e2818d281a) (ReplayFast.packedGroup 6 0x418c69985572c82096a13ec2250e2109be2c988be83e300fc14241e5807e0084b338f37139e049408c8025044222ca0f0c45f12ca0ea43c085b518810746085833904661cd467b8070838f1abc47f408d816637ac046893483572e64a6b40d384c632640d580d30cc106beb16911e834f1fb40f8405b80c6016c2ba93391a6e46b20bcd1bf17f10516594840d140903f66c08ce31571011e0f280fd23d6005c24d8047101a04fc3f68041072a2b9c3528557002e08fc399814f047223bc5cf40478a5e0514023810909361a9414684fe828b06a408488e481fb0514023817f050a03f424d852f0d4903f60a280d302fe011c17080fc828b126cb4081450aae18040bc82e1195a2be49b08a7d00460b6c35d89bc82f30514300813d05062e120a2ca532d02051417090e91c9204ea0acc2e3208505160ac81792c8205120d2c54f10c105160f28144833b3bc473341798df605640a282e31cb505661a681458a5e126c3528557028a0564b339605047d05663528017029e0a3437292da828b126c3528557231e599c3d8813f07120104b3083692c82051426485ff01b2071411f41458936599c3529641021250e2098c5ed078a163c32e412b8dc605d427d41278df211e460f40cd81a2033490a839b024e07dc08d844d0aea4ce4851949d1a3a04ac7f482d702ea0be2095c9b30aea34740f0806511ae0d3c22680710b3e0cfc11f41278256371c6b084571b7d03460668137069e48544c5805911ae03442ba8d1d024e26cc0d2897c824f15d468e82c9229e591c02c88d713160d3c7f4897d0a760692068c0cd026e03440ac411b9aba35bcac840dd869e098c0d782d881a303446b7838f2b7215ac6c789530592046c16c80dc81a331fc4a982d9071e31fc068811b889a01642b588d7245e363c31286070bda0bea068c0d11c0615ac6c782c901bb4b8c70d82ea81a33afc7fb80590ad6235c91782c90c4a0b7423740cd83a207a406880dd019a046c09395bf13820d3c226838f159225f407b875c824f07440f480cd023614e44e0834f017e07ac0938e4b285217ac2f685810262047c03b80790cc603dc0a1c2111c19049e4e0834f08ae09dc6ae812708660e3c7a58fc90bea158c0299429071e3f241a7844d0bd617b463982eb095e0c9c7ea4127824e0e3c7e4412788ca0d3c1b583470ac650a42f585ed0b025984687874b0b2e1f9c41b86130bea129c13d8f4a823736fcad68b12819b02fc0f581e903a204dc541829b1b862c4c6e2869d071611746db8dc1009e158c02980cd046e125c21993991b2e046c6dc40cd83d207ac6e1838b1b6e158c1a3804f1b8a17ac2f68581024e10cc21793991b2e12746dc81450bea16641f880cc824f07a40f58dc30bd617b42c0838b1b6e014c2b181d108ca11e41e284b12a8e365c2fa812705ce1b7436385a3064e36e2093c3470f5209bc2cd85990f4e308c6dc87eb287a0fbc1bb40dd81a2074406e40d1824e35bc0f581e903a203440a1942903d217ac2f68179069e27040958581042226943bb834f089a03dc6be813112fa2f1423e8ac882f300ec35081e903a204dc14d8581071605e422f8d711ada358c1ef91690ac6014c3af87d907e21f946918d6482f300ec6e58df91be6158c02983df22d21d7c3ec8b690fca348a068c1d101a1049e0f48127191d050e6ae813707ae3322093c12705d504ae6b789de824f04dc882411b8bea0c9a088c1e71b09037635f8d6b072e33d2068c3b108be1afc6b595a7072e36d2067c355028615242a180a120c1023e2d98d4a80e711ec03780dd0a6231ea030c451089e0f4202ec673004100ce027809f00e60174019812b025e0e842ba82871a3a527417e4033830615bc027809f00e6023c0308557051a304c7ac808f074e412402e83a11baa1fc482a803304ca1e343bd87a11c7e3462030c04f013e01cc156805d87220e5403180cf00c201740bc828722d9033e0478391072a3754019852f050e0824a0583a72c1e41647ac869f2091023e04786650912046c067828d253a0e9c6f840cfa36e011c0bf848902220e9c07e93dd01a20e1c7718d1d019d04463328489038e011c1438ee30aaa0e1c741969111ea4bac29891b1077a241c088411b880e023e2448047011e046c14383a702fe049c07e916d033a00840d382dd2c1e0e820d3c5752b2e454489d411b811e008424480470236155c1469217074e02841d0828d038e05fc694953b153e47bc304889d1341046e24486a518c6248c13e408f80b204ac244808f072a008435289cf02fe04942ab8c130df2067432982b2811f04ac146839510c901ce04f804f00e6069c168866f02361224703808f10c90b4608d804711ce05fc86e42ad8d4a25520d3c489011e425c0428e0702fe4bf4031411b851a09a2039c04f013e023c08d8e07034e01cc7668ea91da2155c1c983850c5235ec7608e9904ca3b92134cc8721f501ce0d383851c0e023c03990631f42403c2ab828d092a18a4826886d1eb501ce0d383850726381c04780731bba404c019826904c60d0488a860484d33e9402383a721e641440d5876e80e7069c1c283931c0e155c14684950c5201cc6e98da91b3221b46e440738aae069c703848100e609a424d802084d30a3433282bf135e190437085fb1f9e082c6be4073806615841c2807325f5069e703808f20aa)) (q (ReplayFast.packedGroup 6 0x34c1af8361079e0baca4a93b9024e0552069c05d1c0e4d5442c85d90fb21f8c3c280d3039e0aec650883f01d603e43558dd681f31e841a280eb1b3235ec6e685f5110216640ea883481d707a444d8e9881a74194ad98cbe818f005c1e6405d81a6031c018801700ba418484b8fa1010a217c2a58e6704e203ac0008045049a377a075c085002e00f40088421005a058407c405d81a6005c02e808510be205c01e839712d6108202ec0d3018e3f3c40b80a111ce0e5c7bf859300b9034e06380eb014217ac2f6856b1a3a034ca518bdb286e027493c83cf04660db49b8804e81d700c44839096818f03ac05085eb0bda06ac069856b1a3a06344738fcf013e528c5ed9437013a00bc0f183cf052204a401d816d21ea09d43f180c70f7600140d9806304e612242ec883f29b106ce05088e706aa005c1cb88f71efe0fb433984cb224e0b3a094c129192a049403141ab813e0d54000803d294206ac21d910a835706347e780eb0142239c04f835500020e5c7bf86730b2617b42f580cf193205b426a87ed081e129c1b9832b018a06aa0c6c0eb013e0d5400b8907000200f41cb87aa81d700c484b890719b901d62c785890b2600f4a508011071e0e5c00b88bd1c7a0ce470388f912fe25f497183ed01de00b4110896d17fa1cda032c29d00c500d60428017013e4adc1aa803d1c7a23e41f68985232900c603a8577006a172c30b88bf006215141088065009e027c2a381b3043e05b40758e190aae06340ee936b0daa05847658f188367019402780350b96081c0fd80450f7e005c1b281b3118e2f6a0d9c577006a019402780452942151c018821100ea172c30b88bf0352088444b80eb180e18ea032c577006a077c0428221043e06cc01d80310b96185c11985d9030a2f6c0f983e30b6a1e4403241f382c201d42bb80350466151400b85d927c633443f18dff0f0a227c4638095007a4adc6bd899d1a49077e0d981610062084403a8577006a22fc11985d902da061436a83e327c633443f18e8d0f0a089444f8bdb1f9e0a941728263000906ce01882110aee00d42e58617046602741e793e30fc61e1418f8263134648449f481b303462784666832b1f9e341c6c541b38aee00d42e58617046657840fa81b3043e108495b41b398b23f3a03ac577006a172c30b82332bc2010c0bf91b9134e3012032c46319862c62026c355006500d60d9806500ea00c42bb821103be027401783cf006a3c740f9804d02da0a349af41f386ea0fdc1cf83b8809b1b940188211009e013422a8f1b27aa3f3c1389370809b128c1d4804d1f9d00d601880750366077c04e83cf005e50dc108804f002e176426583ed11ee362c01a89831d1a4ce478741df809e05fc0c2816d0daa0f8c22d835b0fc61e1444f88bd1f9d06ce03280750062151400b83550a8e4db42ab809f04221b540198f151c2206340b081b303ba3b2c78c85ff094a4daa0eec3550aee00cc01882111c22155c131827104d63f3c77793c703be096a0d9c03107b616642ab936d0aee151400b85d90d920eb430b86310b6e234c34081b2831b15dc9b686d50062151c1088f1507b616641aa80331c225784022812f0aae15142ec802f031a1b2430b85b711a659ac0d9c84d0be2083c78c418da6da174c36a412f802e272c93b943680cb01d401880650a8e0844075c355013e00c42ec80331c320772032c0eb00ea00c42ec804f0076063410888e7025e525403283cf18ca3be20c6c0eb00ea00c42bb82350e6a17bc4c58211077103ae03a80310aee176407581b310b207cc027818d04220dd20f9c1b3006217641aa8547013e08440eece111e423c7478a859907b603b20d9c033006215dc2ec803b036607dc1ba81f31bae166c6a641b3807600c42ec818d842204be7908f1d07c61b2c23140eb80ea00c42bb85d901d6060412083cf07d6013c9f187db0e7608441ba837d0a2503ae03a80310aee08440b688e71c320dd44c6804e80eb15dc042818c80d721ac8c8406592fe188a018c065006200cc734403180ea376c0358065009e151414280311d9d01d603580650726013a035d05700ea019404f857719ae01ac7d180eb02b20082075c57719ae027c82b804f2bc2005c332866f20ca155c07586170c6206cc340848300d903ae027936d20ba155c00b936b10aa0bc42e98cd911e501d682b8065013e013c2bb8cd707124bac0358fa302b201b2035c577057219d4a0a802080cb15dc66b8065057207d40359415138a415a035c06500ea0ae41aa806b071a0002035c06500ea07d401d85770bb201ac8328a5f115101967d1812f00ca03aa097c03b0a8a15dc2ec905703ba3b3c36887ad10921f841b08455025d07761aa8577002e09b41cf81dd044a341a136c57706aa0e8a097ce071cd101967d185770a8a122415680651fd215d4097813726724f9483283c1117e2c347ae8021204609b415042ad9d9e176466883cf1c7a381c6ed80311cd103ae80880751f46176409b89831bb501d6808855f007615142ec81f508d2262473483cf1f1501ae2bb812f071a01ac0948e6880d7376c15c83550a8a038c138934900ea03ac035847702c200ba097c5751fd201942448fa3026e4f941e0812f1eba39a4135828915b50a162a2857701c60e14808805126923e8c1fa88bc806301a42bb83c100621764588419d833a) (q (ReplayFast.packedGroup 6 0x5c317418b802e062a0d9c0170d79055e00b8156829b005c0a641af802e23c20d5c01711d9069e00b88c8833b005c4634115802e0452016c0170059063613b8f8683133e5c2f08f988223360405095a7022236d2093c34b1385043e05a82bc80a70a4c02981d881ef1e8406488810bea07542bc40eb986208ea05cc0a119ad02d605c80b5013a0faca1b80eb01ee043c93c88bd0001043e07b80eb0b26163c2c480b9016a005c849872d013a13bc1f583e9005e50dc26585cb01421c34038810f0716049c6de89070b521f7a093c1810912172c0388647005e1c3404e83e9080608cc2bb803107d650dc26580170572235c3df812717e216a41b989d104c6055414d959505823b520aac14526220bb44b38d58824f03cc4dd8704821f100c11985930b1e00c4a1b8017127a018c2418c551c0e080c1a78f6926220bb466988bb17bd03de075858f0b1202e405a80172126027427783eb07d200bca1b872d007a108497e8397071e23e43d789a717e2020427c853111ea10c407b85cb0fbe237207bc0170e5a00c493c87f5014217ac11a8305069e1ba4187812681d702e405a8017212602741f594370e5a464493d86170ada34e42e3803d134e212c72d40b9830a02d605a809d016a03ac396801706160eb487c817b02e60c4c9dc85cb0e6e1aa449a810b044a0adc05c91ca81d702d40758005013903ae05a872d013a018c87c80b7000208945ed950724f502d639680172126201405a80a124f502d600b9093100a02843968017212643e440280b9016a00c48c880eb19ae185c11a85b90b8e18c41349437005e0c1419d950f1a72043c0aa8165007a23dc3d889ad1396072c07b84390c2903de56f814501ee238a0aac0011b021a04178802115be051407b8a7914f62a1439094e481ef00840728b0523c502e639680b924f622f2076c7230312340c3e78871263e28c42068bc881d73414af0912e81a7042c00284fc818f40e41f6406b8ba613ecad5405d87a6146c0764057896a121a02ac5470ec10036006807b2242025a002c055000a0f3c063801700f20704035815100ae05fc1ca83930fda2d6409e871100d657840a881c100ba021417f818d10f603aa035c055000a0f3c0358735046601dc0188cfd01ee0e5425581ab140501ae02a8005079e06740358c1900ee005c03c814d038205fc02e87ed027a24d465895070bde354c29d406b833e01dc00b8079029a034c02a8005079e01740aa806b0e5a069c5ac87f1114600c413f83950357161c1f094951dbd069e02a8005079e06761c99495164d01ae02a8005079e01ac1c98397079101ae02a8005002e2d6413f83951cb501560cf805d00aa0544035815506061e520aac1c102fe042c1ac9125126a1be464585ee80d701540e0815100ba01ac119879503b608ba035c2af268e363c15582352bc2074202ac1c100ba01540aa82af239e363c295806b1b21055602a805900ba005c119879500f209f202ac15521f201520aac1c102fe017411987950216449409e86f9072e49ea02ac005079e07040bf805d00d201540aa810b23b6449409e891d0df2035ca70839723210556b3c802113fa1c84856400580ba005c002807700f205340aa819d033e1e54119831106060abc0d3816f072e25ec25580810845069e02a8aee833f126c407419d838206343ca8731005609620c6c735060609620aac07900ee05fc00b87111916578466b81d1224a089411a4129890e4e32002c129002e01dc03c80d3006200145ac87f1101e008c3d785fc800b01dc00b8079029a05fc1d8805d02c20e4c1cb897b19ae020401680c519b6185c2f78c5d0e6a2ecc11a8225044244940028267062e1e6412b89931ab60d4477a400580ee005c03c814d12f60e5c040802d19b617bc39a8235091205fc0b0800482530b1c0bf83b1002e00f4442809b010a02040a6897b0fe23cfc22a81ba824f099c84640f997f6103452440d3892e034a07bc3cf018d034e0bf8077034d01761b8805d061a098c0b0801702fe01dc03c814d01a603dc1e78cd71cb608d4892871501f20cac6f587ed091208d4034800507ba3544580819f058a0b345dc40f980f201dc0a6822112f601d2002c7f107620e4c4bd8221000a3cfa07bc079038201d40908978800b406400287e3085903ae042832a81a70e5c03a40c784fe447a054c5c9035d01d60bf818680bb005c02c830d046a089402e812100f225da02ec01700b20c345178186806b07b415386fc806300c403a805d20c2381c84b8fd70bde59040698def20c6031c0278e67120e021405480f3019e09ec7ad81e1256e188c01a40cf920e033a069c9070512033e00a9138818f01d4018805d20c2381c73390971fae590430b854b0bb20d5470c85471bbe027c82d8a6f205e05842cc80ed20c606742ab936b1d96413203ac5ed0142017445e80c7072a38f44bf838f0c4601d497190d2818f01747038339117a028442c80c711ce05b406783bf21b615ac112804f017e2f6c22f9437013a078c9f283cf05220d8c3ec87a111023bbc1088f5c819f03ac06780d281d7017445e80c70bd608c4703804f07222232069c05d018e17ac703816d0142239c19c85ed002e034c13d894b0e6e0a8c65283c511d20c5a069c0d30a99031e02e8e0710b20ce42f685eb014203dc4838899048a0f14063804f017e) (ReplayFast.packedGroup 6 0x3b40c28bdb044a37d4ad586cb1afe074a024c2b905ae0b840bf8ba5091208fc18983070112019c0098e5b00621c5402580ab01f20cdc3e78811187e03e40768049186a103422187cd179902ae37784df081a05e2025c219009628f40df829a8097425430c950901da21bc51b885109be012a044c0130042264401880890432137c7a040898dde41e2033c23f00ce0b2c03383070bda17ac009817f018e2e9410481c10112251c055834f10ba05dc38240ab80621024a5d91950656541c08740898412019c183827b046a00c42f685eb0b1e004c2c4817f018e2e940d480af011202ac0838409012a52ec06882a0820f061407983ed10ba03460f08c730b021d22063c06702fe04dc0c34067841205fc0338137071e0e54001823f0026031c08381cd0289031e15c80dd01a22b7a033c1c102fe2e9411f85890b1e17ac2f6823500ce04c44a38c73183e160438082210e924ee2033c17f038231c4172810b116208fc033803100260e4424482090572217426580c71406073465384131431031e1c5839102fe070427a80c680cf08d401885ed0bd6163c009858907160e4424482e504120ae4204809529761c4c09581e109960bec373807103f6019c18b82a30406511a083d08d00260d5a07dc17f1161033e17295e11cb608d40678253112d03be20b8b63120903362698746817f46b48c1874281733acc85390850ce641da054c4d12475017e02f84fa811b067c0844065871a4b8a001c0a1000600ee018942880070e5c0468395009e3264018807d079e0cbc1d481e70472000c768821f11cd000e0188c99072a013c197807d079e0ea411f8331011a079c11c80a906b61f8c3dd803b0ce6000c16785f30522019491784a7064a3b1a054cec9043e3dfa046c397006201f410592fd007a05ba032c031027500d605b88832a8e0f9c93240299cbe0ec200fc01f092e163c0318077071e001428196912a4e090405c8235173e005c0c58250803f125c086858f002608cc0e29141027a00d403b838f2d22549c13f81f2802700a405a8013021a125c14a85e906420ce464540138052172400f80cd002612ac032813f12724714b25964f070a000446c8139033207048da8baf03c5019600984ab00ca08d40598705011a0b5c77f82f5130102360328013095608d43fb81352bc217242f7872705ca0234b23829f28e50236046913880cb004c0668029074622342a3964a802702a406680290e4e019415c8339041203bc44691c52c960e1c05f80131002345c2268aaf05aa0edc01785d308623fc473b9067039a568a077c0cd00ca0ce41c58f44819b03bc03c85c9003e0ce411a80b303d225f2054c5c9003e033403c80a912e2041c077833901f60d0c13940fb8b92024406640ef8b92001404840a9815203362448029111a592c2a38727091200a4446964b074a04fc19c82b90b920e8c104806d019a233c0098201013a428407791fb12be49d2077ccf91895004e45888f3002603bc0ce83bb078503d683b845721090246b1692fc805300a439a872d0dee172400f817f063e0c6c07a825701f60a04136823101220bfa014c5c90bde060c014803f00c605fc0aa40298b9217bc0c1858f0b12007c0bf815500c60e3c22496831d1609141498029016a0c720aac28702e20ce445e82f91bd5031e2c783390b1222f43fb85eb117a031c3808155034634741108c59012a068c44b897318d20a8c39b415582ea01bca8184fa818f22f42f585ed078a07640d98e2906360c5c063809502ee31a4444412b8aee07840aa86470789031e1e282250256031a0ffc6030789074e10c81d310f220cc51a82a714ea07fc390864b0cf6299caa1883b14520c344fc421994ea292439181d310f2205451a82a70c9608642448497288619ec5368a6708861f3210cca7503fe292453a872303a621e44198a35054e192ca21867b0fe20864aa18a288433132c14380ef054a27e20e9ca35054e1f540e992191491074e3d98a35054e29d40e98a290432125c5368a672a864954410824310ee27e4417883a843307fc15641d3946a0a9c53a82df03a61fc40ffc49114cd074e244830d13f20c0451f814714ea06e451f87c70f3e28d450682b31426074c92881ff0de20862159ca0d046629cc2058eff14b90ab619c87f084870c341818a29048628fa153ca75058a2832152c83b14cd0a6e19186af29aa555c415882f14d6296c51988110c9a2e2441e85bb07e600c4538419b96be4af2079d429117a172c19c80f3117e0b844a540f3a85200c445e85cb016a4ee471e8339013a05cc0c2817f054a066c11280f3016602dc5018ba527ae102414d8c1f0bda22e2152c70501de22c200bc017126d04c600b813080b7005c02d42a1802e22aa14ec0171c89019e00b8066836b005c0da414f802e053a06dc01701b5059600b816482df005c0b74293802e2572070c01701c10a2600b8c76801f005c0074285802e29a213fc0171ee509f600b898484eb005c5ac4273802e25da126c017049909b600b890c84b3005c1bd4257802e3402122c0172295090600b88f48477005c6ba4231802e2462117c0170e15083e00b8cd880bf005c02f41fb802e0cb20f9c01718a907b600b8d4883d3005c66341e1802e25b20efc01715cd077600b894e83b7005c4e641d9802e31820eac01712d5074600b87fe8397)))) (q (q (ReplayFast.packedGroup 6 0x16c28188cb05060d5470c808b107239240b4401d800225fc00e862325fa04dc493401d803a00044bf803d016a0ce418f9401019e09f200ec00112fe0ce403392fc8003012c0248593002600c40008577057202d4069801d0912125c02f89ed00d619f426f9443022501ae07c9525202d017e98881451ed20bb456c89670c9225bc623401d81a601ac02480af0b12163c00980b50736030c8c3888d003a1fbc02f83ed053a021c9bc943d1265017e1f4805e803b02bc0698049002602d406c84fb096203cc49e801d03fe4682079c0d3016a012405780d909f612c4079839a81b301ac057839b01a601242c4858f00260fb404381e101b203ce23e83c481b350dc49e40d38002019c024406b800201ac02440af80020124165806701a501ae033809c80970ce40004049800202bc19c80b500265784025804904f60c6c23f9437005e0e8ca95839d0a5214ac24b8575234224240354049800202bc19c80488097000405783390092004c0188145000202bc16b82e106720ae405a8ce30042012c24891be815f00040578123067202d406c80fb01e650045ed8095019d03ee05a92310001036624d80af815e5014000833901f6034e05a831e8187381c00040af816a18fc0ac80018e1e02bc06980af00c605fc0e084fd236a083c05b80012146362411e40af815e50dc6ef80c3000102be05a806318de50dc05780d901fa0604179819903120004b07839c83130274a99818925c2174c75d4199870a428c0004181816a036418d831f0026028414195e108fe00043e4839c81fb0c6c18f89310142335c12540d9815e02741e79437016a1cd4119803119fa00046ef85470312018c297838501f902bea1b806318de02d42ec80af0e6a08cc67e80011bbe062429783851b02338c3138b7b0666190a057d43700c631bc05a80af0026000403180d9014224c4b0740d981b20e72057c031046a172c0179437013a018c63780b5008a377c2a381890f7e1ebc1c895e1025e0e141b284970ba605a405d843112c2069431380af0301062e03a809682fb05540be418987d602720c0d02104223c4a089d30f148d042609d89c681c30ac485140d9892e47ba045c0d9011603dc79f804f014215bc21083b1071e00140c68e8b047e0c3470d40d9811603dc06c803d290e3cfa06cc04f1f063e142f0803d1e7e217c86e83b12976501c48380371e723a9413583aa811703dc045839301c2022c07b804101b20f9c5668087026903660848395031206040ae80d92192044a0c0c041000a4374089c2111ded04261ea83890fe201041ca8e19015a05bc86e85051d7503861c9809f006603840b0820b25f9038608483b1006e0e547d0853f01c2073c7e78263002a2502084c3b1072a3e8429f87f10cca3b8c2ab936d1f3e114412d8f3b12824d5a070c77d0e760e547d093e107123e2206ccea703d63e5a045c0f7072603dc7d183951f7e0e247c7855f0fe203647cc854500ee042404586a51222219c2c3850301c20f946848fad087a119c2498c1d14d6206420a8846821301045bb80e18fe23e8c2828fba81b303dc7d1839502261fc41d283891f1e0fc4070858700b2140c52581810762062c06c8fad08ce176a06cc05902120e2428193ad01b2008c412418b8fe203dc1ca808b0d4a244422b8c2a83030e2402c85031f1e1fc41ca81810d4a244461984671f5a0e9c12791a2830305fc1ca8fbf07123e3c2af921725420f3c0f88fad055e119c10f836f0ee63c02070cfa307123e3c1f883951f7e0e94070818b03023ac20c5c39510ce0e247c787f100b2140c52592a11656119c7d640e1872a219c2ab8fa307123e3c1f88fbf0fe20e9402083b101c200dc0c08eb100b2140c59584671f5a10cc5948127092253220c0c3f10abe1514a2a88fd0fca085442091130afd044e1c980f79b52006e089801b1b46062c07b86c91ea236d444c8ddf1fae018c24381c90b4218fa07bc01b1b4636cc0c0859901ed060608981990036368c6d98db1033606044228063070a36920cdc9071b01066600d8bab1b45062e00d8da307d602dc03141818036368c6d983d501ef151c6d3401b9b66006c42f811280370d540898907022622647eb808500c634b41d88da30a920d140008d770316006c3448db50ae2060487a83a90fb203dc64893ff1b2906066d18db508be116422983b11b5e06043f8418b9aee36c46d18ea31b51061e0aa86a482fb44bc0d78e1682f30ba496541778b7208720bac15502f905c60aa872b0dea06ea0afca51288614b20aac0a113a605d44e981551f9619120aac15502be05dc30b817082cb00bca1b816482ef18cc31688d302e305540af86850c8905560b8815502e218b431988d31abd05c605081710db626f20bac6870c8905c6319862d0c6a427c8c7863303562d7c01e92fd21ba31aa0aac0a12ccd014e0f78052827702540b741078896041a09cc2c3084104d60bf81d48263066c96d412b806208e208bc031047d006e104801a81571484055410f8e0e1e72045c08b1bf104360cc85ae82170ebc13341098a46045a083c54f131d03b613b83d281a309ec13040c783ea2e8a057c051269102ae2988288811307dc772407582fe0932024c04900e9012e0108aed13fe547458c4049847e004c091848902fe2e9417082d700ce0ae418988bd0112012401882ed2622) (q (ReplayFast.packedGroup 6 0x129c1c48041001a0a3c2a38e192942392406f85372a8e4bb440f84c68023004c32b800d0d4a129c0088021051e07d400e8eeb06022e649b34011801a1a9400884bb00250046008800d0d4a07547334011802600343528011005a12ec08d402d801a018425d8e1901e90046009800d0d4a00441c483550042027c00f92e30245004632b86a5094e0a3c0d2802d09760042016c657094e247c0b080330039004601b81a520023ffc01e80111a7e08447f58f0901be021401640358ce619d47758061208a34248424023a5c6059a009c00d007a004c042827521b9004e01e80690116004c2b78355001a528400880230fda007400f81c5173237ac4d6803502ce000a011c56f00d2022c1aa800d003a2e64465401580d2022c009856f07624aa4108826304d63cec00a8ef8802701a40458355001a1fc400980232562035403b85bf024a04642c68256804701a40068013051a01a40068013007e008c2df403b882e1c7c2e086751aa100d600683991196394a019c1d514ca2b0c93e830f18a500a61d883d1005219cc73c4017801a1a94631838f000610140b3400d801a00f40908e41079e04dc1c98397006624b4acf812d0c5610b43f18763007233741c6801f25c6007424d81330b1a059c00b80970d7e03140b083110c7e098c0734033803e089402c8079024225ec13989a6801b00d40198117026e39041e783932a2e05942b7800d0606465201ac03302560e4c09b8e41079e04b400689070446081c311403382b2019400f400d809e3f3c9b8827102d9002e01d8c98801303941c9800903062162004c033070a0e4c07280b707ce051400490311cb237347c8877f2009002601980e5001a155c60980b7008a52840a28941070a0e4c0508355013e0f9c1a480091bb637646e48d990a961664abd855f29921e143bc86650be217e494e863b1ba62294189802f08690026006855718260394019838501420d5404f80b707d62504004800b083a00d2004c355013e0134808900d201e39447c4854b2af6465c9a48ccb0ef6136400488c2809b01440448035a0c2399ca9a8fa080670394026400d86aa0394019805d01ca003402288e721ba087c075400d828a039402e80b707ce40cc1e883eb20ca00dc1aa809f008a3264abd877b0f0642c48619181006a01ec03f800d2a663c845b2817b1fae03ac110889906ba01cc0978430806b01740728fa51da2419405b83e7206616641f5905f079e0ed424f9051070a00d41c89013000e014c831405d830603941aa809f016e0f9c1f5804500ba1b5473290dd010a03ac1108161020e22643b88bdb209604bc08a86d280bb03941aa809f016e0f9c1e783eb008a01740b68e591cd2437404280eb043e088436581611bfe22643b88bdb025e04540d386d316ca398424f81010452158470f83290596320a02ec0e506aa027c05b83e7079e0fac022845d1b5a09dc02e80d1294203b40b0809302f611b49ab80c51eba00b473788cd04f600d2076c0e5072241841bf8ddb070a022480840d188ba02f401b827712ca1e0c8c0800d10461dec86182110d9603b42d585f101a2058486e802f1c9e3c52068c46d1d5613b202ec45d006e09dc4b28783230200343c088630ef6430c13c8181209e34bc2cc83b504221b2c076805d0a2a0ecc2508f1910fe17c42dd838121ba1dc407582211eae3e6c068827b19e1060672c8279205103961c281f3016e0d941c8839307d6059c0c5801d06720c3c397831103c205d413481890302048c30f80e5092e22841e889bf044e06ca0c5c385072605140f98391016e059c1f5818b0126066c59a8158831701140c541f3a5c6007a0f8c1f100d504d605e8c2d132e299a011c023026a00ba0f8ca29132e2e5a0f7c2df0039066e0c084eb033507ae0f58877105e142469394b9140a137c4f38311141907ae98f8d1f15e907a60ed82630042057415f89fd15e629e427087468213100c00f4001800204220f1c0011f2503ae00080ea808f000402341e180023fba074c00101d102f600080bc80fb000403e415d800205720edc00124d107660008b5683ab00045b641ad800206b20e7c0010dfd072e000873c8393000479341bf800232ba0d9c00119f506be0008cea835700045ee41a38002240a0cfc001082106760008c568337000457f4199800230320c4c0011c35060600089ee82d3000411b41678002107a0acc0011aad0516000942882470004984411f80021652089c001153903f60008a3a81f700045b740f980022a9a079c00117cd03660008b9281a700045f240cf80022892061c00113e902d60008a70815f00045da406b80022ec2033c00115a1017e0008ace80b700045c3404b80022f62024c00117d100c60008ba8803f000411c401d800208fa009c2490115001624881ba8003000401e80b500260014398826f0b2617bc66b85c70b8a01dc0b389211a72072c286897d023e09cc1428318800b00c400e80b50002007c2c4858f072e001401e85eb014217b497e90dd0046020c2b78049173208b46b4831c80930bcc49889b5063500c6000801d000a01dc009803d016a4bf486e809d0106020404383cf006225ec66b95e1009208cc39a81c50bde33f44d685c72aa64f6c6c38e1903b6174c69d8edf00d9012697e8081010625ec2b78087007a437403b8069063e0c6c1958b8f05fe) (ReplayFast.packedGroup 6 0x288c4fd84d3285a15dc2bd84a70936061a018c74709c2435a016ca1d019a2e4200ac015143a007419e8027005216ec2c28a1b0082129c4fd857b2c3e287a00ac029004e1d1c2708015105a1d5c9558b8c802b009c014874709ca13840b8801d037257dc244833900c62e3403484a700564a9c489803b002900a601381b9003a033c014818901b249f4955806b0ea60c143b380fb248a138405e4029803a0ce40148063003e17540138161012100a60138489005a00cc0188bc7005100b601380cf003a068c02d927d2b1a01ac0a3830501f500a624d84a6804f00740168029019e044c188830300d603ec357821700b6007c936801f0052033c00e8113062201ac18180fb005a00c4268814b006a1224013882710364a94937403580520074089801f060600b40bf8b991dfd00a600e8035005227a41888a28805300d400e804d06222ba40268051003a0ce41888035005a007c9368b8b005600a419d808d006e129c2bd808e80a3007419c8029006a0134188830316e6007c392802b005a0cec5d6814b0d6601445c581d9099e13a485684ad03fa01a41d2894d02fe2282028c0b30baa024c04a840502de0e0c1c58cdc809b00d4015802d003a0ce455083051526013454d87c1151a17540598a77080a1754048806307163e52026c0351542027435c801d005a0cf41db86f509de0104260868107d900d60158029005a1b242d89321006a48ec265804d15360c749338a94809b00d491d86c9005a007419d801f167a00de059815300de083c7e34035805600a42d8801d13d20c0c50b86af156e287a014c02d003a0ce40de80cf13d200ac1888303145200a450b85b1141e02cc4fd80350a6a221c42b85e3011a129a01aca2909c6286c1078bda805b00740c4802d019e28744f485bb06220c0c5148a170d5e1c6426f8a1e805b06240de802d006a044c54b85bb013a00dc26584ef1ede2a8201bc113037a027400e833d006e0104550831d0b620414932404182aa1bd201bc113094e00dc2058a76806f129c2488a98806b00741888035006e2e5c9748b8c806f00d400e8339062206f40c492a7255617741e381f12a321d443ac857709121fe442d8b53074a53a4574918f1a7a129a01ac01d0622062406c806b006a137c05e40358e36029c84c402d837a062400e802d006a0c4401b80d9006201ac053871b09a2426201bc037172e02a45c84037831216ec020885b006e4b345d640418e4a06f44178b3d0a1d00de05385bb0e4a06f40c487c510b64b34aff85e712c62dcc2d685ab0646052c3599109107a17dc2ae81f102f21dd428e866908d60a5c3274035803a06240de802d06760ce418e8113152e2a6c54987250b76052c359832314ee00d442d883d0bce34f43238577094e33940ba4035814e044c39281bd105e1d640ca851122fa03fc2448140805b0c0c18281131536319c5504005800a129a009c01301ed00ae20b8a1f005a129c0158a2902aa1cac24d817d0346062437a84f50e4a288c0d7803501e2288201ac48b23a620ac408810303a22852015c02b144600b425381a303120edc01a918503521bb201ac1a30056288c0c483b71442122c01a8a170cd61b040d784331a8e30ec41481fd0b621e4c10940358056288c0d1818924da137c0c98a0e805700b4253849d09ae06240788a21091623440d7808d00560ae417182dd02bd00b620b81a30cca287c248802d1446133401b835506ca00d451486ad29e20104510864908360a6423086cd1016178443b8868808306240d18379036a08bca93403583b6062450f81af1076209c40d8035074a042201bc417006e01040ed8a288083010401b8417143e19940bf828a8083010401b8417143e00b451184cd034619941f481db0c7e28a42d889b8808304240c44037882e287c0168a23099a12440cf8189035e20ec0dc882b104e20448a4881b006a0e942018a0f0b7a595c5108649083625d4239836b03220ffc0bb859d043500d60a484cd031246f42548a2108320de4b48402d882e287c0c481a30e3e19941db803507da13c427781af145220ec415882910e22144b2b802d144100d60c481a3076e02c42e884910cca0d541b3836502ae09640ee823b114a06bc2658419145220eca78882b10121182019d26d003d00b632486d729e212342f086768053224c50b40238352347415a4011a3b644940d891ca800f004c0068011122200a40168007006a0034009891100822c841c48033004641fc1f580b90d9608447948ddf1d1600741888134806b004c0068011122200a40168b21000e0e240198041004601540dd40338ce21784361901e804741fc4ed821107d6521c7944007802600340088911005a2c841c480290cea001c030803501ea0f541f580ac800f004c0088675001a244401683890ce640945908029006e069432b8023132a39b406280cb01921dec83980072162182c0198ee7281a240410a829104ba0c9411a403383c6075a011c013002219cc0068911005a2c841c486390046075a016c657005a19cc33a811b20024aa41088639120e3cd2016c657005a07d43388ff725524dc41ef82ea805b195c08d80331fe500460098657001a1a94008802d0976046c7f9907d00674aa410895db120e3ca2016c011002600343528389005a075482c90552016398c01b80c6805b004c32b800d0d4a))) (q (ReplayFast.packedGroup 6 0x98c1e79371038a2bac2998159009d002e0128559040a053a001c00100060e3c0e54001800201a4009801d05be002a000c01d001a005415c803d0022027404c94870606001c5cc801f277258f4667894d061a00044a080048023007c01e82b9001a04ec86e8015001a00642c382110021005615c800f02d20034050801d005a00ac3f6803306762e6470040098012018a008c8b703ea079c749400f8936018c050859100220e3c03e800d002e003c002856f000603740b3400f81420034631802700fa164400a813b007a43742d48f37001d005600a80770525005e05592e301b608d200ac0a1001a0e3c008966119162dac00b4011828a14ba004c01d00560ce4004830f0936008c00280150e4a125c00d800d0dca0044307801b0912007c088803702b200840f481ea80470ce4004830f038a003401188a1005d008e00d811d09ee4bbc0144015801200540114029805a00ca011c0bd06720c3c002849b003600340ae81110c3e048cac14015806e007a004c49700120034244849b033a00540118067017a24940244023801a125c24d8015033a008c0148a75147e299c0a391e301c622840e94029891234d4077818f005200dc92780c08053493c09a4023801212244fc8ad3004606f401b8a8b08162aea00ac009091200542d88029006a066455289f1112606f40608ed9006e2ad201ad2e909be27ac4fb89f306461abc30c86490bbd00a62d881b9174e222c2138a390c3228f200ac0bd09be00a46a3882910a2005405a81c701f900566a388290ece06e493e863723f605ac92281ab009603cc07180d3076e228400a80ae805303e402f8b0b0185008e01489f880170734002400983b6122400d8009005a00ac00f8037001a1f0c18681450046061400583b101ee0284757815d00723cfc75d845b006a16c45998997141900e61118085113204a410640378036534201ac013042a006c7c28eb11f7e150c3a28360805f00cc49c8cb0803700d401b80390306007401583390456006c9dc809d292a333c188830d004600141d88f3f1d76049c22d81be803700d400e8339005600e401b80a1003652ec017943706fe333c00f840301c20e7201cc01d006e00d405091f7005a0cf419d8339003e018c4e78227007a156ca508b99017e298428f8cb6806f051401a8c37003e002400e804500c605bc00c40358036007400f8907005a00ac1138225028a0cf419d8033021e01c406b86e90552091c0b9858d006a0274a9983ec806b12dca504033851e099c002401b8066021c00d805925fa00f400f81c1041e0534112806e803700d400f8225044e00cc00e8087005a2364783814506760cf400d8039005e50dc01b80a12c1e15c4002828f048e0aac3ad84bf00e100de019801d07ce00b44508986806b00d446c80330082007c00e83e907ce00b40a283b11e7e3aec22d8036808305147e74035805a00cc1f383e9079e236401a81f9008205b436a804f08b6128a020c03503f2007c00e802d03c622848514035806a0ae4031801f044e00cc1f4801d07ce021c01688d9212e00e4017803709e60cf425c40398572025403a403782ce22844c040358572018c00e802d004650dc450960e80470ae41868022806700d400f8225003a00cc04e8bdb061a076c61e94a2806b007401980a11e6e00d419c806300b2273a01ac01d1e6e00cc0aa801f044a089c342805707960cec037810d0d2e05549dc809d0a8e00b40158ccf061a0014011812702c606fa019c145003a021c04d8043013a58f4186800b027d008e0058311038600b4015863f01d204c49058005004645bc093803184e209941088e08804718fc3428d55030a001413882650062389466793610046035a018c009030a00c4098920b028618fc2208e2105a64d82018ce8114223932005c02d000a195c0048185005a00ac002826722de21740b9800b2772448c0dd90ef0a620f62005c093012a00ac002802d04ce0ec401881a717b6002c112801e80170014016826700560614004916f10ba0ec401880950126069c5ed803304be03141e7818d007202f40748161001614f49e083628017024c04a88eb0cbe00140168311003e047c059800b039e18f2019c52b0a62148c12a88d503d900c60028c81006100b6703817f18de15bc031402b8056060c015802d06020c1462e402d860200140a28303060a042c0168657006309dc18a402d8cae0ec2015c02b02a2065c0d088e501064bf48c3402b828a018c0158305060252d40e2808100de13e431f800504ce001c0b48b8480570b8c18180630842009400f4029952234d40334027a31e02844914015905620445c4836b08020ffc0518703066900160138161005200ac2be800514520c743a384cb152a134c5d6926724ca2e5c1d284dc800b00a43928027003a0cf4182802d000a285c0a38031143600549278a1e806300741828005142e00a4015802702c22de40db40158082129c2488a1e800b007c016802700521d1c27284e102e2129c35c801d067a132c373860f002a001424486f30af649b456e4005805a009c014874709ca13840b884a7002a00ac0b0801d0672018c0348a57000a056c97e4005a14a0012016c015003a0c1401487250056009c0188a171446051c3599529121e209c1d287bd24a2100c5074015803a00a401580270672005401685bb0062) (q (ReplayFast.packedGroup 3 0xc0348013001a0004003800b007e01dc08c817f024a007c00e800f0032001401082bf02ba0c248ed8af1007627f2007c03f0891002e001800500d2004c0068657003a07145b3813d024e04e40184007801a0004332800f000e01dc0f2801e800f003c00686a5030e009c00181ad003a007c18e81c516ce0292001c56f03de000c0008069001a001c009800b071201dc3d887ed0aae098c00e81cb038a0c3c02389ad0f0e02ec926806d0fe5002e00680690026000c000801100f201dc00e801f0fda1ec413181c5061e26b457581df0392002c0108015255214dc36740159fea19d47ff4011803a000400f800d00f2) (ReplayFast.packedGroup 0 0xa28009028a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35647 : (runProg 6 (evenMask 217) (s35647,get4 s35647 0) p35647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h70 h72 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,Z7767,(R u1 Z3 1)⟩,⟨Z1063,(R (R Z4775 u72 72) u84 84),Z1063,Z1063⟩,⟨(R Z2025 u104 104),(R Z5736 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),Z7062,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3874,(R Z7848 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u94 Z1320 94),(R (R Z5066 u84 84) u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2237,Z6120,Z2237,Z2237⟩,⟨Z3097,(R Z7168 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z524 15),(R Z4212 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1527 94),(R (R Z5251 u84 84) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6540,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7432 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z715 70),Z4484,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u100 Z1800 100),(R Z5552 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2671 u36 36),Z6776,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3493,Z7648,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3745,(R Z7792 u118 118),(R u65 Z27 65)⟩,⟨(R u88 Z1158 88),(R Z4820 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,Z5814,Z2095,Z2095⟩,⟨Z2984,Z7101,Z2984,Z2984⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u86 86),(R Z3992 u72 72),(R (R (R u70 Z299 70) u72 72) u86 86),(R (R (R u70 Z299 70) u72 72) u86 86)⟩,⟨Z1370,Z5114,Z1370,Z1370⟩,⟨Z2303,Z6248,Z2303,Z2303⟩,⟨Z3119,Z7329,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z600 76),Z4322,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5280 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6604 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7473 u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4536,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5571 u106 106),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2739 113),Z6817,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z7670 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R Z7813 u118 118),(R u65 Z65 65)⟩,⟨Z1235,(R Z4850 u72 72),Z1235,Z1235⟩,⟨Z2141,(R Z5838 u106 106),Z2141,Z2141⟩,⟨(R Z3015 u106 106),Z7129,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4030 u72 72),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1399,(R Z5175 u106 106),Z1399,Z1399⟩,⟨Z2342,Z6320,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z7363 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4368,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u88 Z1650 88),(R Z5301 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2543 49),Z6664,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7574,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4642,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1907,(R Z5618 u106 106),Z1907,Z1907⟩,⟨(R u63 Z2823 63),Z6844,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3593,Z7686,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R (R Z7830 u104 104) u118 118),(R u65 Z128 65)⟩,⟨Z1287,(R (R Z4884 u72 72) u106 106),Z1287,Z1287⟩,⟨Z2157,Z5968,Z2157,Z2157⟩,⟨(R u127 Z3063 127),(R Z7152 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,⟨(R u76 Z1436 76),(R (R Z5228 u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u48 Z2361 48),Z6440,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u94 Z3216 94),(R Z7393 u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z671,Z4418,Z671,Z671⟩,⟨(R Z1736 u36 36),(R Z5492 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z6738,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7618,Z3418,Z3418⟩⟩,⟨⟨(R Z966 u84 84),Z4724,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1938,(R Z5690 u106 106),Z1938,Z1938⟩,⟨Z2871,Z6870,Z2871,Z2871⟩,⟨Z3639,(R Z7751 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R Z7776 u104 104),(R u1 Z8 1)⟩,⟨(R Z1071 u86 86),(R (R Z4781 u72 72) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 Z2032 48),(R Z5789 u106 106),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2956 113),Z7069,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R Z7852 u118 118),(R u65 Z232 65)⟩,⟨(R u94 Z1327 94),(R Z5071 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2242,Z6140,Z2242,Z2242⟩,⟨Z3105,Z7295,Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4232 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1533 94),(R Z5256 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6556,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 Z3258 127),Z7450,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4504,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1848 100),Z5557,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2679 100),Z6783,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3500,(R Z7653 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7797 u104 104),(R u65 Z31 65)⟩,⟨(R u88 Z1165 88),(R Z4825 u72 72),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,(R Z5820 u106 106),Z2121,Z2121⟩,⟨Z2990,Z7106,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),(R Z4000 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,(R Z5141 u106 106),Z1381,Z1381⟩,⟨(R Z2317 u47 47),(R Z6268 u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3123,(R Z7336 u104 104),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z604 76),Z4340,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5285 u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6620,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7480,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4552,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z5578,Z1885,Z1885⟩,⟨(R Z2750 u118 118),(R Z6822 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3561,Z7674,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R Z7818 u104 104),Z88⟩,⟨(R Z1260 u17 17),(R Z4858 u72 72),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2145,(R Z5844 u106 106),Z2145,Z2145⟩,⟨(R u63 Z3024 63),Z7133,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4044 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5184,Z1407,Z1407⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨Z3177,(R Z7378 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z4376,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6676,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z7590 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4652 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,Z5626,Z1920,Z1920⟩,⟨(R u127 Z2840 127),(R Z6849 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,Z7736,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7835 u118 118),Z141⟩,⟨Z1292,(R Z4891 u72 72),Z1292,Z1292⟩,⟨Z2193,Z5992,Z2193,Z2193⟩,⟨Z3079,(R (R Z7156 u104 104) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R Z481 u12 12),Z4180,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1469 u30 30),(R Z5234 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2365,Z6456,Z2365,Z2365⟩,⟨(R u63 Z3232 63),(R Z7397 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z4428,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R Z1763 u106 106),Z5515,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2623 113),Z6742,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,Z7622,Z3455,Z3455⟩⟩,⟨⟨(R u18 Z973 18),(R Z4754 u72 72),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u70 Z1959 70),Z5706,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R Z2885 u24 24),Z6874,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3645,Z7755,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R (R Z7780 u104 104) u118 118),(R u65 Z19 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z4806 u72 72) u106 106),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u48 Z2044 48),(R Z5796 u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2966,(R Z7075 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,Z5101,Z1341,Z1341⟩,⟨(R u48 Z2254 48),Z6156,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3110,Z7303,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R Z4246 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1542 94),(R Z5262 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6572,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3262 127),Z7455,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4518,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1858 100),Z5561,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u100 Z2687 100),Z6790,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3512,(R Z7660 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R (R Z7801 u104 104) u118 118),(R u1 Z37 1)⟩,⟨Z1181,(R Z4832 u72 72),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z5825,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2998,(R Z7111 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z344 79),(R Z4008 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,Z5160,Z1389,Z1389⟩,⟨Z2327,Z6284,Z2327,Z2327⟩,⟨(R u63 Z3136 63),(R Z7341 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4348,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1606,(R Z5290 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z6632 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z7484 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4616,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1892,Z5585,Z1892,Z1892⟩,⟨(R u22 Z2768 22),Z6826,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3578,Z7678,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R Z7822 u104 104),(R u1 Z92 1)⟩,⟨Z1267,(R Z4873 u72 72),Z1267,Z1267⟩,⟨Z2149,(R Z5851 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3045 127),(R Z7138 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4124 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1418 u12 12),Z5191,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u48 Z2351 48),Z6404,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3200 u30 30),(R Z7382 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),Z4392,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6692,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3392,Z7601,Z3392,Z3392⟩⟩,⟨⟨Z917,(R Z4672 u106 106),Z917,Z917⟩,⟨Z1925,(R Z5636 u106 106),Z1925,Z1925⟩,⟨(R u127 Z2849 127),Z6862,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,(R Z7741 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3860,(R Z7840 u118 118),(R Z164 u36 36)⟩,⟨(R u18 Z1302 18),(R Z4901 u72 72),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2210 u47 47),Z6008,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3086,Z7160,Z3086,Z3086⟩⟩,⟨⟨(R Z485 u12 12),(R Z4196 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u94 Z1479 94),(R Z5239 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2383,Z6472,Z2383,Z2383⟩,⟨(R u63 Z3238 63),(R Z7421 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4444 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1787 u36 36),Z5530,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6746 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,Z7627,Z3462,Z3462⟩⟩,⟨⟨Z980,(R (R Z4761 u72 72) u106 106),Z980,Z980⟩,⟨Z1978,Z5723,Z1978,Z1978⟩,⟨Z2912,(R Z6879 u118 118),Z2912,Z2912⟩,⟨Z3663,Z7759,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,Z7786,(R u65 Z23 65)⟩,⟨(R Z1151 u24 24),(R Z4815 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,(R Z5801 u106 106),Z2083,Z2083⟩,⟨Z2977,Z7081,Z2977,Z2977⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),(R Z3980 u72 72),(R (R u70 Z295 70) u72 72),(R (R u70 Z295 70) u72 72)⟩,⟨Z1363,(R Z5108 u106 106),Z1363,Z1363⟩,⟨(R u76 Z2278 76),Z6168,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3114,(R Z7325 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z593 76),Z4314,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 Z1549 94),(R Z5267 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2515 49),Z6588,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7468 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4526 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5566 u106 106),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2706 49),(R Z6811 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3538,(R Z7665 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,Z7808,(R u1 Z44 1)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R (R Z4842 u72 72) u106 106),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2137,Z5831,Z2137,Z2137⟩,⟨Z3009,Z7115,Z3009,Z3009⟩⟩,⟨⟨Z371,(R (R Z4022 u72 72) u106 106),Z371,Z371⟩,⟨Z1394,Z5169,Z1394,Z1394⟩,⟨Z2338,Z6300,Z2338,Z2338⟩,⟨(R u127 Z3153 127),Z7357,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4360,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5295 u84 84) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2539 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,Z7568,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4626,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1900,Z5600,Z1900,Z1900⟩,⟨Z2806,Z6840,Z2806,Z2806⟩,⟨Z3585,Z7682,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R Z7826 u104 104),(R u65 Z117 65)⟩,⟨Z1282,(R Z4880 u72 72),Z1282,Z1282⟩,⟨Z2153,Z5890,Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R Z7145 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1426 76),(R Z5222 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2355,(R Z6424 u104 104),Z2355,Z2355⟩,⟨Z3209,Z7389,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),Z4410,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1730,(R Z5457 u106 106),Z1730,Z1730⟩,⟨(R (R Z2593 u82 82) u118 118),Z6708,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3397,(R Z7613 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R Z941 u17 17),Z4692,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1930,Z5677,Z1930,Z1930⟩,⟨Z2859,(R Z6866 u104 104),Z2859,Z2859⟩,⟨Z3632,Z7747,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3864,(R Z7844 u118 118),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1311 u30 30),(R Z5060 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2218,(R Z6024 u118 118),Z2218,Z2218⟩,⟨Z3093,Z7164,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z497 76),(R Z4204 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u94 Z1483 94),(R Z5245 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6484,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R Z7427 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4468,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u100 Z1796 100),Z5536,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2656,Z6769,Z2656,Z2656⟩,⟨Z3467,Z7644,Z3467,Z3467⟩⟩,⟨⟨Z990,(R Z4767 u72 72),Z990,Z990⟩,⟨(R Z1999 u47 47),Z5730,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u49 Z2932 49),(R Z6883 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3680,Z7763,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R Z7768 u118 118),(R u1 Z4 1)⟩,⟨Z1064,(R (R Z4776 u72 72) u84 84),Z1064,Z1064⟩,⟨(R Z2027 u104 104),(R Z5737 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),Z7063,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3875,(R Z7849 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u94 Z1321 94),(R Z5067 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2238,Z6124,Z2238,Z2238⟩,⟨Z3099,Z7169,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z525 15),(R Z4222 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 Z1529 94),(R Z5252 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6544 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z7433,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4488 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1817,Z5553,Z1817,Z1817⟩,⟨(R Z2672 u36 36),(R Z6777 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3495,Z7649,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3747,Z7793,(R u65 Z28 65)⟩,⟨(R u88 Z1159 88),(R Z4821 u72 72),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,Z5816,Z2096,Z2096⟩,⟨Z2986,Z7102,Z2986,Z2986⟩⟩,⟨⟨Z300,(R Z3994 u72 72),Z300,Z300⟩,⟨Z1371,(R Z5120 u106 106),Z1371,Z1371⟩,⟨Z2304,Z6256,Z2304,Z2304⟩,⟨Z3120,Z7331,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z601 76),Z4328,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5282 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z7475,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4544,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5572,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2743 113),Z6819,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3555,(R (R Z7671 u104 104) u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3794,Z7814,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1236,(R Z4851 u72 72),Z1236,Z1236⟩,⟨Z2142,(R Z5840 u106 106),Z2142,Z2142⟩,⟨(R Z3016 u106 106),(R Z7130 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R Z4032 u72 72),(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1401,(R Z5176 u106 106),Z1401,Z1401⟩,⟨Z2343,(R Z6324 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7366,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z617 76),Z4370,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1659,(R Z5302 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R Z6668 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7575,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z787 79),Z4644,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,Z5622,Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6845,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3594,(R Z7687 u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R Z7831 u104 104),(R u65 Z129 65)⟩,⟨Z1288,(R (R Z4886 u72 72) u106 106),Z1288,Z1288⟩,⟨Z2159,Z5972,Z2159,Z2159⟩,⟨Z3068,(R Z7153 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z459,(R Z4164 u106 106),Z459,Z459⟩,⟨(R u76 Z1439 76),(R Z5229 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2362 48),(R Z6444 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u94 Z3219 94),Z7394,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z4419,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨Z1737,(R Z5493 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2610 49),Z6739,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z7619,Z3420,Z3420⟩⟩,⟨⟨(R Z967 u84 84),Z4728,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1941,(R Z5692 u106 106),Z1941,Z1941⟩,⟨(R Z2882 u24 24),Z6871,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3641,(R (R Z7752 u104 104) u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R Z7777 u104 104),(R u1 Z9 1)⟩,⟨(R Z1072 u86 86),(R (R Z4782 u72 72) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 Z2038 48),Z5790,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2958 113),Z7070,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R Z5072 u84 84),Z1330,Z1330⟩,⟨(R u48 Z2243 48),(R Z6144 u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3106,Z7297,Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4236 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1536 94),(R Z5259 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6560,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3259 127),(R Z7451 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4508,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1852 100),Z5558,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2681 100),(R Z6786 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3505,Z7655,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7798 u104 104),(R u65 Z32 65)⟩,⟨Z1167,(R Z4827 u72 72),Z1167,Z1167⟩,⟨Z2122,(R Z5821 u106 106),Z2122,Z2122⟩,⟨Z2991,Z7108,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z340 79),(R Z4002 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,Z5143,Z1382,Z1382⟩,⟨(R Z2318 u47 47),Z6272,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3124,Z7338,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z605 76),(R Z4342 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5286 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6624 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z7481 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4594 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,Z5579,Z1886,Z1886⟩,⟨(R u22 Z2757 22),Z6823,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3563,Z7675,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R Z7819 u104 104),(R u1 Z89 1)⟩,⟨Z1262,(R Z4868 u72 72),Z1262,Z1262⟩,⟨Z2146,(R Z5845 u106 106),Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z7134,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4046 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,Z5185,Z1409,Z1409⟩,⟨Z2348,Z6340,Z2348,Z2348⟩,⟨Z3194,(R Z7379 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4380,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5310 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6680,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3352,Z7592,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4656 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,Z5630,Z1922,Z1922⟩,⟨(R u127 Z2841 127),Z6855,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3614,Z7737,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z147,Z3855,Z7836,Z147⟩,⟨(R u18 Z1296 18),(R Z4892 u72 72),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2197,Z5996,Z2197,Z2197⟩,⟨Z3080,(R Z7157 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R Z482 u12 12),Z4184,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1470 u30 30),(R Z5235 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2367,Z6460,Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z7411,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z4436,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z6743,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z7623,Z3456,Z3456⟩⟩,⟨⟨(R u18 Z974 18),(R Z4756 u72 72),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u70 Z1968 70),Z5717,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u88 Z2892 88),Z6875,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3649,Z7756,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7781 u104 104),(R u65 Z20 65)⟩,⟨(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),(R Z4812 u72 72),(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30)⟩,⟨(R u48 Z2045 48),(R Z5797 u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2968,Z7077,Z2968,Z2968⟩⟩,⟨⟨(R u70 Z282 70),Z3884,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1343,Z5103,Z1343,Z1343⟩,⟨(R (R Z2266 u12 12) u36 36),Z6160,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3111,Z7304,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z555 79),(R Z4248 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1545 94),(R Z5263 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2509 49),(R Z6576 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),Z7457,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4520,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1859 100),Z5563,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2690 100),Z6792,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3528,Z7662,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3764,(R Z7802 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1217 88),(R Z4836 u72 72),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2133 u106 106),Z5826,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3002,Z7112,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),(R Z4016 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,Z5164,Z1390,Z1390⟩,⟨Z2328,(R Z6286 u118 118),Z2328,Z2328⟩,⟨(R u63 Z3140 63),Z7342,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4350,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1629 u30 30),(R Z5291 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2535 113),(R Z6636 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),Z7485,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4620,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1894,Z5586,Z1894,Z1894⟩,⟨(R u22 Z2769 22),(R Z6827 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3579,Z7679,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R Z7823 u104 104),(R u1 Z104 1)⟩,⟨Z1273,(R Z4874 u72 72),Z1273,Z1273⟩,⟨Z2150,(R Z5852 u106 106),Z2150,Z2150⟩,⟨(R u127 Z3049 127),Z7139,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1420 u12 12),Z5192,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u48 Z2352 48),Z6412,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3201 u30 30),Z7383,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4396 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5429,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6696 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3393,Z7604,Z3393,Z3393⟩⟩,⟨⟨Z922,Z4676,Z922,Z922⟩,⟨Z1926,Z5655,Z1926,Z1926⟩,⟨(R u127 Z2850 127),(R Z6863 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,Z7742,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3861,Z7841,(R (R Z165 u12 12) u36 36)⟩,⟨(R u18 Z1303 18),(R Z4902 u72 72),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2212 u47 47),Z6012,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3087,(R Z7161 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z486 76),(R Z4198 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1480 94),(R (R Z5240 u84 84) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2384,Z6474,Z2384,Z2384⟩,⟨(R u63 Z3241 63),Z7422,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z4448,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R Z1788 u36 36),Z5531,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),Z6747,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,Z7629,Z3463,Z3463⟩⟩,⟨⟨(R u18 Z984 18),(R Z4762 u72 72),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1983,(R Z5725 u106 106),Z1983,Z1983⟩,⟨(R u49 Z2920 49),Z6880,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3665,Z7760,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7787,(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R Z4817 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,Z5804,Z2084,Z2084⟩,⟨Z2978,Z7095,Z2978,Z2978⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R Z3982 u72 72) u84 84),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1364,Z5110,Z1364,Z1364⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6234,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3115,Z7326,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z594 76),Z4316,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5277 u84 84),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2518 49),Z6592,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7469 u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4528 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5567 u106 106),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2707 49),Z6812,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,(R Z7667 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3771,(R Z7810 u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z4846 u72 72),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2138,Z5835,Z2138,Z2138⟩,⟨(R Z3012 u106 106),(R Z7116 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z4024 u72 72) u106 106),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1395,Z5171,Z1395,Z1395⟩,⟨Z2339,Z6304,Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z7359,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4362,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5296 u84 84) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2540 113),(R Z6652 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z7571 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z766 15),Z4628,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1901,Z5606,Z1901,Z1901⟩,⟨(R u63 Z2814 63),(R Z6841 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3587,(R Z7683 u118 118),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R Z7827 u104 104),(R u65 Z118 65)⟩,⟨Z1283,(R Z4881 u72 72),Z1283,Z1283⟩,⟨Z2154,Z5918,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z7146,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4144,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R Z5224 u84 84),Z1427,Z1427⟩,⟨Z2358,Z6428,Z2358,Z2358⟩,⟨(R u94 Z3210 94),(R Z7390 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4412,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1733 u36 36),(R Z5474 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2594,(R Z6712 u118 118),Z2594,Z2594⟩,⟨Z3399,(R Z7615 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z961,Z4700,Z961,Z961⟩,⟨Z1932,(R Z5680 u106 106),Z1932,Z1932⟩,⟨Z2860,(R (R Z6867 u104 104) u118 118),Z2860,Z2860⟩,⟨Z3633,(R Z7748 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z194,Z3866,Z7845,Z194⟩,⟨(R u94 Z1315 94),(R Z5061 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2219,Z6028,Z2219,Z2219⟩,⟨Z3094,(R Z7165 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z499 76),(R Z4206 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1490,(R Z5246 u84 84),Z1490,Z1490⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6488 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),Z7429,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z4470,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u100 Z1797 100),Z5537,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2665,(R Z6772 u104 104),Z2665,Z2665⟩,⟨Z3488,(R Z7645 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z4770 u72 72) u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2001 u47 47),Z5731,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2940 113),Z7056,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3683,(R Z7764 u118 118),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R Z7769 u104 104),(R u1 Z5 1)⟩,⟨Z1065,(R (R (R Z4777 u72 72) u84 84) u106 106),Z1065,Z1065⟩,⟨(R Z2028 u104 104),Z5746,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),Z7065,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3876,Z7850,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1324,(R Z5068 u84 84),Z1324,Z1324⟩,⟨Z2240,Z6132,Z2240,Z2240⟩,⟨Z3100,Z7171,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z531 15),(R Z4224 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1530 94),(R Z5253 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u48 Z2465 48),Z6548,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u127 Z3255 127),(R Z7446 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z4492,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u100 Z1846 100),Z5554,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2673 u36 36),Z6778,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3496,(R Z7650 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7795,(R u65 Z29 65)⟩,⟨(R u88 Z1161 88),(R Z4823 u72 72),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2107,(R Z5817 u106 106),Z2107,Z2107⟩,⟨Z2988,Z7103,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z308 15),(R Z3996 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,(R Z5131 u106 106),Z1375,Z1375⟩,⟨Z2312,Z6260,Z2312,Z2312⟩,⟨Z3121,Z7333,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z602 76),Z4334,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5283 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6612,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7478,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4548,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z5574,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6820,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R Z7672 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3795,Z7816,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1257 u17 17),(R (R Z4852 u72 72) u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2143,(R Z5841 u106 106),Z2143,Z2143⟩,⟨(R Z3017 u106 106),Z7131,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z406,(R Z4040 u72 72),Z406,Z406⟩,⟨Z1403,(R Z5177 u106 106),Z1403,Z1403⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z7368 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4372,Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6670,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3328,(R Z7576 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4646,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1918,Z5623,Z1918,Z1918⟩,⟨(R u127 Z2834 127),(R Z6846 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3595,(R Z7734 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R (R Z7832 u104 104) u118 118),(R u65 Z130 65)⟩,⟨(R u18 Z1290 18),(R (R Z4887 u72 72) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨Z3071,(R Z7154 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨(R Z1442 u84 84),(R Z5232 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u48 Z2363 48),Z6446,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u94 Z3222 94),(R Z7395 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z693 u6 6),Z4420,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u100 Z1750 100),Z5510,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2621 113),Z6740,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,Z7620,Z3451,Z3451⟩⟩,⟨⟨Z969,Z4732,Z969,Z969⟩,⟨Z1955,Z5695,Z1955,Z1955⟩,⟨(R Z2883 u24 24),(R Z6872 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3642,(R Z7753 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7778 u104 104),(R u1 Z12 1)⟩,⟨(R Z1074 u86 86),(R (R Z4783 u72 72) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 Z2039 48),Z5793,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2961,Z7072,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1333 94),Z5088,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2245,Z6148,Z2245,Z2245⟩,⟨Z3108,(R Z7300 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4242 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1538 94),(R Z5260 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6564 u118 118),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3260 127),Z7452,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4510,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1853 100),(R Z5559 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2684,Z6788,Z2684,Z2684⟩,⟨Z3506,Z7656,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R Z7799 u104 104),(R u65 Z34 65)⟩,⟨Z1171,(R Z4829 u72 72),Z1171,Z1171⟩,⟨Z2125,(R Z5822 u106 106),Z2125,Z2125⟩,⟨Z2992,Z7109,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),(R Z4004 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1387,Z5146,Z1387,Z1387⟩,⟨(R Z2319 u47 47),Z6276,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3127 63),Z7339,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4344 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5287 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6628,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z7482,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4596 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1887,Z5580,Z1887,Z1887⟩,⟨(R u22 Z2766 22),Z6824,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3572,(R Z7676 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R Z7820 u104 104),(R u1 Z90 1)⟩,⟨Z1264,(R (R Z4869 u72 72) u106 106),Z1264,Z1264⟩,⟨Z2147,(R Z5846 u106 106),Z2147,Z2147⟩,⟨(R u63 Z3037 63),(R Z7135 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4048 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z5186,Z1412,Z1412⟩,⟨(R u48 Z2349 48),(R Z6344 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3198,(R Z7380 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4388,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6684 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z7596,Z3357,Z3357⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z4664 u106 106),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1923,Z5631,Z1923,Z1923⟩,⟨(R u127 Z2846 127),(R Z6856 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,(R Z7739 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3858,Z7837,(R Z162 u12 12)⟩,⟨(R u18 Z1297 18),(R Z4893 u72 72),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2203,Z6000,Z2203,Z2203⟩,⟨Z3084,Z7158,Z3084,Z3084⟩⟩,⟨⟨(R Z483 u12 12),Z4188,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1471 u30 30),(R Z5236 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2373,Z6464,Z2373,Z2373⟩,⟨(R u63 Z3234 63),Z7413,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z4438,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨Z1782,Z5521,Z1782,Z1782⟩,⟨(R u113 Z2632 113),Z6744,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,Z7624,Z3458,Z3458⟩⟩,⟨⟨Z978,(R Z4757 u72 72),Z978,Z978⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5718 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u88 Z2903 88),Z6877,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3651,(R Z7757 u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7782,(R u65 Z21 65)⟩,⟨Z1129,(R Z4813 u72 72),Z1129,Z1129⟩,⟨Z2046,(R Z5799 u106 106),Z2046,Z2046⟩,⟨Z2971,Z7078,Z2971,Z2971⟩⟩,⟨⟨(R u70 Z291 70),Z3885,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1350,Z5106,Z1350,Z1350⟩,⟨(R u100 Z2276 100),(R Z6164 u118 118),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3112,Z7306,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),(R Z4250 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5265 u84 84),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2511 49),Z6580,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R Z7461 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4522,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u100 Z1860 100),Z5564,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2695 u84 84),Z6806,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3531,Z7663,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,Z7804,(R u1 Z39 1)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R Z4837 u72 72),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨(R Z2134 u106 106),Z5827,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3004,Z7113,Z3004,Z3004⟩⟩,⟨⟨(R Z349 u72 72),(R Z4018 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1392,(R Z5165 u106 106),Z1392,Z1392⟩,⟨Z2329,(R Z6288 u118 118),Z2329,Z2329⟩,⟨(R u127 Z3151 127),(R Z7355 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4352,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5292 u84 84) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2537 113),(R Z6640 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),Z7487,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4622 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1896,Z5595,Z1896,Z1896⟩,⟨(R u22 Z2773 22),Z6828,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3581,(R Z7680 u118 118),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R Z7824 u104 104),(R u65 Z115 65)⟩,⟨Z1277,(R (R Z4876 u72 72) u106 106),Z1277,Z1277⟩,⟨Z2151,Z5854,Z2151,Z2151⟩,⟨(R u127 Z3050 127),Z7141,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1421,(R (R Z5215 u84 84) u106 106),Z1421,Z1421⟩,⟨Z2353,Z6416,Z2353,Z2353⟩,⟨(R Z3202 u30 30),Z7387,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),Z4400,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z5436 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2570 113),Z6700,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3394,Z7611,Z3394,Z3394⟩⟩,⟨⟨Z926,Z4684,Z926,Z926⟩,⟨Z1927,(R Z5656 u106 106),Z1927,Z1927⟩,⟨(R u127 Z2852 127),(R Z6864 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,Z7743,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3862,(R Z7842 u118 118),(R (R Z167 u12 12) u36 36)⟩,⟨Z1304,(R Z4903 u72 72),Z1304,Z1304⟩,⟨(R Z2214 u47 47),Z6016,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3091,Z7162,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z488 76),(R Z4200 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u94 Z1481 94),(R Z5241 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2394,Z6476,Z2394,Z2394⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7424,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u70 Z706 70),Z4452,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1789 u36 36),Z5533,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),Z6764,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,Z7631,Z3464,Z3464⟩⟩,⟨⟨(R u18 Z985 18),(R Z4765 u72 72),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1989,Z5726,Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R Z6881 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3668,(R Z7761 u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7789 u118 118),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R Z4818 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,Z5805,Z2086,Z2086⟩,⟨Z2979,Z7097,Z2979,Z2979⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u86 86),(R (R Z3984 u72 72) u84 84),(R (R (R u70 Z297 70) u72 72) u86 86),(R (R (R u70 Z297 70) u72 72) u86 86)⟩,⟨Z1366,Z5112,Z1366,Z1366⟩,⟨Z2295,Z6236,Z2295,Z2295⟩,⟨Z3117,Z7327,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z595 76),Z4318,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5278 u84 84) u106 106),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6596 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3268 63),(R Z7470 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4532,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5569 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2719 49),Z6813,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R Z7668 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3773,Z7811,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R Z4847 u72 72),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2139,Z5836,Z2139,Z2139⟩,⟨Z3013,Z7117,Z3013,Z3013⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R Z4026 u72 72),(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1396,(R Z5172 u106 106),Z1396,Z1396⟩,⟨Z2340,Z6312,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R Z7360 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4364,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5297 u84 84) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2541,Z6656,Z2541,Z2541⟩,⟨Z3324,Z7572,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4632,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1905,Z5607,Z1905,Z1905⟩,⟨(R u63 Z2815 63),Z6842,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,Z7684,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R (R Z7828 u104 104) u118 118),(R u65 Z126 65)⟩,⟨Z1285,(R Z4882 u72 72),Z1285,Z1285⟩,⟨Z2155,Z5942,Z2155,Z2155⟩,⟨(R u127 Z3061 127),(R Z7150 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1430 76),(R Z5226 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2359 48),Z6432,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u94 Z3213 94),Z7391,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4414,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1734 u36 36),(R Z5481 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2596 49),Z6735,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,(R (R Z7616 u104 104) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z964 u84 84),Z4704,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1935,Z5684,Z1935,Z1935⟩,⟨Z2862,(R Z6868 u104 104),Z2862,Z2862⟩,⟨Z3635,(R Z7749 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3868,(R Z7846 u118 118),(R u1 Z212 1)⟩,⟨Z1317,(R Z5062 u84 84),Z1317,Z1317⟩,⟨Z2229,Z6108,Z2229,Z2229⟩,⟨Z3095,Z7166,Z3095,Z3095⟩⟩,⟨⟨(R Z510 u106 106),(R Z4208 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1491,(R Z5247 u84 84),Z1491,Z1491⟩,⟨(R (R Z2400 u106 106) u112 112),Z6492,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),Z7430,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4472,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u100 Z1798 100),Z5540,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2668 u36 36),Z6774,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3489,Z7646,Z3489,Z3489⟩⟩,⟨⟨Z1023,(R (R Z4771 u72 72) u84 84),Z1023,Z1023⟩,⟨(R Z2002 u47 47),(R Z5733 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2943 113),Z7058,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3684,Z7765,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,Z7772,(R u1 Z7 1)⟩,⟨(R Z1070 u86 86),(R (R Z4779 u72 72) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,Z5752,Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z7067,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3877,(R Z7851 u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u94 Z1326 94),(R Z5070 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨Z3101,(R Z7172 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4228 u84 84) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1532 94),(R Z5255 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u48 Z2467 48),Z6552,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3257 127),Z7449,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4496,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1847 100),Z5556,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2678,Z6781,Z2678,Z2678⟩,⟨Z3498,Z7651,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7796 u118 118),(R u65 Z30 65)⟩,⟨(R u88 Z1162 88),(R Z4824 u72 72),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2108,(R Z5818 u106 106),Z2108,Z2108⟩,⟨Z2989,(R Z7105 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z309 15),(R Z3998 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,Z5135,Z1376,Z1376⟩,⟨(R Z2316 u47 47),Z6264,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3122,Z7335,Z3122,Z3122⟩⟩,⟨⟨(R u76 Z603 76),Z4338,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5284 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6616,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z7479,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4550,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,Z5575,Z1873,Z1873⟩,⟨(R u113 Z2745 113),Z6821,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,Z7673,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,(R Z7817 u118 118),(R u65 Z70 65)⟩,⟨(R Z1259 u17 17),(R Z4857 u72 72),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2144,(R Z5842 u106 106),Z2144,Z2144⟩,⟨Z3018,Z7132,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z411 1),(R Z4042 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1405,Z5181,Z1405,Z1405⟩,⟨Z2345,Z6332,Z2345,Z2345⟩,⟨Z3175,(R Z7377 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4374,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5305 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6672,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3335,Z7577,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4648,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R Z5625 u106 106),Z1919,Z1919⟩,⟨(R u127 Z2837 127),Z6847,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3596,Z7735,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z139,Z3849,Z7833,Z139⟩,⟨Z1291,(R (R Z4888 u72 72) u106 106),Z1291,Z1291⟩,⟨Z2191,Z5984,Z2191,Z2191⟩,⟨Z3075,(R Z7155 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R Z480 u12 12),Z4172,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1447,(R Z5233 u84 84),Z1447,Z1447⟩,⟨(R u48 Z2364 48),Z6448,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3224 u118 118),Z7396,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z694 u30 30),Z4424,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1751 100),(R Z5514 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2622 113),(R Z6741 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z7621 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u18 Z972 18),(R (R Z4751 u72 72) u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u70 Z1957 70),Z5699,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R Z2884 u24 24),Z6873,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3644,Z7754,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3718,(R Z7779 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨Z1075,(R Z4799 u72 72),Z1075,Z1075⟩,⟨Z2040,Z5794,Z2040,Z2040⟩,⟨Z2965,Z7074,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1338 u82 82),(R Z5095 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u48 Z2248 48),Z6152,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,Z7302,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z550 79),(R Z4244 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1539 94),(R (R Z5261 u84 84) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6568,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3261 127),(R Z7454 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4512,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1854 100),Z5560,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2685 100),Z6789,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3510,(R Z7658 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7800 u104 104),Z35⟩,⟨Z1174,(R (R Z4831 u72 72) u106 106),Z1174,Z1174⟩,⟨(R Z2130 u106 106),Z5823,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2995,Z7110,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z343 79),(R Z4006 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,(R Z5158 u106 106),Z1388,Z1388⟩,⟨Z2326,Z6280,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z7340,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z607 76),Z4346,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5289 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6629 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),Z7483,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4604,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1891,Z5584,Z1891,Z1891⟩,⟨Z2767,Z6825,Z2767,Z2767⟩,⟨Z3575,Z7677,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R (R Z7821 u104 104) u118 118),(R u1 Z91 1)⟩,⟨Z1265,(R Z4870 u72 72),Z1265,Z1265⟩,⟨Z2148,(R Z5850 u106 106),Z2148,Z2148⟩,⟨Z3042,Z7136,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z434 65),(R Z4122 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1417 u12 12),Z5190,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u48 Z2350 48),Z6348,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3199 u30 30),(R (R Z7381 u104 104) u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),Z4390,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5312 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6688,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3359,(R Z7598 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z4668 u106 106),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1924,(R Z5635 u106 106),Z1924,Z1924⟩,⟨(R u127 Z2847 127),(R Z6861 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,Z7740,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3859,Z7839,(R (R Z163 u12 12) u36 36)⟩,⟨Z1298,(R Z4897 u72 72),Z1298,Z1298⟩,⟨Z2204,(R Z6004 u104 104),Z2204,Z2204⟩,⟨Z3085,Z7159,Z3085,Z3085⟩⟩,⟨⟨Z484,(R Z4194 u84 84),Z484,Z484⟩,⟨(R u94 Z1478 94),(R Z5238 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2382,(R Z6468 u104 104),Z2382,Z2382⟩,⟨(R u63 Z3237 63),(R Z7416 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4440,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1786 u36 36),Z5529,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),Z6745,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7626,Z3460,Z3460⟩⟩,⟨⟨Z979,(R Z4760 u72 72),Z979,Z979⟩,⟨Z1977,Z5719,Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u118 118),Z6878,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3661,Z7758,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,Z7783,(R u65 Z22 65)⟩,⟨(R Z1150 u24 24),(R Z4814 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 Z2050 48),(R Z5800 u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2976,(R Z7080 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u86 86),Z3886,(R (R (R u70 Z294 70) u72 72) u86 86),(R (R (R u70 Z294 70) u72 72) u86 86)⟩,⟨Z1357,Z5107,Z1357,Z1357⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6166,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3113,Z7320,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z557 79),(R Z4252 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5266 u84 84),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2514 49),Z6584,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7467,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4524,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1864 100),Z5565,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2700,Z6808,Z2700,Z2700⟩,⟨Z3536,Z7664,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3767,Z7807,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4838 u72 72),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2135,Z5829,Z2135,Z2135⟩,⟨Z3006,Z7114,Z3006,Z3006⟩⟩,⟨⟨Z360,(R Z4020 u72 72),Z360,Z360⟩,⟨Z1393,Z5167,Z1393,Z1393⟩,⟨Z2331,Z6292,Z2331,Z2331⟩,⟨(R u127 Z3152 127),Z7356,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4358,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1631 u24 24),(R (R Z5293 u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),(R Z6644 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R Z7488 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),(R Z4624 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1899,Z5599,Z1899,Z1899⟩,⟨Z2774,Z6839,Z2774,Z2774⟩,⟨Z3582,Z7681,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R (R Z7825 u104 104) u118 118),(R u65 Z116 65)⟩,⟨Z1280,(R Z4877 u72 72),Z1280,Z1280⟩,⟨Z2152,Z5872,Z2152,Z2152⟩,⟨(R u127 Z3051 127),Z7144,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1423 76),(R Z5220 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2354,Z6420,Z2354,Z2354⟩,⟨(R Z3203 u30 30),Z7388,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),Z4404,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1729,(R Z5447 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2575 113),(R Z6704 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z7612 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R Z940 u17 17),Z4688,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1929,Z5661,Z1929,Z1929⟩,⟨Z2855,(R Z6865 u104 104),Z2855,Z2855⟩,⟨Z3620,Z7744,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3863,Z7843,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u18 Z1308 18),(R Z5059 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2217,Z6020,Z2217,Z2217⟩,⟨Z3092,Z7163,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z496 76),(R Z4202 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 Z1482 94),(R Z5242 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6480,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),Z7426,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4460,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1791,(R Z5535 u106 106),Z1791,Z1791⟩,⟨Z2647,Z6767,Z2647,Z2647⟩,⟨Z3465,(R Z7632 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u18 Z986 18),(R Z4766 u72 72),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨(R u49 Z2927 49),Z6882,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3670,Z7762,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,Z7790,(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),(R (R Z4819 u72 72) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2089,Z5810,Z2089,Z2089⟩,⟨Z2981,(R Z7100 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z3990 u72 72),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1369,Z5113,Z1369,Z1369⟩,⟨Z2300,Z6244,Z2300,Z2300⟩,⟨Z3118,Z7328,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z599 76),Z4320,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5279 u84 84),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2525 113),Z6600,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z7471 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4534,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1868 100),(R Z5570 u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2738 113),Z6814,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R Z7669 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,Z7812,(R u65 Z63 65)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R Z4848 u72 72),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨Z2140,Z5837,Z2140,Z2140⟩,⟨(R Z3014 u106 106),Z7128,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4028 u72 72),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1398,(R Z5173 u106 106),Z1398,Z1398⟩,⟨Z2341,Z6316,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z7361,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z615 76),Z4366,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u88 Z1649 88),(R Z5300 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2542 49),Z6660,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7573,Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4640,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1906,Z5617,Z1906,Z1906⟩,⟨(R u63 Z2820 63),Z6843,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3591,(R Z7685 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R Z7829 u104 104),(R u65 Z127 65)⟩,⟨Z1286,(R (R Z4883 u72 72) u106 106),Z1286,Z1286⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z7151,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1432 76),(R Z5227 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u48 Z2360 48),Z6436,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3215,Z7392,Z3215,Z3215⟩⟩,⟨⟨Z669,Z4416,Z669,Z669⟩,⟨(R Z1735 u36 36),(R Z5488 u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2597 49),Z6736,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R Z7617 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z965 u84 84),Z4708,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1936,(R Z5688 u106 106),Z1936,Z1936⟩,⟨Z2865,Z6869,Z2865,Z2865⟩,⟨Z3637,(R Z7750 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3873,Z7847,(R u1 Z213 1)⟩,⟨Z1318,(R Z5064 u84 84),Z1318,Z1318⟩,⟨Z2236,Z6112,Z2236,Z2236⟩,⟨Z3096,Z7167,Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4210 u84 84),Z512,Z512⟩,⟨Z1499,(R Z5249 u84 84),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6536,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z7431,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z4480,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u100 Z1799 100),Z5551,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2670 u36 36),Z6775,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3491,Z7647,Z3491,Z3491⟩⟩,⟨⟨(R u22 Z1025 22),(R (R Z4773 u72 72) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2024 u104 104),(R Z5735 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7061 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3686,(R Z7766 u118 118),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35647 ok35647)
