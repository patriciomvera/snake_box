import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s34919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 1098986069003108412) (lf 90117)) (node (lf 1237135) (lf 7084333436405832597532) (lf 1237135) (lf 1237135)) (node (lf 180326886850568) (lf 105015306682418) (lf 180326886850568) (lf 180326886850568)) (node (lf 139104933028069) (lf 801722100888240148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 756683911430455428) (lf 963877533110681628) (lf 990900776921169990) (lf 756683911430455428)) (node (lf 10994736874783047434250) (lf 9298140890235679752232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564352149) (lf 14966980712) (lf 14564352149) (lf 14564352149)) (node (lf 68727329366077) (lf 891803990382477350) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035172900632860393480) (lf 702640708586242064) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424767508503) (lf 9298140903429819285568) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832853149) (lf 909801896485978120) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 108856349261872) (lf 3293461) (lf 3293461))) (node (node (lf 10330428900450345598996) (lf 864776894657298456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 105014500917286) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742763) (lf 6789068428839538032652) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 972885283597484082) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 79167186206736) (lf 990907372917112892) (lf 1597587)) (node (lf 10805813393) (lf 8043600157037493141532) (lf 10805813393) (lf 10805813393)) (node (lf 14027415693) (lf 1098983324787834936) (lf 14027415693) (lf 14027415693)) (node (lf 16712130743) (lf 936846588960456724) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476787339) (lf 107214061076526) (lf 13959528552) (lf 11476787339)) (node (lf 61026184060967) (lf 7896071250339426730030) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269854691524) (lf 122610311331932) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1007735) (lf 114360350244902) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 7084252365015470014480) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1004410478170505224) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 828737102253850632) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 107759387836464) (lf 3522847) (lf 3522847))) (node (node (lf 12550643867) (lf 819750793317302296) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 105014769352746) (lf 1581247) (lf 1581247)) (node (lf 909359) (lf 118756651433996) (lf 909359) (lf 909359)) (node (lf 3227987) (lf 909828284765143096) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13221666949) (lf 981891930814890000) (lf 891820485607211076) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 8043744272225569259548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1504262753983479822) (lf 134155384815676) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 136905775325369) (lf 81370840268820) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537246859) (lf 119859854393396) (lf 134148204101736) (lf 10537246859)) (node (lf 32439284441139) (lf 981886979388424244) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 630578721601978376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023615) (lf 972878685990748202) (lf 2023615) (lf 2023615))) (node (node (lf 29138736029715) (lf 6862972500923845558288) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524279119897) (lf 122604942131212) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315726437) (lf 1098953083654209544) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 14497218608) (lf 3162419) (lf 3162419))) (node (node (lf 51131384569877) (lf 864791188308672536) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 12818284592) (lf 565315) (lf 565315)) (node (lf 202317388120112) (lf 114358605021196) (lf 202317388120112) (lf 202317388120112)) (node (lf 3473761) (lf 891813888269008952) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7305658333200028598407) (lf 105557613084696) (lf 990899677409542212) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 981877083783725096) (lf 26940786663433) (lf 26940786663433)) (node (lf 12470512453668972421186) (lf 1004418178912763974) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255135803) (lf 114359142285332) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 1116999922454822970) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579221) (lf 9150422830154240180278) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 666607518889443336) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 990889780730806320) (lf 3326211) (lf 3326211))) (node (node (lf 3691192343) (lf 9297978747454954586128) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 860285395295158292) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911015) (lf 114358336946184) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 1098999263142838320) (lf 3506491) (lf 3506491))) (node (node (lf 990879889489035404) (lf 1117012562409111576) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768159698950) (lf 14966128688) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846315699) (lf 114358605381644) (lf 16846315699) (lf 16846315699)) (node (lf 3375473) (lf 118759604682808) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 990900775847247932) (lf 155659)) (node (lf 8191210140627507527822) (lf 9150368772665060474908) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 1099000916571226162) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135043461982863588) (lf 891794094777827348) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 92368641532038) (lf 878297596123529256) (lf 114362766131274) (lf 92368641532038)) (node (lf 15772016811) (lf 864786790262145070) (lf 15772016811) (lf 15772016811)) (node (lf 14161584277) (lf 122610043732050) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050675347516) (lf 91266444820518) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10035244966473436856328) (lf 819734300642705424) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 93696104730989123407757334) (lf 14966128703) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 990866690986606600) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 14496006192) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 1116978477548142616) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 1004410480183771174) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943787) (lf 666609717644263436) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 891810589734125618) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 878294295977984016) (lf 14496366652) (lf 1409359877)) (node (lf 319523) (lf 8043618171436002656284) (lf 319523) (lf 319523)) (node (lf 14027366541) (lf 122608834625596) (lf 14027366541) (lf 14027366541)) (node (lf 16577781943) (lf 7231952420594004721684) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 864786790463569966) (lf 118761349546066) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 9298086850338686091310) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269451923604) (lf 14966161512) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1720442135784570942) (lf 91266713714726) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 10134659219) (lf 9150287701274697891856) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 114362028195848) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 8117396129536604045320) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 118760543928368) (lf 3260711) (lf 3260711))) (node (node (lf 12550627467) (lf 963865983540641816) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 105014769451050) (lf 1581121) (lf 1581121)) (node (lf 16040943791) (lf 828739301277106188) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 990893079265771576) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764803079) (lf 85766403489816) (lf 9002920942854914785348) (lf 4764803079)) (node (lf 100616656707719) (lf 9298275991627431346204) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967751) (lf 122609506746436) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303956054201) (lf 936856484565254164) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9731940485) (lf 138546787147828) (lf 9731940485) (lf 9731940485)) (node (lf 92487031301390908245950482) (lf 963875879145439284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711885015) (lf 6272559592575707807752) (lf 16711885015) (lf 16711885015)) (node (lf 17249050873) (lf 8117450191423830261802) (lf 17249050873) (lf 17249050873))) (node (node (lf 29139004465157) (lf 9150368766067990708240) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524279021593) (lf 122609506287628) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 8117450172732132589576) (lf 7315693637) (lf 7315693637)) (node (lf 3326259) (lf 134154378182704) (lf 3326259) (lf 3326259))) (node (node (lf 85837127663781805736280084) (lf 864793387331960856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 108864469516336) (lf 1614019) (lf 1614019)) (node (lf 7986896979) (lf 76973062193164) (lf 7986896979) (lf 7986896979)) (node (lf 3162467) (lf 972888582535069752) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1140924423) (lf 119859854393368) (lf 1098986069003436100) (lf 1140924423)) (node (lf 31339370061833) (lf 9150404808059149271080) (lf 31339370061833) (lf 31339370061833)) (node (lf 14698602707) (lf 122608834904134) (lf 14698602707) (lf 14698602707)) (node (lf 16980598971) (lf 118757188796436) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745239183) (lf 981891934036115520) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 9298023804341949300790) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 8117315064743311228936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260685) (lf 101159096746032) (lf 3260685) (lf 3260685))) (node (node (lf 5838921751) (lf 7600923328666862616592) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 1004411578487455764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108016365720617126) (lf 945830695786921992) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326269) (lf 828760191998033970) (lf 3326269) (lf 3326269))) (node (node (lf 221199) (lf 756690502795198492) (lf 221199) (lf 221199)) (node (lf 127008023044231) (lf 134155384815664) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727597867123) (lf 118756651892748) (lf 68727597867123) (lf 68727597867123)) (node (lf 3506545) (lf 9003002001051137835064) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 111057654333500) (lf 1138821)) (node (lf 4362346525) (lf 864776894657495068) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 1004411580903374904) (lf 14698537163) (lf 14698537163)) (node (lf 8121147479) (lf 118757188304916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812045835) (lf 864783491727163427) (lf 111057923014730) (lf 1812045835)) (node (lf 102816082649227) (lf 7084369475098456277038) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832836757) (lf 122610312216668) (lf 14832836757) (lf 14832836757)) (node (lf 139105067245789) (lf 972878685722312742) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 114909770817677) (lf 981863889643962384) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107859607) (lf 1004393985495842824) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 801715504489578504) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 134148203708464) (lf 3440925) (lf 3440925))) (node (node (lf 6107144219) (lf 819747494782369816) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 1004418176765280294) (lf 68723839311901) (lf 68723839311901)) (node (lf 1126030764498567338) (lf 747674510937079820) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293515) (lf 118759202062386) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 107212047810576) (lf 120953527566396) (lf 4630683653)) (node (lf 1876137) (lf 7896071240443822080028) (lf 1876137) (lf 1876137)) (node (lf 990906280788394124) (lf 120959097602108) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 66528440295481) (lf 828743702276407316) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9887580933094851559428) (lf 100060054863924) (lf 120960775422044) (lf 9887580933094851559428)) (node (lf 3288719401) (lf 9298276001523035996206) (lf 3288719401) (lf 3288719401)) (node (lf 47834326425623) (lf 134155384815724) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105567) (lf 882798990016774186) (lf 2105567) (lf 2105567))) (node (node (lf 12013723795) (lf 6715371526736136437776) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 1004423672310235144) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 891787497708158984) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 1098987168514752560) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 100059182432280) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779502624) (lf 105014769811498) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1076488969238724782) (lf 936849886958518284) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3391835) (lf 7305793459875714990136) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 107213658325016) (lf 114362363510852) (lf 10134560903)) (node (lf 127005875364007) (lf 7084333443002902364200) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 107764958167108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1121531563521802424) (lf 936857584076898324) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10537246853) (lf 927848737836482614) (lf 10537246853) (lf 10537246853)) (node (lf 133602945163411) (lf 981897974504865844) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978131) (lf 7231790284410349322248) (lf 67626206978131) (lf 67626206978131)) (node (lf 3162371) (lf 990885383758381098) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 864770297587728400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136901614297257) (lf 122604942589964) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876165) (lf 936857583271591944) (lf 1876165) (lf 1876165)) (node (lf 3359031) (lf 115455969345584) (lf 3359031) (lf 3359031))) (node (node (lf 121506572230805) (lf 963875879145439256) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 14966980656) (lf 1613893) (lf 1613893)) (node (lf 7718199347) (lf 882782499758440460) (lf 7718199347) (lf 7718199347)) (node (lf 3342691) (lf 118761215950904) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2751537157) (lf 878294296783290396) (lf 114362497695814) (lf 2751537157)) (node (lf 10920940896786378440712) (lf 7600923341861002149928) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14698569875) (lf 122610043666506) (lf 14698569875) (lf 14698569875)) (node (lf 16846250171) (lf 81371109064724) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222791) (lf 1117005970372755534) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299797) (lf 9150566947541339553850) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241869853) (lf 765686706665242632) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 114361557778480) (lf 3408145) (lf 3408145))) (node (node (lf 14429642887) (lf 9298023783451228373008) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 122610043224084) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258153) (lf 1098997065461956616) (lf 7047258153) (lf 7047258153)) (node (lf 3440961) (lf 9002839868166017318962) (lf 3440961) (lf 3440961))) (node (node (lf 1319063) (lf 7600815248872875294748) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 122607492366386) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 112434676557187077582389300) (lf 9003001976861882023948) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3277173) (lf 891820483057057852) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 120960238452796) (lf 1204359)) (node (lf 270361) (lf 1116978477548339228) (lf 270361) (lf 270361)) (node (lf 14698504331) (lf 105015709335608) (lf 14698504331) (lf 14698504331)) (node (lf 7986667575) (lf 1098959680723877908) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885902347) (lf 1116985074618228776) (lf 14497218668) (lf 2885902347)) (node (lf 1392780) (lf 7084387489496965791790) (lf 1392780) (lf 1392780)) (node (lf 16443482309) (lf 14967046252) (lf 16443482309) (lf 16443482309)) (node (lf 1153060609606975708) (lf 882796793409601574) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 936828446616682632) (lf 6420169578360718196752) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 1004400582565707784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 23623073824) (lf 8117369107938839773192) (lf 23623073824) (lf 23623073824)) (node (lf 3359007) (lf 945863679390810160) (lf 3359007) (lf 3359007))) (node (node (lf 6107127819) (lf 981877083783626776) (lf 6107127819) (lf 6107127819)) (node (lf 532543) (lf 122606687420454) (lf 532543) (lf 532543)) (node (lf 1957999) (lf 891789696731316236) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 1098976173398753330) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221568645) (lf 864770297789153296) (lf 134148204101692) (lf 13221568645)) (node (lf 30239724216359) (lf 7896134290838605381660) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960239304844) (lf 14966128700) (lf 120960239304844) (lf 120960239304844)) (node (lf 1693419988264484920) (lf 909808493555843092) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1206980094170578948) (lf 105557613084724) (lf 134154915053676) (lf 1206980094170578948)) (node (lf 4362477609) (lf 1116992771199516724) (lf 4362477609) (lf 4362477609)) (node (lf 135804250415303) (lf 7231754255613330292744) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056415) (lf 93465468076074) (lf 2056415) (lf 2056415))) (node (node (lf 14161436819) (lf 9150341744470226436112) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 122604674187272) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925315) (lf 118756383096840) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 111057654333488) (lf 3326251) (lf 3326251))) (node (node (lf 33537319477269) (lf 117653515960344) (lf 33537319477269) (lf 33537319477269)) (node (lf 1153027620231119008) (lf 1098983323848310826) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315726385) (lf 828739304229896204) (lf 7315726385) (lf 7315726385)) (node (lf 3318163) (lf 882806689282687032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 13086654488) (lf 118760409989188) (lf 13355835527)) (node (lf 1035927981128999046) (lf 819747494782468136) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027448465) (lf 122608700719172) (lf 14027448465) (lf 14027448465)) (node (lf 8389615723) (lf 909808495569223700) (lf 8389615723) (lf 8389615723))) (node (node (lf 1171471) (lf 1135014320695902262) (lf 1171471) (lf 1171471)) (node (lf 133053122240658) (lf 1135024762163740724) (lf 133053122240658) (lf 133053122240658)) (node (lf 12765696388745191374874) (lf 7748299118475156291592) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3260675) (lf 882803388063301680) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 6863008529720864587792) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 1004393986301149204) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274567) (lf 9002902895471056437256) (lf 7047274567) (lf 7047274567)) (node (lf 3178809) (lf 14496399408) (lf 3178809) (lf 3178809))) (node (node (lf 8117288054694580748428) (lf 1117005965339246616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 120952453586992) (lf 1630279) (lf 1630279)) (node (lf 16443662515) (lf 891789699013197836) (lf 16443662515) (lf 16443662515)) (node (lf 3260781) (lf 8117513249515194957880) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2751668233) (lf 107212853116956) (lf 118760544206918) (lf 2751668233)) (node (lf 12416524425) (lf 9150512894450206359592) (lf 12416524425) (lf 12416524425)) (node (lf 8929206034056095482002) (lf 122609103372362) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732084845) (lf 765703203097755686) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26939175854093) (lf 1117012562409111587) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 9298086860234290741312) (lf 1499191) (lf 1499191)) (node (lf 1810651) (lf 828737101985349640) (lf 1810651) (lf 1810651)) (node (lf 3522833) (lf 101162049536048) (lf 3522833) (lf 3522833))) (node (node (lf 31338296188949) (lf 783712100156669976) (lf 31338296188949) (lf 31338296188949)) (node (lf 1126004372998078634) (lf 105013293449236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8121032745) (lf 74774039298056) (lf 8121032745) (lf 8121032745)) (node (lf 3547567) (lf 97863514685490) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 9297915703657241051164) (lf 1269911) (lf 1269911)) (node (lf 7047012361) (lf 1004418177570586674) (lf 7047012361) (lf 7047012361)) (node (lf 13724936103172250566708) (lf 747678905225494548) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3375481) (lf 118760409694268) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 909835981346619452) (lf 155653)) (node (lf 1826967) (lf 7600842270470639566876) (lf 1826967) (lf 1826967)) (node (lf 180326886834184) (lf 122607492726834) (lf 180326886834184) (lf 180326886834184)) (node (lf 16980582645) (lf 828743699055116308) (lf 16980582645) (lf 16980582645))) (node (node (lf 79174032212100) (lf 981870486713819164) (lf 108858899759174) (lf 79174032212100)) (node (lf 10994736881380117200906) (lf 9298275998224501112872) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443482323) (lf 13960208492) (lf 16443482323) (lf 16443482323)) (node (lf 68727329235005) (lf 114360349753382) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035244958226898321416) (lf 756683904919994384) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93694038668630720082395158) (lf 9298276019115222040654) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766813) (lf 114358336487432) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326229) (lf 111055640952880) (lf 3326229) (lf 3326229))) (node (node (lf 10330428896601853558792) (lf 927827290380009496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026781) (lf 1004400584578973734) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181262891) (lf 936830095748923404) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 8117450195821876772914) (lf 3342661) (lf 3342661)))) (node (node (node (lf 873778601320824964) (lf 79169333690384) (lf 115455700910140) (lf 873778601320824964)) (node (lf 12953329821) (lf 9150404801462079504412) (lf 12953329821) (lf 12953329821)) (node (lf 13624713357) (lf 1099000916973879352) (lf 13624713357) (lf 13624713357)) (node (lf 16577880279) (lf 972875385979420692) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 878301994572759086) (lf 134154378182760) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 8043645202929371578414) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990910679371776148) (lf 1098999268176199772) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1007727) (lf 118758396756006) (lf 1007727) (lf 1007727))) (node (node (lf 3422724115) (lf 7600761199080276983824) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 891817738707189768) (lf 35737953558581) (lf 35737953558581)) (node (lf 942183) (lf 7231952413996934955016) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 1098986069003108400) (lf 3162407) (lf 3162407))) (node (node (lf 14698127515) (lf 837765192095219736) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 122606955397162) (lf 1564859) (lf 1564859)) (node (lf 7449960495) (lf 990868890009862156) (lf 7449960495) (lf 7449960495)) (node (lf 3277139) (lf 114361557811256) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1613957) (lf 1116999919636250640) (lf 9002902928456405270596) (lf 1613957)) (node (lf 100617059377319) (lf 9298122869240100470812) (lf 100617059377319) (lf 100617059377319)) (node (lf 1504262753983447054) (lf 891820491177246788) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 141303956283609) (lf 81371108704276) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537246859) (lf 136347495333923) (lf 10537246859) (lf 10537246859)) (node (lf 32439150206995) (lf 1116994970222805044) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798002144061571222) (lf 630578721870413832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958111) (lf 8117396148228301717546) (lf 1958111) (lf 1958111))) (node (node (lf 29139004465171) (lf 7084333429808762830864) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953443865) (lf 1004403881369075724) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852597349) (lf 7305793433487435923464) (lf 7852597349) (lf 7852597349)) (node (lf 3195187) (lf 120960238452784) (lf 3195187) (lf 3195187))) (node (node (lf 51131384569869) (lf 981884780365135896) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 14965768240) (lf 581699) (lf 581699)) (node (lf 1990771) (lf 118756651532300) (lf 1990771) (lf 1990771)) (node (lf 3490145) (lf 891813888537444408) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 107215269134360) (lf 9003002007648207601732) (lf 1122313)) (node (lf 57727649128487) (lf 1116985074618105896) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470404365078690807826) (lf 122610043633734) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980599027) (lf 1098992668220751892) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301985295) (lf 1135014320964337722) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864371) (lf 7896071254737473241142) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675210) (lf 747672308155727880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 97863514603568) (lf 3326217) (lf 3326217))) (node (node (lf 5838675991) (lf 7084387473004291375120) (lf 5838675991) (lf 5838675991)) (node (lf 33539064422427) (lf 860288693830090772) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577781959) (lf 114358336978952) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 7248609328) (lf 3522875) (lf 3522875))) (node (node (lf 270359) (lf 1135026961187029016) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 12818677808) (lf 127008023109831) (lf 127008023109831)) (node (lf 16309182643) (lf 114358605414412) (lf 16309182643) (lf 16309182643)) (node (lf 3441009) (lf 118759604715576) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 108858631045180) (lf 286739)) (node (lf 1318945) (lf 9297942725255005323292) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 105015708975160) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023543) (lf 909808493555744788) (lf 2023543) (lf 2023543))) (node (node (lf 92368641532036) (lf 92362466721827) (lf 114362766164042) (lf 92368641532036)) (node (lf 12550758539) (lf 1116988373152989230) (lf 12550758539) (lf 12550758539)) (node (lf 16443400341) (lf 1004423677276291154) (lf 16443400341) (lf 16443400341)) (node (lf 14020088513050675216444) (lf 91266713255974) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 114908697059469) (lf 837748699420622864) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957927) (lf 860264503768612872) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 74773770403848) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 120952453562416) (lf 3522841) (lf 3522841))) (node (node (lf 1946378259) (lf 1134992876326060056) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860061) (lf 1004411579695415334) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250187) (lf 666609717912698892) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 1098992670234017842) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 878297594512916496) (lf 14496399420) (lf 4630585349)) (node (lf 352291) (lf 9150422815860589019164) (lf 352291) (lf 352291)) (node (lf 14832771213) (lf 14966980668) (lf 14832771213) (lf 14832771213)) (node (lf 16577650871) (lf 7305739396888977145876) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 878307492130979886) (lf 990907373722501202) (lf 1155085)) (node (lf 1071961176664260774) (lf 9298122879135705120814) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269854576788) (lf 134153237332072) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2105595) (lf 1098969576328986662) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 9297861653864642740240) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 122609506254856) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 828737105206640648) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 990900775847247920) (lf 3309863) (lf 3309863))) (node (node (lf 14698111115) (lf 981880382318559256) (lf 14698111115) (lf 14698111115)) (node (lf 35738222010417) (lf 882810541734133802) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911055) (lf 7231952416195958210572) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 101162049568824) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617368583) (lf 107212852920344) (lf 118761216049220) (lf 2617368583)) (node (lf 127005875314855) (lf 783718697629237288) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858267791) (lf 1004418178778546244) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153058410315284696) (lf 972885281584218132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537279629) (lf 138551552344116) (lf 10537279629) (lf 10537279629)) (node (lf 92487031319405306755432466) (lf 981890277923356724) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16644776150) (lf 666607514862911496) (lf 16644776150) (lf 16644776150)) (node (lf 17249050817) (lf 882798992701292586) (lf 17249050817) (lf 17249050817))) (node (node (lf 10182728842672787832836) (lf 9297942718657935556624) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94300641405253634983526424) (lf 122610043158540) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7852564549) (lf 882780300735184904) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 118761349333040) (lf 3375413) (lf 3375413))) (node (node (lf 85837127663781805736280076) (lf 1116994970222805016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 122608834625584) (lf 1630403) (lf 1630403)) (node (lf 7986896947) (lf 1098955282677465100) (lf 7986896947) (lf 7986896947)) (node (lf 3228003) (lf 909828286778523704) (lf 3228003) (lf 3228003)))) (node (node (node (lf 22541666164743) (lf 136347495456792) (lf 972888583474593862) (lf 22541666164743)) (node (lf 57728186064937) (lf 7084387486198430908456) (lf 57728186064937) (lf 57728186064937)) (node (lf 16309215443) (lf 108864469827654) (lf 16309215443) (lf 16309215443)) (node (lf 16846315739) (lf 1098997066267262996) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892722831) (lf 1116999922857476160) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286613) (lf 8043708257722201391158) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 747672311913824264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 882806686598234160) (lf 3293453) (lf 3293453))) (node (node (lf 12282159251) (lf 7896071233846752313360) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1004413777510744084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121032807) (lf 990910674404868104) (lf 8121032807) (lf 8121032807)) (node (lf 3350935) (lf 972878686527619122) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 6715371533333206204444) (lf 188431) (lf 188431)) (node (lf 1035945575865442498) (lf 860288695843356722) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727597867109) (lf 118756651925516) (lf 68727597867109) (lf 68727597867109)) (node (lf 3539313) (lf 101162318364728) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 111057922768956) (lf 1204357)) (node (lf 270365) (lf 927827290380206108) (lf 270365) (lf 270365)) (node (lf 15772278987) (lf 122609506648120) (lf 15772278987) (lf 15772278987)) (node (lf 8121147447) (lf 990873288056373268) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 864783491928686632) (lf 115462680412242) (lf 2885787659)) (node (lf 129205167022219) (lf 8043600166933097791534) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443449541) (lf 14497079400) (lf 16443449541) (lf 16443449541)) (node (lf 141304224719069) (lf 990883183661121574) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 114909770817673) (lf 1116971880478343184) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802102669479) (lf 860280996443275272) (lf 135802102669479) (lf 135802102669479)) (node (lf 2883676) (lf 7231925392399170682888) (lf 2883676) (lf 2883676)) (node (lf 3473693) (lf 891820483057057840) (lf 3473693) (lf 3473693))) (node (node (lf 3959644179) (lf 837761893560287256) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810909) (lf 122610043371558) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389501035) (lf 828739301008605196) (lf 8389501035) (lf 8389501035)) (node (lf 3342667) (lf 1098997068280528946) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 878301992559493136) (lf 1098999263142838332) (lf 9463472261)) (node (lf 1876101) (lf 8043645193033766928412) (lf 1876101) (lf 1876101)) (node (lf 114362766885004) (lf 122610311200828) (lf 114362766885004) (lf 114362766885004)) (node (lf 66528306077753) (lf 828743702544842772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887580933094851559428) (lf 107214597963828) (lf 120960775454812) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 837769590141796404) (lf 35737416622097) (lf 35737416622097)) (node (lf 1540295949585891350) (lf 5460866824533992112136) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2105535) (lf 909820588183650346) (lf 2105535) (lf 2105535))) (node (node (lf 14161207443) (lf 6862945479326081286160) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 105012488110088) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 909801896486076424) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 114362765885488) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 102258474123288) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806208975238511067168) (lf 122606955855914) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449976937) (lf 7748461250260765179916) (lf 7449976937) (lf 7449976937)) (node (lf 3440987) (lf 936856486981173304) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208302727) (lf 107214061027352) (lf 1098992671441977412) (lf 11208302727)) (node (lf 819750800968704134) (lf 7600842277067709333544) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092566125297806) (lf 122608700686404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410315055288) (lf 891794097059708948) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537246853) (lf 963877534855512118) (lf 10537246853) (lf 10537246853)) (node (lf 133603213598867) (lf 1117005965339246644) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 7305577260705321746440) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 93465736970282) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931263069331460) (lf 981863889644191760) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136902151184553) (lf 105012756578316) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892455) (lf 972886380290555912) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 1098993765584617520) (lf 3424567) (lf 3424567))) (node (node (lf 88521223348365) (lf 981890277923356696) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 115461539381296) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577896691) (lf 882782500026875916) (lf 16577896691) (lf 16577896691)) (node (lf 3391851) (lf 114361558171704) (lf 3391851) (lf 3391851)))) (node (node (node (lf 22541666230281) (lf 878297595318222876) (lf 1098992671576195142) (lf 22541666230281)) (node (lf 12416524455) (lf 8043645199630836695080) (lf 12416524455) (lf 12416524455)) (node (lf 16309182611) (lf 1004423676739420234) (lf 16309182611) (lf 16309182611)) (node (lf 16846119099) (lf 1098959680724336660) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706439) (lf 1135020368882270286) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950966136882) (lf 9298140900131284402234) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718605853) (lf 765686710423339016) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440913) (lf 945857082320945200) (lf 3440913) (lf 3440913))) (node (node (lf 14429905047) (lf 9298140877041540218896) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1004423673115541524) (lf 138001260109995) (lf 138001260109995)) (node (lf 991337) (lf 990866691792273416) (lf 991337) (lf 991337)) (node (lf 3473729) (lf 882803388063383602) (lf 3473729) (lf 3473729))) (node (node (lf 1319055) (lf 7895963154052764991516) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 882810542271004722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936103172250681396) (lf 76973062553612) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3309941) (lf 909834881834975292) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597575) (lf 13086654499) (lf 13959495740) (lf 1597575)) (node (lf 4362346513) (lf 1134992876326256668) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 122607895380024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130803) (lf 6789203541226405904404) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033385995) (lf 1116999921246863400) (lf 120960238551132) (lf 5033385995)) (node (lf 1433647) (lf 9150422825756193669166) (lf 1433647) (lf 1433647)) (node (lf 14832672917) (lf 134155385634932) (lf 14832672917) (lf 14832672917)) (node (lf 140754468946140) (lf 882796793678037030) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 936836693155233932) (lf 702640710196887568) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925142) (lf 1004403881100640264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2883616) (lf 801715507442368520) (lf 2883616) (lf 2883616)) (node (lf 3408159) (lf 118760409694256) (lf 3408159) (lf 3408159))) (node (node (lf 6107389979) (lf 1116985074618007576) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 105014501408806) (lf 516155) (lf 516155)) (node (lf 909419) (lf 909804095509233676) (lf 909419) (lf 909419)) (node (lf 3490127) (lf 1098976173398786098) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000375941) (lf 878307490117713936) (lf 936857587298123844) (lf 10000375941)) (node (lf 56628540203047) (lf 8043708243428550230044) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 12818677820) (lf 1695823) (lf 1695823)) (node (lf 1693419988130267192) (lf 114359141892116) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1206980094371930116) (lf 107215269134388) (lf 120953527664732) (lf 1206980094371930116)) (node (lf 3288670225) (lf 1135007169977434164) (lf 3288670225) (lf 3288670225)) (node (lf 119311441649815) (lf 7305541231908302716936) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056383) (lf 93465736511530) (lf 2056383) (lf 2056383))) (node (node (lf 7748434236364146507923) (lf 9297915697060171284496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 1098983321566609416) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990851) (lf 990866690986704904) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 111057922768944) (lf 3359023) (lf 3359023))) (node (node (lf 51129505521677) (lf 119852807651352) (lf 51129505521677) (lf 51129505521677)) (node (lf 140750441922720) (lf 105015306240048) (lf 140750441922720) (lf 140750441922720)) (node (lf 202317522370664) (lf 828739304498331660) (lf 202317522370664) (lf 202317522370664)) (node (lf 3375457) (lf 936857586492817464) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 107214597963800) (lf 118760410021956) (lf 11208417415)) (node (lf 1035927981531652230) (lf 837761893560385576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027440272) (lf 1098986074036666436) (lf 14027440272) (lf 14027440272)) (node (lf 8389615707) (lf 118761215655956) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973579) (lf 878307492936286266) (lf 1140973579) (lf 1140973579)) (node (lf 133053390676114) (lf 1117012562409111604) (lf 133053390676114) (lf 133053390676114)) (node (lf 12765696388745191309338) (lf 972858892499451912) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3285391) (lf 891810587452260400) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 7084369458605781860368) (lf 1237015) (lf 1237015)) (node (lf 136352328261800) (lf 860280997248581652) (lf 136352328261800) (lf 136352328261800)) (node (lf 7047274535) (lf 972888579313844232) (lf 7047274535) (lf 7047274535)) (node (lf 3211577) (lf 134154915053616) (lf 3211577) (lf 3211577))) (node (node (lf 990879889489084564) (lf 981902372551442456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5839118407) (lf 120959097602096) (lf 5839118407) (lf 5839118407)) (node (lf 16577880275) (lf 891789699281633292) (lf 16577880275) (lf 16577880275)) (node (lf 3309933) (lf 945857083797553208) (lf 3309933) (lf 3309933)))) (node (node (node (lf 79790579942186610048679940) (lf 878301993364799516) (lf 118760544239686) (lf 79790579942186610048679940)) (node (lf 101166412513416) (lf 9298086847040151207976) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832836819) (lf 14967046352) (lf 14832836819) (lf 14832836819)) (node (lf 68727732084829) (lf 801731996492890150) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 26939175854089) (lf 1117012567442522202) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772796967) (lf 8043744292016778559552) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 74770817613832) (lf 16980353243) (lf 16980353243)) (node (lf 3178773) (lf 101162317971504) (lf 3178773) (lf 3178773))) (node (node (lf 31337759285257) (lf 85765396856856) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 122605479493652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449976939) (lf 1098953083654569992) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 97863783120946) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 783712100559470620) (lf 1269903) (lf 1269903)) (node (lf 7046995977) (lf 122610043469874) (lf 7046995977) (lf 7046995977)) (node (lf 139104933028083) (lf 747678906030800916) (lf 139104933028083) (lf 139104933028083)) (node (lf 3408249) (lf 990899676335603772) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 114362497417276) (lf 90119)) (node (lf 1564815) (lf 7895990175650529263644) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 105015306715186) (lf 1663051) (lf 1663051)) (node (lf 16712114405) (lf 81367887380500) (lf 16712114405) (lf 16712114405))) (node (node (lf 756683911430455428) (lf 1116999920441557020) (lf 1098987168515031110) (lf 756683911430455428)) (node (lf 12550791339) (lf 819750793317351470) (lf 12550791339) (lf 12550791339)) (node (lf 14832787605) (lf 14966980716) (lf 14832787605) (lf 14832787605)) (node (lf 68726792364093) (lf 118758396264486) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035244966473436872716) (lf 783705503086870544) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93696104730989123407855654) (lf 9298276025712291807322) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2072797) (lf 945830694041813000) (lf 2072797) (lf 2072797)) (node (lf 3375385) (lf 13959135280) (lf 3375385) (lf 3375385))) (node (node (lf 10330428900450345598984) (lf 963856087935844376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 1004403883113906214) (lf 68723839311931) (lf 68723839311931)) (node (lf 109412288176133265261412394) (lf 972858892767887372) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162439) (lf 882803390479368242) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 107212047581200) (lf 115455969345596) (lf 1089541)) (node (lf 12953329809) (lf 9297978754052024352796) (lf 12953329809) (lf 12953329809)) (node (lf 14832722061) (lf 107764957872188) (lf 14832722061) (lf 14832722061)) (node (lf 16577880247) (lf 801722104512135188) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 878304193596047406) (lf 134154378182764) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 9150449847353957941294) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269854691476) (lf 1099000919389798492) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1007679) (lf 990883184466690086) (lf 1007679) (lf 1007679))) (node (node (lf 5570207763) (lf 7895909104260166680592) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 1004411577682149384) (lf 31339772813353) (lf 31339772813353)) (node (lf 942187) (lf 7305739390291907379208) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 114362497417264) (lf 3211559) (lf 3211559))) (node (node (lf 12550627475) (lf 864786790262095896) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 860285396771553322) (lf 1564855) (lf 1564855)) (node (lf 7449731119) (lf 76972793659404) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 945857082320977976) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1105927) (lf 1135014318145765392) (lf 909834883848290372) (lf 1105927)) (node (lf 96218610196615) (lf 9150566931048665137180) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300615) (lf 1004411581708681284) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303956283577) (lf 1098959680723976212) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1155211) (lf 136347495456820) (lf 1155211) (lf 1155211)) (node (lf 63225878454323) (lf 1135009369000722484) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061472918) (lf 9002641686692668473352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1958079) (lf 93465468174378) (lf 1958079) (lf 1958079))) (node (node (lf 15944596496389) (lf 7895990169053459496976) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023593) (lf 1004410478438940684) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258181) (lf 936856483759947784) (lf 7047258181) (lf 7047258181)) (node (lf 3277107) (lf 13959495728) (lf 3277107) (lf 3277107))) (node (node (lf 85835946946058649289785356) (lf 1116992771199516696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 107764957872176) (lf 614467) (lf 614467)) (node (lf 7852679251) (lf 990868890009960460) (lf 7852679251) (lf 7852679251)) (node (lf 3514795) (lf 9002902921859335503928) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271623) (lf 113262784528408) (lf 107759388131396) (lf 13745036271623)) (node (lf 57728185999399) (lf 1134999473396023336) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512451469747699730) (lf 1004423676470984774) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599019) (lf 990910675210174484) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956875) (lf 927848738507571264) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834773) (lf 8043645207327418089526) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191345281055680184474) (lf 747672308961034248) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178765) (lf 97863783039024) (lf 3178765) (lf 3178765))) (node (node (lf 3691175955) (lf 9150422809263519252496) (lf 3691175955) (lf 3691175955)) (node (lf 67624059232299) (lf 105013293056020) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577781927) (lf 1098992667415445512) (lf 16577781927) (lf 16577781927)) (node (lf 3178813) (lf 134148204068912) (lf 3178813) (lf 3178813))) (node (node (lf 270351) (lf 1135043453861691416) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 14966161456) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224480056519836713138) (lf 945832894541742092) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3457393) (lf 990893080071340088) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 108858899480636) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 819740897712701468) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 122607895019576) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147507) (lf 114359141793812) (lf 8121147507) (lf 8121147507))) (node (node (lf 1138699) (lf 92363473453096) (lf 118760812642378) (lf 1138699)) (node (lf 15772115115) (lf 1135002771930906670) (lf 15772115115) (lf 15772115115)) (node (lf 14832836805) (lf 122609640210514) (lf 14832836805) (lf 14832836805)) (node (lf 14020088513050138345532) (lf 1098969576328527910) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 114908697059465) (lf 864770297587499024) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 1004379691844468744) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 74774038839304) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 6979813424) (lf 3375389) (lf 3375389))) (node (node (lf 1946378251) (lf 783718697226534936) (lf 1946378251) (lf 1946378251)) (node (lf 35738221977629) (lf 1004413778718703654) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846250155) (lf 747674507178983436) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 972892980178993202) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 79168327147536) (lf 134154915053628) (lf 1409392645)) (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 14832672909) (lf 115461539381308) (lf 14832672909) (lf 14832672909)) (node (lf 2039929) (lf 936849887495389204) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559947) (lf 1116999921649516590) (lf 115455969525842) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 9150566940944269787182) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 134155384815720) (lf 1761367) (lf 1761367)) (node (lf 2105591) (lf 828755793683021866) (lf 2105591) (lf 2105591))) (node (node (lf 12013707411) (lf 6420223621556246741008) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 1004418174752014344) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 828737105475076104) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 108858631045168) (lf 3424553) (lf 3424553))) (node (node (lf 14698373275) (lf 1116988373152940056) (lf 14698373275) (lf 14698373275)) (node (lf 35737953509409) (lf 122609506533418) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040911023) (lf 7305739392490930634764) (lf 16040911023) (lf 16040911023)) (node (lf 3490135) (lf 101162318004280) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 92361661374488) (lf 990906280384888900) (lf 4765048839)) (node (lf 127004935774343) (lf 6715398561528040243240) (lf 127004935774343) (lf 127004935774343)) (node (lf 131405532717255) (lf 122610043617348) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153058410315284664) (lf 882786897804951572) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537279629) (lf 878304194132918326) (lf 10537279629) (lf 10537279629)) (node (lf 102816619585683) (lf 1116998268757737524) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 6567707497755597504520) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 114360618680362) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182836931263069331474) (lf 819734300642934800) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 106115288719529) (lf 1004423672578670604) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443547845) (lf 882780301003620360) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 990907372917112880) (lf 3391797) (lf 3391797))) (node (node (lf 85837127663781805736230924) (lf 1135009369000722456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 122609103093808) (lf 1663171) (lf 1663171)) (node (lf 8255332435) (lf 7305793435686459179020) (lf 8255332435) (lf 8255332435)) (node (lf 3260771) (lf 909828287046959160) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1677795335) (lf 136352529055768) (lf 118761216065606) (lf 1677795335)) (node (lf 57727649128457) (lf 9150422822457658785832) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 122608834936902) (lf 14430134419) (lf 14430134419)) (node (lf 16846315707) (lf 990873288862040084) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222795) (lf 1135014321366990912) (lf 11745222795) (lf 11745222795)) (node (lf 64325524332597) (lf 9298276005921082507318) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 747672312182259720) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 891813885987192880) (lf 3326221) (lf 3326221))) (node (node (lf 14429642899) (lf 8043645186436697161744) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 122609506353172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121032807) (lf 118756383457288) (lf 8121032807) (lf 8121032807)) (node (lf 3375425) (lf 8117396152626348228658) (lf 3375425) (lf 3375425))) (node (node (lf 10551816850932691550222) (lf 6862945485923151052828) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 963883583311200390) (lf 1004403883919212594) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727597867061) (lf 990868890815528972) (lf 68727597867061) (lf 68727597867061)) (node (lf 3178869) (lf 1098979471933636664) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 115462680231996) (lf 1597573)) (node (lf 2214797329) (lf 963856087936040988) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 118760075100216) (lf 13893197963) (lf 13893197963)) (node (lf 7986896951) (lf 81370840170516) (lf 7986896951) (lf 7986896951))) (node (node (lf 5033271307) (lf 878307491728326696) (lf 115462680445010) (lf 5033271307)) (node (lf 1053944579064422538) (lf 9150404811357684154414) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14564237461) (lf 14967046248) (lf 14564237461) (lf 14564237461)) (node (lf 1153060609606975708) (lf 91266444918822) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 720655664502898824) (lf 1134986279256260624) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 105012487651336) (lf 135801968418983) (lf 135801968418983)) (node (lf 23623073824) (lf 7305712368694143107080) (lf 23623073824) (lf 23623073824)) (node (lf 3490077) (lf 909834881834975280) (lf 3490077) (lf 3490077))) (node (node (lf 6107127827) (lf 864783491727163416) (lf 6107127827) (lf 6107127827)) (node (lf 11658630518499585720348) (lf 1004423674323501094) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8389501029) (lf 76969840869388) (lf 8389501029) (lf 8389501029)) (node (lf 3359055) (lf 990889781536456754) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000343173) (lf 878304191582781456) (lf 7248609340) (lf 10000343173)) (node (lf 15302197380) (lf 9150449837458353291292) (lf 15302197380) (lf 15302197380)) (node (lf 120960239353996) (lf 6979838012) (lf 120960239353996) (lf 120960239353996)) (node (lf 1693419988264583272) (lf 9002839851673342902292) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1206973497100812292) (lf 107214866432052) (lf 14496399464) (lf 1206973497100812292)) (node (lf 4362477615) (lf 864791188308672564) (lf 4362477615) (lf 4362477615)) (node (lf 1540295949585793046) (lf 630578717843881992) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2056439) (lf 114360618188842) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 7084306408210998558736) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 122604674154504) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 114358336585736) (lf 1892547) (lf 1892547)) (node (lf 3260715) (lf 118760812396592) (lf 3260715) (lf 3260715))) (node (node (lf 33537051025421) (lf 105557411659800) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115624272032) (lf 105014769844266) (lf 106115624272032) (lf 106115624272032)) (node (lf 7449976881) (lf 972878683977482252) (lf 7449976881) (lf 7449976881)) (node (lf 3539291) (lf 972885284000137272) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355786375) (lf 3489947672) (lf 945863680867319876) (lf 13355786375)) (node (lf 1035927981531660455) (lf 9150368779262130241576) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125265038) (lf 107759387836479) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153058410180837560) (lf 891794097328144404) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1155205) (lf 981891933365026870) (lf 1155205) (lf 1155205)) (node (lf 102266796662930) (lf 1135020364117164084) (lf 102266796662930) (lf 102266796662930)) (node (lf 50033349713947) (lf 7453151213295266594824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 828760191729549360) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 1116971880478572560) (lf 10537312403) (lf 10537312403)) (node (lf 105565532897448) (lf 122604942622732) (lf 105565532897448) (lf 105565532897448)) (node (lf 7449944167) (lf 8117459179931387346952) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 120960775323696) (lf 3506487) (lf 3506487))) (node (node (lf 121506572181645) (lf 1116998268757737496) (lf 121506572181645) (lf 121506572181645)) (node (lf 1876165) (lf 122609640030256) (lf 1876165) (lf 1876165)) (node (lf 16846332147) (lf 9002893890470824935436) (lf 16846332147) (lf 16846332147)) (node (lf 3178861) (lf 114361558204472) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1677860873) (lf 85765396914204) (lf 972892981521170502) (lf 1677860873)) (node (lf 11342766217) (lf 9150449844055423057960) (lf 11342766217) (lf 11342766217)) (node (lf 120410953375891) (lf 111063493050442) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298289549712696230074) (lf 1098959680724369428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892968591) (lf 981902379597906006) (lf 13892968591) (lf 13892968591)) (node (lf 11363716797751741530132) (lf 9298276008120105762874) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389369885) (lf 765686710691774472) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 118759604289584) (lf 3457297) (lf 3457297))) (node (node (lf 13745439023113) (lf 9298275985030361579536) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260044443) (lf 105013293416468) (lf 138001260044443) (lf 138001260044443)) (node (lf 8121032745) (lf 990866692060708872) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 114361155158066) (lf 3506497) (lf 3506497))) (node (node (lf 1564833) (lf 8043537106642709839900) (lf 1564833) (lf 1564833)) (node (lf 7047012421) (lf 1004410480989077554) (lf 7047012421) (lf 7047012421)) (node (lf 13724918087124272316468) (lf 1098955282677825548) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3342709) (lf 114362363183164) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204363) (lf 107214597963811) (lf 13959528508) (lf 1204363)) (node (lf 270353) (lf 6863008536317934354460) (lf 270353) (lf 270353)) (node (lf 14027415749) (lf 105015709368376) (lf 14027415749) (lf 14027415749)) (node (lf 16712130791) (lf 801722101559345172) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 95661001654307) (lf 120960238583900) (lf 5033517067)) (node (lf 26941189349415) (lf 9297996778346138517550) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443482261) (lf 120959097700444) (lf 16443482261) (lf 16443482261)) (node (lf 139105000128732) (lf 909818391173873702) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 936836693155233928) (lf 6715317483540607893520) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651826838) (lf 105012487749640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 801715507710803976) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 990899676335603760) (lf 3440927) (lf 3440927))) (node (node (lf 10537361555) (lf 1134999473395925016) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 122606687453222) (lf 516151) (lf 516151)) (node (lf 909415) (lf 114358604922892) (lf 909415) (lf 909415)) (node (lf 3539279) (lf 882806686598266936) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1155205) (lf 927848735286345744) (lf 972886384317087812) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 9150512887853136592924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 14966161468) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905775554777) (lf 945837291111677972) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86321394720907) (lf 113262784528436) (lf 1098999263142936668) (lf 86321394720907)) (node (lf 4362477585) (lf 864793387331960884) (lf 4362477585) (lf 4362477585)) (node (lf 118211661586583) (lf 972854494452875272) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 1098971775351783466) (lf 2023663) (lf 2023663))) (node (node (lf 1220629) (lf 783705503489703952) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 1099000913752653832) (lf 31339638497305) (lf 31339638497305)) (node (lf 1089999768121016514) (lf 74773770502152) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3506479) (lf 1098989367538040880) (lf 3506479) (lf 3506479))) (node (node (lf 33537050976269) (lf 136347495333912) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 122607492284464) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 202317522370608) (lf 882782497342455820) (lf 202317522370608) (lf 202317522370608)) (node (lf 3408225) (lf 972886383511781432) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355901063) (lf 107214866432024) (lf 1098997069488488516) (lf 13355901063)) (node (lf 1384489) (lf 864783491727261736) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 1099000917779185732) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 990906277163663380) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973575) (lf 927848738104918074) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376620322962) (lf 1135026961187029044) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733439131) (lf 8117233999950018412552) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293443) (lf 114361155076144) (lf 3293443) (lf 3293443))) (node (node (lf 1677910035) (lf 8043600150440423374864) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 105013292957716) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 118761215557640) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 120953259130928) (lf 3359035) (lf 3359035))) (node (node (lf 990879889489084556) (lf 1117010363385823256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6912860231) (lf 122610311200816) (lf 6912860231) (lf 6912860231)) (node (lf 16577880243) (lf 909804097522712588) (lf 16577880243) (lf 16577880243)) (node (lf 3342701) (lf 945857084065988664) (lf 3342701) (lf 3342701)))) (node (node (node (lf 92918464454791) (lf 878304192388087836) (lf 1098997069622706246) (lf 92918464454791)) (node (lf 1400875) (lf 9150548923247225389096) (lf 1400875) (lf 1400875)) (node (lf 14564352197) (lf 122610312151132) (lf 14564352197) (lf 14564352197)) (node (lf 68727732019293) (lf 91263492030502) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18143082815497) (lf 1135026965952036954) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772698647) (lf 9298122889031309770816) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853149) (lf 882780298319101960) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 1098979471933243440) (lf 3227925) (lf 3227925))) (node (node (lf 84626873552489231146975240) (lf 819740897712504856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004372998013082) (lf 1098983322371915796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8255283307) (lf 1098953083654602760) (lf 8255283307) (lf 8255283307)) (node (lf 3227973) (lf 1098976173398392882) (lf 3227973) (lf 3227973))) (node (node (lf 1564827) (lf 6715398554930970476572) (lf 1564827) (lf 1564827)) (node (lf 180326886850628) (lf 990896933328093234) (lf 180326886850628) (lf 180326886850628)) (node (lf 16712114419) (lf 747678908983590932) (lf 16712114419) (lf 16712114419)) (node (lf 3424633) (lf 107759119401020) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 118760543928380) (lf 155655)) (node (lf 1826959) (lf 8043564128240474112028) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 122607492759602) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980549861) (lf 882786895388868628) (lf 16980549861) (lf 16980549861))) (node (node (lf 92368171745412) (lf 1135014318951071772) (lf 1098987168515063878) (lf 92368171745412)) (node (lf 11745452171) (lf 837765192095268910) (lf 11745452171) (lf 11745452171)) (node (lf 16443400389) (lf 134155385569396) (lf 16443400389) (lf 16443400389)) (node (lf 14020088513050675347548) (lf 990883183661023270) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10035244966473436872712) (lf 79168327057424) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 93696104730989123407855638) (lf 14967046207) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810589) (lf 118756382998536) (lf 1810589) (lf 1810589)) (node (lf 3424537) (lf 115454224334896) (lf 3424537) (lf 3424537))) (node (node (lf 10330428900450345582600) (lf 981870486713761816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064504349) (lf 122606687060006) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040943819) (lf 8117234002149041668108) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 882803390747803698) (lf 3424585) (lf 3424585)))) (node (node (node (lf 872488965) (lf 878287698908119056) (lf 120960775323708) (lf 872488965)) (node (lf 105563922071696) (lf 7084387479601361141788) (lf 105563922071696) (lf 105563922071696)) (node (lf 14832771269) (lf 122608700391484) (lf 14832771269) (lf 14832771269)) (node (lf 16577781975) (lf 828743699323617300) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 864786790262095907) (lf 118761349513298) (lf 13624500363)) (node (lf 131403384971431) (lf 9298023799943902789678) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098997070428668052) (lf 12818677864) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974959) (lf 990883184735125542) (lf 974959) (lf 974959))) (node (node (lf 5570453523) (lf 8043483056850111528976) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 1004413776705437704) (lf 31339772813337) (lf 31339772813337)) (node (lf 106994141370981130044981282) (lf 936849886690082824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 945864778902454320) (lf 3227943) (lf 3227943))) (node (node (lf 14698111123) (lf 927837185984806936) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 860288695306485802) (lf 1564847) (lf 1564847)) (node (lf 16040943823) (lf 1098955282677366796) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 118759604322360) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617319431) (lf 85764256006168) (lf 909834884116725828) (lf 2617319431)) (node (lf 127005338443943) (lf 9298140883638609985564) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967755) (lf 1004413780731969604) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905641107641) (lf 7305793440084505690132) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 86321394720901) (lf 136352529055796) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 927847081589604404) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 6124985639985762959368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445859000902036996286) (lf 93465736609834) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 29139004497941) (lf 8043564121643404345360) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 1004411577950584844) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 972885280778911752) (lf 7852630117) (lf 7852630117)) (node (lf 3309875) (lf 13959528496) (lf 3309875) (lf 3309875))) (node (node (lf 85837127537679366701088780) (lf 1135007169977434136) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 122608700391472) (lf 680003) (lf 680003)) (node (lf 7852679219) (lf 76972793757708) (lf 7852679219) (lf 7852679219)) (node (lf 3539297) (lf 7748542339243313807416) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541129293831) (lf 117660831105048) (lf 1098986069003403332) (lf 22541129293831)) (node (lf 57727112241161) (lf 7084369471799921393704) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668770955282) (lf 108864469794886) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599003) (lf 118757188763668) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956871) (lf 963877535526600768) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299827) (lf 9150449851752004452406) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675162) (lf 7231871349203642138632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 1098976173398310960) (lf 3244301) (lf 3244301))) (node (node (lf 5838659603) (lf 9297996761853464100880) (lf 5838659603) (lf 5838659603)) (node (lf 94902964506261946789871642) (lf 1004410478975811604) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15503777959) (lf 972892977360420872) (lf 15503777959) (lf 15503777959)) (node (lf 3309885) (lf 134148204101680) (lf 3309885) (lf 3309885))) (node (node (lf 221207) (lf 6420223628153316507676) (lf 221207) (lf 221207)) (node (lf 127007486173319) (lf 134153237332016) (lf 127007486173319) (lf 127007486173319)) (node (lf 2007157) (lf 990910674673303564) (lf 2007157) (lf 2007157)) (node (lf 3482023) (lf 990893080339775544) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 990902974870536252) (lf 1106053)) (node (lf 2214830097) (lf 837755296490618908) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 1004410481391730744) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147495) (lf 945837291111579668) (lf 8121147495) (lf 8121147495))) (node (node (lf 1006739467) (lf 107213658423336) (lf 118760812675146) (lf 1006739467)) (node (lf 15771984011) (lf 6863008546213539004462) (lf 15771984011) (lf 15771984011)) (node (lf 16443482329) (lf 122609640243282) (lf 16443482329) (lf 16443482329)) (node (lf 14020088509751603462204) (lf 801732000116785190) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 114908697043081) (lf 963849490866044944) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669491) (lf 1004384089891045384) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 1098953083654111240) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 7248248880) (lf 3391773) (lf 3391773))) (node (node (lf 3959660571) (lf 92362466721816) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311925) (lf 122609506500646) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772246187) (lf 8117315066942334484492) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 118759202029618) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 79169333919760) (lf 120953259130940) (lf 4630618117)) (node (lf 1384581) (lf 7600923335263932383260) (lf 1384581) (lf 1384581)) (node (lf 120960239354052) (lf 14967046204) (lf 120960239354052) (lf 120960239354052)) (node (lf 66528440393833) (lf 8117396136133673811988) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944059559941) (lf 1135014320159031342) (lf 1098993765584830546) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 9298140893534214635566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 134153237332076) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105583) (lf 93462515286058) (lf 2105583) (lf 2105583))) (node (node (lf 14161191059) (lf 756683905725431824) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 122610043125768) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 882780298319200264) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 108858899480624) (lf 3162411) (lf 3162411))) (node (node (lf 8043618171440365453450) (lf 1135002771930857496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 945860936517435434) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040714415) (lf 7453313345080875483148) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 1098979471933276216) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 92363473354776) (lf 114362363478084) (lf 9597689991)) (node (lf 100617059360903) (lf 6862972514117985091624) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 1004423676336767044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445854497302812229816) (lf 882786898073387028) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187981) (lf 878307492667850806) (lf 1187981) (lf 1187981)) (node (lf 133603213631667) (lf 1135012667535654964) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 666607515668217864) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304157634752) (lf 118758665158698) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 10182836929063844724740) (lf 837748699420852240) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136902151184567) (lf 105012756545548) (lf 136902151184567) (lf 136902151184567)) (node (lf 2007269) (lf 9002893888271801679880) (lf 2007269) (lf 2007269)) (node (lf 3424565) (lf 115455700910128) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 927847081589604376) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 13960208432) (lf 1728707) (lf 1728707)) (node (lf 8255332403) (lf 972885281047347212) (lf 8255332403) (lf 8255332403)) (node (lf 3309923) (lf 945870283305795640) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13745036271621) (lf 138551552344088) (lf 990906280519106630) (lf 13745036271621)) (node (lf 57728185999369) (lf 9297996775047603634216) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309248211) (lf 1099000917913403462) (lf 16309248211) (lf 16309248211)) (node (lf 16846250203) (lf 990873289130475540) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706443) (lf 963883583041880142) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864341) (lf 9298023806540972556346) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369947) (lf 9002758780282980319240) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 909828284765110320) (lf 3375377) (lf 3375377))) (node (node (lf 12282159239) (lf 9150449830861283524624) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 1004418175557320724) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8121032805) (lf 118756383490056) (lf 8121032805) (lf 8121032805)) (node (lf 3408193) (lf 828760194950823986) (lf 3408193) (lf 3408193))) (node (node (lf 1319067) (lf 7084306414808068325404) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 105015306321970) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13724936103172250681444) (lf 990868891083964428) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3228021) (lf 1098979471933669432) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 14497218620) (lf 1138823)) (node (lf 4362346521) (lf 981870486713958428) (lf 4362346521) (lf 4362346521)) (node (lf 15772377291) (lf 122610043519032) (lf 15772377291) (lf 15772377291)) (node (lf 7986798647) (lf 81371108605972) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885804043) (lf 1116985074618007587) (lf 14497218664) (lf 2885804043)) (node (lf 1400973) (lf 9297978763947629002798) (lf 1400973) (lf 1400973)) (node (lf 16443449493) (lf 14497079404) (lf 16443449493) (lf 16443449493)) (node (lf 140754468946164) (lf 91266713354278) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 7674566190327676371080) (lf 6198808649475800924176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7010591510958326464662) (lf 860285394489851912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623073824) (lf 972875385174114312) (lf 23623073824) (lf 23623073824)) (node (lf 3522845) (lf 114362363183152) (lf 3522845) (lf 3522845))) (node (node (lf 3959644171) (lf 963862685005709336) (lf 3959644171) (lf 3959644171)) (node (lf 11658900734477227950108) (lf 105014501376038) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1639378441399517284) (lf 882782497342357516) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440975) (lf 990889781804892210) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1122437) (lf 864770297587589136) (lf 134148204068924) (lf 1122437)) (node (lf 1368103) (lf 9298023790048298139676) (lf 1368103) (lf 1368103)) (node (lf 120959836651660) (lf 12818645052) (lf 120959836651660) (lf 120959836651660)) (node (lf 1693419988264583224) (lf 882786895388966932) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1206980094371930122) (lf 105557411659811) (lf 134154915053672) (lf 1206980094371930122)) (node (lf 3288719377) (lf 927841584031383604) (lf 3288719377) (lf 3288719377)) (node (lf 119311441748167) (lf 630578718649188360) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056431) (lf 990885382684278826) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 7895963147455695224848) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542185) (lf 105012488142856) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990891) (lf 945830694041911304) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 990902974870536240) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 113254932578328) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441922744) (lf 122606955888682) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944113) (lf 8117396131735627300876) (lf 7449944113) (lf 7449944113)) (node (lf 3244381) (lf 882806689014251576) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11208351879) (lf 4496719896) (lf 945863681135755332) (lf 11208351879)) (node (lf 1035923583082487942) (lf 9297942731852075089960) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092016033906830) (lf 107764958199876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 972888580119150612) (lf 2056315) (lf 2056315))) (node (node (lf 1286285) (lf 1116999922186387510) (lf 1286285) (lf 1286285)) (node (lf 133053390700723) (lf 1117010363385823284) (lf 133053390700723) (lf 133053390700723)) (node (lf 12765696388745191374922) (lf 936830095480487944) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3227907) (lf 97860561813552) (lf 3227907) (lf 3227907))) (node (node (lf 10537312389) (lf 1134986279256490000) (lf 10537312389) (lf 10537312389)) (node (lf 136352328261814) (lf 1099000914021089292) (lf 136352328261814) (lf 136352328261814)) (node (lf 7986815079) (lf 891787500258377736) (lf 7986815079) (lf 7986815079)) (node (lf 3522871) (lf 14496366640) (lf 3522871) (lf 3522871))) (node (node (lf 720662262378037388) (lf 1135012667535654936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613957) (lf 14497079344) (lf 1613957) (lf 1613957)) (node (lf 16443662547) (lf 972886380558991372) (lf 16443662547) (lf 16443662547)) (node (lf 3244397) (lf 1098992670636671032) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2751602697) (lf 85766403686428) (lf 990910678565617734) (lf 2751602697)) (node (lf 101716168335497) (lf 9298023796645367906344) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092909203) (lf 122609103339594) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072701) (lf 765703199339659302) (lf 2072701) (lf 2072701))) (node (node (lf 1187857) (lf 1117010368419266646) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136852) (lf 9150512907644345892928) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1567320846287716380) (lf 801715503818473480) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3490065) (lf 990893079265738800) (lf 3490065) (lf 3490065))) (node (node (lf 31337759301641) (lf 756690501989793816) (lf 31337759301641) (lf 31337759301641)) (node (lf 855786745484361882) (lf 122605479460884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 860201) (lf 9003001974662858768392) (lf 860201) (lf 860201)) (node (lf 3522881) (lf 118759201669170) (lf 3522881) (lf 3522881))) (node (node (lf 1826977) (lf 9150341751067296202780) (lf 1826977) (lf 1826977)) (node (lf 4765294601) (lf 1004411580500721714) (lf 4765294601) (lf 4765294601)) (node (lf 13724936101522781798452) (lf 1098955282677858316) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3252619) (lf 945863679390810172) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 107215269134371) (lf 134154378182716) (lf 1597579)) (node (lf 532513) (lf 7084369465202851627036) (lf 532513) (lf 532513)) (node (lf 14832771275) (lf 122607895412792) (lf 14832771275) (lf 14832771275)) (node (lf 16712130775) (lf 7231925398996240449556) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 95662008336430) (lf 1098999269317050460) (lf 11476770955)) (node (lf 26941189316623) (lf 7600923345159537033262) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443285653) (lf 122610311299164) (lf 16443285653) (lf 16443285653)) (node (lf 140754468896988) (lf 114360350212134) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 936836693155217544) (lf 6862891436130552741904) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653868811560468630) (lf 882810539452432392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 9002812823478508863496) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 107759119401008) (lf 3490079) (lf 3490079))) (node (node (lf 10537361547) (lf 95661001654296) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 1099000915765919782) (lf 516143) (lf 516143)) (node (lf 909391) (lf 945832893065068556) (lf 909391) (lf 909391)) (node (lf 3162451) (lf 891813885987225656) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1220741) (lf 963877532305375248) (lf 8117459212916736180292) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 9298086840443081441308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 134153237332028) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775554745) (lf 118757188403220) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731940491) (lf 117660831105076) (lf 1098999263142969436) (lf 9731940491)) (node (lf 1466419) (lf 927843783054671924) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 8117197971152999383048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023647) (lf 828755793951522858) (lf 2023647) (lf 2023647))) (node (node (lf 15944596496403) (lf 6715398548333900709904) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279119913) (lf 1004393985764278284) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876069) (lf 74774038937608) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 115462680231984) (lf 3522863) (lf 3522863))) (node (node (lf 51129237020685) (lf 138546787024920) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 105015708942384) (lf 1597507) (lf 1597507)) (node (lf 202317522337840) (lf 891789696731414540) (lf 202317522337840) (lf 202317522337840)) (node (lf 3440993) (lf 8117459206319666413624) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13356032135) (lf 105557411520536) (lf 990899677141106756) (lf 13356032135)) (node (lf 31339370061863) (lf 927833887449972776) (lf 31339370061863) (lf 31339370061863)) (node (lf 63228026216531) (lf 122609506762822) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332443) (lf 114359142252564) (lf 8255332443) (lf 8255332443))) (node (node (lf 3154255887) (lf 981891933633462330) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286643) (lf 1135043453861691444) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733373595) (lf 666607518621007880) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 118759201587248) (lf 3318163) (lf 3318163))) (node (node (lf 1677910023) (lf 9150404794865009737744) (lf 1677910023) (lf 1677910023)) (node (lf 33539064487979) (lf 122605479002132) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 990906276358357000) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 120953527566384) (lf 3391803) (lf 3391803))) (node (node (lf 990878240020267148) (lf 1135024762163740696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5302181895) (lf 12818645040) (lf 5302181895) (lf 5302181895)) (node (lf 16846315731) (lf 990906276626792460) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 990910677626093624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454789) (lf 878307490923020316) (lf 990900776652734534) (lf 92918464454789)) (node (lf 32438747488267) (lf 9150566937645734903848) (lf 32438747488267) (lf 32438747488267)) (node (lf 16443449555) (lf 13960208488) (lf 16443449555) (lf 16443449555)) (node (lf 68727329366109) (lf 882796790993518630) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26939175837705) (lf 1135043458626453624) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508519) (lf 9150566950839874437184) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353243) (lf 891787497708060680) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 107756703416368) (lf 3277077) (lf 3277077))) (node (node (lf 10330320810210796666888) (lf 837755296490422296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 1099000914557960212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 666609713886167052) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 7305793456577180106802) (lf 3260741) (lf 3260741))) (node (node (lf 1826971) (lf 6862972507520915324956) (lf 1826971) (lf 1826971)) (node (lf 180324605132808) (lf 1004423675128807474) (lf 180324605132808) (lf 180324605132808)) (node (lf 16980549875) (lf 765693303735009300) (lf 16980549875) (lf 16980549875)) (node (lf 3449251) (lf 107759387836476) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p34919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4572281c50321e10aae1d382aa88af144422b44e38a1a138a20dc3cd083511462888450889f144422744558a22115218cc3a506310c761d2831c863f0e9418f437f87460dfa1bcc3a306f10dde1d1837688f30f3c23c43f187960fc2263c50f098d131628784c48987143c2614317874a0c5a18dc3a5063543ae1d190ea87e70f2c1f943ef87960fba1f5c3cb07d50fb61e583ec897f143c25f44c18a1e13021dbc3a1076d0ed61d083b489d7143427544e78a1a139a272c50d09c913a628684e8a3e70f2c8f9520b8a9e45fa904c223230944ae287912aa2730e9489c5207830248163df87078ffe1c1a156c25304b21584156471b8e3607b2380c7b90e02053a901c5330c111cb63ff872c8f5b1d543e287ac8ea71ffc3a95201850a0dda8ffc1a103ad47f61298255001e14a411a51fb8f021fca8fcc223077547de8c787f2a3eb159432651f380be159c1f951f181e203b401151ef9c263c2c0de8da2a1a706a486951ed84220e0c8f5c18f03911c5e10987c703921de438b51e9843e475a8f3c66906f147963df87fd8ffe1ff28f1c0cb03bd478669e8cc1037a337a659d1e123c607040e18cb2a3c733740de8cbea3c3333c65b81bf1a75477e35686b50d29477602991d30046088407291db833e08228ecc19f0182075a8ebc51722b20ec28eac3cd0b1e14f21bdc3a306f5474e01b8053010147462c080930a4e0a043e887398ed61ce28e7c019010147360298258a39715942b086c6a3930a141bc42c9845a0b228e3c2b715494716334837aa3871604115914287731b2c1dc510d806a021a39dc5bf221a1cea8e0c0df05490df61d1837ca37f0e8c334837ca37b06840ee51bb8bda1a2a8dcc2210196046a157c3a7055d46de1d08223076946d615591b38b5a16a429e51b18456024c141503da36241641fc903ca3630fec1fb9078a35f36d40bd8d84a35b09cc18d825aa357106c2238438a3532b9c8d491ab156a0d1c55c51ab865a0cd456651a995ce26f44d8832f1369469e01f8158a34b1ad48d1c6ab0ca5364613682611b2146866768d0d04c635e28cfce7f04ce3c7a882c3c50b0644148cc519d805e46528cdc3a30baa17641bc51998456027414151978bae128a8cac54907a51e063dc8780a32715440218234a323153c304518f8f721c028c6c3490be9462e3c187038ed61c0a876c5310a6619d2399c56721d91bd6365869a82cb08742d0839f01be0d743dd87c110221f9c38c873b101e1bd43f29189054a041408385bd0b7e09f42ad80470126009c2c0854105061cdc39987b90fee1b743e58727001a149c11f81650c2a07b435481890cae0df28c4c5a1073e0adc06f82a2a30f03a408d51858d960eea8c1c2250775441e2a39106a3030f2c288850f07e51d0604e8280823f20143a04119823e07cc08c517f807e08d28bec2b10572250a8bdc13908f10c1e1ce8306a2af0e648ab51798796016407a83f2a2ef008c87982d1063545d628790f500460674104517390221cea8b8c519038e45be3de916d90161c3a8b5c6650cc614f28b4c22501d204728b3c5870b610ef61d086cd069e0ef28b2c3a10779458e112811ea2c3064426d515f8b420ac42df44538a2203d4229515d8cd611bc273515b843e455c28c91598eea1f0e3e287c2a2af087c1d951558076445401151538cc2066c1b551518a1a0e8c33986c6a29f08d4021803f095545362f1813905b1452e07481e1844a04520efc1df03de07828a1c5272286165a8a4c2e90246054289ac0a30a6a14c414a81a50045195689a8fe08ca319543568650a28f06c40ac47058f52204438251458cfe165a8a1c7d5100a1f228a0c67f0bed44fe07b8082a26b44d47f1513d806e020a7dac3f51f6944ee2cb877d0faf1fdc3eb51378d0217da397d1370e5d1b6e36d87f10bed44e6315817306351e2e3c59137900a1dea89ac5b91de944ce00b8011010544c62a5803107a544be2f0867305b544b60928150a25718ac0b984c2a253084c0f685170e3220443dd46ff8fbe1bfa893c78b100a1b92892c1bf0175448e31c91218e121f14400511f83e607c415786bd0639022e33384e68113022c0078088a23b0c4488dc05b04b1446688a8158a22f15fc2cb5115825604a410451138e8220143f644538b5e114a888c3a705591a7e28885af08ad1a7634e86ab0d3d443e2888452a21b20443f0510b8fda1e16402878a8da71b4c3c25109900a1cba883c6810b2d1e8e36d87a28e8b1b6c3a25105881a440e36f8736a203165c87fc78b100a1f523c8c4291e091c96403872485530e9c15446df8dbe1e42398c725100e1cc2391c8050e451d6639188050eb143f63fb8732a1f7042487cc7c121ef1f9c37a50f582da05c401150f382de05ac01143bb87420eea878c6670346139a877c0df0566041a876c05f04b143ae11183ba87630e641d850e9825a0b62873c07d00fe008a573d0e515ce0d0419489c095cf4394573832713a9439619d832306722712871cdb701fe34a2870c12d21bf176416c50dd83e207e40ee50db8a8618cc2f750d983e607ec0ee4d5387ea0fec6a950d786160d5a86ac533059e096a869c6b30d560a2c1be50d1905620ec15b88aaa19f0ad4866c2bd1281432e19c833b10d920ae15a82bd1055432602b805b0411431e15a82bd1291431635886ab035a139a861c21f075d) (ReplayFast.packedGroup 6 0x43640c481a322220abc56d827d09b2136c1b785d1012a4b642de86870b82166c2cf859d0a86103496dc6df0e3d4b66785868104e6482c7b052d7805e02e2966d2cd15154b5602a8082a5a7163414a52d18ce20df2966c9550dde035c96652cf81564b36965851aa3bb13b427791dd03b94b2e3dd9173231209f414c52c981be16848ca52c787220ec2962c67306f94b0e06f82b302091bbe4aa8a190dde298c15d820f137a01cc044929519f6070c0de8d071a12124466552c1850a1aac357837d03f649c2950c7c10fca43dc3dd91730576037c2d0915f100a099c08346ef92aa4a84566825d25661bbc56f528589da13c434d866715b51bbe4aa820f118a230c15e928507062b0c95d8a8b01be05948cc81c309e2041456d86ef035a45cc8df827d23114aee3348285237e0a640fd842b24e21abc34d52b3841e0e4427a927aa54326f49598adf0d964a841db52b3a56607cc0f7825d041e13d495d8518a5334a640c252bb8f761d748b988c511864aec960838b1586059495f8a8a82cb0adc0b252c189ea3c2c15b8a8b25722b0c95fc285257b49c435b837ca57313d40c7923d01564ae295dc42b25720e2c5618299050a09f48c48a8aa5730a6413e918915160a1456192b7831e4ad632e836ca5674a8c1da52b184f20462957c7890f811f3e3e792ad8f5612d2955c4e915b54aa603a8106a4af068c92b52a7a51a2a2a952d22f0b794a8e4de92a186420d3455c8161253f087403a929d8a3648140c2529b81a6055c0ec529982c22ae2379c7070de54a5e4de929580ea0424949d0f90a354a468c491730ddd4a3e92e83b0a51b03a4117928b864246a412182a9055e0a1c35e9289a1e60c72943c0e308854a164aa82bd248e1dd43e182110a354a0e33984eaa503062c0e4527f819202fc011527d8c3205a425a527b857a475a93cc617059148de2cf9236a4ef038422183f90b7d49d633681a505a60dfa939c0e924e30a14888471ba2da1c6a937c19b0cc20db2936c19b09b549ae07491b8a4d3036407582a30b4a2b4a933c343137949960298256a4c710442725261841a26f292fc1a309d149763ba925b8f86146a92cc19109e6196c26d5257882213a291ec213247949069208440a4ab10442295253842a26f2928c411249f06b433984e8a49b033c08d524b86da09f4888524984261462923c211076148ae22c922aa48b03a48885243806e08d2920c405086d48fe0df8e14a47b466491dd16f039548e63e1873ca46f03842205235a45e16fa919c59f07b6110a900d201020948c63bb87eaa45f489c28d522d830e1c1c3df851a8e131c243ba522b95a615dc2cf85bea4531464913c7c30fd145f68be8106a44b1e5437752238b5e4442910c7950885487e083917d0b7d1c4e87b8712a43b00dc043521b88ba11a456d92198cb6136290bc7f10f7948568cc9213a1f2041a900c0e115a51ce639c8720a3bb068c56d51d18dc21eea8e4c22322c947060278051041146d60aa8022a35b1b7438f50fba1f646628d5c1ed0fa1465608285bd22fb1be43f55177802e02028b8c0e1020d456e27a8516a2931d8c3e351458272178c16d51419a1a152467e51258d16151c34641658746059288fc27523b9441611591d0a1df0f348d550c3a35a095a40cc3a522ed205e1d391b4902b084c8b84813805a4492408c5472281203e2a3914490170e648ad480987464802403c09d220920161cf91c08fff0e9c8e447f7857645f23f3c3c123291d062c187408f8b07d488f47b9806245221d9c39907650a8e1cf82a2850708ac141428184560a023cdc21b21dd0c261ce8308847f08a411f423d845208f2120c22904810a961cf82a4881b0f142064305873a0c12181c39d06050da61cd8368859708b416547798732430a1d7c399075d0f4e1e083d288cb0f1c23243e187860f82230c3c708c1118e1e384628e3b1de438e47778ef21dda3b1c7790ec51d5e3bc87568e7f1de439f470b8ef21c2a37cc7790df107b63e281ec8e2b1f1438a476b8f8a1e6a37bc7c50ded1c263e28708801b1dac00647698ed61da2376c76b0dd91b8e3b586e28e931dac3a446dd8f721b72375c7b90dd51e963dc87a48fcb1f9c3f247998fce1e623c4c7e70f111d3e3ff874e8f571ffc3d547878ffe1e1a2c2c80b0b091fc640588088f63202c3d8475f90161d7a3a6c80b0e991f3640887cc8dc3204437047af90221eba3d4c8110f511e5640887948ebb20443ae475190221d423efc7df0fe11ede3fb87b68f1b1fdc3c646e78fee1b9a3adc8070eb51f2640287c88da32014368479f900a1e7a354c8190d511f4e40986a88fa3205c35447cf902a1aa23e6c80f0d5116163e985848a4f1f3429347cb8f96149a3e4c7c90a4d1c863e885268e3f1f3c29341ed8e3e07b238ec72103d91c6638e81ec8dc31c640f6400d8dc2003236ec6dd00191b6636c800c8daf1b5c00646d58daa0032368c6d100191c3e10985190f7a202c387818f0392202432e868b0f7620443ae82e906d5484620d920f888a10e21b7c39b06dd0d9e1cd836686d70e6c1b5436d87360db2207c3c5081d102e1e2840a88cf0f1c233520d843e145a8f3c3a323cd022e286808aa3a709d48e943b987420ee28e2c3a32389466610e8518a30f160c8cc517b844a461a8aec5e322f544c61e09130a2a70e6c8a950f18a1a)) (q (ReplayFast.packedGroup 6 0x49a4355838b04fa2b0a3d8c7b10f792b4e38a877492ab038408248c3a3b22b344aa8ad3057a230a561c37d1585230e06b81b51e0a2b344638adb1516230c561838515be06d428581df08723ad624f869c95b706d46ce9253259d2b4e8ec8acd12aa0af450c91d9159a255492981b51e0a0e441c18adf1586477405591e315160a1475a91bf03f606b40d4911115b616642d485af08362b4c79980e1080e461c082919522121bdc3ea87e90b2e15042df51e392aa28648ec8acd036a3c141c88adf23ba02ac92992c321ee1f040da8f0507062b0c1c88adf0a3213b427881c115b638340d6808b09161a728eec1b51e0a28646ce81c30a0a3d0a8ecc95523b2088c90491b70642494c8f182bb14c60d3455c89bd073a058406b8adf23ba46643df87bb0e0e48040da85071bbd480607c80ff0dc205f40c4813d03ad478e111920901ae2b7c8ee81b50a0e3d0a8ecc9551432480415d8a6323b202ac942928b15164aac5619253036a466494691e2a5574b0414283bb03de07cc95e52998d6e49c28f1d1990f7606d480c923d253206240c8818f23c62b6a8ecd28525162a2c15d8a6325562b0c92981b523324764946c7bb256a1ebc070928d15a54aae96092ab257307cc1dd52b58736063c1c586e115be1b2c4de83b702c20d3455c52aba5820a141db8273055147668cc87bb0576298c9458a8b036a370480c80ff1a6a4a648ec827903e60ed294cc75d22e609f41428ac3031e4ae41b68adf0cc213fc56d520194324a2c545929925162a2c900928589ea4a12900c0ab24a606d48cc8f430f82109487b845324014a660da8f05143236740e181bd23323d0c70687bb0f2a1ebc9468ad30b3e03842208405093610ca946c4530b5e03d4202841124e22b6c561866122c14a2e92981b501be0adc94580ab020a43dc3e0919922b64a1656f86cb25094a2e15b8f051b3a4b2c0e19198a4cf1ea43dd851aa457093c90dc2cd0045478e9628ac2a3b309d415451d7856a2a2c2dc8299050a09e456183831f5545d60ce819f21cd2f6614291be95af057c0ae82c90e8a1b62396c18f24551bbe031818484e306740cf8022836b06d410c89bc836b1bbc46381b523ae286411080cd04e22b3415c82b514c62a2c1d380e9022a018c03e807f137a4a3428d87bf0e0e06140c38163027a2b5c8ec917484e31bbc8eb8a19019a08849048adf23ba14643df87bb0e5a1e54377822107761abc8db8321019a11645698bd901b2038c08a8a8b00c60abc11b827714c615dc1384bd98dde08841dd86ad019a1164569859f2466110c56b83d917b2478c86e84c50902131a8ebc6ef118e475c56682b9056a298c545928d0a361f1c3bb877907060e4456192bb15bd475e377845915a6089486283bb15be1abc8ad87bb0eba475c06c81e901c6499c54551d78dde431456f915b0f7e1eec3ca872d08b22b4c2cf92330886110456b83d9080a1d748628adf09ea08941dd86af0d561ab45ec91d724362a2c0749267a5824444561827d24570e2c95a521b8f5e0e7c370815b2436131a8ebc18903224aaa5ecc0cf044a0eec35786ad076a0c845ec8a63056215dc54580e922960abc031823704e12f661128279022a080426288c588f6131a0dac6ef08b22b4c0da80d901c62a2c4628a1917b22b3437780cd25ba2b7c285869d23c64a2c9054bd98dde03341108115236e48241dd8adf0d5e4774157851904ee1f0453187e5245523160da80d90dde116456980e31516499c56688c517b22b7c95d8ac325160e0c53185771e19231637780cf09da475c14c83831189499e3778225218a0ed41dd8adf0d5e456c15787c10fca48ac1398a62836b06d492e9299159a0ecc37780cd0442231c96c90d903ba04540ce819f21ce499c53152d98dde033422c8ad309da142c28c8adf05321eec96c827d22e64b3454552998dde0334110845915a6167c8db920906422b7c8ee85190f7e1eec3e087070f2a1f9422185bf24560fe4531834d253226f2978c161030943161129184836b4bc450c86ef019e06d45668bd915be1a749798d951b460e0c278928503822b0c56d8d7f09164312979c6ef019e0a6413e8acd08b22b4c97992cd15164aec56183832516475c531920b037e15dc720528b81d22b34463822f25154bce39e91730f861db428c81c307612f6627a83911e1506d637780cf25e2286422c8ad30b3e460c35686cb15be13d48ad8f0b1b462f648f787bb0f821f1c0da871d0f2a1f940ad9233088616f456b83d90d02131424b8f60a5e32864377845915a6167c276842b084e14643dd87c10f2a1f9422185bf07ea3bfc78d8d97037a124470352ef8346077290fc57700ee487a976c6ad0d6a1a6a951c6ed0fb9230e95f81f325d91bbe46189550dde0af415d8acd14c64a8c8db52ed8342202495f81d7025a00fc8f852eb8c461b1a974c5a508814b9e336837b25cb177436352cd8b4a0a8a94bc2232379230e461895524a64a5a461c0ab12aa494c96686ef118e230c56692dd15be142c0ef90d90d3a00fc905928ba5164b8e92e83b2a5c3484421b52df8d5e0aba96ed2d921b24afc5618385251d4afe0d092bea5b313b48eb8299070a23161428ac2918702ac4aa9253259a1bbc46288c3044646dc90483bb15be1abc96091dd1586466432e87bb0f7a1f043ae87af0fe21f9428381dd03be) (q (ReplayFast.packedGroup 6 0x31fe2e2913697e70afc5f94c6b87460e9497a4c4387460e9c9cb4bc98c6617d25c0c095099e103a599c3f517912ca623f8652964702542064b1f9702310c58f8c6b169e4e940138b32963f310c5c0938d19062c7c0158b22963f31fc58f8b81271a2ca49d68bc89653320c5c0938d274e0fe42148b2899074e945c04b1f98862e049d28b1f16a6009c59b4b1f99062e049d28b1f00562cda58fcb1f1701310e5c08c43193a4eac6418b1f963e3142641c42919054eae5c0938d275e4e949d58bdea75f327462193ad8b7231fe628842918fd32766218b81274a31ac6288b3317be329c5a780ff18fe109c20e8c9d18ea15fc04a80b50dda1f744078cab0926324a635cb81274a4eb45c0938d18d60fe459b53ad97024e949c685b927572f241fc8b14a7531cdc3758b9a98872e049d28b81271a310c5914c67856e0af44d24c4397024e341fd83f718cd1ce633f91168b07160c39c9186963f4e3462193a5163d4e9e6218b1f87f22c7a9d2c27526b94e8e08792fca743058c991939fa24206029cec7df0be94da69b48a58a73718cc0da53998a6e1822591cb3307ea2c8a62dc01904b52fce1d183a518b64dec5f95397813e0a529cac09301694e4e2c780a705294e468c78150a4b709cc8bf4755a4b61d529c7c6bb03fa11f424684e6a71b0e941d3938b8ace017c12d538980aa0fc29c3c09d0b06103a9c2c09501714e0e1d183a50272178c16e53818fae165a9bfc32f065a4df28c6c5c702464dfc1648747023e463c3f6918d029d4dfe198833326fb053c8fb85f4a6f7176416b537987062b129bbc80f254602e28d8cacf056a2a325cdc09301712e5e2c091b097032e6c5c085b9172d4dd61d283a126e7191c1ab53719422283c1c28a1aa6df0cbc55e536d8ba2049c232536b937613bc4df5369a6d20cac19889b4a6d3263c1968a5ca6cf0e941d08354a6cb00dc9b1c54f04694d861d183a505ae0b54296935f802608d29aec3a5074e4d6e0298252a60316849805359871e0eba9abc39b0cba1f3223bc53307de11dc26352e58bc24b92346c65d0d19494e01191f124a54d562ff860723654d4e88882af0512091c29e53518c2218d2974c0e325d14b76277865b0426456c1c992dca5f7087407092fb0a354d3e066822103b94d360d6867309cd4d2e36486030c9d4d2610c807524594d1e07280e700454d160c793438cba0daa9a0c629063d4cfe277851892ab08744aa533d843a146a99dc22526730d4c999533789ea072a99ac1630c2212ca90bcf2d07ee3c7a347d2170d1d4cce3669164a6631efc3e087fd0fca18e435385ba8eaf1d5c3e35155813e4552997c213032213c491dd23b0a2d4cb619a932086130cd40b0861306114cae0e081c31b094ca60b984c6a64f13bc4c5532584320612991c6110c6d4c860b091b4826f40ac2dc9028826704dc0998208a63f15dc200529d8022005c04351b584324a72061c507253607740ed80c323694c7610b838f06720eba98dc3a30342082298cc1a106f9105e0d1841709d1034e28380d307ae10e2978c07525e127864f284ef13c14bde283929b25ee008a98bc5af01ea115298ad1fb0bdd4aee0b492ba8ebf1d7c3b75313843e0ec2936c66124d94c46285869a8edb086c8c491730eda0eca987c41b086d4c3687c8104a61706845ec530982d218640f68755060d0b16078824f055d0b0e16282c30db21e8c23351d1843a4a4c083471988d2130a388c16323a2146a0bec18f0736083c38881c501f203fc38c870702f91c46388870d0e0e1b8407d817ca5ff4bfc0d382d4a60f011c11f52c38b5e4b0a982c07503094bfe8a692ff05ad4c0e0a3820d03914c0615b85bca5034a040e452ff8bc2139a97ec03501050c5e0b58316a5f711043ccc7990f814be606b91bca5ef06740aa81d88e9b0b048a942f78e9a0bda97ac12d05a94bce0b984c4a5cf145c96ed2170d154b6623c84a8a59f0abc122824f06b14b2e8f882aea56b4ad423486b509cd4b161e783cd09c94b0e07a82aea58306140f58106a577186418352b588d21394261841921e92b7e0b08adea55b10640d584e8a54f00d4041928d80320562945d2ad0f2d4896912810695e3197432d8af08e27041c38981c8a4370d348b286ad0d5e486a942c4f924a14a0638a8760a4d31c1c38c5261808e156c8d6470f89ea1c3a929c2872221488e1cd875d0dc20dac0ad82bf0635480612182ab05521af4900521b84860abc900c2010639478e2b3805f07e1477614291d981ea488a8ebc0b523731bb43c151958506011c8bdc6dd0e6d050e0a1928095bf0c9c94f4adb8f1a1b5a566c063046e09ea561c6bb0d352a2e3388a63851a0df2463c3a325cd230e01a91c100451bbe90b8516836b230c3778221036a231c50cc0cb237204640fd80e501ce075c01a91b48ddf230c06788c3036a2b0c08c86ef218a2b3450c82b91516298c8eb82791fa92b0e37788c3019e4772377c6ef15bd2ae6145921a8ddf28643778ac303f607bc0da924d11851bbe93088c3019e1bbc5668a8b07220ebc3ba87c322b51bbe8ad92050ddd2a2e56688c705720ad49538a628ddf230c0da8119044a45ec1da8a8b06420ac4531834d137a2ae40b086ee958728649308ac3019e230a561ca1922b6230c0da87bb0f8e45cc3bb92c7159a45ec54588c3044a06d492691831e0a) (ReplayFast.packedGroup 6 0x143c0fb81ff0a1a1444246847d092a327c6468b7703b206fc3dc8c770fb3133c51d83db14811ee624a8b7708fa32342468c9f00c600b42578bb3195216043ec47b58b9e314c3da8c77083a32023dacb51166a009c2e78c53195a05240fb81ff0a1a0f1404a8c810f6a327c64a847d092a32345bb81d90b8a133c09281bf1106119c03686d98f461b623dad1f70b9f32b42a585cf005e00c45a88b77192a120464685c50f72306c3da862d195230e414b8681176617bc3f7c58127021fba3dccc950d62143c35f8321277d1ed60158b350d6207dc13c83bb06b51ece10c85170ec7479431c45cf8b9e18b428789dc8b9f32b42e785c50a960f4c3bf87df0bde32a43408c388b9f462c656854b07a61dfc3ef877b023e1e0c0a48b090a1e143464683cf22ba300c2e78b77090232522e7c5c70e06152c1e082e90f72048c2fb85f5041a06442e782cb059213cc26c838b02c21ecc3da87530ec61c741848097256d462e656854b07a61dfc3ef87830e06143c286918b191a0f3c8ae8c030b8e4f3464f8c9509022ddc17487b909ea17da9e6c47b1929462e656854b07a61dec3cf85c508ce04945bb918b279a327a9e4c163275b086498ad2070a2d462e656854b07a61dfc3ef845d0b8a32a4276854b07a2143c33f85ef275a12828c0c57f0f421e8c3c6877f081e00043f34c3f80aa4602205c57f099e102a5ccc50f0a224eaa36dc6db0efd243e61f878289630ad455744af8a1a144421fc0a70b1e106a21ec5d905b506de0168125078e462c8ce4149a79213b40a48c950922123423d848f262a2ddc6298c8d195a04942e291310ef61e7c233865b087a31dc8b084250f5e2d443dd81b70a2d10f69e48c95262a11ec646848f195a17142488b77024a123462991310ef61e7c23381910292196c3c280310782243c584850f0a2232042158b51195206dc04a840d087a31a48f98b9907da08a402286d0887b12c4257843f087a46aa98ac491091a11ec2478b7718a632346568031226204948c551f7884e314a0a4d3c90292278e2478c9482934f2428285071316084c28689e3279e2ddc654890f0d621afc656854727a618b4325848d08f647dc6298c8d02921f9c22f9314a7a74f24276890f13ca184464a851723ee1efc17793d18ffa18e29e7d3c9279b124464a51f7891a11ec6298c8d0062152c09285c523ed4f2e24b8c94a793327c9e0850d130e07dc0ff80d703b94f1e287850d275d4f16287850d0a220fac1f68531002e106a9e1c31f06ad4f0635c86b10d3547de0a789dfa3ee17da4c3c98709e213d44f149dd899632524edd16515cd243e358850f03ee14344878c1b13b64f0464f84ef13be4f0c30189dd13720cec8b289d0a7871ae43588698a783243c358850f0d7e325424793bf8c9a132a966c0e325994ef608a845aa7772f8428c518ba316052a9dcc1250b8a46b29dbd19917c3489c2df49a98fce46e49bf46d78dce1b5a4cbc1e30a35243e28789a9132e1ac45f082bb0572243c8c189d093532f8436182070a1e09cc13c8b99055e2cd44d493b7053a2d4414b8bb2a76f02ac103850f03ee018c08a80ff121d4ed60298086a76704bc23c53b1825a469a9d7c3cf22b94eb631684ca968f2d1c8f98b3ea75701541f653a78ce606b41be45cf8b9e19741655327a3ca145a4c3d327130d4e9629284668dff17342e8836a8dd3054437f86e88fb3171409281bf101e1f543ed87d90f3e463c3ef84650296058c2e28125037e20440a582ef23694e5e3d28746a7230bc40de912ca71b199c27153838a6609629bfc09501694ca60d184ea881b02542bf840c98ff0bc463f81bd0fe6463c896507b87f241ea880c30b04b132be33486969957156c9834c9d8e4a1b52621c30b05b130fe381814e985b18ac9944c25812a15fc880840c98430a2c0d4837697e70bec60e4be3824e17442334bb980120b2a5d7c5810b2d2eae3bb880295e72bcc2788a2c97531f7c3ec4b7d85961d2439047658596047c3b24b7982a22d9637f877f07a5025e1148097009600325a9c3a3074a0e845598ab50706283259dc4cf08cd2c7636886fa919332743ed859684772c7c1d183a5074e31ac64182d505ae4d8400e8537052a08ec5f98b7d177230fc5f3829d0be2308413c8b3b07f632aa2f8c3a707420bac9cb423b98d6320c5a983a507460b5c29b83a705aa007414a8b1d16ca170c090938d27061aec359869704762eac5d78b79175108ee1778b1f0b0208ec3408c250be20a745e045f180620bbc1d283a707422a149bf8a8884772c7c11483a5074e0e845468acf1576232411d832f0f921fb42f84b65963e1aec35983a716b61a5c5b28b5d05da30b258ecb5318d62c745ae85b916e92c761d183a505aa0b5c29b83a7003a0a54090936116a6320c9c69383163e1aec3598b1d17561a5c6128be3178930b6340829d15192c7658f86bb0d660e9c34b8b1d17a630b45d78be3853a0bc43408a8c963b1aec359869716f2302c13c8b1d07f630da5bcc03107460e84178868118fe2b1456787f307064e425a9cc83195e31ac62b8b7916a64e9c60e82ef163e0e8c1d283a707420b5c29b8c43176a30ec9d28be2a74f4d8413c8b3707f6329a9d2c29d272f0eac544538da71a152c2a38c56a71b0e8c1d28bf30a924dec65751378b860b5a64ec7812261320e1d183a526f5)))) (q (q (ReplayFast.packedGroup 6 0x15b6092812316ca14742f1856c95d7143c2888aea8aa72e642a94b658a1e1434090812508f21472587c50f0a1a17142e3851d22ba15b22a9cb8b0aa614a413a92428aa71ac435f8c3f1716154c2b68b0f16aa12c45b58b350c9a1556177939a8aa730fc5c5805304061afc15f8553063609d412c4553987e2d92042c5530ab615642aa8b11187e12c42ad85590aaa2c440428b8b16d62cd41788c2896d709d49b24b6980320b622b6c50f0a2215b22aac5590ab62ecc5b483fb0aa92da62ac855b16d22d545b5849316692dae04282ef09612da62a98b690ab2156c5bd40858ab615640428b6b0aaa154c5b48b7b96de2e2a5b9c1c10d061ed25b7c27323252dae2ac855b010a154c287851107f60fac5888b6597162d1e13c803727692c3e5cc8b8b04ee014c8804aeb985247cc5c3456d97ee47cc5c14085961e156c2ac8b5516de4f1c0428b11096200a428e812516e514762878511172247cc63040858d62143c35f93bf16de2dac2b684930aaa4f1c2ac8b9918c2021409285591732123c575851d02a20704614451d8a3a2d92042c0250ab615645cc8b8b00a612c413a802d168e033c0424b6f8ab615642a982030d7e0c6c5b5856d16de2e2c5bd802916fe2c925bdc55b0ab22dbc5c582030d7e0c6c2a98b7b16ff09d48e64b7b96d615b42ac855b16aa2dbc5fb812316222dce0bd85590ab6147429183fb029e15548c784930fe62f2459a4b6f8aa62da2588c50f0a222c948f98b1096d7125c358850f0d7e4efa5b4c50f0a220faa5aac50f0a2230448f98b84968f143c2888b4693c709dc8e6478f84560a743a0467b86160b5a258c9e3090b052433d84b1090a15042a2842d18b11216258848509223224258867b08562d5462f83c708561274287851107d6154c14b8c85190e30ac3c78bac96ab12c4248849b168305241fa8c4c8cf7059c33d4583843a43ea258c6b90d621a6c4f1858309612c262dc8bc28cf705245aa85b91681160e2c1867b092e32646178685192119ee6588ca50d0a31022c1c5830cfe1a0c61e458399421a0461944b193c6059c0a48b6b0962160c2dc8ca089631b0c10386b103ee14342dc8b55052e0eec88884b11601160e5b5850f0a1a16e45aa867b190a0a5c2108c3d176e31e45b4822b078a0f3c8ae84891612301c62c85c306be15142c14b6d82c60ce4384c1810e120eba5b5cb4117ca2f7414b854117862e8c5b58bcd08422f425b5c581222e02743ea91090f0a461c207835f099e2ef49e38bd496d331e42678c8e82cf059c2578b6781560a625acc67f0bdd2c3e2ad85591765135626a8bc6960f09748c9467b8a1e14442ad85590cf513562dc8c58886304b40ac416782ce10c426a8149005e2c1c24d802f0e252c1e24d8c5889ab059c21884d509223262520c3d3237202e226ac43102ce052426a849d13bf16e45f447138b722f1a26ac1670862124426a857f18e113560a484d50b722f3226ac1670862124424d8149090a13b4055820703ee144462684d50b72018c9de8bd089ab02542a083d30ef61e0c3be85b90f0a1bb43eb8bd5081a103c9bf80b9220e1354070820f0e2523e63c2840c8f9f156c023826704791e3e2e28681238519ee63691f31739173e1fd83f518be2e64595443182ce173c2188b6707ea05222e7c16702922da45cc8b0f08620fec5b34431884e2db20b3c14913be059c5b98b6b08622d9c2e78b6917320fec58745cf87ea2d9a2b6c50f0a22156c2ac8b5923e62da2218cb7f02922dc42a1847d16de17142b68b690ab210c22b6c50f0a220fac2a98431801615fc5bd416793be10c42e7867b0ada125424481490d621afc325850d160e326c64484cf11f21e3c0b3456d8862277c2e7867b0912052424a8c9b0a8632242e281490ada002c3c7c57f193119ee24a8c708aaf03848e8400b899e0f145c0878f0dbe1e8c38f800b08cd155628785110ab61564230cb8923e631120b3c4cf0b8a150c1e28b810f1e1b7c3ef87a30e3e17bc23084670aaa155c2ac867b02ce1f3a36cc3c51482049c36c4bb38a1e14445c991f318c52dde01a827727692cd62878511173e47cc6374b098a1e14349d9443193be05246528b351612313c2a183d30f061bb4639809501561444218845b01ee02d25afc50f09952d465cc8c64966b00bc6278b09892a3242575c50f0a22156c2ac8ad1972a47cc63249df93be278e4f18b7a9483133c5f149e3829216e45af49df893e173a441c5d90f7304b416d45cf815610da0a4c5cf13c629044418c5302922d441e087b9233a32a23dcc14915a2327c5bb888318a62d4401787830dda277c05c8bb3012a1ee2568d3cb0b9d29062e78a4127962dda520c14916a2173c0df89e3193d28ee13c924293bf05245a8888318a600bc0df8b9a88c72e6c8dc87e68293173c64a847f091e323464f814908c6133c4ef41498b9e325424b8b770292143c2658647183605ec59a80330106043c64044638b9e325424b8b770292143c2658647183605ec59a846304061afc286851100aa014c634831d07b62bac1938ad088c7118c4efcc7708423202231c88318a6173c64a849716ee123c64f847f191a04942678463230232a24eec6850b0215242cb48838b9e124c64a47b9895e31da3dac5c513be44b22e7c5cf18a61ed42148c808f6b173c6298cad0f6a32545cc8c6916a2) (ReplayFast.packedGroup 6 0x50fe84b904b07ea41b2614c161185150f65588a8d27ca2a5aa1dc21902c24c52945c0e302d24a2a377c6ef0d1950e63fe87f10d114ece1a393b28d1317b4344528b87b618649455431a862132aa1bc219187150d67e98fbb07ea3ecaa19c47d098d02ee10980baa86311a4616542f8aa2153c834542d89ea13bc4908c3312d91b5e36b80b8a73f4e7c31b542b86420d3431b8613121107360a381cca833051c1a09419240d50a60b9831ea84f051c1c98c7909ea1efc3de870722da05fc0f38b88839b0e4c0e654258bda1a3a259c16909651a3e27a8c7907261a3a38bc7170a31508e04a8c9c8d131a243508636a843470497b541f8d5e1af41a9864ca5174a2c221541d84422eda382c7050309506e27a8391266d16ee10c85baa833079c40a541782c20c1aa0ac61109691d5610c8754a82705840c0503d8ae616ea3aac7550611354e81e8d52a823184c19a86388b7716ec28d540f9ada16e46b75269a4d20602a06c6850d023fa2a05c6790f99502623484caa80f0e3499b5405895a132aa01c12521593a8614e8ea0a80305cc18e4ddb9be6330c1fc8ddaa10735e483283f72105490610e851b21f343e40804e558f861dac289851b09da079492041e39a7e0fe480641879caa0fe47384183830e078c0c153ff980610da9fec1e7039106360c686dca5e74bcc73841cd89ea31e48b781cca7f747cc8bc82a8a7f30fbc07882a8a7ef141c21b48c5918a132a9fac1a521cd4fce9f993f5120e0ca448453f5866a0d044a653f392be06d41938912a7e33f542dc8fd2a7df058c8da53ed80a2131a9f5c4ff0d294fa602f8256a247184c8918d42813f03b404f505d9ae242dc1fd905c9aa735b46a98d469ab335646bd83f51a9d4f9e02e84bb07e14f9610c861302c2146c3df93e38e0e1d4c3fe830703020ba431b53e18b7241429efd0970b7242629eece610b72397a9edc45b17854f662f68636a7af184c0b091aaa7ab014c028831ea7a7086428d411d885204729e8c359062208229e7c31f06a94f36224805f07dd4f2e265847d18594abe957851aa767085c92e53a5843e4bc204fc09f05514e6e0a39207a40e146a9c8c3db09694e060c081e703894d4e10f925ca68b080408a504187f20fec8205337a41a45643bc525da4ba1de2986c22522c94bce67083fb1c9d468613691a0a5e31d8c28d52cf84860c72964c0b7258f1b9c39340bb8176146a95bc6130c7102ee3df861327a102de05d8001016d26a601789a8a537479428d52958442033408a527b9d5609846bd5277a6fe40423f1c7fd0fc5499e2158114a4af03a415445bb8f821f942dd524d854e16c2925c57303692c7658e8150a45b07bc0fd8114a3ef08840eb51cd80aa0fba8e1c3fb1aed46e60a88009017146761108114a31b048c3ec4b6986162da48805053a0a60fec6b2518b8a5a14a4185910100320b7236cc22d0db14606177918ca2bb46cc9a950fb843248b2388c2190e2143be07892cea0e30adc964503b842a4a526a8c58721dd206629d88189793150c5e44b598a8e2d6263fc54718fd351610993369a870854978470f87121c3a5d1c21d17452d562788b54995b00b49c84ca9805e0f4a64fc549222d1db615e876c9933141c94d4c95843a49ea5f1c16f17c5323e1338caa991b0e2c9a244178a02105a640c211258d31e6109915a98ef140492b4c69878246723a0c22b0e81121609e84848a0714342814c5f83de07ec08d4281812616041404c538c564bca619c4fd18650c1e3098306987f0a149d34c398a321e642214c3388d230ae0d184e6985301e41989324983701741f64c0783f207c40ec4477803205b423b4c038b0e106a5fbc55f07dd2f9602c820897c7092418e4bdd8442039c1044bc397c62f0c5ee83f9209d2f0e5e18d4497c72f8c5f24be984f202225f2cbc31a852f8e81d8bdd87f60fdc8384bc39ac20fd46a84bbda5ca0b6a5dbc51101d608225d9c3cb0ace45aa433c8670a791bde2cf80e10eea1dcc37b876b0fca49dc0834bad8b4e14f25d1c2b701be4c348cc4b9f81c2167c2214b9d881a10ec22d4b938d5e1adc34a4b918d92192a5c7c45901d608949264b8d8b3e4eda5c5c18903f6492a5aac19116a92e2610981c8970f087499f4b558426072a3ecc5c70591154e10c92672669059e23081f703fe2d542a98487170e2d2c6448167027a2e240ec8167192206fc287850d0a2231ec20e87d918e12e262138c7a970f2d542a98b85885231ea59dc12516752e0e287850d16ff175c23c4b7b8576041a5b9c5d90c112d5624985538aa62bac2308b6b07f22c823d4c7a90ff12c3e2a78b0e967f153c01e8b0f84e608d2575c461161e2baa59ac4cf274a2e02587cb0f17222e4c0428493091a2e7c5ca85430b8a2e3c2148b3f083a2e345ce8b118afe002a587cb9308c211f4575c3f5171115b613c80868aa70fd4230451d8a5a08d2230c51d0a862cd42a28b8508c114762a98b11096200a4287851116fe2e1c59a8bb3091a11f428e856d02f62d545bd91f3172a2bac4dec2f116e515b65bf8bb308fa147424683c9170e2cd45878553162212c401486b10d7e464c2b6827316aa193431982ef137915b62b68b8b172a2e0c9e286fb171a1e7c59d4b8796fe2e162498bb2970715b40a581c115d52dfe2a98b1107f611825b2c64716bd1186287851108c1)) (q (ReplayFast.packedGroup 6 0x5cca378447279602a4a6e94e313a20a2c2b989c90ff24c444eb47f98c2217b49ab87f926a151be35e948904ea0c64a758298a797018c9e553ff8d7a4aba9e5c2190a361efc383815b02fe04f48edc507180d1b16067906d00fa1664a378bf72912530436294dd29c615cca7994af0c12273c4eb85ed0c763fb485b880106ae4f2c72a46c5a8de51cc836807d17ee033c2dd822100fe1b1436194bb04f2531ca78810d23b64ffaa5dd06d00c653eaa37d46f0b7552be15a9353071e26baa4bc28b01514fd60d493f4a8bb3eb42dc8faaa55f09e495745bba986033c836807f00fa517419090cb235253342dd94dd20ee15cc28d87bf0ffa525c83b898113ae53842f684f50c6a1a8497345bba0da5174a6691a921960c84a6180cf00fe01f42cc8341249616ec83b851b0f7e1ff4a5794978d6e1abc35e82990d2e09d4a4b94eb063152be83b851b0f7e1ff492586bd159e52bc13a90292802132aa57c68126a209d4a008ac8a8bb41b4a2e90770a361f1c3bb94f320ee52bca5d83aea8bb41b4a79945ca9ff0c6c13b831ea9f7056c8da54f38d6e1abc34b869b04f2123ca78545da0da5174a63c27927e1517683694c300fe1af4086811329f609e413a94f128ba132ca0094c729764ecaa63d4c727ca53caa61d4c320ee41b4a7180630d7a43ec19091a90a361efc383817f02b64abe13a831c88034abc20054fda03a16e480d54f3956a051c50f54c3836a538c0a394c2a9d72ae4a7994f8a9cf35842dc8d62a9bf03ac228480786be201aa5dc2b529752bfe2788afea9ab039c03054d3804e00a46c254cda9be53aaa59c46d098552ae1a09474a0db41b4a655077843e084c10c8980a0db033c357918308b24d1491694e7079241b4a6a86c50d6e1b0c213841d09d241dc110929517ba039497b5077a912530430486bd20ee1314a5594b329a552aea6693b1275e129283bc55f20ee52aaa7dc6c50d864462a73c0cf29cd34e68148ff907f634e2a7cc5890529539ea6a8d530abe1124a69506da9ce532a825cd5d20960fdc83654f79aba425c1fc906ca9eb357482583fb212d396e0bd8e5aa9cf1164a7354f3803a0b6aa73c6b70d5e539c34d54f19fc216e47f154ef8abe0faa9a2c1f1268953b6073816f00c1539e21394e6a9d706d419c94e2a98314a4a6054e7a9aa539c5fb8d52a9cf539c2138d52a9d3005c007824921e60182a73c6b70d5e1af42af805d07d6130c24186969ee30b947b854e59f5e389c1748f68a987530c51a54e393aa0ad44d654dda9ba26d2a70c9b513020e4c4eb54d5819e5352a6fc3470676537615a899ea9b71adc35785ff0d2d526635e9498a9ab132c11894d502321af40758449022a07c4a4cc4c729320f3c5d654d5845e132c35e947329aa4ffc072811503e22314263847d086e53660538298a9af28dc2788b00a7ff132c35e90f5118a131c23e846927fd53562af94d38b6241de2c482989ad741dc85883f91ad55346814900707f234e240ccbe310315116a279444a197534486581b5068e2162a68c8bb11d60d044314a2d87020e341c78a2ca95f52bc4ea54cf82c61c22a66d48706ad52ae35e8bf707d6017c261827b046252ac1ab44fb8d6e1abc27d869aa997033c08c54c985320dec14a54bd825a52f2a63cab5142253162b980baa9870ad450454c18a5616c2a5ed4bd268d52fe108838d291a2b4c0e254bd8a760b62a5dd4b5297327ec1c88a8ca8e714d4a3954b5856a4e461c6838f141541fe36286b70d861abca5a505fa0fe0fdc82f47978c221e5a4cbc5d923211e5e1ed84430f2e1e543d587bb132e4e42a5bc05907dd4aee16092baa44f489c28954b5a396096aa59c56104f552c62778aa2a95f26d44eb9475130152b625184ab0bae1822a55d44d063d52a61a08a5ca8fb0fec65e47fb83e251f23a5c3d9098d0bde17b87fa85e71d2c17954a789e2064489454a589f24d32a51c33515091f8e3f1863aa94345bc0e241c78f7a079c8b681c6a93f15cc85a549d8426063c28d914906cd526e904884aa93311ac26354978bce176431d83210631525635b86af0d2d516627e9458a7c7058430993e2a927218c19a88cea92313b425453cd8abe4f32a47c3db0a361e64943548d84220e341d7548b828e06d2a44c5330a6e16c2a43c273063d52160b08613273d520e0f884c2a9030fec31d547f86360c640b78256a7fb051c27a93fca8fb080408d417d870e05f2a3dc46b098551e60f783baa8ef051c9a454758426518aa39c5390b6151c635b86af262151be11080eb019a116408d546d88de1044271546b8432184c27a85170f7e1ff42b98638a8d300ec0ac54678a0e077a8f2d1e50c7551962828698a8c70e4ca3153fd841a145c3df87bd0e0e45b49fe8180a8c713d4a20c5ed2882145a940cc8d0716063c94054618ae618ea5d6c5ab17594816902817e8bc705cc2f18c2ca8bf0ce4384545d9c6616e4718545b9cd216e4733545988de30aa384c2170e11178e2f1831ea737058410c8327273551262b99448a8af0ce40da545584860d44a004709828e0e34384545384860d4413d5451898612fc0b883eea89f0f3c1e584bea89b0f3c2f1853ca4370f4421947c5869a486c12187c4a8971d54566932ca8930cbc95b54478cc2066c26c5445a1ea1312a21c5ed0a2651063df87bd0ffa1fc431b86a12375) (q (ReplayFast.packedGroup 6 0x505e19a94168bc718ac2f155378b4a4a1a23bc62308ed51663359458a80318aca0053e98ace4fa220bc66f082d0b0e1e382c2a23f00dc88f4b7d845a2df295ad2c525692b5e0b08ad69b5736e46d683f51b5554d677c95339dd60fd477653ed80aa4fb2a98c05500a254be26384caa40b0864902552d80260064043444d8abe11348e647b78f6e1df2a95c0e9022954a62b0825495c7058c5715229a45216f2a93c995056a2632918d231076549362b0924c8b63157c22485b0aa4b3be477583fb19f132ee65d83f5198142161fd83f7210948c691885bca35b01348d655238ac2095aa90c5c50bed3ca67948d0707f23d5a91dc2132475225615889a49113222415c82b11155222644482b51129485e6818f4507f63c5a67fd2171a1633fc1fa8cfca42f485c1fc83fb1e253ece7d98d2707f63f4aa8fcd3520360fec7fa54e38a82152482c5167889a459a792cf171e4a0fd47a25433a866132a836d4e3068e41b2a8ec51b0ae62f82a28c5730b7d3f8635e855f28a253ba714cfe11c51546e7948f5707ea3c6aa49c19109e22e227f0cfe1068e524aa8ccef51eae18cc7ad4dd987ee3762a8bc21f251d4c4e8ac9312aa2b033c219551388da132aa88c139094d541e1429318a9e3196c0c884f309b1538e511832d1311533609785e4a29331e48a4872c9c5338a443654b18bda4a6e94d9322a85b4ffca5a839329e50c1e18381e706d54ffe15e94f0975718dc30994c68e9f17b43a7931c92bf0acc4fd474f975618ea2ddc971072625420c6c21903190736026823e831b073407f9426817702eca3885bb0d5e02ec8fc8c67031a1d3c8634945827a4d223a7c2150d5e47e435b82bd056e53c428d87bf0f7a1ff43f894c1068217b49ec93230c761a849ff85b90d0e30cca58418d817651c42dd86af017647e4a8190c7031a1adc35791f9297e319c10c93e5298e1c242f6895f0e9e0e2432e92e709da13bc0ef813d27422514619942d056a251a4afc6af23f2434435b81a106f60b3c16693190b120a2c35e822f0462008c879853d255e157ca74850721b102ee35780bb12be0d341db547389e225caa35cc8d2292456a4afc5bb18ce257ca3594c1057a53cc0a390c7068243ec07f9510a8d716ec4af8c67218e530415e94f1295653ca4afc95f0d6e1abca15c5050d35257e2dd8c67218e1c24a5f94ab12b35414490474fa19e258a17ac34127f903ee27a912881771abc05d8321076e46a205dc74f05ea16ec07d95090176319a07dc2f50e9e03ec3a782f50b76531c9f294c08e9f0bd42dd9473299a06d217ac5bb27e6257ca7182f51202241c35783bb04160edc2dd942a85eb1abc1dd820b0a361ef48b687bf0ffa1d3c38381ef0d6e51ac9f2891d028e544c0c094950dea079c2f384ed17120bd41c382bf238a2562a71cc67298e4f94a5f495f8b76257aa63d4e3298d518e1c38389146d3ef60a38fbca87b13bc5195425954e2a241c48a98a62b087c28d4709a97625c20c6c6af0e120edc384950706420d340c693150b761abca8491f9017702ec10e851b0f7e1ff435791f9056e16e44bc89a1284a184c4d795150c6d063635791f9262a03ee35b80fb056e4f9410e89fd28c65434a1e40fb843a146c3df87fd0ea61eec15b889f113a27ec542839d02c24cb43aa9417256e481c07d806500de1f3c09186e1031a1caaa83c7090b764c54a8386af23f224041098907064250aea31851b122a1efc3fe942b2a2b179ca4a55138432518c9f28960aa0f08641a683210d5e47e405586b72a0e4f9448e946328322584a85c4ed0de9541e10c851b0f7e1ff41a683210d5e47e4a35c91b129a184c31b946b0bce52544ab4709a62a16ec63387092982035c1a0821901560af4a7995112a151c2606b85bb18ce086498a80ab297e540c38482b51242518ca838970aa23086435b86af2a21538e15e94e2aa0f52fc10c86b70d5e146c3e387772a0e2484a88d4192a1f13b434d550ba9e6518ca7853158b7651cc06b950b2a1e06d435783b7069a53320e3c1c72629543e06b950b0d5e0edc2dd950b069a257aa86c5050de9542e2dd90c6a1f343e428c5509856e267aa83d48d2a0b0ad448c479781c61e5aa81d5032a0a25bc1a0890caa0b0ce419d8912aa0706d44a88347120d5406a5b84c6a9f71f3433c8634a9e70adc50054f1856e2a9aa75c0330105531ea63895aa9c70adc54854dda9ba0e3c1c8891aa9bb24ac1c68956a99b0adc504939b1529531e15a893ea97f52fc49e54c387ca0182a60c2bd056e2a22a5fc2b512a14e0610681472701490603a929f03d649024afd4731252257c9cd81b4a9770ad44a547099286246449e81470e12079ca5f51c7a7fe25168e38944a7ff0adc9ff54af8c224bc29ffc2bd1541471e15a896aa18f4ffc86391c6817702ec10e851b0f7e1ff495b82b7134102ee48080bb121151ce4d682b71225319e633890d056a2412a37c4f908f2129a9ffd0c712dd3f466eb83f91bd1396e8b281f1063935766ae8e5b1fa14f2e0e1892aa6a3175c8c8528183ba12440eb506d93020cbc4be4fe1a9260cbc42d4fbd85824a027dacfbd1f6a3f82714c8eb065a235a3fcc3f51c511bbe190930d23511b1627a86ee8b7741b435785bb04f24c322ddc0cf0b7641b403f807d0d6e1abc2cc86c52352533419090cb22ea4ffc10087fb21e6) (ReplayFast.packedGroup 6 0x30c48980e9222209f44f2872d2556272a061c9e5043a4aac4e5865d01861eec3de875d22da1fc430a898909ea0e2c0c78c8d03921a2c17481b48c2b4aac4e5865d06ce46dc19081b505760e244cd87c5138a0c0e1608302818727941b3886d18f2262411191b721de46644f081a301850da663c898886071efc3dd87530eba0dac1b481e704fa0c0c11b82aa876311a4a5243678b5e276435b859906ce18544f283b109da13d44f089890346497c9a7840512260384220879d0f2a1be43f089550b7a02ac34281dd2a2e088c4ea43b18d5e1dc428c87c10f8e43dc3bb83b110d627521d8c61513ca0d9c35b83b119020e144c48ae7aa0e272a435c61513ca0d9c2d789d90d5e47e48c1898912262b9c5b389548ee3084c10f898923f227523afc38d03691856436935529290d9e30a89e50ebe0d9a30ac7711312185448982bd13aa4aac43546158ee2262430a899b26fa21ae4e586178e1e06d230ac77113122b9c92b8c790f8e1ddc3de87f122da1eec1098599053621ac12189c50c2a272c955928b13a918563ae84f50cba063c396838b26ae1a348928d450c2a185c8824ae784fa0a148a489ca8ee31adc35791f92a0e27544e5821f05721dc41c2865d0a32266c99b87bb0f7a1f1c190875d0fe21ddc34581b525160b8c900827d06d10d9e1b3947113110d9e10985190f761f1c3ae877706ce244c15e82bb13aa266c95587c5139627140da82c1070e32721b3c6bd218a27540da82b9071a0ebc573899b0642090c900831904fa0a1415f89cb031e0d9a3b8c2bd122603a415c899b0d6e1dc492b824521ca1d7c4f250e589da21b433b84f513c2262495681a301ae088497b477184fa1b0c1d3886d057a244c14282870ebe272c4f289e1229226240d180d7252a0884a10475f8d6e1abca874305846e090c4e282c10702087c872875f075e1a843b8875306094df695582b913a94a2e1d481b523524d62238c1730c5644e418f824306b507962e2812526f9069e0d3847109c904267568ed506be3ba2081c10303ca04223b9c7710ee61ff43f28639aaca18e291ec2b902cd48961ce81610e3917ae2f585950d0d46b610d82bd01c248945cf44db8a321ec426d4ca589da328633486f4993b063c8cc923d0f7602ac3ae829904fa0d9a648c6cd2305322e6878f6507f63c8a63ec6cd23f131ce1c482f298cb1b34acb4c57869e18843294be1856e16845f0933c824f049cac14c518a9215142a590c0989f44ac3994bff8c420c6a5e2c27103ad2e5664e823c96a30b7c5594b4d81fe02d2598c02d037a02e2568cc57178a16e4628476f803a00440ac47218b4a4a2a36ad53f1afe07046ca400d98fa003462781492b422d4459845d1864e531a006c14919421074639857f08522d3404a83c5010a1504258876f005a00345988b9918ca174465294390daa2e5413a91928dab08a48d645d189263242006c429169a12c4016876f19421504042841d18e615fc04a83c50a1e14342888ad107f23194230822907d60fb436a800d0a660064392872108f2323c64582f90ba20b645ff4b5187ea2d42568c50f0a22011c0248ad0ab430fec0a45521995247eca90476f824a048c3b754398b8e17143b7cbff278e322a3a8c33b075e1dc4a1c876e88cf180c5c843078b8a119a179c329058219742f682f30ea21d74183559fa7d203d4abc52e789ea084c973559da67a4564ab5559b8c0a17f429e5593874e16b436341ab8356564aaccc2250769270eacc8347065e270aaccc9d3066a2b92acbc34f239106b60d6867306f556563398c76ab230f34ac85593834e008a891c33522452b4e56983aeab23104c29e558f889e114435e958d8402131a941c1ad2505562e27f84e28cdf19ac337853cab1303ac22a52d580724b52ac3c29b271515b601b856cab0b0bbc5e44099a212026414181930da1560e2e882c8ab031b2c1db440f8afe103a932d2430a524992abfc3a50c421b1aabcc05f2af14326864825a9baf373c6eb83f51bd155f60df87b4aaf724bc03a898eaaf3159c1f7557780f201dc48355758c4e131251fd2e505ad177e1ed8a3e8bb7177c2ed86c6a8db17542e986c6982f19aca36475f86460b043bc875f06d1305660b8c15041155ce30e861b0a7955c63088638aadf187c264864aaadb4dfc893840caad70af41d9541582c65052ab4c6cd261948be917915ea60b085498255678d921a5231ad33d0f7e1f043fe87e50c6a559635385beaac70d1c8ab55618bf62e423dbc61f098913de89887b709ed557e2d080df243d55766838f5707f63c6aaadc5630d8d556613c9192a983005c1f6400b8b8a002aa5fd4c1297d555eaab82bd056a24b2aabca51056e24d2a77d1e3055e16bca775555804647c402982aeaaa729d415e8938aaa30f341e4843696ff12ac5bf84a2aa9f086c1d846f784361bdc1d847e38fc616fa69bcff720460fec69b4e519ca2397aaa6c533296d552e1f583f100b2443a599cbc516662f7aaa4c5090d39551e282869caa8b035c0ef4167843e4b8a0a9d2cd25d21dac39e414d82ce0522001c15300060532aa1c213277555064f382b513dd41f685b83f920f954fe0df81c31c0948fe91f8da49ca339241fa8e50aa7b27bc53b838b14d554ee7ae8f2b07ea3c72a9cc5770b8131fe0168c7ea49b1624926547b8c4651eaa2ac62128a9))))) (q (q (q (ReplayFast.packedGroup 6 0x31cc9f2885c8e1b46dc8fc86cd06b1195e1de887915be212a179c25d2b7d072610a807316f506160be95b52b8e0ef427681850392212c8db822325560eec42c86cd043a46643de87f105e6236446688d70cba0e248dd42f3864214ec29785390a6a0f2c1e78c2d10ce21bca58886c8393526c0c2c18505e656fa0c2c1c9077a085427683cb079e195c61687c5241221e444088710682058c03981850e0e1efc28b4657a41221ea179c7c510f6235c107c2232671072629792ab09da072400a944e839321ec46c88b3119a088c8fc8389076a1b34190944311ad05f6ada95c7077a13b4ad583cb079e083c32b92ab05e605f438d883511a222cc46680e10712051c1cd818f0cba072438687150dc220340ad81632376234c46b861f098d1c6e2978015289e23620bec2f325560ef4ad580210a760be416e81b10e3605f4471471b841e13b441e88dd116a03841c9871b032213e446f471b82c20e7438d9302907b083c276818f1f7a22f407092250f8e13e45c388c085e70ef4ad582f301c22192179c3bd05e6216c41ac7c52b7d0bce95582f3031e2172179d2ab073a083c437885d07160bcc0f68761191a0b0442c42f38a7614bc29c853507960f3c0ad816910ce131c30f886d05e62162414c6bd0555209e434928310b9195e28295c6877b0ef441382132b5620f4276859f0a321f0c41488430d9a0f2c1e792ab106a0e6c32b87d10c1656941dd883303e21864263883e905313b41de8827042656ac41e85190f86167c1e583cf255620d41cd86570fa2184c3088763906630b441f4657879a0f3c32b865d0cc2211442086cb28f213aa1ded5ab107a13b41e683cf077a20cc1ce87631086184c2cf85130f761f3432b93291082196c28588448ec7088c99c95be877b088c3b183bd10851d8e41883cb079e30b441f86110f8a20a419f85750ec6144aa20c2192881513e3e28234a7af006c1e480150796116c0418bc2a6671324a2748fd84464cca1dcc223077123ce47188f311fa23fc43788d90b3e0e6c0cd80e10cc208549eb55c7ab560f241e695c588b610baae1c87b185a2202ae0c3c9079633faadfc52f002a08d2adec6ab07754e361e683cf271905f646582c1110e008400a886f02b205840a3832702fa38028e2c6cb28f247126bbcdf11aee03fc7b0544f8c3e513aaddc3cb079e184c30888cf185a239aadbc27d229156d641d821d2b6621fcadb95bb11da31e43de916d09ea0f241e683cf2b6a10caaddc3c9079a56e6282842eab6f56ac22d55b58156072c46d928311d222ec1c98b54ab67035c9fbc3c9079a4fda346c38b0d1956c687b95af8f824cf2ac5c3cd079e199cac552c58a024b12ad5c5af2b5556b646d865b250623a2ad5c3cb079a03d422b55a98036005404155a787920f3406b8436a58b068c962503f87f240fa34fc0f50d3d54862a59520ab4b0d3c1db515b869e188418d81f107791d5e10c915b0eae505aad1c73325854de61c88310945b0c445169378ab2f14142544bf7a5862fdc1575583844a0ef2ab2c33b26a5554e18e93898ac618ac9c454978352525aa9fc5730801543e10984f10e2d15e62bc8400a9671b24301864ca43b015490e5483a9062972a52c33914cf0c9c5335483856a292a95ac4f9256951c60b08335264951be4c682b71205465e8cb83baa7534ea415d82b9121950e6a1c895105762972a1cc2b9057a24baa14c6ab0bc94e662959398a843313c09c912aa7c307cc3579110a7a311b425153a992060af44ca537d82da48ba9b8c61f29654c7e35e86af0ca54bae2fd86010a79413e9f0904e98af1b3462b52ad93ae0e244e4528b864e2a5292fd55305760ae44b74aef87262bba923ca55056e24e2657c6cb195d48ce13c8650a46309e49b251d798d200bc8eb45d18ba2319a917c61f09852b9e29b8ae6a32f07cc1574e919d220a74760511fa8de12aa872c6ad29052ee61af8bb9050542c68a291388e0b058c38294149ed303a4157479d83221e726a2c2bb276d327607092330f331e6499e4c97842613c428c4c938a361efc3c3931e990315dc9174c4f8c5650a25ebd3a9172d2e2e146867106fd2b9e1448816944f313c8f949e1888a306a4e5c4452af1255614e8b9490d7090c157473b8e7646223f0c383248d1ec619682b52461072e0c7838b03951e7610984f10a2a1ec426c472d8e5a24ec15e8a768ee342c42dc90b28e5b0ae415d89708c2b465c3044369992e2f5c2dc8c9286cf0704188d371145a518c513419d853a1f3a061c0c3033a0c4448982bd057627544cd920925561f144c489cb138a06d416b838705823dec2dc8f7886230674061886d01d243144ea82b9133608c48ae427785823da20cec0c306ce09dc36589d5057a0ae4489899b01d249cc157819d222109de061866306ce0e9c1888913057a27541dd82770d2d0c461b380e9055e08dc1d380c30cc61a5c0a6946c860b143c975427783ee51b2061c0c313aa09dc15e8912833b09f40ce4277818627541b380e9055e444413e82b9133649cc0cec9cb060a06d2061c0c3122618544f2836701d20abc1d38369044a21b48c19295076a1ac413b8359062208240ce911e8c2b030c48981b506ce03a4157822513ca0e9c3dd875d0c2a2624396927323064a544e583b50d620e245c5827727a11cb632b865d15cd18563dd875d06ce) (ReplayFast.packedGroup 6 0x1eec3838bc300c620f4434885b1bae21941ce85730b3e424c84484d30f9920f6ac583cd079e51c446a85732126422426785052135209641d82a111b223fc0c286cb1c52116c7158e55104a1efc3fe94610bce1a641e583cd079e1ad435b883c904b4f4c99e88249cab1b2c19091649c5714bc1e583cd03e207cca4c84569c5338ac47fc8d907960f3c41d8c2d075238a447f4e2b854243140c248ff87960f3c61683c9262a1efc3fe94610bce12a409e88ff2892216a47fc21f07960f3c903815b098e15cc30593a490e30864903483b907614e429a88710a5e14ec43382a107920f3c03193d30f7e1c1c2658505094604f40c18341117d23d626584a0914b0e6c1cf88a491e70c8486588ed8d964c32473c221019654aa46cc505054121c6a0288708ff30fd470342a1854223fc43888cb10de132c1a083cb079e30b49f288d88ef31fe471545e9871e0cec3bc42a1854217a4473886d1bae4f6440087c328ea212c962886911d313bc28948e7854217a429d852f0c120f241e788e711d217b410c88f3258a141c254813d11da13bc28b90630f7e1c1c3fe9481030523ce01083c9002a0f3c0ac88f309524f64276932691d356cc44248e7854217a4413c39327f917a61e683cf0642432c2f4886d236e221410c839309ea051c28b87bd22da524c47788e88bd30c842f68341236e212c1c992e70cba196c41342a190b20a840be88a110b206d42f488e7079a0f3c47a85a10f9a4d5c32d88b52506230247ac7bb27a517a61e583cf0c22184c46f42a1836a239c29d802107960f3c1a382172836395443c87bf0f8e1f0c96287070f561d4c3fe877711820ebc8ab865b09de0e1445a81a10bd222fc61682d911662024309830911420a843e845e982c64c8c9e493352ae24c942f488f49cab4834277941b11824b1443c4dd78a7614bc29c853507960f3c308861310ce30b442d4b87867a0d240da486b81d221aa5bdc5a12a392bc62d2948e945b15dc8af4889ab56222247bc2bb243d0c0e1e583cd0605209e1e683cf104d23be1c591ea91af0f2c1e788d1185a23ba3b1c3cb079e1d8a0c4c2130a2e1f1c1e583cf225248940b1818911ad23d60148125225a1bec3cf846507f2505241dc4cb107523ce1e583cf0c22184cae148ed87960f3c9d0948511ea30b446a48eb856a16fa474c8e1250623ea473c399073e05f445048e583fe1b1a46fc8b3185a22fa3fac54b0b8e049c3a487f50be92376310831891b7236c82c487190e20f2482c8f1b11b716e482d487187960f34438906b07ea4232438c8710a92151485a48719076006c00a913f10e2025401788cf816a1bb43c18ca88f171e2c20648ab83420dda438c8ab10e122ee80383f5205122ae41d83c90796375c087943e90ff1b943c28b8090e356a441d4863a6f228b242ed12f09c52116950816490770f241e58d52906b1b341db481f85b6203614292008e37127421b465f899e4e1a0e6c55d0399110632682f58d6a1a5a0c4cc2d11ed06160be83bf07920f2c1e7881f11560e7c17a88ed107620d40c2887f04261c6c40684592b16062406788e511d213c428d8c39291e44a472a87bb07ba239c0ad8795098e1104305861f080e1f44475865f09a640f42b990550a92450a420c5091081061617a88ed030a20ea420c1a1269d20d61e5883b079a537c472817d1156038c2d282f511da0e7c1e7958b031220fc474887f09e2084c28a87bb0f2a1b8422183db106a239a41fc3c90a16033421c418985ea23b4ac588e9107606240c8887f0a164d3a41ed58d08ad20ee17a88ed107e4e34474883d015605f4455883b174613c406b887e907f20f4055883b02fa22ac2768ba2907b20ec0be88ab2aa213b45d182f511da20f427f88e8907b20ec0be90d1043a22ac2d084ed245220f48cc82f5276e150461287bb22e620142ad91890b021ebc476881f077e142c8a1887f0cbe458241ec83b043a05f445585a121a2037c2769199276e30e43e090f707f2041a17ac2f510fe141c17a95a710fd20d661688cf02c2218a17ac80d05ea23acadd817d11560e7c1e683cf042613d428b87bb0f861f449ab95ac901b05f42d088aa85eb1c6c17a88e92666239c0be88ab073e529c0b188628e3705f445583cb079a037c071883b11ca0c0e22c94de85eb0f341e7928311b61c3c45d417d82fa0c0c38d82f5117605f4181871b05ea21fc1e783cd101a4a0c474819111da0e4c10984f30e2e051c431480d82fa0c0c38d82f511b623b4387887e85eb008400a83cb079e0894955815907760ed435786cd0642491413e883505ea22144258887101a17b410c8c2d2536220217ac22507761abc922827d0d9a4aac17a8393070e238a17ad2ab107a238c47082f510b920f6109853b0a5e18241e483cf031e4524437814729221c5a41ac8791196452445a480d90fa221c639887a8e3705f41e483cd019e1c5628284368caf03a429d80210a5e005414282a923ce08d41dec24305b10c0e0be80cb27ed06161e483cd019a142c21b417dab5656d4ae384ed077a05f40c28657060622f42cf8715111e0aec8fc86cd276e15d40da4715877a0c0c11184ed24124ce446581b50c2656ac45e859f255622d49ab87bb23310c0e17c83bd09da56ac1e683cf255646dc90491f906421aac35786cd265223cc38a88e115e246641c483028e2b)) (q (ReplayFast.packedGroup 6 0x21ce264937090df1b34ad2486d8a9632a210dc21b2ad5219e13a926490cb186cab0485b89f2305a42cc01523e11c5e109871690a7087487c485186524f8a425c213284d210610c9418845b08b456b483f875241b2419c347299d2066312881890630e74984482b8702518a412c3351a85207e8ec93fa903b0d049f2480d8872140420d4809a5da0c7a279c4f326051fd61a988348f37088c97746d58aea16fa32bc6af257114ee27a91e88a730e14aa7453586ee07bcade83788a5f0834a3543cf896e478a1e6c0310a9646021e5c4c90f6d0f2631e86430d8d0efe35e86af0c950eb630e856885e71b548f7418987162b3a0c2cdc1203206fc71d417d8fee555a0adc1730c56231462940e382f6341a010c0211a5e0fe47fe402187ee0fd469e401f802a17f4302915c802b0bcc00a401b8aee2f8200ac021003605f40c280e3002a007c0c483c9079620c444788a117c20d4ca9940e3802a20c415b88a08037008410f801a80430bcc00a81890042061499d888e804300540108859002a007c1e583cf236a4c840b188de804300541d682b5114203a400f935300c64a5443c941b0706232c32b88b48037005400f959d1061005607183bf0042007c0c4853b003614bc29c8535002a0f2c1e6933310ce021c041933b29be0614432821f26a62bc41c6885324d6212a010c0e3003e062400d80150432146c3df87070f360efc0c193252642021c0419333027a051c0ad8163031214ec01088d31102188411080cb29fe47fc16d479b87920f2c0318bc28e63087483840e38f36116cadf95ab0e6206140c4835301c51e6e0c4879b030a4cecadf479b803e0eb49a982b5071e0e341c0879b115e221c47180e9257d1e6e067883f0a160a64439828510f91d8e11092808e6320ac1d646f1a4e207ec40443bf87920f2c5e143ad803e059a0e2cfb11f6e0fe469141999a4a0fd469540fb87ee0fec7e040e3906a062200fc1c5110a0664071801b003e14e400a83ad01060efc087821f251e0a6442c80fb071a0e3c14a884b108221ba1dfc19907920f2c79243ad83325702161c42b03ad07160cc801b079200541e5808719fd0666190818910da0ea40e28889075a038c29d852f0a7214d41e583cf10a2219413582690656100442d83db0331071607180fb056a214a0cccc2d10cd03ee0718321031214ec01088590646216c121881f11b9038e07d80e30642062429d80210a6a0b6c4568621033205f40c2933b28fd0666190853b01c6008416d8189115a2ffc10088dd033203ec10b83430672223c45a824311420ad49478383252a21e20ccc0fb06420624ab4818506720cb4071801b002a021c13a81890a76008416d88dd116503eeadf80e30642062429d802101f605f41968199038a20920ccc17d2b56006c00a808307960f3c1618763077e235c61680e103310efe0c4945311a50b0e0be95ab0586234441983db23590b0e0c4853b0042071612181c484ff0b8c3fa40fb84fe03ec00d801501060f241e58cff01c6062429d802105b60b0c8ad82b3030909fe13f80fa86074c4c99e427f81c6062429d802105b609fc45042c381c6062429d802105b620c413fd15b067206120e2c2db11b903ee0718321060606140e2832710620c840718303030a071419388a10642038c1818185038a0c9c0b081890d9a229419091c901be0c8445a88792b02063c07d88ca838b006c29a825b004214ec16e801f0a720a5400a8083119a209441988a30e620efc378916d10f6063c10a881d004200541e583cd079e22cc0ac8387028e33249818cc719aa33646698ccd038a09fc267804d015e0b0a398c8fd03110efe45980df042a008400a887b02b2051c6648cc7053a041a181c32d104a20cc45195b10f3506664198217057a4cf43e090f7104a041a071c885065a038c44d41958e62461a071c88506720d0c19080e31062223c181880d117a0f2c1e78c2d117e085c57888a081c7221419c834301c603dc00d8015111e020ca29818881c723540718885067222841e783cd25060f2c61682b3117e058c46088d9032a06641df92cd10371cf42d2c7c326790efe1ae95af0b4a206c1df90f725f6461c3cd873700ca01bc36e48d9842e0e6437087bb26792356442833911aa228415980f700360f2400a83cb010633fa46ad5ab1179038e07188ad910a0cb444dc3391165038e44283430672038c190880d111d038e07180df1141038e41888a101c60c0c45e488586420624436c835030921a6310831c908715cc5f0483d8ae6448a41dc347042e55aa269c6bd098d0ef61c781b4854335246aa83f51ae50626150850503120614269958b11f60f241e6950d0cd210dc47080ab01ae22140da8387265d062626983bd108621b4150958b11f60e6441d88d510d223c4070933d107a22b49858189110921a626983bd108656ac456933d107b134c1de884305660ea43e387772196455a41dc3a921964d4a1dec4d3107a22b40be886d04320a8429d802110760ae444d886924ba235414291e7077a495a46ac4d311c20e040da486991e60a8241fc3c9079a033c21b483d854243140c282b510770a848628185262a1f1c3bb88f322ad06260c884f10311209603a883289a70f2c1e7883b185a0a841e688252b1e4f5cac584d327a6144c43484f1107e212a269d58b07920f2c1e683cf0f7e) (q (ReplayFast.packedGroup 6 0x31b24c2c9830292053413284b10bbe03542878511148626146268c4718920bec3bd8723039a4eac631498581aa1afc101814d046e0c742438c7b01aa1ac435f86530962177c4c184ed03ee07fc2868429083a07645a58c71037e291419a8a20930703544c18c0f02920fec58d83f51895260e06a86b10a1e1afc4c180d5040e080c0fb81ff1829177e4cc80d50d62143c35f8bf10bbe2c84597898389264efa2efc5df029a052406a8bf1090a12c45a181bf09da07fc0fb80ab03b2260c60782650d7e080c11b831d005a2e0c37d872317322fe46228b2917e9260e28785111732124c4c2898307b6318a5a1c5df1686124c5c28b4a96870354258848517e213b435881f703fe303c8b281db184e2f1c17581c1075628422efc4b117e2052406a86b10d7e19342ef8c0f0aaa31722efcb430bbe1afc06a86b10c9a32246438b56968713b40ff848503ee02ac0ec86b10d72143434a89868bbf2e64258848501aa13b435c86b103ee07fc6118c1118262d0c0ec81bf0d2a307c33f85de982703542148c12990f10a46434c89896215540a44bf197e200c42584bf187a2035427686b10a1e1afc2428bf1029a32225f8c48507a2035427686b10a1e1afc11b8bf11913193426584aa97e3035435f8203063a12c40a4854507a61e0c3818999170606c40e08bf917e2048c0a783f505c22c6c625cb9918212fe62a780d50d7e080c18e86c30a1e07fc28685110bb20b6416b801907da15a429e828d237e261a5c1c14b0242048c0928b8321be2fe2623c4ed09464f1c5fd4b2985f607324ccc4b101aa1ac435f813d1332311c6258b290c99312e09e8999188e4f1c0fb820301aa00a40a482070a1e07fc2658bfb182a048c170814f07f6463c62687f3090e326c2e38bc8988f38acad08c4b092632224ccc1f700c6035409e814909da07fc35f850d08ba38ac0a682671332133c6238fb12966076c4c34fb18292143c26593c507f2318a623d5a1188e124c638499981aa053411b850d04f62662715c0d509da1ac428786bf0c9a132c2524c598f0a1e7c59a4b7189ea13bc50b4b4980e602da59cd1310ef6047c09185c7231a152c898890f0efe0cd49ce4a47819e0222521c207040607dc0ff8b7088c300d40ac40d581aa291c5b784608bbf143c28885df1485118623084ed090a12aa523ca4701a92cae185835888c303545a380d5046e05242308a47169211f41fc8085167a2cb42a185c518b22c34595841d16722c445934c5988522caa5a4c0d5046e052423083f907ea2c82523c237029927d62678a46924713bc4fa440f8f023122183c40f00120c1a389c5f70a4a441a1b3c3fb18b9035606a84b104f20d9c24282070d860abc4918b49029231641fd871298b30fec62c4b49890a13b425493c709622cf45908b1900620ba42e386db1671248e0a4820703ee14444918b2b08524ef2491c92308522f442dc8c84924713b4103850f03ee07fc28881d9022a116c5a48bd1037e03fc491892512321c842b982b5123a24a41a78920924f24ac277892686cf38ac06a81f7090a2d9435883bb09da07fc0ed84b10d861ae42878511185e0d9c1bd837d132e17641a882d9051a006447583ed075938ae27693c096ff0fb42b440d589da1ae410186b10a1e1afc28680d5090a38ac2a79193046a004c5bf83550c8e0c7c34d89969c57035435f8203090a38ac9e74e558ae615dc4fb4e2b89da143c28693af232612a2624c54500620f4a487d1310062243a06ac48509da143c286919301aa12ac5bf854f26bd035624284ed23260354254850f0a1a3124921952d0a5a11e2624c149040e1444715845b18920fec5954e2b819e078206ad19309da1ae428685110a9e191c11a950d002203549cc930e9c5331341fd8b2e96e33054597817b16e12db610b8b6c98e331c42678c888f5b1eb495d4dd782c621c2024c047009211826aac5050c06477a3a7c3410e9d186645988f2896718642594d49802245da5dcc5c70a8e1a042c085f70fda442408f8bb883cb0bbc0bd81e49a87049423246db8a9619fc36d87e68c47188c0b684c09a5f1b945cd44f3832213ca692c21d0209348e62783f2971b0fe45c64be5975e43fc9c345a58b4a1dd202ec05d17c9336611080cd11c9335613881d8999303cc0114cc7819a47da640c1910426136a60bc21d2429188e25f8c530c460b623d2c7a50fb52f160b08870975b2a245638ab50e422b225beca01143e28bc3908a3095cf196c27787cd0f76145a56bc6bd0d5e193255cc273231608d250cc21500ea45f4a2848ff8bb2153c21e82d70026090c11a48fb8abe556a00ac01525d523ce00a92ca91e3005457348eb802a566a337c0150cdd06ae00a81aa91cb00545e248e3802a5552138c01504e1238600a957291bf005494448d9802a2ae246bc01527e9235600a917491a70054a7448d1802a2eb2466c0151431232e00a93549187005492948c1802a4d1a45fc01522b922f600a92f6916b00548aa48b3802a46ca457c015245522b600a88c2914b005493f4817802a205a451c01522d5228600a90f29137005487a488f802a439a011c015004514f600a853c9113141c97c474d87121d32443c525101d221609185c716f920364068432910307f447246c584261b1237bc2bd0ded21f62d088ea90c70ea4431487b8432320243cc21f2b39) (ReplayFast.packedGroup 6 0xfec85a4fbd95ae0aba7ddc6c90a213ec627a93c89d43084412c4dcd9b9a37441fc8cb88c4745343114e538276008a5fdc00f17f50c1618286270a79391e55d8335137d38ae00c913c9c532544483832d1299373e7e88cbc861306d44df83091575355e10c890c9a87176c2544d35874e1b1c8bc4c11982235ba698d1af1979349e21f84ff0871334e3b8945b037e376c2dc8de899a31b1c1f74cb7996e393466f83f71ca532de65b83fb07ea334a65bccd107f2391a314cd271fa60fe47dd46258c52189429e4cb1835613a264dc5ad0b5223ac1df4c898b1607da643d20527a5321621584a898f718fc32281f696333da458c4c7182762162637c975104e24a2320c6410c9207da636d5790041318e1f691cd097644d40a44c61891a10d262ecfa7205218cc8164c4d8c664002625cff520360fd48024c499136306a623c8d706f9311684190411a9a0fd46ab4c41aa2654ba61ecd35187a406a5f6c8e10c9900860108bed1fe130f61fc9004985f37a4a3e8dce984f0ed41db81f325bd308e2b488a2983f48b48fb4c1585e2246a609c3c3078a400a608c17b1cd1303e0f19034981b1b2434b4c09914205225fdc01911c52fe626491e297eb1ad4355864c97e30154abc8bf697db402c1fd8d3097bb0b4c29e4bd58d96465a5e8c4bb07d92f360098aea8237089408d4bcb9b7a32dc1fd8dc6978f04b40114bbd8cfe1a147884b999d423d1a5c4c4cb280246a25c2c1b52946267a149c2cd0526008a5c1c89b098d2d960d584e696bf07f40fa81d896af07d4102811a969b4d3427393930d6e3da25a5c28d0b212d1633784e2933301444cc808296870d748a24b4183821a1450d4b3d805a463c37591b8965f14c414a4b2d91be46a2594c6850d064292593c957057a2b3a592cfd9037e36ca590c02d012a15fc9bb4b1ba2162e0258cc083003223ca586cf550cfe3d6a584c125037a1ba601686e9016d2bae28682d895a719bc2744a6386ea0a52521c125037e00b462c86fb02a128fe2e28b3a8f6b00b43da47cba28a493c9d743078a8e15fc1e284cf0b8a1f2c293878d0f460c1a510c13b1181277e0d489db834a008a4ccc0cf0ff51d260138b4c822f230408b46ffa7a64564ab140978cc2084c28b87bb0f5e45841e2819109b21ef48b6875d0f7e1d4c1cd8b5517120db41b586ff260602540a2813f045a4db489487a7012e1d241848126930b47542194291852206a495e405b80b6015c0a44983805a06fc896495585d2463247dc1cf029123de01a8208919b50448909470918f028c0a448b58cba0e2c97348ad81c2167c47b4705844647fa02ec14904e20822006c00d00b91b1e00688fa879300341e446c3801a28fa35cc00d2b251ac60068bbc8bb700342ed45df801a51b22e7c00d21911446006957e8a1f00345ee450d801a4b9226ac00d263512c600688b48267003409944af801a22b2242c00d118d0d9e00691c0842300348e54209801a4462103c00d222907de00686c68293003410440d584422332042c21107062b4c8f6404d801a073c88c4049801a01741f7400d81aa0524288850f009a4eac1fa8545096200c4103806300920214006848f08f631246378c610ef61e0c3bf85c5024a1e7c38187df2b0a243c6a1912d03ee17d2103c0d507a21444287804d27562d0463142038322543a0ffc5c705f646348899584809b03540a4804d0b9d07de106870481ab03540fb8085001a109c5e8414d824a05320fbc149010a00342dc8427190905361e28229013a255206ac4d502910136042800d040e07dc288926708b501262868085001a080c0248483278e3022024c1490406035402492310d7101260248203010a0034026842d053101360a4804d06ce2cf2026c149010a00342478e288093177c10180d5090a1ac40fb81ff052e075c0a486b924620eec0248b0d009a0fec5a2404d810a12640064049829a081c06a81f724620a5c08a8229096212bc2878511005a01245968b27078e049404a8b310dca1b44022804d144101260a68237040e1b0c1578149096212bc024898513062f324c2c4b1037a256607f8958930702541e2802d04522f5409286d10dca2cc235fcc8f078e0494a1146b993be32c22efc20318820214006848f185d080e25882f102922c2461e40d581aa080c6118c0d05e212c2101c0d50a1a2fb42ec86bf0406053411b831d05b2004c16b854f046a1b0c28786bf0a22177c29e827b275615a22efc6b903fe298a286c50d05ca12c2286c0d509620ba46068c4116ca30ba1ebc00f25190b2648483231219035625882ef05d603540a68c4081ab0b2435f83210d6219341018237063a0352164c3210d7e080c11b831d0d6207dc164865313b50b26042848f001903560fb89da810b12142ef814901aa13b42588983010a38ac9e3850d0956326c5218bfb07ae0bbc09185c72b0a1fb408f82c905f62bac13a93b48a1b1afc06a86b1010a19345af40858bbe260c042814d05f6261424980d50d7e080c11b831d029212c40bd850f0a2214345908b190bb20b6400c83f5144114362ef8983010a0c9c19689850a1e132c2a781f70a1a180c9219339039b2b2c2778ace810b2614249814d1306052413285df096205ec0428c4909a902160a68149010a143c288877b0e46073411f8045133228861f68b24933305245cc8bcb0b72)))) (q (q (ReplayFast.packedGroup 6 0x1ab436689c506b139fe1e6952d08c20204044810d022600d4043805109aa0d6c1aa8621138b0a449ea43cda3260f3226ec16714b90ab61569256879b4d9404084dd2a5a2714264808908b24eac01b9243010e4ed4296805122ee0b648e7956915ae238ca9a83cd1cfe4da4533d25314ce43d28e7c081022619241dd8354a2ef044c08683a50c42460490387b785b60dc414c456da49e451226ed3652a5a27140408089022612ac253865126ce490c2b6852d00aa01441b387b709b927169b289c4a21b437c2ec8d49826a04c48bb82d6938b464c04489c506b256647509326938b020404489c5006e490c043852b00aa322622c916528624c3a4e2c3a501020224089810d0956129c09980372486021c296805506ce314c26ec4dd08f10c9619289c494d32e1c1938a6898bf380c77e82e91da92d5e9c28e0a93830cf419b8325138102068c98089265e4ccc90e8037248614ac2a7808106423a8456b91cf2b124a749464081a48614ac01b9333243a02045ab8c5f0ff610e4276929d221a021c2879077251a4c5c59c85151ca21f1c3bb8c892906051ca934c8989be051ca46889489bf0ae41588a888103490c2958037266635240be8c8901020e9c40684df26694d76364864ca66700dc9998086a6ab490c2a78650a3d71b2c8f54c89a43a4c5c0be45878b0e32229a3c0eb02350b46168831ea66b089c1b34183828e060a999c0551e49162e2c3858b0c814bbe9778031005e35fa997d52d006e4c8a8bcc8eb15ad457611091fea21b54b4044910d0a1e1182750d17922ba3a84994c34728ad3a86a548a748a23144475052df825a5442801d003125e0adc525500385760ac449e4c818d9a188464045898b1a162463d4333866626c2755c509094139761d290029bbf40646ef81bd1cb93996ad193169bcf379c0de8e6496734b7c15c9540879b3c7c7b28e1516723b8a12fc25f04d63aac7478dfd079a100a966c289259914de298852b0a6d4c9e90e95349cff099473d8e7f1bf20f347464375852a0e8c0fb8375240d4c9635a86ab0c954c6e98d9392a647230408d4b3d837a2cf298dc1ad087d11be2378b44a62729dc15a8a56a39f35248e788e302f94c260fa81d6a48f4c249234a4d856e2932985c2b10576252a984c2b10576252297cc8b3055d4bde3b48394a5df365c0168e069f3f3e7c7d583f51f394bae35a86b70ad14b9e16288c2a5cb15dc2b98a74a5bf55041588a00855b4d74029935b01d20ab2966c2510a794b2e31288dea39f004c8e752c5a7d2159c40f51039e123d6c1788e109cb71d04881938699030d3c72d41ff85de07fa59cc2e916712ee62788c8091e30b9c5dc47b1842e1ec228ec52b11e1118e0178462852300fc28e40ed81da0a42439c16d10e5084611b8210a57b15940fb4b9584522e523d8c5a10f6102661158098a5730aecaaf528f869225ba577c023130b069457745378a6e261226fc4df08654a36219841b251713e421c51f18bb247c28c0d3d523014a26450831a8a3b14743dc528385160dfa577caef06f949fe09a8148a4d70694802526792ee27a419c89ee979b2f3411a52659f563ba41368d20a4bb4a74a96808709960d9c9f69409035d11ae23593eca4a70c8c19c8990a4570b5423b82d697bb235c9064a3d941254dc51e4aef851a2f741bd418983122af2415c82b15dd0b4e145837b05a6223a90fc89b0985485603f888f113604cc263520d81460a52904c8632a7946d644d84b700c12b8e87a91b526422b8a826cd5f209a0fec84d409789e2025a903c113021a0522182c30503ed1b161c586c48ea30e3c3a8520585e23c8a8fac42509cd47c62eb813a818f02f40638022a3df132c2408c2ca3db0cdc1a281b4a3d7199c0fb51cb8d6e1a6a8e0c4cb0c5650ca8ddc23704aa084658f8210a373301c0ab80a8a367313c9f48c2ca0db1b1c83651af932e3de28d6c1dd03be00d4138518d83561392054c1f9015222828c5c37d034a2bac1bc5181874a22840118149026a0c7a8becaf915d22bf43908aa6a2f32e1c8bc8337067e27528bcd1790369189e3138568a2f30d241a289b4a2ef0e8c0a45175a1420fec828516b8c9a124c329516582b6132a26fc41b09be10e2052c0a50356106a0f2c02903c92f460068bd1029145867ff8d3f07f640d28aec98f132a0cec4cd515794ca26741a08a82a2ab0fec68651439e1a33ec1fd8efea27f3c3467d82671cf944d603082709b3336946cb83f51b3144b62a189bc8ff338543fc8e08a25355d412d512391824672890c6250635439e03a89169a87189418f45df8bbe350a5c2cb8521ce0d0494550e7a1ce26b288cc5910a79445651a8a110652287a2edc5df0bb6129a327c6bd0d5e193a889d39726d9443e8898810a1a31ad486850ffaa2604ea87cc4f5287943d64e089d1134a1c844e750f3a3ea1934310825aa1cf0ca44d050d18b221892865c07d0ad943264988327120542c689c91e2a12710548875059a0b22baa844c1f5040a0452841d0b122552fb61a98beca0e3177c8c8506d801a0fc202dc05b04a541ae11081d8a0b30c54187827aa083453482b501b807e52f2803cc5b05b14016088810b0291400e31281f69feb0e9c155911100ae3a827f8c05704b1376601b808097f7005c5fd4dcd9aaa119a65dcdcd19760fec6ec4fd1801a0fb27e0cd6f20b6) (ReplayFast.packedGroup 6 0x388c1738e3e92132424489890b18e6245266eccdd01fe361a250c4ab09424db609791a6a3ef52fca1685baa24748b489191f6a0f7055c83d5369807651a4218812b06ed4d9e8f1912b271511461c089ec889f114422780f32a453e2e8ec9579102e55341544e63807e496c99a4e219cc638841788f8a9cc70b941738e62a6cb18946a1535b8a12077a5cdcc8f004e4b1c5cd4d43a762469c094831e9a83350481b83fb200131c69cc8d4306ad20a615481fb040231c20ebc1f303ad0b4641482d0a6ab326c155512382aa055c89153358556205c15486bd0d6e216409694cca667326c956c85922210b4640b82a904020b4442c4eaba28a220c755843090570e841d1818886230e4c9994253a55a0e041c789cc8313062418888631055015e9f482532a52015c22b418990c606241885333871227b2664c4cb09020f9426347d18b421f42077c0ef19914cbe8f391bf034a437a829d05321454c9e3578568a5b30f8c3134a538b42167c52945e1a5ea43a42f09318a5a3228418f52a5837a37b27fdcd3b1ff60fec817512fa25e30aa94ec9b3137e0e144da515f8aea457a3b3c1bd0ecd0c1635a86bd0d820c126a4cd4905b14a3e0538373052943460da89b7068e2b1a842ca89154a0d044d2504394b627a41c18a5c9efb0bbc6accd59210a410c1fc90669a6719bc27548959a660fec808400d912a005c00c800c9c3b25c427a89209a4303fcab64ccf9dd2348407f8da8918f231c17782e31c39231e72282e11ef90b2624290d1059117e6018802b199d028605088c6859312142f941c58c66150c0f24199859238a207dc1c501f606621a2c3450bf149fe9c98298a4bb3e7490ecd2107f63eaa161c2c303b5486603a821d24264f4a906d40d1fde1a0c7f34ef586e63bd2901cf111e1e19fc785511f82e2447a8ffc0751329473e37580b68bbf13242ef92d8a30336941fd8cb4a2ef4d4c49a47b38c261eca88fc0f3298516eea6e85bb12414456961843e907f20fc88a40a9840202a24f5c9f7066a27aa397c72f230d386e17382f11c350cce52e8a6b071229da198c21d04262402192c331064a0cca491c4f51245446e2ff86070a79034606880c111bd0d161a28343251d0d16486834512254346146853ca14f29944f4914914b50cc61988332a0f70554461432b86560ab49b44ef58b1a19d21f5d57907d51c6e24f871a9cff0b8c0da40e39dea038c7084c1b899e396a1f5d40107d6306c2b1831c94d342d483d8d6e8bf3240c49c8347126917ce968853c835f189418c400d835e003228fc5f90a3e17ca4e0c21707652646277933f182e1eec0f487af24310cc6198899b06522642198c34114d10ab673f82ac8657270419889b5065626c2198c34306622ad22b2d1e3097f44ac39984bf0982159488d4f8d8ae6266a6d5c5a12549349e04382da967b0fe48534325970e0cfc1924af5870e0e4c57a4767967a1d9c1ca4c89824604947c64895912a0fc2611c50508712feeab38b931845291e2cf8c3891eb349c2194895a1da1b1a040ca4701011ac6333950c8bc71b04359864a862f0e94043831689ab1af486844af8a52480a199c1b5066606d452c8335131d118646f83cd8d5a0eda12fc2db29121ac20e8ce051e220ba476b4131912a549a043c13124fd02068c980870742097c01a921d0102022494e952d276a04340899599095e11840e881a107761ab436683592302220c3dc91450bc623d2043d193079a02040448113021a097c01a929d2a5a021c230805109aa32249aa849715ae2fec92182990a560a52644cdab07992b8e64d8f68879b02040448113021a097c01a952d276a021c230805109aa490c29583cd0902132c9f686bd0d823da4903920d0531097e8c9825e94cf1884325489585722252471d35314b91de685b85b921710f361ad911e84bf4d9412f42ad93220c8c4ca425f81020ab43bc952d253a32241e680892ad2044c03186510992238c9ad92430a5614b416c84df05320a5422c91ff20ee2ce428d87bf0f8e1e1c3bb8ae304be299a571d48d15c543d636086b30c99238e15687792a5a2b5c94e803711c532260448c8905591de615680890ef243d4ac191cea1eb0ab46d5c08906aa3226a96929d010200dc92193b5191127164df897b229226ca3bcc2ad0ef21b34a9683a11b564d941df89c49b571b349b2956e90cf43d44bb4779855a02240408355253a54b43bc80372486219c644c8a10a5a45da3bccc9b17f600dc46144df89be520a156cc8901125664156433386920cca156d3270102132c94e8c890112044c1e6921d1d4200dc92193b50a565004156877905320a547cf91ff167206f46d542ada53a02042658037113654b4089921d074e0ab447182850d7a497446281de8ef31de471853279912022499395991d414c9e90e8fb4a23f48747508fb499130204044921d06b2447c94e92430a563222467c095119d447e1ad83a106b202040448113021a48746299243246214b425384ab026613e423c50f5931e264c387899c9cff0cf4a5249c58bb6447a1e6d29d079a54b423080810112271487a95991cfe120424b849509222fd4615930f88b210dc929c43f053143d61e68035010e015404489c52b3239fc24a8ea12a6939fe4e29355138a3a8477a49c5879a54b42308081011204340898035010e014426a8e7f0776)) (q (ReplayFast.packedGroup 6 0x48b41398321046208bc14c85f903121454145828d050a1efc3d5813b06e628742d88c4519763564a138cb6943b19041ab86cf1cb904ee0c4813b06f6008c35a86ab0d6e535418f82c907b20fa446791b1175a506c15a89fa919f52d444ad4e1143a209c8be45f981ee2f2c8b08c510bf216e47fe45f98bf2233c44a5491837a374aa47cc8f1d352f962678be4a913009c0168cca860f08a418354858a8e15047b25483a6a62df2a40c55b047d51f61f68d52969b062469c4475a68a48b41178299014e10fc23a84b7169911d6a6a84c708ea008a5fbc73317ed51e6a7e8f049a67313c9a083f2965f06b45978d32a7c34f844fb4df984e60a5c154427f85f609fa052c0a5086d298e70a8df91995220605188810b1a298aa20c16725c9509e0de868105e2286aa11c681240b16044644fe98a6253227dfc18900413936a118e4d1f7d3db6a20942724093b0e7b68ec31fd223c47f3546d80be008a840d08107f242ea628cc510a82151c833546b8a8e079282accb705d60082487d0551c9a37d46f28dd1121e3622a31c305098d515e2ec93f499db35e41318cec9f073e0c686545398a2514c833854720c9514e2a0854320d151464788d1aa89f35f41788ce0a87b50f472754499ec635e41308ea895871acc561532fa65e466c30454439c2a0fec6655441a5e60bc47b3543d85e241a2464c54711914d2e3019546921f04944874d559aaa4d2aa18c8c103c1119e23390ad8d5a1ad49768697893a1a5a82acdf3215a4194a9090c09c9b3934634802f0f061bb49bf80b7037a3962726ce4d20aa31fc833542d9be639c4a118766a84f31a43c186ed26fe02dc0de8e0aa40b48147035423a06a39c417890c09f7f36241788df49b2b3f9471881bf1b7134a67f28d2907f23efa005cf031e1e36547838f111e163c342bf854100151dce2b98772a81722949a250b79d9e42dc4788f8e823b047408a52eb86f62e2c9754aff95fe28d22d9c5b32815355e10f8d569cf73c8c7588ed911e23c8273bce7b1d163a344788e76a8333c2c7b08f5f1dc223c475b4a4f949e0adc4994e37a0023dcc1748e36a82b00f411a540d84ce3d9287cc96d09de25c2831d0f929ad3e0e6788cfb1a1e23c467b4ec99d96024c6e94ea5a0c63e0c83088f11d9133a6752826d04c633a2a02c01d08da487a311cc530c454e9612192c29b1b082c0ec90769aaf08746ab4aeba74a2baa69acd35055d2b8665a82671b191ae6570870f15d9005600a88e10d713b7e76f8f08a7ff3b5477482e51c053b7e70882e51dbd2d4617d8b50a7fb00744c28294a64f08540804e538d5a4c9a138c2711ca5308669e82611d29276e1bb8c2113b54af612a952921da4af29fdc18f06dd4f061c38a9ca1374f040da506f94b629941c28a5c8f530b343d44d5fa0de357c1fc909a809b07f402653f9868251029b0c0d728cd4b662d592d8a51f163c94751eb874247aa8aec0cb22b9318e02a8c62a0b31ab482c51b5801e46d2169c2d306f946e610091b8979b4d845e64bed8d9a2fb2026c1ef009922161748884a7ef166c2ce87c8a7c313c453f4a458fbe147a50aca15149213bc522502da05a2922940c3b727c20ed26efd2ab248d27ae4f589769b0336a40e181c11b01077613881dc833f067c9404b0582ae05540114a1589ea13c45824553942a154c4bd4185830a377a6d4ce271f5206fc6d453f3970a0adc9f94c4d989a3ff2198c21906614fd616c82d7026a46fa89ad0d921ba44d40ee485990b222cc88853ed856e258a9e2d3c503690c163568304a7cb08744a84a6f862229bc1c389f8a79f056400e9288a77f4f3c9df48c7918e53929f1c2d9130a0b5a9ebcee91dfa0b9c76a53d584960c729e7d3cf1c320bac78853cf85da0bbc70253c7a18e0d0463353c5a10a0d1c4cf53c194220d1c4bd53bf9dd23bf41788e0295b32dc456c50d3857a53ca6fcc2671bf1114e6ca8e051e063c2c5218f0680af1ccc34f8056889f114c9f4844ea0fb332c70a83f91c111ea68698022830b1ea40c24d71a0fa35c29dec24511854b269648c8e9ff3230c12d48bb91763fe29dac0132203310c2999100a5d74bac29e4a2987120e4c2778a28a74b0e8c16a41ab835634ca9d0c2871c414e76849843ea72f51ec1f85093804603bc84952f5a5ea10c49c6c22311113f465db8fd0a30346046cb526b874649aa9bcd3690311287650f927d14611ec64fd8a1112f61ec4506497fa05a0e244bf881d14394ade15b883d1509397ea8489069a2b0fd468a4d83a616295c15b893a8e134ffc38440f5a3b2360a078d4ef01e203d41f64e49902e49d47104cd79c92397c1fd8cd69f170e241c982bb123d3a966b982611d49360e7c595790a524fe232bc2a90cae0aaa691c95712361b144a7490992124de2577d0d921ba0182239c47310511ea60e081c31b0512d69c980a715dd05a63098169096a1ea495b47b987ae1ee469153879a9e03fc6ea5379925225d43878964a05b262c7c9c81d14492426484881d123a52ac4b04f75837e070c7204e6b9b0e40b473582e51f2511ce40b84731c4138ee506875512f5388642c82a898df31bc4894af59c4238ec80f82e91ee928ae57a8a49071228aa9bbc8510f7d33be131826d19dd4dc6109851a99bb33747094f77950613d44fb4e2395661d544d94d879b0e0bc41748f769b0f) (q (ReplayFast.packedGroup 6 0x231c1dcce1b1ee238d200ac3b90a1246a436480150881379e55e926d159500561dc8509065646a400a8d651bce19a43488e3981ae49fc21b4de7877214246f391a8802b17ec30086c9117e035c86c82990d220a2400a450987721424aa4860725da180c7508be301a2092c451869b01ae38e271ed3c5210a0cec19c89ac9c73142497695491aca4d6c86e8157092e0c6c3d48eaa81a3034486e831c9bf7188406890dd10d1379e36493109b8748e48c44d6581ae35949ad4d87916653e26b2c49f2a9134ce8f293d285bb008c12482dc85eb1ab417a4d1f83fa4c22688c35711a60d6a672cbf50d2932c61f58c2c98a3347468886811a3d30260778c0911bd178e1d285e306ad308635986bb0d31302635e938908ad2da6296852916d12ea68a6934d25fd1dce15e8773043528661608bee93e74a7c0f591d087670ae41a183b2921f020468348fb81be168415b8a18822f08646eb88710a3627cc0f394a0822302048b140bd9922045c04080bd007e0e84265835923de05cc085914b27d2313c08884308217042c0269004822f020405e91691922132c24a8bc3121e4fa401f822507420d64627812d0862230447d81168223020401f8225074205544608111022902f601f8225074202045d48c9107761ab46a98359017a1dbc10484311142567c18f4ba9807e0f5411a40bd82aa055c11283a11182045402680bd18110a0e2c082829707187c5c14b8b8d5e472a5a6c405246d2cbe2e894be9607503c6834ad9a586116a313c4b70c4d291e33f851f1752445a487c4bb0995233e8d094488e433084136826319c9162e85b90b48017002c075c0cf2245002e067811901d6002caa380cf267609cc9d8922d268a162c24884271cba2d322c5c45901d6002c1eb91a710e60fb409780cf276209ccaa3876f26761c8420e84a10b16106c9a68fbe8e434d14916954713ea397446746d9808e1b62287c6ad2851044601d80cd022103ae067890f0232089408a80eb01ca4d14916914b069a002c862850f007e406c11891a7025e460c14c86ad0d564c6ca6489f5165e14c4a0280491e52354c2138d711ad6285409b87210ae60b9c7c74a1da2aa3c82390cb7115b22a3455d872115a927d62488495086d243e005835704e6033c08c8459268a48b4287823127620f5c9b28c4f1a662e2c2659547119f0624a68411182160444104450f8a1e4a540728b04912b135418f487d8d0642ca3d9c7b32656379a3d9ce3f1b8606fc81347718d4e4bc2311c42d0d39157e2af91668b6f359485183f920e5154e10c821f1369110e1858d48860f3c9c1fc8f4e8277129421384a68017033c8919345245a04641398443008604ecaa38427083a002c2a98307044a0eec08a86ad118250147e88f28860f129413983068aa709cc891954705e6046420e800b08b24d14916832108fa13942a9822526720d348a583bb099616dc35684c707b2188c3b3c683177a3d9a311c90f1eb9154e0b39063146e0ff67af86811ec1002e73e8f0d0ab6002c23e8f08860f1544021818905321074183413b8886010c8918119268a48b409d83a9044a4ce41a6914b218a0eec08a8bb70d5a1aac07388c1083a109c658862307fa1294a02845d229a3f446b88d87036a154c3b881c128b50ff61e8847d099643fca19922b07b20d743b38a150ae60ff4a1687890d0a1f049b885b68ecf225448785b91bde06f473746238c4611f409b46238a1a188c0f1c573142904ee22185510086448c08c9345245a09cc19082992a8e1164213841d20ee078c0c4828b051a0a149278307094a146c3df87c10f561f9409d8373143a1af405d85b1098e0d443d9889520c61d9c43e9390912b37b485d90ab1cda31fc85e47b38f6646c45d6941b0b721ec23d9c8cf07f216e4a274307851a11f472e914d0f962364a2683e918a5078e09b8119083a109c22c9547224648b4139832108fa139428689870c4615cc50a835109920c1c3d980f10b72078a3d9d483028e1d9a183cdfb0ab60c1a3b3cb7123610c1e71e8e431c8a37ec1838e388c4740dc6e39035204640447ba867f13e9143681785b9206111d62868ef503ed110e221955d08ea089408a834d26720ea422191430232132c9778459268a48b407b822f118211b487f84a92456107c1ae91811eda1d9c2fcd4431c0d11d6221811908b2551c891907704e6450c08c934506420624aae8cff02ce146c1188299051a0a141ec85b10f7e28743d586b506e60c7c1ab84c9112a2eb2221c11908b209cc1908623044a4ce41a6914b07761ab43558443095610dc23a84ca8887046422c9547083e110c253914d245a045407294c90a6201246a9444389da045407280d922464d14916847b118a0f64024853108860afca64444381ee17e4221890f1c9a06d44bd87b31419243e28987bb0f2a15cc51e45b7a05a286a221c2130a2a1efc3dd87530f2a110c1c981b50b6e505c5238ab68b6f267ca9b89b688871eec3ca87bf0ea603dc2218e4d121e06d4a0b8aba888715cc2db84431605188e08c84590c4612ac2548437245a0a64139843f18a243c47b482311165314621f931b28120d448a6462389f2551c62884a722464d149168273046208bc14c8d3903120a2c1468e5d25be4ebca26802307d2188a72ec37b0d6a4c949e14c5188f6046420f84ed224641dc22c9547268a) (ReplayFast.packedGroup 6 0x14d406b809f020a060476b831104f2450a0c0c69d145615cc4b341058182000406b87f50d3a0a5c29a813d0156027c0828a2b12120adc4bf83932781041606080010fea4fcc34e82970a6a035c09e80ab013e24240829349130d0416060800101ae469c09584e7034e1aac2108a19076d027e34e809f06620ab499e87bf0f821c1c87b8283020a07ac06f8b850302267a141ce5f27e60a0a156c957129e348c48d867f11690a0e15b8bc51509027ea0c8e5f27e64eb40b08a85056e2532006cf0b1dc20d7c75b4001818200041398231052e00ec141800d1bf2476473182d1102e0aac04f80d703f6127487085fd21e2300c2e84283850603040008297055a0d5c06b934b26f10ab6139829701ae350c856937885070304000827901a333ec78683fb0f223bfa000c0d105ee035c24b8f09093e12743b7829726d24ec401d81890c0642b494491a9055a3ab40848eeb1dee27742a487d50fb644243c0828300020f4a156c2ad1dc90bde06882f709423b5c188cf110b8e3ba41718f0f0a8e0a5c7578f09092212547858eff177a1fbc77a42f789420a5c17b88ab26d10bdeaa38894855b3bec75d82df06be06d49b78ab2822f19bc8fa84ea81a3003406b829723b20304118803b234e034408b82ad215a551c2ff8497093e205ca0291f301f50ab60688117052e4de45a984291f45045e06091a7025604bc3b7829723b20a6c118803b23a64cd440b82ab092e12742ff90f118064de47d090271d7e306c7d240d181820a5c90091a9269647649bc845b28f103069058297282a14b406090e901a207542f0869d0e1a0d541958f990e5a4f5c0848ac481a3505429680c121d214a48c9808124160a5c9b483d704b2551c06891430e42045c15686572006293c17a82c118a23de41fd8f7285eb293449842ad81020d541958b52822f02046c1865714ca0ab41aa8b5281a3551c9b4808126f2195c0688d83022d034606881179f0639ec1fd896681a3400c7c583108183505429f91930102482c14b82f901a221bc189865701824ec49b49547022e0bd480192471b060c442f68c9e85eb3e0c73d8e7700560f4c3bd8723191e259a08bc0d1062603046a186b50c160a5ca0a852905ea482caa391a7025e4ec462783d70cae0c844379193010200ec055813d16562d947fd82f7130e360c89f81169657124469c42f796ca3fec50a8b7127b217b417b40c1852e00ec06091f911421ab4355831f26320a42189c0d701a20a5c43794150a520bd45958313223a14ac8c986990076469c3b783d7025e430c8ec8ba1077607cc88886b716d92e8614b869901a221bca0a852905ea2cac189911d07ae430c35591d9234e04bc3b7852b232600ec5b6cb6d092210ac513943e96db464c5b2841b2b890bd68db83b725024ec4356947e81a3464c905829700762db40688ea105ea035c9d893ce85eb020417a80d716a74de492e40d196da482c328862126ba12445a980d11a852db6905835b16da551c5a94b6d86b6188406b8d4296a7464c040829701ae469c9bc8873258a00824b3cee31ec63ae44788f64912b035c0c4482ba7ae0b7c1768e34801b0034250c12d08cf035c8d3400d912a119c41594bf001a4f1c24f869d1f321c22006c89508ce035c006882b02fa52fc8d393c7094238ac2458fb526ce09ea44ac46701ae003444a491fa1a6248244ad1a71aaa04a48fb8bff165e3e9a2e8d1a706ae04a444a446781ae0034415803b0ede05f41398321297e04f463391a70ba204bc1ab937d08ce471c38491f71f624f245b690d31c391746633832102fa4b4462783510c164bb48e390c70e12058c2f68d57273d003606b876f105605f411882970d3200ec4b3842908424a9c24b95470e1247dc2e88273234e4da409481a7112a0d5c2648649044e003401045d1a97e247c2e88f9892cf12541eb882b02fa52fc01d80230252125caa3870923ee259c50cc2792a3d259e7cc85d117fe4f1a415c49d1055247e26a928890570754415954723ed20ae27694bf1056247caa38708923f431c9fc8c66905712440be842d0ca209e469c46998d3212441b4473185f62d4a34cc0ab1f9e08ec7d786bb07461acc1d283a707420a5c34c80cf0e62531c38494bf174213d44b380d71056286448f4ba199462ff41738c3092cf0e8c1d383a109ea38e486947318d661aec34c83a3074e2f9c5dd8bdb17422f04341835f11e2259c3988a9ca0370d7c54e4fd786be2a1a7e7c49506d13ebe24b83689f370e8c1d383a1219a2a627ccd20d1f5e3ea433f8fac9ee30a1c15386bd045e237a7b6d2d1063e03249a24a41805e2902793c1c116f300c45bc49dd852e3ba475689dd1df517860d085e106ed270e005835a907f20fc27889c29deb152c2fb4ee7a922393a242c9df090938b67ea8db11f463f5c7168c7f1f9d3aae4ef91be8d0f13b43434e7d925e2e8c5254aeb8d5a0c3c57547ff8446055c58280c103b909ae94c87fe84d3499413582691a7939762e285f4948b44c41778a450efd39362f093b09c8b033c14c4e3f8c424d7271acf991f3616e47734baf84f20202026c3d7009e003c02681d306cd2e5e04990fd0dce1f5c5cb80b907162eba70dc279001533be677839307222972677c9e9071e27ba64fccef24f5005606b850b002a552424b81de802b005432a4509812a327c95192d68883)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f4834942f2336191c1ad8609091e3282317d4150531168e17c830b291d07560458ecb047a3ffc01f917f241650bc31781d527623e1c1af85a307ae276a2d1c6d10922416a0eac62f047a45fca17920b01163b2c7ff85a31f0e22ac1af86d103aa0a62368cfff20c21a743418ac48b4708f404585a28c5f08f48bf942f01163ffc1738f870b47030414c44cf83622e6a060c0c101964ec2045c23d1ffe419414b8dd3099e411c05385851a9a022c01f917f0a5a50bc790826d01fe168c1738f8716d243a45e38e9b05f201142ad823f0e564ec40d891ce8b4724bc05e84df050a239c821408b8b0a08f414b906501163ffc7738d4d1ba63c8413680ff1a2d022e82d8e4f099e411c2c780a7047a0a5c7ff82f105ca50f4a178f8726c6191c2ec848f0a7a003c0098b7308fe1edc8808aeb1716022c90885688b0b08f404044cfa0b60a5c6e98095175e08f414b8dd31ffe419462284cf1c9e45fc294942f27ce16140e1849120c116166a68dd31e4203fc136852d0a52009c56880b10dca1c8c2c282e71f0e2da48748e9b05f232aa2c2c9e9125e4674916941d296d133e6a682971ba63c8407f8dd31ffe06f409e8d4d047a41941368d1705e20b94a1e942f1f0e191c5b9935b1ca908f67ff906504ba09cc13c8f211d363534023855b099e04f401485850c5e0a6c11e872b209e311482d80f1096e415c1e38125172a1b4482380950b46374a368c4211ba63b9c8e7462f8c5e3b2c2c28279099e09cc74d825d052e04f47ff8ee71ba6353401490650ab6011c1148c4520a202dc3728723260e0be43939047078a02543688123024a41047c34727814e163c20f844524222ea498d462f84f23534267906504e63a6c7908fff04fa0a740ce8727209e43f43a09047083e41840e08d550842374a2c2d06504e63a6c13c8d4d1e4203fc6e99051052e16122d1ce9b053608f439390fd0b460a5c76545a38536359a2c2cecb053a067439390fd1acd133e72784cf092e416a268c0cf0001133e72782791a9a3c847ff8ad120d2386c0008dd301fe133c82d849120c21a7460144cfaa9209e46a68f211c9e2b4470d80011ba603fc14c9069007e3ffc19084cf1f0e0b9c4ab868309a20ab44a6943b120d13464a883850626253a267c2791a9a2b4470d80011ba63c8407f829920d23ffc26784d10d06141c83044d1825a25d41a9835112e20b5414294ba899f04b40d88ad11c36000414c827d04f235347908dd301fe514c834906504e63a6c2ad82291ffe3154317905b0902415c24883c70b8a41848978683239e25cc395871f09a2133c3e785a30b0a1f4a6b3c7410842411a6aac02701fe02ac7658ec9033a4b1c0584d25a0c23ffc834869d287a348e3418a1a9a33415c58ec3c7024a2c7268bc9e9183e24ba67ad13105e24bdc3c1457d81fe3d621b0c54706c215f44424cef8a923c9a65cc57f012a441c9518b309947328c0e081bd1bdd328e6e481bf206131c62dc904498a7314c0e081bf1b8d314e952902e98a306f46284765805a1d92628cdef0d0237c2523c547148d1d96014803119710e563b283948e271a042a3871297fb2ff429288c8989f15245204c2b9b16390c2758e6f0d3a077c601c68327952ff62a385f723f631a25edc0211ab20bc465b4bbda34e4ec40948bfe854b16841524b91a3be2e4234dc8a30d352e860098c4296db005c8da404d8d3201321d9c21707652d4e009940488df14cc2374b518aa245d2258c69909612bae35e8aea967b0d4404041a983524a0a595cb7318e1177e2ef84aa908b08744224af38d7a4162469c3a323151ede09a87b685a719b4169446f8a5a11ba26bc65b09de135a3cdc50101ae1e6a312c22f04620a3446c82cf0c4a234a547c6032acd29361f58c5291a708c4957853d07ce234a514c00b06a92866a208ef893bb33bc53b8a65071a27e245ad0d50a7a092c16c48959b0236a46db81bd1c5d201e18288e109951fbe9a6939323191f5607492f88f2303a445f44c1898613042b183ee8ecf13b421a466f843a4a4c69245d1a27a09ea0a5c02d166206f4004814a8b170a6c9b344eb9c3239cc2dc8e74894309d40404467883e1a7a1fed075167a359a129c253253907660fd81f303b10f360c48313850a52fa188c6b71856300a168c3b521ca0eda141d38b22510426901876707f9041613c91b6813f3b5c78882e31dd1000614b80c104620004082849f050610b424a803b055a1fd4055813d01ae4da49d8809f08521a7480b858b0ae628aa082c109020a04bc233410983aa124421591a71c5653d2082c0d700020a5c01d80c1055a041487085350fea125c11891a70256042413982790cae557409b811705a23a8c46d82f719ea0fec76942f786be0a745478a9b1346207454342d18b7253d422d842108763b3c403908c822f3e047c783fb1a2d04261eb90e10a6a125c9409581095e045c12d82d11e12042477b8ee11d0e00345a84109942a04245148b708213261c57981090682391a168d3f31fbe3e9c7f18ec11ed63a44342901a855b0d348db876f27620602082c297018208c400082831c9a0412141ce63250106061a683cd2511041606b8001052e14d406087f5015604f404f810528324fcc0c08ec304f23a9414182e71f2a0fec68c4283a38642f20c0cfa904f23fea082c13d01560a5c06080010fea) (ReplayFast.packedGroup 6 0x2c45b18beb033b0b947eb40b1963e0e941d383a1075617c454882fb16c1027658f8bf3180901b61d183a118420624618406b80da17fc036806b013a0a5c722409d8bfa127c2a88a3b16de010c916934523e250c4595406b80da17f4058809d09261264035819d093e15445b78c07165502c604e849300da175c2ea85d3093201ac2a88a3b16de010c14c80b109c6139c5b280a7272607e40fd8061243e03c2058c5511476464c1a984990926127c04e837303be0d7c11e8d74813b124c03685d70baa176424c806b23262dbc0218297000220a404e87f5069a3d6406b842309c640ac11e80b081fb031490f40b19d4e3b4417b8f96813b124c14b800100da175c035919304ba154451d8b6f1eb2035c0c484231a7e3a5c81a90251c863b1c058901280db01b4214809d00da154424981d50c12464c1a9849f01fa1264035819d16be31ec468845a813b01b42a8849303aa1824035919306a20d4c24f848701fa126451d8b6f0faa10a4916906b09ce062404e41d583aa03f424c85e70aa22dbc0218321090e180c1ca83050a3a186445992c30a7a00649768b7e860b1bd46b28304872b1bd48958356860b3d6486390770a364a6c3df91c70ffa44ac5d541d5893203f437a855114762dbc06794cb093e107424384930c060d5c17c90b51ade3a8c8548e691bd6534c8478229008e1afa07ec06b0aa228ec5b786b50d6e075445186650ad203f47b480cf299639149a28459090e124c14a84c3298103f65b785511476075424c8493093e121c332866700d60c141ca8297084603f21cac299086a44549c943058852116c20e829925860a54046801d05b642cc6b78ea32152423c7c894d30db1075624c84930aa2182424f954523260d4c035819d831240aa04ecf0f03aa390a035c09d09320e8c8c98e1b072a0c1404e806b0aa228ec246850503390e56283809c860b0274035830509361c12182c09d091a027424c809d2326126c03583a30aa228ec70d8deb1cd235bc8158f59217203fc0de8c1484570c1490f409d80d6464c1158eb509124d3404e87f5252e125411e90b2833b3d646f58d6f205603fc2dd409d8456125404e822b1d6a0674142849f20563d6485c887d0e1108f6a4f8a148457067404e828500d6154451d822b19420e5411e8d6e872b124c34e423d86e6077c7ac89591bd508ae035809d06e606748c9822b047a121c249934d06bd0dce6518e431b16070c737435f83be37ac2be8927216508f61af8ca304790d7e70b8d8b01fe30aa11ec1df074608f46e48f0f206a40e407f891b12560ba42f6902b1ef624a41fc864909920dcc1b88353201a089c836423d847a37dc7b390bf06be03fc22e934d124d08f6178823d12363d7c07f8dee86bf37dc7b380ff0b76246c1a682e51c6a4534857423d85e2348a115c06b03be06742a88a3b1a7e33846ba8cb3045635a42438d7d289e348a115c551147601ac661802d1a7e35e4092822b225a35f2115c5511476343404e8d3f050a0d748c9822b06a647da115c9970c1234742e182e5072a257c48d419d8746464c2a88a3b1c36124c6b78b6f232601ac1d18e1b093e124c07b819d1942180c1ab82f9216a37ac75187b3259106761d191931c3601ac2a88a3b090e127c9a2922d008606743fa81e1132e28820cecb6f0aa228ec8c9809d00d60e8c70d849f0926121c7ac934d245a4d3c9a2828516560d446f581d51c8639bc0e1819d0f61075665187b1205642cc0ced4b520c502760358298811706fc6ba406b8aa228ec5b7919300860a5c72480d726d201ac7388d79206a3d8c7548ed30052011c11480cf0846424404583c5013a1e3c1a685350e6e4534a0186dc80d72dbc2a88a3b01ae0a5c8c98043019e108c035834d0a6a4534216842901f906564ef814da4ea17ca07ececd21162e6484e8c1b212902c601480470ab60532035ce4906ba108c0358d0d1c2e3aec7458f3b005208ac02383c5013a461c39b86dd024a3d6423e8f5080d7108c1ae806b011747dc311842900db124c84c406b9a7e3b1c74b9013032a0672033d0651ffe08f404581d500d6019c98c86ab22ba01b401e8f2126c643aca1e943880db22ac7658dd30e0a02041aa8d4d05f20c2c2678e9a80cf01ac03380d71ba5019e0458ecb1ffe0c8411e81d500d614fc1af8f87228a099c036836320d2415c2e28e4f024a06c41159065012600b46568d190df61bf402287230f3e1b9c23280b101ee03746ec8d4d00ce03f42d1883114b10d7e29f806b01163b2c11e8fff06be01b652d8f2105760a64065894e80d701ac036853f83aa393c11e8fff05ca50f47c38267a6c6004c21e406d8b0a35340358fff047a022c76581d51c9e41940368ee7038206f401e8f2104da296c821838b06be29947c390c515724d8ca4a82ab1cf901b64f4826d1e4101ae11e808103aa393c045823d1ffe41946a6806d1dce01ac4bd897705ca50f41338f8726c6466c5d08e9a80d707547ff806d1dce022c76487d31c9e35340148ecb045608f482d86d10c8e0bc469289e908f601ac68c406d8fa618b40ea8e4f1a9a00a40458fff047a3b2c1159065007a505479093630a7e50bc136943d111a27a44c781c1027e418482d847b20ae39745a8806d0fe6108436e809d208d1f4e82d81d51c9e3ffc36882f124964192393c97b13d201cc48d46d18116)) (q (ReplayFast.packedGroup 6 0x132430f8718878b0d34ac043a598f21efc3fe85a10f861eec27a83350eae184c0b0875528224d5c31b823b275a156c2b7865911090e8e2b98d3282c7058ca2f401380260b3494442f9842209ea136c12305c22de2131d4b9151109069c984210531052e20884568183107c22b400584ba02040a583a504da0304131814b19da1c8467580ab04ba31a43c186ed000a327c90591e1057602da002cc690efa1f5c3bf87df0f061bb43bd8723005e097438983c1220e0b9c66f82bb0562148468d917f016a14b400290e905f20902136c2630182052c136826101fe0e8a1e0c2f10d022ff21d1c02f1d5231a43c186ed016e4dfc74e8721038633a420f8e9e81830304131c14b04ba098c136826123263a62131c14b04ba0e8c131919319cd0e8e12e91931a9503060a5825d07461c841e283c11982337c90588cf193e0a5c060945119e50f161d1814b04ba0f04660803d119e4d8c64f82970d02481467943c182960e962dc88ce8747052c12e8d9104da098401e8e951d524d8c14b8c9f1cf21a0447885811d1e03044648dfc829709741d29193233e0f040a58da5052e00f47b1913f1d724d8c2c083a312ce1a0406088c914c5052e1e08f63227e0e941e08e89008e09748c9919f00561524634877b0f061dfc3be87230e061bb43ef87d7172e052c531803f22fe482c29683a30e26441c17385210af63b8c874812d05f2090439d86ed228e02da0a5c14b037a2d221e0c3a504ba464c1fd919e874b3434685825d19c60e946879363007a2b849058a63227e09748c98cfd18d21e0c37687030ef61c8c3be9363004a004c2a2855b037a2e5c0a58b31016e0014004808f16f20b9467b90df05f2090494881c8874b179c1d28a6304ba464c67e8d0d078232d414b8cf1284644fa1e0c25d1a1a464c67e8c690efe1df43ef87d7227e0bc438943a584ba342c8c98cfd074634341d28ae118d21dfc3ef83c51a0a12041e043c59a16150c2e2913f0d0215d42f743c184ba0e9e8c9955c874b0a5c0608f828747343ca068e8c87430a2c011439584e62da411a423d91b2092411e4377a3c621cca3642a98a7a0a5433693fc84d7390472185b91c0903b6020843081930ea443180ed04d60c841968343068e0d7c4ee81b50c422f8c06480cf045e08c44ef8a8b055222841458298855318845f1886906360b3445a426b81da0ea406494b9056a27040d2c7750f864c52076c9bf072225ea064c18901d20a1413580ed22221adc1be81ef034a032416c852d019e04540fe9242819303a414282a9115e090c064808124590da614291110d6e07f21afc35f06d22ad41c88aba86d30e4c1c68ae886bf287c506838f14490c161428e48847b0a3414592ca84770e7c3e84205850a0ddc0fd826a83fb0a14076837d034a08bc01181f5848a38820eac353230a464204fc82b013d06767a28ef11e92155470641799a1a3d8c7b38f51038a385a08ec04b1c3609ea058c0950afe498204ec17b037e000a036c41d08ad012e025806d175e1b04359916b013a0e941d091a9072a3062036c1790162012c04e8b1f046e08140fa827b023a0e841d38c67074a0e841d394c7297e012c19086bb0d6607d40fe8369092612549c7869515be1c2441381db124e01b20bcd193009502c6025848d06d10276058809d177e1aec1d186b307422f040bc9465031105e602581f503fa05e424a848d03b505e61d085e281630da404e9375177d02765ef83a3074a02745dd937b013a2eec6358b5d064208f204ec04b013a127c1908be721ea18cc73f409d8642012c35986c116ba45ac04e855517cd0276025849306d1012e0ce809d15a202c404e804b16ba02741b4823b177e0e941d091a9092e43d2025c09d16660154040835f013a08ec5df830519062eec1708b1f05f60da40258743024e11fc5e9404b874a027411d8bbf060a320c5dd82e107422c7c17d8ab503aa16843168123033a2b441fa82650ab6151411b87250eb608fc025834b02f217441e08ab72a2e3c9c61c43c1813a11645e7435f874a0e8404e823b23522efa182c09d04762efc0ce823d86be2f9a11dcbaf013a067456880b187f62c5204ec19d013a2ebc182409d847a0274055869904760a5c1d283a70742531ca5f83c101622d6c1758ba687832c7c60582fb17dd08f604e80ab0d3208ec14b819d019608f4267409d833a02741e084cf07420e9c1b483a327260f1438a8188899f16e461d43c583fa1d8a1e0c3a7033a0f041d283a1165e0e521e0cbaf033a0c1656883fb0b722cda04ec305033a0e941d083c1235216e487a8c83163e0e941d383a1176a027414e8a91150a0ce44d043c1860a06741cac5b918390d7e87a855483ab2c7c1d283a703a90c160ce8ad1175e0c141fd8b12860b2ebc0ce8b1f053a156c568854507820e8c1d283a707424224a5f8f9b298e0b041828b0b166e2c5c89b9104860b06741fd8ad0847b2c7c0588b5b174a2e9c1728730833b08f435d86b3033a1a5c561419d874630dc1d0818915a206745d88ca70a920e9c1d1939318ea0a5c5a7809505ef06c4520423d833a0e9c1d18bb1272631d414b8b4f186e2b441d0823d16ea06f465385090cee062211ec0d71a3d067613e819d0d320a620cec27d163e0e8c1d38bdf186e2dd414e8299015608ec0ce8c0083ab0bec1708a8481632c7c14e83a3074e) (q (ReplayFast.packedGroup 6 0x67413c8ef113823d020cec2791e8606744b989c305d63c124e1c6031e8604f4aa28f0516823d1a0cec13d033a265c03095811e0a0bac0e0909a938304f413c89c1091e06724e0c48f12e73d147a089731e2e15143168f4905de27047a1847b1e7e397420787f2938329144c1c67f1e8d25ce23e848d09263cfc7a18f490b8a0bbc5e487ed0fe61e7c8c78b3b13063ccc2118d9c85bf0b7c4b98fab05c246ba4b9c2e505d6265c7b742df84aa09ac16f89971c49235646a810f0ec5259e422933c92bf0bb417584ea92b3566441a8c2727e5186630c845a85670accaa7492780ea26d20f2c1e51e9923deabb957a90fb112c43e486f9d4238fc195455b8ab62c423e8c22119a905ae0b5940a8e4b407433f90188a77444c093405b80b6068c3924391872214ea3d2cfd51fa616e4778430f84aa1e9437884270926121c214841d1b6a00b443784931f920954243830f0fa1233e2dc8fe4861f00b40df88cf024a0c3a467cef30b723f6a437cdbb1f9a3f747f3812510dd1e962f3841d08521bc446784270f4a11f47f148cf884e1bc421482550f4a233c23e8fde919f233c23e8fc8919f19fc2a391170fb61bac46781bf005a4e12467c47d1b691e9612a87a51b663f747ec8b2516423f1a3d2c255024a1e947f38dbb1f9a2306016886f837e0c3a3d2c2550f4a1f467f285b91ded1e962a385c50cfe1f446d791170f4a2cea3e8c125005a06fc63f87d118b23e823e8c6e5270a3bbc2dc8fca8de33fbc7f685b91df909660928b3484ab38c471985b91c05076e11181da842321bc3e8800504ba1ccc12a85ab0d9a0eec0f98455042214a402b841f08222f348fe86f121da180c34e425584ba00143e880570d9a47e412c8255001e00641eb85af1cca0edc20e841f08222c3c2ef47d184ba00140408c912af2464c9ed47b7a61a116a382c321045e09d459646d9958e0d0457b46bfa2ca354a359d09d0d02427a34ac6910d2607da33dc0811a15119e233845a8bb3489c2df4171a68a05c43e843e98ac60fa45a9802288a3013c22b44438a3a4b2a1f9d0e31aee0bbc66e437185de290a187cc590dca4e12186c92709ea51ca16dc4c708961a52166d0d32a090a4e15d8073069227ca0a4d043029227bc1c38a6a82930e3422841218a9e17640a481ef03e2048433482db0cf600743ea92d3061a0a4a090c121052728eca65412186e20484a1585d9218a1b2486b87d506ae0b3434986af0d5a05240f781f10e0a1b640f9820b00c20fcc1d08293061e0a3429e83e909950fce86286c9045e0d6a187c35b27620d5c16690d7064217642f383a105260f6414686250a7a0fa43d9851b0f7e1eec3fe8795147a4a6c31b8a39140a1a9c943412186e205240f781f10e0a1b642ec8883228a0b6c16b867b0242007400c830f0faa361c14a939303ee14c4349843700d6124c1f9942107e10fce07b88f686e305240f781f1061b1b6414c41498bb20fcc8868719061a19a40a483710886033c9164443988e02021f9c0cf01ce0fcc2ec90c5053228ec2218669051a14f435986c90c8e1afc6a946b386ae0d6c11788d888870a641f985d908864e4c38a43f38bb20fcc221c7d501d2110a1f9ce4500c203b486280f70bb20a5c8c98a3b045e01ac9a287b7022a046435986030932124c24380e7118210741ab912b0242233c29883f311ef1ecc7948d6b1b9e0ff405b86e518b216e484648cf803a0b3414a48a1a12e42642dc8f408a1726244c0833b12f50a4e6888569052614f2281c0df0cdd12d67508a1880c3233c00a95492462153c47b8d65114200fc000925b09160a6428180a70b1e142c20d8d5124224bb486e90d9258615a403088a3096923deaa488a1119e000438d48f18c065522467c0d726b522d65e39288915f1b2467248a5a3e634d2450c0cd0a16228486c919c9143020403e8221235922166f085b91bc521f626083ec90c7193431082d88de701d432c86f302fd20c6ab4832483b706840ed482ba67a20a603a82150f7e1f0438390f72581204e19091b68fa717b40a384ea8fa305b445247b180f20cf40c1478fa5da15a434d477184a24d023adc0ff1025022e670808b19851d5e0a3826a8e87179c34e404b809628a239dc04b1385028602580a08e63012c70d410b8096042a005c04b001511d602584748e4b012c95e472180963f422efc04b0bbd1c660258d26810f012c04345898096162212fc04b04bd161e02585868a23012c288471380964852382c04b240d1bf60258bd08bb7012c2ed46fb809641c2373c04b15e51b6602590048da3012c66846c7809631ea320c04b0c81016e025805a8d87012c631405d80960172360c04b11ed012602580488d7f012c36343c980960f2235dc04b0d85173e02585ce8d67012c5db4133809604ca1b3c04b06cd08260258208840f012c10341f7809607da0a4c04b02910c0e15e83028d33032cacc8081017a307a34bc4f5042631e48b781ca8d2b0804a8046658096028414a4659842a4aa2311d3f523cd1866208869e8be722cc92245f18bde38d41788e1f199a0fec71245ef85ca0b9c275420d841a504a2f1d51d0ae61dc2008c011003a142229fc0110a7d17461398231045e0c122d1c6010bf61e422c2c38727010da607483688afb48041218f711ed115ee1219201050e237a29fc01d274114269de88f2899f) (ReplayFast.packedGroup 6 0x2f0c13f86ef0a6e23ccac485ab8b5645e2479c4330a6e029c94647fb81022f0a377d43f0ff650d421c9165118a1ab437748dd975e2f0a463d2d52865069e04181a708b50b4e0408279094200dc4638ad716321fd4463808104f21284860803705a62374167940110d244cc05f80a90ff610744f0906907ea421a46ecf6705a6020413c8fef165e42943b1c10f05310b4e0408279118e2fd47f78f67217240e46068763165e429446a810d0226062446b82d31a920dea3b1c297046209e401b84a1059e237411e913301461d8c0c448c7810209e47f784a12172231c5c44443a4020a1c22148c79fde3d9c265940112b1226e3288084826304c459c814709bd22661958654912f141497648119bd215443f68db914763304249848d08fa12546fa8ded1bca36240148df30a8e26f46e347ed9bd2124c23e8df5091a12546f288971bda36242e28df310221fb46f0879f083a2cec6ee489785de12546c44395872a003c9da483f83d6484a106c33504191f6630f8c330992468a156c2ad118d1e9e47086528f170d0404242a3900a46541514761a55e02023afc97b09ea26fa392c725203d033606680008e8f0bc470046998bde07422dbc67f0b6d19c62228436813b1fcc8c7809c8c2f19fcabe44f38046091447941ff85c607fa227c67116950ef61c984f28773009c69041f5801e07d2156c95f0771004e00e80128407477c5fd419f8c5a20fa0b2c03f0559042e0cf876e807700ec08541638822113a042c3bd13ee021454181630c2e29b20b1c3bd010a1e9c44b8899077a02147bb816314aa04443a3893882c702141de92ab0f4d02160b1816514ea021410183bd0d3230fc9f089f70ebe47a234cc08502c624e444c889712ce29520b2c163127202143348899112e4aac52a81652a164662101cddf24bd058e04283bd13ee431453a816304060ad40408a55040a2f640da878b06b604d4916838d28d2389a101c163218a29d41de89f704264b8a0b1d0c51d41021653683bd13ee021453a950d036a199c1c38a7f0f16080a02bc057258502161de89f713360ea428281b51d420d6c3c58163010a095453e93e107ae11a4333803f16c90b061608760877b1a6453a87d900c20ef4a8b469980c22a0c34c8939043a217452a80d70f3629fc14c933f04fa370a3ecc7d90d32491c42ed1f90d5e46dc8778841a0f64d823ecca7524be0ad452a808111cd0ef61de8a748f6b0e3ca8b43bd877a2a0a3d3c9f714ea2a0c4cd932928351e2e4cd948b13ed1d9e000826a8e8f05948cc471f93120ce451a46df88b6031a35fd0b111b9199649982bd14d5189e8f18d528ab34e2c6a9450d88b210fa269cd151a3512c64a88acb13222b3a1b8cacb159e53c4508436b8f1631a2036c06d08b50b3e31088de8587132c32a42c18f864cfa12bc6030a0a22ba103c2070962223c08a41e1827212a20dcc65d05820e241b54111804a566205ec89b004603bc1f284d308ad0126515897f10820e1c1c989cc804b0894067827f03c248b48a580e701ca0dc41dd8c910d560d64012800504ae0c2c7f44025819e2e3c088827f245a452c0f080e506e232441ac822507761aac8c9934500920dec18580cf04fe07840738b8f022248b48a580e506e208941dd86ad19220d647b690c5268a464c05e82c300920b3c54587a9046614f472983ed095a0f64012899706ba1abc06c80f706420ea42868627095213b420f81b904d64bcc27586810a2629ec3dd859f244106e652985590cca2f2c0dc8c3914f2297ca3a8a7a8ccb06f46a08d3722c204942e284650f4e1bb48a185b924ed15664bb943713e1143682e8c2f2aba34e422981bd19ea236a229ccdb1c960fec7334049853219941208531086e012435f4371a18a0d4c3988997273246442ea94c884ff432c0404111a56204420c2c5ed28c100e6aac840f092a00e413f8493091a11f41b8845b03090dc6214947884ff033c207847d091a12542498185083a0dc413f418584d6407c6e08185203a3e8c80a90190cfe151c17787b486e3103c246849504d6124c23e850d0ece0c3c22985b9206e408c6e383712021114e81c90251b920dc4809440f826e3c2201cc40f28f200e420e8459034e020a207d47908761af43578449088e304c1ea842911a2109c2e1846f29b61284aac916b081e114c0f190311b8a40248078e930a8215642bf840d04524b6a229d0dd28ce472418e849508a346a432a440f8b86304c81a8dc72022402c74a857f081a08a42ae86df0e3e151c81b82fb892640a213fd3bf08a5099698f83ac83ff047c39182fb04ca1f640039480834f0154228406d81de01b2093c1a710b902c601385410161031e7a080c708fa049a0cec54f2829031e063819d1e92124c90b419d818e485c0638d03092a3834014848d1e863cfc7a28543137a3c12093d217018f2ebc77880c71c1a3d140ce8edd024e3d240ff84a11d05049e77880c71c1a06742a78037046a2dac093419d818e067470640c79e8a125c7a48481092a3cfc78b8baf1de218cc2508e8304fe3b7478b819d1c1a04b477891a71e8212042488f3f1e8617144c190db0fe61e044368d9d00020134063419d833a0202093ce83064208dc13d82791de23d1413a8e831dba25cc7418ef11dba0bec1708f4109263c5c23f8f3f024e103c3a3497383fe3d220cec2791de2)))) (q (q (ReplayFast.packedGroup 6 0x154451d804308fa12542468c6128ce551c2c780a72596028c0ee959903120c149a693f112be0c8c1d593dd2362073462841dd8aa228ec0998297092a1234a3395470146010c630858f133211f404084a100724b54a3181af0fea132a0d7c189060a47da051d3bf014504ce24988a0822716e4063410f86762762086c99d071e263a085c0df056e305a05ac385056a545a052cabb065a2b3a046d45b1c21007e00f8762810f27544e7879713a1007e043808d016a0204089810d0266223c052841d021e525c213801f0d3a1d8205ac427010201f403f810f0226122466a40a5822600941da408d811a021c213808100fe01f4087811303ba007c08686c109490236040801f0e62021c213810f010201f403f841d13ea1f441ea8113021a1164046801f094202941018ad7055e0eb42b140a5810e107408789f5061e044c086808100fe116404684cb185a0ed48d440a382120bcc50d408d97e21b0a043c31702260434087808100fe01f400f80a3083e021ca4b808d28a603dc0888279014a042c46a847b2b2e06241358f9f035e081c3f9825f00620f4c3c186ed016a36fc1fa8dc684bf0bbc6268e5d1fed081e3758781226236f47f9802d26fd06be00f810f01ee0b4c6e591d7200102960438081003e043c13c865104ea0444089810d00fe01f4051841f292e0a3c00e80a50462116410381af04be141436743178226021c05080a508b2007c040807f021a1b0c9d584bd225604449198207a3520d5c32a4087814a0204118845900fa01fc08681130046021c10386b50d561adc2c692d311020dd413a848518924baa103c113021a020403f807d004604cc0528459062e1ab410386c3243e4eaa103c11301020c5c356810d0e2601fc03e80230266021c10380a5003e08c422c810f04f2128415692891ca604444728985063254d43fc8d99175a0c8c0de9516863304442a9808100fe044c087807d11ca116400f83ef2b2e06245d684771f3d0c5e040807d08b21b448c18113021a043c03f801f0146008c0998087040e029413e8319051a565c2838275031209e418b82ad1f3e46a45c189c5175a545c23bc32d0ddd0c66089810d021e020403f807d014a008c0438bdd29910296040801f0462116403e807f021a044c14482870f22008c1038087026611dc28780a50bca1af440385da814b460c00f8081021a1ad435b82af10d62d1c32691a90585028e22c8437014610fc33584e10fde08c43c840a388b210dc053843f004604cc5b2401f814a028c18c801f010201f403f810f2322175c2ea8b65261d029604083190146044424784af003e11648e682790942153c49c8fb4814702040878319003e028c247843708b201fc03e86430c7a161c47580a508fe12841d686b716ca494a1f7c9b9133e2bc44db40a3810201fc3b180a30c0a17f48ea88eb00fa043c38d8cd908b2473499d8319003e0a340c488ba81472ebc98f80a308b24eac1f740a381024cec3b18873111e028c053831900fa01fc08783a10e36331c2a6c189081d120e6cb8dd10b72374a132c351049609921f7c4a107590c66301831884831a443348241086d0c665d78113021a043c040807f00fa17fc30383ef117e141422c84a1218a043408980610d82043c14c92ed26360c6421b91a9061d0fbe38c808707420a62052c459010201f4086811307de029437e401f8a9a28ec040849f061e0434241857d003e56648d444838a9a120c040807f021e01f42138113093e33542b1c08100fe107403e810f021a566401c818905320e8446b8a8b292e0aa2241c4830102124c25782752ab20992241c08100fe11649d5849300fa0fbc1f4810f084e044c24f8cd5083a0434a4b84af26761d82052c4592756158c0fc80a50926121c26140a58ac611649d581f90102043c02a807f090614c405244838906123c261497d8cd2303238fd0cf27da2a622f7ce370bde38d41788e1e86470c8c508897b065a2832191c71f13020c8c4be471f86720c9c50f450ba136142c1a0871e854b077c0ab913483db07b439e82a492732dcc9cc893892ff26345f0890292e736c40de8fa292cf3b9c7ff437b8c1206242ea837a8fc7021452987e292b310ac0634939835e46a248fc45711eb0804a3184ca91e705d437045bf8b4216fa46fc4930ca9230609288c091bb033c22d48859d420b0a41fc413086d203630983350c6d1fee10e93d3107e321a351c6a30b7d1e9e07a80328ec3062401c4757929a531448d470387261d5a269c6cd0f4d000e381800287ef134c1fb83fb1f11193e51d8b3d0a52278a079c6df0d5e16b407994ea8b5b115421084568b53058493441db8446076c06691bc8a6f16a432785ad11d50b361c69564849f539c07f8884809b003c00b824f11bd00ce0199317009909fe166891e809b09fc0268bc2806709fc5e18033009b3c945f4804d04fe52fc5e19133286a4f1c5978621006e128446f40338ec20134019827f178614dc47a9133101a0a140c48c4a8ec31fec13f8bc31c5607d489e40538b3e4bea026c04d0d5a3c9446e9435178612841da895903e21d82026c8dd076d00ce13f8bc3226600cc46e9435009a3c94041805308c22562026cbc304fe00cc04180531c560134728829718963c9471088f3297d01365e1827f009a4bf2479cbc305d62ebca1a46ef856a2a1213fc0cf0532) (ReplayFast.packedGroup 6 0x16c40fb40a38a6603ac0518ba9044a1f54120c1ad052908960128111065602fc00f856123fa49cc0c4925c814703ac00f80cf268a02fc0889121063a4ec412880a309be2ce4098889512be09aa0fbc111004a007c65b813119fd07961a893d482d7002c9ea412181d6033c29e801f245a43c4286829881d7033c01284370b1e0a6205fc0bf2a8e03ac3238025003e04846a9816b0b621624722416b817e551c075802502421b1c06782408243551c07585fb0c0202fc08885a30be622cc23b835481d7044405f835b06ae551c090801f112e05aca4340bf912e03ac07480bf02224d2c7509547004a007c2ff860711964be431784770e6603ea0cfc14928b903ae05f934b002a551c0758695033e551c30380bf02224d2c75095470bce009400f917f04aa116406788950caa510423f8feb1b723edc7ed8d2b0fc601e40db40eba69602fc00a954701d6067e0888ea10262095424b865481d74d2c05f81111d4203ac012801f11ba1c542af8cfe817f551c30180be82e305c426240bf912e007caa3802504f6153c117816f017e272cabc844907c62ecc0fb8693086e446c14b8590817f05c405f847f098d05c600f8170817f007c26280bf288905be265862682d705bc0b540eb804a007c22480fa817f02fc9a2408daaba2fe467f408b8b3e1762012c429004a10744fa80250852116400f8493011a022c3db9569268a1ab4a199579023a464a045c0250926109c045869d0449022e0f28429084e007c916802508fa107427280eb011a124c045831b235218b40cf828304c9067e2138025092602340f291a9115e0c6c0cf802506360eac249847d084e007c135902f1a7640840e29032833f009498a87bf0f0e11f4213841d0852007c91684e501d6067c12c431b804a109c214801f01d60234249869d01450a0e83188af15fd0796012847d084e1074214801f245a13940759345011a124c045845907d647043168e3f044a0a0ca42831b20c6342470981e51ec10c6e0128493011a007c214934508b20fac8e08e3f01d6545c4af80c88507023400f845907d6009421493452382124c71f8225084e48b46c6851b0f7e1e1c316847d083a1394075808b04ca096483142658b7242f46b98e6d28d642aa12cc02508fa109c20e8429003e48b427280eb0926022c1e889870b720ce4201817b09d6291c72c4225804a11f4213841d0852007c91684e501d60234249808b01ee09543788225119e418c2dc935310223f6c1788b08844b09547798d931dde3bdc01680b2811b02348c94115aa2e275a046c025003e124c0054043899a248c27889f8804b022c2148025102216e46d04025803e1074214808b00862dbc8c9811d093e0964243808d268a48bc213835108b203dc016802521be00641f68d6b1e520ff42dc80b32119009600f84290116010c5b79193023a127c12c8487011a4d14917842715c603ac1a88dcd004a116407b8c890f66103c3748edf296a2df2059c57f10fe4dfa046c043004a0d6c00f8429084e010c08a80b307aa009400585e7093e48b49a280eb011a09cc112812116550896404837a811b007c2148043004a109c9168d8d022a44ac1908265011a0892132d35313a24a6c4ea42599cce16e4708408d811a051c1d181b4844b4d4c1d18a34822b00941ab40b3804a007c243873a8087010c32a40878a6e4912021c0870086109c2148459003e09ecabc80eb016655a43288323093e334c19240b3808604448d44087808620c41954043810e188422c83eb2966464c5f182650ca2127c98f9569083a010c66c88eb089e1532043c459149a109c214841d003e021c11287b711da48b49a281150d5a1aac07280e7063613a49d78043132e22d409d40879d4211641f58a4d0116109c214841d003e02cc916827b0496090c2a88ad301d635ac71e850b0b7216d415a84f120f2021c36c83db15f502ce22c83eb003e3ca2045c459003e02cc190808b04b20a0c8d483eb14d10c9613d95791e510a0e12c808b01660c842148459003e08943db914b268a045435680e706e613141f58321050609ec19243738852007c9169345044a09643908a6884b3061c0458b0701660c842148459003e132c23e8cb1268a46a43db914b0d5a50ccabc827b14a602144f582132079061e00f80ea8117007c04580b30642194424f8c11234a109c214841d245a13a483590b31b9a261a045c49501660c84213842908b2007cab481870852109c00f922d20d62c1c059832108b2499c04583eb0655061e24a83212ad209ecabc847d092605e4916906b181e0dcc1d5895f1421022e6ed808b210206fc0c340b3a32602cc03588de8167109c214841d003e03dc0058d2d1f9a36ec0138655092a02547f38255037e02cc37287850f3e11f412c8fdc890b15cc2bb808482db00640b684c088ef4b347b443ef88b611144fa437580ea1fea18ccb290d650c5e24f8650860b077424a88a085a72c1c0ee428f812645ec140425f807e2f1a0eed04f018d04ce8ff893481e7154451d88a10942097c021899910d204cc56b8bf5091a12540ee88af0942010c58c8551147600e4aa288350532062406788d325aa47dc079425f8aa2228412f84a11476132ca0091a90aa228ec3d2425f8aa228ecacc85511476228402183b713321ab4463420780020a620eec0c727be128401c82970266)) (q (ReplayFast.packedGroup 6 0x187430d8025030e1af435a86ad046a50548bf853d001e48b42888a8b000a11040cf84dc8137002c04386bd0d6a1ab405f81110ba61bec04d862107922262012c00b010e1af435680bf004a1bec2a78621179900960c393b10016021c35e86ad0222009400f80cb0c42012c19586bb04aa49cc09895248197061c00580870d7a04441ad8ea10192095493981310969028e29594c88017021c35a86ad004a007c074800b023a0be4075822101964a54473922d01ce173c87980a281d705bc00f808701d2002c08e802501d604840ad8fb71dd616e47dc416f803e021c35a86ad01d2002c17c811d0462177418a86e70f22316a0adc01f010e1ad435680e900160be411886bd017e04440ad818905920de414b922c82b7021c074801f023a002c0758121003e4872090c111003e009405191a881d7044483b801f010e1ad435680e900160be408e82310c1602fc012861b0c421e4412d938b07ae03ac28d87bb0f86356467f8cb7188a0bbc8d885b50cf21f3411d8399151103ae0438621003e03a408e82310c361e44005938b004a03ea074c231010e1af435a86ad017e009400f85d30df6026c3c886210792156413d40c9822202fc0c4801f0e763a8412c40a38c5605ba04dc63f2321021e04385070145022e56594471579021e051841f0136044405f80eb010e07dc04580c901d252d413540e9804a007c13140c9813602fc06480eb010e09aa04dc111017e03ac04381f7019e116483b80a309da007c9a284f90a321eec3ca87af01360dc4563845d05320a145448af12a6e1d2c564409b822241dc05184ed017e14643de916d0f761e543df870701d6033c04384f901d207dc22c801f268a026c5808a3715f2524c9cd87b106be29dc1b48aa715e254dc57e83d90796056a04dc0a301d6021c01280cf022213e483b84ed0a321eec3d780f702420904519845d08f6196c26c84d71b0a39a4725809b23ad09060889077014613b405f85190f761e54075808703ee00940678459003e4d140908a2f04822804131c28501ea32da120caf12a6e1d2c5184121814603ac043802501d2044483b84ed0a321ef48b684f908b2007c9cd83bd104e2b94190812083ef0624135412187d632da074c111017e538413540878116033c05f8111004a007c07b812101d204c404381f7136a275c4c0870f13920a1407a8d5283ef05c403c8d6f1a8e32f44d48d5a82e327bc0a38a5c810f028c27680bf022204c415c89dd010e028c276801f266e05ec5814087817e04444ee8867266e0a1419080871d4103a607481f70222033c012801f0eca41dc05184ed017e14643dd87bd0f2a1ebc3f8822502e253844c0811110c202fc4eb885f136a13b422c84f9139e274c97495370cb653c496e8409080e0f7c1ee9125277105c60889077014613b405f85190f761ebc090801f019e4d1422c84f902e2051c1b88ac708ba2bc42618ac882e3044483b80a309da14643dd8795145e2bc4a9b8a3107b205c2112ca89134a051c50041f7822202fc074808b056a05ac090801f004a34e20b5d39104c503a6090801f019e4d140748231117e51ec07880251aa504860b58121014602fc088801f091e1164120822503ee55e407880050992277439d8ea1090a3eaa112c0cf017e0444051848f003e4d14012800b044a231456b92731f7d090608880a308b2123c0b581210116007c09881f7044b55e408e41f7804a007c6ac8c45078200820b5c08b08b2028c247801f022207dc09880cf004a05ac08e41f7819e007c05f8111004a05ac92b828503122f2a0b5d5791975048606780250906022c090802518e2411a090c0a3004a04840b5848f20d105ae090801f004a353407580cf00ce3ee40bd82ef12ce25ea090c08b0146123c01285b920ce009465c8ffc811703ac05180cf004a05ac0fb808b1b2e3c8423d848f1e323c8c63f8efe8117033c00f80f70242028c27680cf01d60094977801f01ee0fec79c91811ec6022cab641f7804a007c2fc416b81d6009406792ef014613b400f80f71e6a36847ac8f1b1a0e55b41fd808a824332d468689a91a0103ae051803f02b212445a983d7003e009422c947c8147033c0128437019e007c916934f019e0a640518121046214b4294801f019e4d1408880250a1a03ac39d888508d212a49a684c705b60f5c9c989cb17ee11143dc40eb8a1a02fc0888025003e03ac35b8673272606240fb40eb8a1a048400f80cf245a4d1405f8111004a139c0758c3f031245140b581f79ed207964e5802082d7044400f82a715ae0c7c02540eb8a1a007c067922d09ce029c0518233046203ac9a280bf0222009414a94c9229a23640f294ed0abe05aa0f2d3b127d207da0b5c31d000a190411241218a9e028e075801f017e04440908e45014e1434051816b03ca09045d4832b035a062412ccee924ca067a120c0eb003e033c9a29121063a4ec4128856703ed079605f85330c121434053801f02220094323864506aa0794002822593ba34e20f2c56104a2454414a416b8a6602fc30480eb003e033c9a2879103ca0892051ce450a1a029c090853301d6007c067934501461e440b58225852a2ea40d640a39c8a1434053812101d6007c08880a30096089418582510481089600f811102423914053850d01461cec025853301d6033c9a287d51a860c7c947914f0c82) (q (ReplayFast.packedGroup 6 0x1540288e2b22661b7c03686bd293201fa059c4270ca21b7c03686af11a22e4c8e4885b0165028e2d385aa810f003c01b808300aa021a031c037001e020c02a8087001e128456c800f17d200dc04491330942018c11880a3059e4c7c08284d308b6104c0d34105965e1952051c00f011202ec2508037010638ac5f480630462015422d806d034e3ed420980a327e5018e00780890462003c22d80370106015404484a100c604140d38413100e15a429e85d50bae0f24a98410591a217f405d406380c6003c0448105283e02ea082c00f08b600dc0418055011212840d38413100e2fb42b484cb08d614f2031c00f17d200dc04180510942018ca0088690995018e0078c6700c62cbc99094c681e710a407940b39eae078c7aa409180aa003c97e408f9a7e33ec03dc5b90005011e319867f148900e624f8d38805f0cdc19d808480170fdc7c28f7f07f2344a004c4ab09520f3c67f40078b9217343e64003800e3eac5d78003205e40d400594791a7a107c808809502421bb40824003800e3eac0058039015651e4276800304d600245bb81e5086d002681a800b001240dc33f84ed0d3a003c74a802f1e1a0014040893b01fe34f2017c0391ffa002c004903710da1df43eb87830dda1b8c3bd87230006001c7d59035005e30d412e82791e1a34f43a480ff008e203c048808f016e01ec29081bb0b5208fa004c00304d6001c7d58039092e48c469c4003800640dc0038fab206a002c01c8ffd18d21e0c3769231001234f2001d035001600e47fe80ab09da04f421b8c5308c63b142c780a703be179c001867f0d3a13dc2668a1b24222f6a01cc00b015640d4a3c800f007234f4213902f0166077c7ba82fb206e1a7433f811b125502ce7869479083a4044213902f001600e469e8027206a03fc059400ba8f2371c210800a80d3002c2109478801751e400584291ff9002e14b800f0ece3b1478680071f5640d401887e70efa1f5c3bd91090a924044a3c81130e8240dc14e8b3f1d2900263ad8f0c800f40a40348ffd206a1524003826b0016371c0988c53023a2de40048a40823b04c481a80691ffa001c135800b18a6371c177903702b606dc08e415b800e09ac17790370a9e40d40058069026210dc7fe8dc718a6118c762858f0a9209b47bc8321001e05ec69e8037094238ac05190de826340d40058dc728f2107c80880691ffa001c13580310fce1dec3c2801e8257003c22d41218f26007a005d479085640bc81a80691ffa001c13580310fce1dec3c28421202202ac0059037052e3b1432f811d88fe408a034c00704d600e469e817b005251e400790350852371c213841d28ce40bc6299011108e2124480857f00d204648118487206e1a7433f898a823302540928adb1701001e1908007023240d469e800f0002371c01394791e1a09ec07f811d205e02cc808841d03c902ce00780011b8e15fc9bf80b30dda408c3ee848b101e40da08ec00f0002371ca3c811d084e3ff208ecd3d28f20f4420f9011077210ec6364119800e0c8408c82691e19046690580070642046424a80210642482c08c800f28f200041f741058e923c32003c007006b003c9534007a8f2001c0e981cf06ce4e8a003c321010200d401c800f0942041478690290922436410384370462163c0518497165e3ef48d44003823a09ac01c8ffd22621dec39187830a9600c4177812b205e048400581bf206a000c5bc86db0cfe001c2918a4509420d2419a823f1d2904ae0908131025609aa098c491205104ae81a80391ffa44c43bd87850016003c20f8b9d20210486a7e8f0c823b2ebc7d5411b81fe3c3208ccc5d1135002e0058dc7000209ac2a591310efa1f5c089c42b084240bc8088739206904460da832f156503de1788fec81d70c3c07940e986321c92073c273072903966f081131bc503560d184cf256a07c464c40cf8b3a4412065d2c30dbd032606f86a923561cfc17e8804817f0a8482f83fb207d028e89992ca813f006443983f08137255c2778952810f03cc019407f8e0a0b0a03ec15d02be1b72025c28503424afc2f081d6807708bc1188243088500969e987bd0fe21efc3fe8341071217b434485b91a65007e0058b9c801f033c00581190016003c07981dc801f003c1e8800b010201fc0678999003e046c9a3918319224c8c07286ad004a52dc298928c804b3104450401f80160f44019800f010209e400580c700fe2664250801f10d2033c012807d07a20f64a8a8439089a13b461180d525160c8c92487bf0f5639149ce947910e60d7c1d5927d15920e4c57e402580164fc200fc00b0102128413c807f1332033c1e880f7004a00ecaa991a91b623f4c017854507a61e0c37680b70872124400f403b801600ca012c081001601fc4cc80330942020413c955308a1003e067800e803f25cc12a400f8232002e04386bd0d6a002c0c380250136003c06480cb24e606a401f815922fe04ac094926b0145003e04d81870016021c35e86b50d5a02fc088801f0c42012c195800f000a46ec939818924c9003e04d8111003e021c310804b00160cac01281870d7a02fc4ee88e3001e49cc0cf809e801f003c119852b010e188401281870d6a039c3b78159025604a401d94c881cf002c088832b003e026c0258025030e09540988c5e801f026c088801f010e1884025800b0656) (ReplayFast.packedGroup 6 0x58c9618493099204ac078803282c746940fd816309262fe4095803282c707fc0fd85d523b20a24142867502c64764144828503f617540ff8675234a2fe41ee41ff8c0607ee41a8ad717ea07ec00282ab055e0a141008869065607fc2268c0d066507ee41a81fb15ae1884026843d059219448c9808117f22f6a0fdc83503f60b5c195806107a619442488f9885af2fd456b81fb007e0b5c41a8325981a0b660c4844c85af541c14283d7255a277c096837e83f72b5c5fa82d7050a49c40fd8ff106fe14a4299935f05b10b5e41a82c9055a0b5416b80192705085e52d8a650d2e27a20ffc2c9057a07fc03083d3071e0c920ffc1e5071a0c92099c2cf059205f4042835b1d4204cc15e821707a601840f2814728be20cc12a816104664ec423881fe82673a841ad808125ca04cc6954217842e1d3c2dc8750889b464c00185b91ffe0004224c3fb011d110e4df932d157511061cf80df0e3910f601f88c3003a22d2207cb8b0f1d102695b8368880f0a8413f837105721f4c14e409ba3b204ac3d3400f801e026a065c00f019504ce00781328333003c0cc43fd801e25fa1fbc00f0e3d06be00781ae87eb003c3ab43f1801e1b7a1f7c00f0cc90fae00790e687c7003c258406d801e01b21f0c00f11ed0f7e007846687bb003c30c430d801e0c32189c00f06250f6e0078ad887ab003c39343cd801e0f3217ac00f05e909fe007827e87a7003c39643c3801e2cba1e0c00f21f10eb60078d568757003c5274399801e4f921cac00f27e50dee0078c6e86f3003c7154373801e4f1a1b8c00f0e110da60078e5e86cf003c484435f801e51ba1aac00f1b050d1600791f68663003c1984325801e45da191c00f1c390c7e00785ba863b003c1a2431b801e400a18cc00f26150c560079246861f003c71442fd801e432217dc00f164d0be6007925e85d7003c3fb42cf801e4ea2164c00f287105f6007817c8587003ca6342b9801e52fa15ac00f2a050a9e00791c68543003c633429d801e431a14ac00f105d0a0e007882c844f003c113426f801e2502136c00f104509a6007882084cb003c41c4263801e20da12dc00f129d096600789568483003c4a8423f801e253211ac00f120d08ce00789368443003c4964207801e24ba0ffc00f12610796007891683bb003c49a41d7801e25920e9c00f12c5073e00789328377003c48541b7801e251a0d4c00f1231069e007893e8343003c49e419f801e252a0c3c00f128505be007896882bf003c48a415d801e240a0adc00f12b904c600789048243003c4a4411d801e246a08dc00f12250466007893a8227003c4b04105801e25d2075c00f12b5030600789208167003c48040a5801e2472051c00f12510226007890c810f003c4b54083801e25ba03fc00f124901a6007892a80c7003c4b84055801e254a028c00f1221013e007896c808f171c8878954808b434419c86d88087010c4918a80806f000c137808e8003011c0078be90002127c07584870926021c20e8427008a153c031803701060154715913309421b7c0368c090d5e1adc98f88d109c646a42ff8f552392078a023c0010a9e021c031800f17d200dc041805500a238ac89984a12a3611fc36f80470996028c2fe83ad2b22069a023c0bd0826518a022c00100c6003c01b808300aa0114a8d848f001e022403180371c5600040418055008a546c24b8f1f17d23d740238f5d1e3e00dc6cc8f630a923be42a78e15247e09b42318ee31d72437c11e843c808f3be426880691c2a3d8c17585491e4e049423f8f4e808b00dc007808300aa018c79683c309423a241148be91df2000404380450852109c20e849f090e1fb47b18f5d1e7238547a7802d0afe0462000c04f006e003c041805500c6011c79684a11d1215747b280b3008a1b7c265843b095a0f84369877b00fe000478f407f809e02cc043800f006e020c02a8e2b0aa204140364001a26221b470a80011b49013e01b800f0106015403180471eca021c5f4804f1c5618b456b8113018254ec78f854b0dbe16b46cc8f6319521dfc3be87df0fae221c5ac4047810e018c0078be9006e020c02a8e2b2266128403f8f31008e0b3c56b8bf502260eb4060953b001e018c01b808300aa3c4c2a18be91dda18cc2508e81009e022436f85ad1b323cbc654877b0efe07fc3ef8edb16b208c42e193e2808f018c01b800f0106015403f8f3117d23bb4059808700a2022471580a501823cac36f806d034e3c4c2098f2f008e1fe46648231100d029601b800f010601545f4806300fe3bb479880b300a2128435e831d014a46a2082c063001e00dc041805500a21b7ca4c84ca814b1abc35e8037001e020c02a8be900c63bb404380510f6e33242aa8e0880ff003c5f4807f014a1abc1db40a580fe02940078be907ea021c031803701060154715806d020902960078be900c61b7c0438037010601540448e2b283e044c366820f0182069c8d384110bbd01fe0438063001e2fa401b808300aa38ac89984a100fe0b3c56b80c1014a044e56b806c814b2fd41fa80551dd63c8ca9d8eff2ace0bb434180a5137d0306043800f006e020c02780550182116a03fc3f500c6003c5f4807f020b3bac7918633036a0bb477f40b3810e018c0078be9006e020c02a8e2b2a3619442a880b300ff021c0078be90112154403180370106))))) (q (q (q (ReplayFast.packedGroup 6 0x40ec8e885c10806025c06d859505ed0586ad7824081f303e456341018ae604043f588030c71040637c870b0cb207ac98240f9836a15cc12089b511f620f403a8a89156a4e94164867a80a7090403a8052811719a40fe40118482249c15c82c90732146c02987bf0f762b1c383875d0f5e4e948ee91d9156a09f407c8a11136a0584a38932102fe06d4190813d00220004a73401180c20ae48ec827d05924b0c12285af0022477406b8101039a022a080cc770346140420883dd09ca0f3c8d2408b957a0184567865d1596022c0cd845d06de476c15f822f04e103e655e839922922b3c9a581b52a7e0f6498b869f07ba101456584f11bcd014e1cc851b0f8243dc120843b01c20404055812b01f2014c202843307a20c1404b816281f30e6428d82410f8243dc0708101015610ec0958053080a141c21a40a9a69606d204bca11136a41dc04b93d303d205c40d940978482025c56780a909ea042c1124097936a41dc07c8abd012e4f4a054c241136a41dc56784f50a32214c04b81bd01522af20b8c24103d61f0487b89b5253e09040708ac702e247640ba83cd051d05c61208103037a0a3c0b88315a6963a820bac24101c22b1c1648171a74a4d2c8d440978f8243dc3dd87950f8e0e6c0c781b3053609044da87110dc248940e48ac902ea2ad40b89455264e090c0da8471037a4b0c04b82bf158e527472d9236836709044da82250572037c8e881750a3611043e340f9848226d483b81b3044a0e7c06f879901f22b2c2788191192e042c47987ba836719a412089b50a0a2a3c0da829303fa05c2054c241159e13d48cc87bd22da1eec3ca80a916aa03e456540a984822b3c27a91990f761e5405480f9848213e4928924f169a2b1a054cacf048206cc055828509ea46643dd87af0f8e41dc5659259080a0c5416480f9244a08c411785d1156a135405492ce862b09048cc87c121ee1eec3ca91dd158e45c45c68b9e851f41dc4da8241117222dc5678145027e08b455e84f523321ef48b68845062a0894565828516ce2d52116c4f523321ef43f8916d0f761d743e3839b0d1a32340c781cb0cba4524056868b0b8e08b4220828f0dc10c5645b88b9048230fc4228224861f180c36493ea851f0374147430185b2013217fc12b08710be6422851885d30f6407882c307ee0a9c3d6927c840315dc7c6404785d2011a06ac4c901a90166100805883eb00640fa42a9809a0be205dc0bb004908a61cc83e2816308a40584215842a1bca00ec01d0551016602c887c85b7080416d41d9825610a420e81d908ad0bd68298cd705e2547a175c5f10bde112400142d986a200ea0f6c39f05fe0c040f642d785720dc42f6829c85630bbc66b4291837e2832130c0011aa508ce381827e84230dd49b541fb8b5e41fa0ccc30f03320ce419380ea83b7000413d41c78002485a0c1c61f2889058e9ee80c681ff058c14b81630306020407f4183804a0a1413e81e5023245240e740ff82c60094142827d214e29bc001808f0b7203fc6e4417d8086049e2b6812682c7464c04dc09b004b058c158817d06be0c6c012831b02fa013418a835f02c60adc0c1832103ca071c08c81471bae08cc0ed826b070e0eac65785e70745076e026818306b200fc9b684312365071e0e3835e8307058c15b804d062a07ec0ed821103ba46dc0f2818306bd0846158816283f7076c0fd82eb2b020c620fdc1192b0207720edc3a902f9058e0b182bb009a0c540b181310692076c0308355063617b41d141db82c6013418a8131069206a418d814700f243ea0e9c575119a09843aa41c7809a0c540c1d4ab0635058e026808502c60c6c110835f06824f4c3df87bd0e0e45b401289e7038e06340c1835501fe47142c283aa804b013404293d30f7a1fc43df87fd068201841aa85ed004a4f6431d83ab0d4216e434381da838f0884026808502c60d7c9e987bf0e0e0c6c1a0821d13ce4ec40c6814703060d5413580ff070e071c65283aa82c7058c9898a5104420134042933d0f8e1ddc2f48a4a82c72944026808500c255041668a4a809b01340be86cd076e01340be821106be0d3c17a816106420c6c0b1814710e1058e026817d042231f44f382b703c9013616b804d00c20f4c0e98163009a07ec992950682c70b5c026806107a6153c0b181d3889a0b241c4838f07de0aec0e94163850a18ba026c2d703f6464c026829105b20c949188d5302c603d2192c63f10ca1804459829914761b1c34a82870512354c33392e085b30a4414c828505ae07ec99283248523067414881fb2326013425584a7052e00f4999935523b211b432791f306550a469b68081241607ec8c98d5305ae0efc16c8291144e1b240b182aa85b307ec1df93252326354c16b92c323b21ccc1428fbb05b10cae215904a85af01341a786cd010207ec8c98d530e66465c0fd8c9a8523192c99283bf0c3e22920fdc1fb042231f40409193099203c401983dd07be4d2c02180be83f70134323919301020b24264809b01e20a142268d5917b60b9c148800a82c70a1416c404d82c607ec2fe860511660f2402686cd18ae0b5a026c16303f617f430288b30792020416782c906660cf419583390c4201340ee843d282a34c407f940e8667058c0fd85fd0c0a22cc1e4865485af4c7c3298ff5051223820ffc41d0d3e04aa0b1c1fb234a) (ReplayFast.packedGroup 6 0x2f8c31182d50119019e28292ed1716551c2ff82730136019c120911a813708242b440318462560436582730d360824207402b80120a5c33b804902f21344015809b0a0a018405580311e3a3ac40e080c708423c5405e89fb0a06047205ec2e51db204e478f8f190a822f92018c031054616042bf81fd1d65026e7578eff0b020bda046d1a927fe08a2024c0092a8e012404695b909264f7a046c0090a0a2e2c14b80c52a8e012404682ab09a2108c05e80010a0a53d45c5853105564d2c030809b25b2132a04dd2ed1716106c8f5809a817b1414aa3854f00c2228ca86809b84fe0004a8f8cd703824132046c03d26c617fc2a78275011a108c01985670a7a104cabc408d8bfe56e403384930ace53da024c0090a0a2e2c01e954726c617fc2a7934b00c20a5c26884290842019c024824d049609cc1238eab28ae56041fb82b904fe46a4161838704ed0126aa3854f0bfe14145c5806726c64d2c1558049053a179c030808d054e41dc0ed83212535023696c812a80cf228c88c40498a0a2e2c155954726c6153c9a580612b021b2c1a68ca1064209e434d86bb00ce04ac96c84cb08a62c0c07482e51f1e0fec46d4009852e00f4268809b0462034400480c501ae012404680ef068a02f43fa83b5076e10ac0f786ab06fa076c1a2827501e64e2c1ca80fa81df08c40f581f5035e06240118247032902f6046804901ae031400480d1013608c414b803d09a20d143fa83b5076e07bc355837d01de076c1a280bd01e720640c0860903c20b72077c345076e1aac05d84250b2202f440c8461049614f205ec39527e10236024800901a2026c00181db04ea16e48b040498012034404d82790092019e04780030b72019a024c4d1007a0a5c04d823101a2002406280d7064209cc13c81af03d61fd41a680bd015603a417880f300920704046800901360a5c0f5834d0fea035c19080e90ae603bc15b83a312f103ce04d834d0fea09e40688231052e134429a932f229a321417a40ef81360d343fa827901ae0344118829709a20d9c9d3932f061a0bd421590bc81d306d420483f4817b335c65b8421085604aca5684cb096e4b6488f80bd095206542f383310a361efc3fe9461011b28ac0da406787f6019a00cca97056e044a006c2b901ea0dc2004c0d1001210ac0e3400982f2034414b84d1001209ac7578eff1e16160401887e705461dec084878528f21084781865f1e0e11fc784400981ae0314068809b052e00f426881fd02f210bc0048019094602344cb9191001a466c2378685031200ac0c081c1168228547c98986811b191c000808d04f5006623f85d726a21fd40c493a701d21f2c23c801913b503a69e8818300460f941f8400982f212a42558109005603a43e584c9001103a60bc941903a22d02004c4ab0952000409595130996008c077800916d9034613880f3013608c414b803d09a20344243849301d2476409580fd0bfa216440b937d048e207ca7b40fd83d608c44cb820508e609cc1218d5d2352094c7d140e981e603442498487013600f407487f50176464425785d301fa108c214954b29ed03a6268813481a310b4068809b09a210a406b816305721fd40748369036a096447d8a8c82c70534074817d02c6282c03488fb149105f60af89e5108626ba0b1c14702c505363fa837104660a8209ac2b906e20a8438180d704fd03d61c483f681a30a5c04d81eb046200f426880d108e609cc156842d085203a417d40d181360a5c0fa81eb01e608c401e8429018a035c01180f5026a30f40d78189048e053204dd19301a20a5c04d40d1833a0914068831b09a24efc0738005018e464c0bc82970156035c21584210212049c01589f902fa2a04178819124750c6e8c983198002322a068d19301a10a3e07195190ca22792068c19d01a205e414b84d1051e13ac340802b9bfe160470382a30056000466542a38a920a8a147c297033a0914068895902f20a3c29285811d623af475b80310db50a3e26884a9021205e41478f2305ef152401882a3a2761f9a147c1790a8e232478e81c10b2e1f743b48b43072d034600080d084e310a40634245833a134412281d183a21a643a38e34848b067414b800107c23e0a114c2291ded090620983f084533ba412a8ed51dd6048c677420987ce0fc2006cf1d1d6e003479b8e1300621cbc3f341fd8842031a0f5c65704e64a020e6c227041105e60bc80011a1905e60bc81cd1e4212547ac41cd87f63d8a0bccf6302f2000450e417982f201ac7b38f630002343470b8f590a8600a423e848d1ea23d7c4de8f0e82f33d640008efb039a11f42498178839b000450e8f628367096408e914904b5066e3018b9083173fac1fc8fc282ff077403c808882eb0e1412d4171937e09640398a64821f23ac4cb4045808a434408789ce82c334b407cccf90b7234aa04cc5b91dd1025e0408d0880cb009c03286d68127168406f839f043a146c8e88dab17c219bc3dd87c700ca01bc8b99189100a1604049807d0132014c697407da44a1b84647807d0e55014e06f818f03160a8a008c9b500a603e40b0857714ba09044da8075269622dc008933d06ea40ec8e8882b0f7e04f404b80ab005a037406f80db06421eac0d88a89163a08a43ec84fd1592301c2598ab5048621a20b0c241136a01d49a58acf02c21e243f2801106ea)) (q (ReplayFast.packedGroup 6 0x299452d888b111a46643de916d043a085c4f480af11de0e2c09f822c839306d49558171009646643e087e50f7a1fc48b687bb0536087415d82930daa1a9c2cc82c5137e215c4d980cf108225ea0b8c05723321f1c3bb81712b02004418a821a82e3015c02591990f8e1ddc190821b00224aac07a9185051207c40a7d5472236099c3b8405780961f1400882bd01c5012e02b804b1576053c9a5958106b205468c281f32a1a551c3318607117d053e02b91990f8e1ddc0258abb00c2283400882bd0fc205f4559404ba332015c45887c70eee1ef43f8916d0f760a6c10e89b1009606d441d801125562acc32e85eb10ba283406781cb0d1a4524307860d2209012e8cc8057029e1f1c3bb8151141a083c00882bd01ae012c29c8ab282a3466402b814f25661fd4008414f8f8e1ddc3e090f7043a296415d89b1052601cc0e483b3036a45c406c8011156e4aac63e85af15664444adb8a0c80af015c00882bd192a202c196832f036a4d2c07a828504a5015e0a8814f00ae4d2c1ac958080af46643e090f7043a299415d805715aa05c48b84057a5562b148cc87bb0f5e015c202926d08222b720a7c1510e1a4aac8cc87bb0f5e1f0410e814f141e07bc5098057080a10449368a1683df27a415d90f707aa45c20a7c151255646643e090f70f761ebc14d814f14b607bc55f80e1039226ca0f7c057080a104492c8ac0829f46643de87f122da1eec3ae821d0cba072c34688ef229232341c591250d1602bc0918281058e1cdc39a918f0fbe053c2fa806f80de1d520a8c21d23321eec3df87530f7a45b43f881ef02a207d40644145a3321ef48b6821d045a051447741f58c261d5442b81f504e646da0fac62d2556388c14d8e3b019e0c241399580819f1d740e5865d191a1a349ab838b229217ac34585c7019d05460f791990f7603241ce86130eaa05420f7c7f5046e0e748cc87bb053606d4309806f02a34b0c95589b3136e167c9ab87cd137e19845ea84fb137501be309839d23321ef43f887bf0ffa1d4c38387bb066a505ca38943b101a50442e3812300de15bc3e7872b0e52463c3ef874502a217dc16585b30d1907b664688ef0246072c016822c83d748040cc41e1864200ec0cc41c7802607165f1815982b203d20ced06f0686094a0bbc11d057a06d48f6832f13d2038c50640c98fea06d2013c5150f7645cc3e187c70b4248a49dd8ba302164a848c48805004e2f5c1b18365088208ec06481770c620d2c3ac8c8e832b21ec10341838b42042c566880482fb0a1407a41638ad61674aa1413982720e0c12d415b8fea01320acc22f074104e618980f4825314040d1812903bd04d690c89be825313942448436824b047491b8a1282274f4c4df40fd84e64b0a07ac03d053103262d080df056e0e7c0f680c881e7168415b84f5276d030e1ca80c3064e1ae451140a5853a00ec8d4401981e6006415b823e8033006407982b702b64b7405240f380322a1454992dd13f903be73090952142358c0e28fd481d310dc208812a81c74e941f840b980c202e408280e9064223f403080e2817305e41f8843b00ea40ec8e880db06ea04f401680ab018e06c40ef80b9083e1b943c2840d00023402074c0611056059c63e806281c7018c19c8258819b342c2a0803d196a123424a847d0926342466594891a0a343c4de808e8163124c024409f984a395a02ec4d101c602c4905848b007e005c24b849f07ae056424e8129019a027c2578353044e01741f6844b08710336a3d937d2321027e00b803f07ae056409480b1092e027c9cb91908163033424e849f0161033600b83d7093a180c245854f007e005c24b83ed2256033445186f506ad03363b783e8802f033438d80e30a9e055c587849d093e033400b86450c7e17f42c3853d29b22c141f382fe802f127424f806123224e64a2c9211002e14fc3ff855f0d9e1bea071cbaf093e125c6a940b1a41e1c6a014c1790052368c6cd80b10926369c51f87a10f1a102c21d83f081633684014c0e3005205e405888c101de124c07440ef9e7a151c4de8f028163038c09283c702f23cdc7aa84931ec217147ae804901622dbc74340e991823cd2071c0011a1232d44608d00813b22fc9b34049818e03440008179290a03a40718495085211f40248da7196a367c0e28d7e8093000424a842701de10740bc80490c660272024c495009213aa04ed4890cfe02747058e0f0afe17145c0910b21b5027633f82ef0c2e147c04e8d0481df3d846848e13038a3d32071c6512a3200042148da11eb605e421380c51eaa2c34244828f01c6384403081bf131103a62138ef70caa1254214841d08fa09546c98eef11823bca068cf5702f252140008d0b1eca1254246847d1c2a3d747a78029137a000a062cf550cfe3d2c2e280c7083a031479a90db0afe2c6a062c5470caa3d547a5841d16de171479a855b1d09019e0bc80670a8e1a041788d7f011a00040629489018e03442cb87db083a1bac5ab40d18afe107470540c585e6031c213808c817b464c046409b888a04aa046c067000217e4178914280cf0c64275803d1b4e3d6c0638049884e107423e8f611e7a23047a9403d801200f4015850526c61a72015c049052e00ac018d1d907e100ae0248271005600f400480490a0a551c2ff80c5004600c4976823102f24d2c14b84d100ce) (q (ReplayFast.packedGroup 6 0x15607a8055046a09f42788c970f7e1eec383875d0f5e02a412d866124de4feca2381bd041a375c29d40a98cd2543204bc01700b6047414a825901164aac0d080250fea03d4118822f036a08d414583a5047e0d3411e81808117005c12c811d18f21eec3ae84f5001e0a54141825b0366063c1c586c50b021c5c2ca85b526ae00b464685cb272a048c372811f24f21f2202dcc7d004d015e00b80110572015c12c941b023a00c401340578022005c0308096801f015c045805b0752005c0078097823a084c98a87c70eee04e41d7405780b60ea402b80170569022e02d83a900ae005c0458167235247b407182068117005c007811d00ae06d403ec21300df2dec0d0405b80ae06d400b800f023a0a54008805b04b21ac402a84f10322325c40a87bf0f761ef43e087530ffa45b43f28b5500de058c03e81a1073e16848af85bd040e0f1411a823f0c26505c40683610f9901f6008801700b6096402b815101ea0a248c281f12b024aac0a7835880df005c007811d0022016c12c86b100aa325c3dd87af0eba13c402b81b50426560407a8235064209f403792ab04b61984a2393fb00fa081c0e98575295e14ea03ec0170022016c12c815100df005c02d8259046a003c08e86b100aa325c3e3819100ae06d410981a1004a0f1411f8755053e489202dc057036a005c007811d052a31e434b87c104b61f9495581a122be081c11a83a5047e0d340ac4057802e003c08e934b04b21a5c12d8235008a004495587f5032a0682022c01707520e44a0d82c905720c4c19081ea801f005c013803111e201149c682b90a0e035c0728da3001e49440954045802e009c01881a111e2096c022801104461b34632933900b61e6c11f8207001e08e428380d71b1d011600b8031034223c405a82588063005c63e8011046a05f412d803106420d0c0cc82070c4215ec0698017046a31f400880310686066410393a5025500c600b8c7d002223c412c838526a5009e01381b5002e08d401880112766018407a8259050a05d2018c85d004f06d400b81a1073e168411a821927a61f043f2915f040e009c11191b7230a0d343cd8259047e01543098ae6804f004415c86fe802f009c05480270062005c15c85730c6a179caa34027802e004401392b300622a3406f82b90269009e01880170572087403e804502f2022c0378057004e3a84342862d017226fa045c045002e0044018899f00de0d0c525407d8062005c15c8011043a27ec50d85a50566086c0c480270d0a13b45b89301249e1fa43b58124808b0114037c031002e0ae4025c16700210116022804b12f501160228057802e015a022c3210062005c00880451c7a2a344cf8385065a2a1c54280d728ce18840aa81c4808b00c400b82b9043a009c06f8031002e0ae4022921904a501162768031002e0ae406b9467027a084406b946702ae0c84a2c9595025206b49d38405083243a45e3827d02a609246fd8044802f005c07a827d1036462200bc01700622a349a581b5133e0a4c9e98a4b0f7e0f143fe8a8500de2034276874280a71414aa386070d35005e018808b004a08740bc8593002e0e7c2d080df012e032427a8c7901e62e8c08587bb0f8e4a8405780ad22e622344458053100a01f44c74097802e19dc04b40c9802e022c10e92b913d1025e3cd80f504fa462439e87c323324f4c9b540178062022c012809713f646dc9b08507002e042204bc08b09ea31e43e090f70062292c01280c702f20874040899f00e6160c04b9171083e109c680836b19f9022e04580c88223051409f8716811700c410e808b236e04449e9944b0f761ef43ae916d02260adc44e889f150a27ec27a8159150e0e2c0f6411382224f4c3de87f122da1eec8b9808b289646dc018821d009613d40c1889f150a044c0678a8702b30edc35681c68027004c0ac4113843a1a9ca8e4111811646dc33b8031133e0da43af91990f7645cc0c1408b8cee00c41a6808b06d226c40bc861302221eec8cc875f0f364daa088c031133e16841cf885510ae08749ab87cd136619f417c408b8642022c025894526c1022e27a88fb00df00c40378a84809700c443b887513f60adc04940318062012c276808b255603d413e81112b0220d4613875f036a08dc1498755214e1f1455d84f51c750446190804b01ea09f401884ed01164aac0888599171616bc926875f022606d414990a70f8a4f4c3df87fd043a518403a903d0cfe110a089c0f504fa4aac3fa8005214d0446190804b006213b404581112696056c415875e8223012c07a828904fa00c4276811102a21a745ea835904a2446a088c1b5064200c4276804b01164aac3af829327a6429c3df87c50e0e49049a488250521022e63e91f9236e1abc877907b2a89012e089804b01161694025811300c2004415e821b0642038c12b81110fc205da092c40508220492089c011057a012c0bc803110f20c0c34280e301ea2aec142832d04a5012e025934b002200c40b881c909de29940ce821b0eea1f0c08941c98062004415e8a6102ce06761a1936a82e330fc0088879033a015e18180108097004415e8ea102cd00c60188011192a46643e3877700ae05c40be801120de0ecc129403182e2015c02581c9009a1b34310915b069e3204063865317f204ac01883dd0b5e11d20e4d2ab02e2015c0e4898f10ba) (ReplayFast.packedGroup 6 0x6e02780ad20ee00b4031802d003602b451b9077015e418c28b87c1008e013402787e5115a0f6457c869f080a2ee42bb86a280c701dc649404f815a030483b80af20c6145c3dd87af009e018c92c84050f821f943de916d008e013401680ab087628b4a9c81870d3e0f6464980712ada02da055c12b015e013c05680c120ee418c28b87bb0f5e018c92c84050f7a45b401680b3015602de18f8b548167486c16940ad836202bc023804d005a02b41e0933d0aee01dc3df87c123a21e1c87b87e501b6100c05a8c4f2a7102b60d880af008e013401685130f7e1f043c390f70fca02b4580804f0aee02cc03b80b523a2100c06d8a40815b0eb428987c10fca43dc0d88047009a00b404380b5145a035c0c380ad01ca00b464983d907be020465f40b580ee040a043c5130f821f943dd87af008e01340168577145a54e491a859f016a09941318063016e061c0b780b30dca1e149fb840d09ae117422f80872586132425f40b58aee48d42cd859f0a261f043f286a30f7e1e1c03b91d1080607a406d84db25ae449c59140b38ae216542e040af815a02ba00dc06300362a9a057c0b5008e01340648557043a02cc016851b0f8243dc08380d9019e28bc64985af015d033e023804d016a068c06583f1018e14041ee9263079e243a05ac0c9043a02cc023804d005a033c1f8851b18ee1f0435b90f7020e036405a814a819f280406f91d0819300b4064818710f6001a064c047009a00b42bb83ad080248d41ec80c88167011c026802d0362084c0598063064631e43e087e50aee1004516954307b2061c064c59f07ba49540b740b3808e01342ab8213005a146c3e090f7020e037c0598af9154e104434f80b587b2324a059c02d0aee13d4023804d0426146c3e090f7020e036401680b3080202be1ec80ae816716646a240af808e01340a583f081074a2c27c80e8808f0eb404092e5005a020c154802505760b3c00280ad0af20c7469981d321f605846b08b0307b2179c075813d061645940ff804681070eb4057808313aa146c7508828815f003c040802d067e0d6c0b080ad805a01dc0bf402d83ba00b431692e5015a29dc0308be114a202bc0be8148815f00b431692e5000502b6056802d0c5a04ca056c02d0c5a4b940ee8635012717b4007402d812606c44ca82a91122224c0ee8375243240ec01680dd01b61b5c0a0800e80cb07a40c981970cde01948e8409383ba224c4488995012629ac0568a7713de48240c784f50e1e0442049c1dd01262654154921901be30fc5284093812629ca056d34b0109024e0498a7103ba03844ca82a92431024e0ee899505522244449933d01261ef4528916d2586003c1428085015a27bca8380d711561aac3369467025a310c9058862815b265404283bd269629da04cc6330005025e31684848117000c04c8fac8113045403a83ff0f121f049e9407d81f63564171800a80df19c4095405b8562414a02bc01f01f50146156800e809732dc07d82e10015011e05f8d59188a002c0238cb6808b003c5c3878a803f3df465b401781de4292003c0170166001c044800f071a011400f933723d2066418082a0808b001c044801f002e02cc00782b5280d001e003801f803e014400b84f10165001e02280a902be011400f80510cb6005c19892ab026216841cf80b304d209b464b879d0f761ef43e080070f9a45b43f887e5145a05743fa811b207a183c30885eb0b26149c3d18465001e0e4c0a140458376005c059804500aa057a022c017016614140078387206201ec785401f808a057c00f8131002e02cc63c87c10fca012c516815c8097005c059804502be003c1c9801f009601540dd84f50fea046c2f684f9269a4d4481940558e1e003a025c017016602241508390803f007c0af80458cce005c05984ff061e1bd408d8089004f0b34007401f802e02cc0138391003e0222013c0170166007c04482cf03c2506a00fc017016631e43de916d0f761d7427a833105364aac0dd86970d8a45244778c8d05021cdc387802d02461c0200bc017003e009c007808900c21ed40af40318f6a003a013c00f004e0224030815f071e559408d82cf05424d4c16c8198804f01840af801f801e31f48db811b06420614400879b0f8623a4028401780c2057a008c33b10f1003e00f934b002e007c030811d042600c40da800f0022009c8f691a9040e038c0374027802e06d4018801f00c2047410985e2801f005c00f8061023a003cac086b10642015200fc03102f2005c12c801f0642009c08e8c7907221efc3dd87c100221ff43f2804b036a01140d0839f0b7e457c103834d047e184c2d986368097005c12c8027023a31e43df870700620e44008801f06a60d3c103823f185208d2013c01f064200c402d804a803f005c018817904b2031c007802700ae06c463e8507016e004437286ed0f0a1e0c634801f0d0a545a00fc1791e3a107400f8f3680af009c018801704b204741c888350021009e00b803102f206d4013811d00fa011614d801704b21654018800f052a047410984f518f20e440b187bb0f7a00443ae916d0fe24aac12d81b3191a033c2e591048063005c02b8097056a005c0568259012e0ae40088031023a011404540ad812e015c190801704ae0ad204bc0570642560404b4057801e005c02b805b023a025c9a586b1036a)))) (q (q (ReplayFast.packedGroup 6 0x42032c21f0182019428a87c70eee003c1c7931d192a001a032c0c109de13b4032806100c6003c05b8083036d02de060838f09de01940308063016e1bdc4d59595134d030603283a900c20dc44d78095812a059a032c0c10192033c03284ef09e2282a032c0c10192033c06980d5140e4a141d88065193a281206ac0c10192033c06992b3155e4a141d88065193a2aaa069c19f09ea06a2067c0c10192087c28a87c70eee033c0cf800f263a001a067c0c101920ea40b58c948193180c4be40c1a696018a041d34d01ae077c2448082812b0ce4007406594064acc5544063817e018c0328aa7012a0e040074095817e019455383712a2d019603280bf00c6030404a80551401030603180550351019605f8065030e001c00781a5263902de99e91592639019610e8011017e018c0168031267a1efc3dd87530eba1ebc04a80d70a0e003ca128065019202dc0608aa309de49bc8a9926d04fa0afc20291b917fd030620b945903b6092c118853c816f003c05f8063016e2a441e180c0819302fc031802d00620c841a880b71522030606a92bb1541019600780bf00c6025445488a7267a1eec3ae81b1005a00c406083511522269403281b88183003c28380d7017e018c04a88a9114e4cf43dd875d043a06c432e802d0062269403281b926860db454882bf04fa18845f1922317fe03840fc81f123722a7c20a88bc812b0e1418140118022025205fc02d00621fd405f80270129018e0318a9b04de087405f8a9907ee003c19d85e280c74d2c54e800f04de03040318a98818300b40188353018223f44ff40c1818209bc27a92490f7a45b44d19303028e07a40f3818d0429030601680310726083c4ff40b795222a6455182c10e9902560498ab0804f00b401880271c7a0f145c24027804e025405b80bf134a01841129348816f02dc4d6800f28ee0252013c02707520a744d680951c7a20aa013c061012a0304013897881830d1c43c4011817e02540498aa70022003a05fc093017e26bc04a8093017e0874016803127a61efc060834d001e214454b40c1812602fc8db8a0b001e051c1a080b4817f03d4007806104fa02fc4bc86b11356325c3dd875d018202a44d140c1870e49ba05fc02d0062018400783c5170a0254a3b881d13f90256049802d006204840cf800f012a01840d4821326e21efc1e281a710a2001a04ac121001e061c19d809503520694a464095812601840cf40938126048404a8187000e003c1c793b2812b001c04a80bf035252ac00740bf805a00c405f91b7001e001c1a681a726ee145a049c02d0062087404980c10192088c8db834d001e2a543cd8aad267e1eec3ae874d11122a6a064c0c1135a2a94994887881830324060821d1c7a178a064c0c10126087400780c90682178a064c223005a00c48db834d134231cc44489a281834cf43df87fd0ae6024c33b80c105ae030471e863a8183003c2f688130c75024e0608a090ae6024c4bc8d330682003a060c00f018213d48cc870f0f7a45b40648a9b135a0ef43818aad276206b2064c39309ea52ac2f692dd135613e478540c1801e0e4c27a91990f7e1eec3de87fd0fe20324347868b0b6a16e435086a529f60302064c5ed018306344d640b780c2282204ac4f509de06a43cd81b6805b09740168077006100b604a80250102023c05b802d199606f40608cb4805b0094040802d1a0d030604781c112b2342205bc0b7006206a44bc829314121b3441a83bb064200140f893ef27d20f2c5024095816e03d401281b101ae02048c98cb5228233f452080d7196a088c04a8d0111124e4a05fc21d0432001a05bc0310036003c19b923c816b19540058254806326341108025006202140228100806300c41108025016a279c4c68081207601d41ba81bd011d02d6110802511fa2634190882a8063009400d934b0062295a059c4851a1502be14d9392815b3d2c0148e10815704ac21a843f01e901f603e800e814b001c4c383f280fb0a841b883c3104e09fa031c38f0605008657783d68017134424a8491087201bc03e800b001e125c00080208077003c00080a5067e0ca41a0800700c6455c4e3803b056e26ba031c00f2b0221bc0318372814b02acac080a510dd02ae007810513ca0adc1938045156200ec576407d815600b4248849509a210dc21c800b236e05540308497007e04ac03e8415088e0dc427983d2815700b400591b7015501f600089cb188a356433f80be80434ec403e400b805a124424a84d1086e10e42408497007e002c0aa8021015a02bc1ad835923f21abc97340af84e61424961853f062102b609580fd009900862688495092210e40378321027a009401086492ade0d4c1538dd705410086012827309221344000802104460a92010d1ef06ad002e9d88491092a134421c800f092e00040378d5900160b9c01040ab800a076c0268132810f3f141fc8fec805b13440008491092a00b467f40799bea33141fd8dd480ef01dc03c800680e708642f140718d96014a031c3212352090c13d404f811a003a023c01b043e3a8400781a526b100b603784388037006c9a58046803700b405780ad009e006c5198b0113a601cc425800e8037013c0569077015e418c28b87c10fca43dc3dd87af0f7e1e1c023804d005a006c45680b52a7215dc03b840318d2021c3bd88f924b1) (q (ReplayFast.packedGroup 6 0xac4e5823100be08bc2b381ab00a200248f184b9279a007c8db9581000e00bc1b38017005a4e1a00bc00906ce005c12a82f1199d005e4af80990185001e015800f000209ec027805713960f3c118805f045e159c0d593cd23c612e4028801f236e0afcabc843b0082005c003825505e23e72020c02b001e000413d804f00ae272c1e7823100be08bc2b381ab279a478c25c8051003e46dc15f802d0077001c12a82f1011500b66a0895f02c20fec7f6401f81ea002438a86cf08e9005e03c8d4f20d20ee48244007801200ec2f682b703ae001c29780a2802702cc7f080928013004c004804d0002464c67f955d17f2191c075401380120134009800b01020e9a009c00f0012013405e40098012007c02e813d002e0d4c1a88321077e004c130802d1e5253dc130804701b900b61bc80408027002400f805d002e0efc01f813d06a60d44190862d0026126c244819b04e600b402380b3016e05b406d4047812a2f14054402d8912126c01f80c7019601640e680f5021209f405c806c8027002400f809100ba005c1a982312aba496c015934b008e0324009401f803e005c0048353005608c411782731b9a00b4243806b093200cca3381af00f500ce063841d015900b600b80091b9a09cc11782310056003c1a98351005a519c0d78136805b031c09d914d03a1007e00b8009001e0d4c1a880012aba00ac118822f04e6007c3018d3928ce06ba00fc4a7229a0baa00bc00906a60d449b9800b002e00f40008231045e09cc246801f040600b4a33807d01ae03ba016c47d091a00f40058179018e41f4066841d00520c1a00fc00906a6003c1a89373007a13240058321016e007c174897d28ce01f200fc3d9002e00241a9800f06a24dcc01e848d07a2002c033934b28ce0424179808900d1005e00482730002002c007835106a64dcc00b80d705e9005e015800b0012003c1a8835326e602349a5946701d100260048017027a02d200bc0090caa00240758001003e005c5fc80dd0c51007e004825501d600040b0802b002e123424980b117f2095c6948ad7031618a4043867f00aa076415b8068802f03ac000800917f203ea004c7f50011004e05980f500e601dc095928c8013003c117934b0012000407a80eb00260384041807700e6066400b88eb06ee007c024401781d60ddc00ac02d0016354a009d34b001203ac00a80330026005c18b94668067000407580cf2b0e03f2009c22f04624d2c07a80eb0c4209245de8033002600040c481f7011e000c0bd83f9012a3c02019d1e30d7e2fe411e9082802b003c117934b00120004075804b0c42092c1248033002a34e46a9955d0ca61afc3d4800c8067089c019404b819e561c67f4033801e08bc00080f501d62ef401691e302e602841bb401f81ba093a00bc5070002002c058849308fa2fe40648ad703b2357c2db8016802b002c00a800101d62fe4019804b003e141c095883f021d03f60588f28806f257c01b40f3856e0d9a078d4af00fd03be0d7947881d7076c01c401182fa004203ec29b00f9006614d8018801b0a6c00640e985360532012c29b0049039614d900681c70a6c16b40e185b2004206fc29b080d03760ff80108197032c00840db8a12004206cc5d10021035e1ed801081ab14fc008401d85360072069c29b04fd033e14d83c281930a6c1b840c185360d1205fc8ff002102ee28e8010816f03c400840b3a5860042054c29b0585025e14d80ba812b0a6c1504093855e0042042c29b21a9020e123801080ef0a240084073850e0042017c2430021006e017801a80db001c3b689d680cb354c03794f480c701dc01340559b2a06fc1fc8dac808301041e8806d0609014e50a88fb0619011e69c905d0d023f02022c0970551010e44188d921c100e6002802680634aac0084027808e0204022802700c6086401c8025255600c403a83eb023201540e74031809a1214042802529ce00c41ec953e80630f7402180308073018c0408039010a12140598f5700e605ec0058e14807300e4022806310560c8441a4039808a1b3403180470102009c08c81e500a6003c1c9870305fa002c01c8a6680a7018c0138119104e003a023c045004e018c10c80470232014c63e80851026178a029d3d3009a46dc042848506420e8c00186812661011e0408063008e013424280751ada002c9b04047808a31f4040806300ea02ca022c027008a013402383d2808b006c04a8062804f018c007802700a60d6c022405380360ce410c804d25c50116031800f004e006c19c8061008a051c43c81e4808b009c031800f00360ce405a4027801e018c03080272696011405489ed28ee073a013c35d269656041ac918503e2560403086cb0a0a551c5c5805300ca009c1339340804f0094008805d046e009c59f82f280cb09448cb406380c6001c427884d00ca4d2c4ce808312ee31e402a899325562114008408380c631f4032c063000e0214100933d0f7e1ff40328977236e0184190899d00064cc4340946080cb018c1fe92ab1326000c1c3800e80c7001c00d8063010a3a843b940638036001c9a5810d060500c66b083df1ae500b682a80fa804f16840f2881b10090046013867700c6024c0168031002218841a881c68023009c049802d00621fd40078011030e269456f8a90804f004405f8aa72696009a008c065004e) (ReplayFast.packedGroup 5 0x262c02980dc802700ac00b9467003a001c2438499002208bc11880190bfe00b421a8059013a004a016c0f50b1e029c11580b7015e32840144013800e005c0ed806b064200642ff802b28ce007424384990022002402c812b002600a40ea807104164b643d982b70b7203c405140298f66034a00cc011003a4f7c0038017046208bc0088487001e03d400493990046076c0358321095e0f640159467003a12642f3841d00b204dc5a2801301820d343d980188047162c8f180730455007600b8007090e1264008802b0065005e008802b0002005c2828064802f005c0088001000e00746a983d929ea34e40078fc1005630bc139832101ea179c117823100124e6430a9351083e016400984f90a0e06bc095834d087600641c981bd29c6027a00cc00901e60a2c11582b70b7200641bd816900fd007600880070056000413d94f51aa6478c9e689cb0e2a00249a886fb05a21b3a00bc01100025572008c0070056124c00b80f5002209cc0038493045e08c401580010012123c265812b086e447c96c80b30b1e029c00e8022802b0004063849319fe124c247806e8023001c249800f0056000413d80150022005e24784388023124c4e5848f086d001e003801127be003caa3802b28ce005c1398011000e08bc118813b026e06bc1a6914d1cd5007e139822f0462036406a80bb016e45141154017801e03d40038051002e04ec32a895f202d005e1178231228a08f48a64011800e440c0074007801e08bc118802b0002002400382730022031c17a80f5091a11f463094672a8e03bc1a684cb002e0364059922b15e9005e2c78009012e02bc9a6843f25b2447c00e90928023001c139800f045e08c40158001001203d40088017069a132c095954728ce4b6488f80b301e60a3400e83a0802f00ac007800704e6004400494672a8e037c06b401180ce09ac046848d08fa10740148f06800f08bc118802b0002002413d8007091a02c423e801718c203d4028858f003e004411e934d012e02acac388f508a9007e0158007001e005c63080f52a8e014424681df016211f4000827b015e00bc5d480a51c5a003c00483410185005e003847d01621234000827b045e08c40158009083a03d40288127002e0044146823d012e02acac3891e802f001c246841d001e014409395470056077c058800104f60024052801f005e0d9c00b8d7700ea078c6bd401f800200ac0ef800f2a8e029402882bf0076002427586f1028e0d0415b80a2800f003c000800700b63eca003c00104f6003c02b805f23c655e41e7856709720b6c25d80f500a2001c3128011010a0392003c00f000209ec0278057079e))) (q (ReplayFast.packedGroup 4 0x46dc07f8063006e0582006c00723260234004801b008a113407b8254800f001c005800d093e098407a8007001a01740ed803f23c655e402f8567008644e40fd8ff9025e08c400e400d801a0184003800b0d3a004401a8261084e53da008c00d000e002c048802b093653d404d8714801b03d41188007001600fc004800d093e0174245939903b6008c130400d801e03d40158001000e002c0098273003e122424d8011026e005c0108029093600fc09680ed04be0e843ff800d01a9005e015800f000e002c00f84890936004409b801700531de41738f910b723e3a00bc007001600ac009801f0912126c00880170ef100460088178803f004c0078001000e002c130955d1a7241741738117002f001c005803f0012007c071816525e9004e00780f504620004003800b027a076c0098019091204dc00e80171ae10076005803f0b1601dc01140199a72417400bc2ed0169004e024955c802303447ad80c51b41001e000802b000e004400b8499003a519c00994f7083a00642ff8b8b01ba04ac01484572b0207cc0ea4019802e0044000801329ee1074015800f000e12646b59467090e08c400484af168a006413981e305bd0066118801700220074000801329ee10740038487093200242578b45005604dc6e78d6b0386519c0ed806b0d0a) (q (ReplayFast.packedGroup 2 0x2040318d7906b6006c07c400d800e00242424001800e464c005803d00020054aae400b800e03d40009193001a00fc0058d532aba00940398011000a1594097946c8023001c013400d800e00348c98001001e0bac0738038801b001c000800d027a002c0079193003100360078001000e464c046800d2b02) (ReplayFast.packedGroup 1 0x6800700020094007800b004e020403180052416337c0048031017e346c17280028013003c0068009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34919 : (runProg 6 (evenMask 217) (s34919,get4 s34919 0) p34919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h56 h76 h82 h86 h88 h90 h94 h100 h102 h106 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u56 (R u48 (R u36 Z2047 36) 48) 56)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7696 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z5091,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6438 u116 116),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z3002,(R Z7082 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R Z188 u76 76),Z4168,(R Z7792 u118 118),(R Z188 u76 76)⟩,⟨(R Z1046 u22 22),Z5306,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2166 106),(R (R Z6644 u40 40) u116 116),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3195,(R Z7311 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z375 u40 40),(R Z4733 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1351,Z5746,Z1351,Z1351⟩,⟨(R u102 Z2383 102),(R Z6798 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3418,(R (R Z7513 u88 88) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z588 u44 44),(R Z4910 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1501,(R Z6238 u88 88),Z1501,Z1501⟩,⟨(R u49 Z2707 49),Z6889,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R Z7592 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3973 u76 76),(R Z7719 u94 94),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z5122,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1954 102),Z6490,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3051 127),(R Z7100 u40 40),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4316 u90 90),(R (R (R Z7830 u40 40) u116 116) u118 118),(R u65 Z232 65)⟩,⟨Z1136,Z5458,Z1136,Z1136⟩,⟨(R u106 Z2183 106),(R Z6696 u118 118),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 Z3237 63),(R (R Z7381 u40 40) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z406,Z4757,Z406,Z406⟩,⟨Z1394,Z5992,Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z6818 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,(R (R Z7529 u88 88) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z647 79),(R Z4953 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6294 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6954 u44 44) u88 88),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3701,(R Z7635 u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R Z7739 u118 118),(R u65 Z70 65)⟩,⟨Z943,Z5178,Z943,Z943⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6532 u94 94),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z3107,(R (R Z7125 u94 94) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u86 Z281 86),(R Z4404 u90 90),(R (R Z7852 u116 116) u118 118),(R u86 Z281 86)⟩,⟨Z1236,(R Z5527 u90 90),Z1236,Z1236⟩,⟨Z2237,(R Z6728 u116 116),Z2237,Z2237⟩,⟨(R u127 Z3259 127),(R Z7429 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z462,Z4801,Z462,Z462⟩,⟨Z1410,(R Z6048 u88 88),Z1410,Z1410⟩,⟨(R u49 Z2542 49),(R Z6838 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,(R (R (R Z7547 u40 40) u44 44) u88 88),Z3553,Z3553⟩⟩,⟨⟨Z690,(R Z4980 u76 76),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6358 u88 88) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u56 (R Z2885 u40 40) 56) u64 64),(R (R Z6985 u40 40) u94 94),(R (R u56 (R Z2885 u40 40) 56) u64 64),(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,⟨Z3761,(R Z7657 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z139,(R Z4079 u76 76),(R Z7764 u118 118),Z139⟩,⟨Z976,(R Z5230 u90 90),Z976,Z976⟩,⟨(R Z2104 u42 42),Z6580,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z7156 u40 40) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4508,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1291,Z5596,Z1291,Z1291⟩,⟨Z2338,(R Z6746 u118 118),Z2338,Z2338⟩,⟨Z3327,(R Z7497 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z518 15),Z4837,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1454,Z6118,Z1454,Z1454⟩,⟨(R u113 Z2633 113),(R (R Z6866 u40 40) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7563 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R Z723 u94 94),(R Z5049 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1791,(R (R Z6392 u88 88) u116 116),Z1791,Z1791⟩,⟨(R u113 Z2956 113),(R (R Z7019 u40 40) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3826,(R (R Z7679 u44 44) u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R Z7701 u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z5100,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,Z6448,Z1886,Z1886⟩,⟨(R Z3013 u90 90),(R Z7086 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4196,(R (R Z7800 u40 40) u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R Z5420 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2171 106),(R Z6656 u44 44),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3199 u64 64),(R (R Z7317 u88 88) u116 116),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4738 u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1366,(R Z5942 u116 116),Z1366,Z1366⟩,⟨(R u106 Z2393 106),(R Z6802 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3437,(R (R (R Z7517 u44 44) u88 88) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z618,(R Z4919 u76 76),Z618,Z618⟩,⟨Z1507,Z6256,Z1507,Z1507⟩,⟨(R u113 Z2739 113),(R Z6898 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3656,(R Z7602 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3984,(R (R (R Z7724 u44 44) u94 94) u116 116),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5133,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1963 102),(R Z6500 u94 94),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z3062 127),Z7108,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z244,Z4327,(R (R Z7835 u44 44) u118 118),Z244⟩,⟨(R Z1176 u88 88),Z5487,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2187 106),(R (R Z6704 u116 116) u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R Z7395 u116 116) u118 118),(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R u63 (R Z3247 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4766,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R Z6002 u40 40),Z1398,Z1398⟩,⟨(R u113 Z2525 113),Z6825,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3503,(R (R Z7534 u44 44) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z658 79),(R Z4960 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,(R Z6306 u94 94),Z1606,Z1606⟩,⟨(R u127 Z2847 127),(R Z6971 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,(R Z7639 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4051 u76 76),Z7747,(R u1 Z92 1)⟩,⟨Z951,Z5192,Z951,Z951⟩,⟨Z2009,(R Z6544 u40 40),Z2009,Z2009⟩,⟨Z3116,(R Z7130 u40 40),Z3116,Z3116⟩⟩,⟨⟨(R u86 Z285 86),(R Z4419 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1259,(R Z5536 u90 90),Z1259,Z1259⟩,⟨(R u106 Z2271 106),Z6733,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3291 127),Z7449,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z476,Z4811,Z476,Z476⟩,⟨Z1414,(R Z6076 u40 40),Z1414,Z1414⟩,⟨(R u49 Z2547 49),Z6844,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3561,(R (R Z7551 u40 40) u88 88),Z3561,Z3561⟩⟩,⟨⟨Z694,(R Z4991 u76 76),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6366 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2926 49),(R (R Z6990 u94 94) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3765,(R Z7662 u44 44),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4104 u76 76),(R Z7768 u118 118),(R u36 Z148 36)⟩,⟨Z987,Z5245,Z987,Z987⟩,⟨(R u106 Z2110 106),(R Z6592 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3154 127),(R (R Z7165 u44 44) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4536,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1298,Z5607,Z1298,Z1298⟩,⟨Z2345,Z6775,Z2345,Z2345⟩,⟨Z3376,(R (R Z7501 u88 88) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z531 15),Z4851,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z6136,Z1469,Z1469⟩,⟨(R Z2645 u116 116),(R Z6872 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3604,(R Z7567 u94 94),Z3604,Z3604⟩⟩,⟨⟨(R u15 Z732 15),(R Z5059 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1811,(R Z6400 u88 88),Z1811,Z1811⟩,⟨Z2966,(R (R Z7028 u44 44) u116 116),Z2966,Z2966⟩,⟨Z3831,Z7684,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R (R Z7709 u94 94) u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z5104 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),Z6460,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3024 63),(R (R Z7090 u44 44) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z199 1),Z4209,(R (R Z7815 u116 116) u118 118),(R u1 Z199 1)⟩,⟨Z1063,Z5432,Z1063,Z1063⟩,⟨(R u106 Z2175 106),(R Z6676 u44 44),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3209,(R Z7338 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z394,(R Z4746 u76 76),Z394,Z394⟩,⟨Z1375,Z5968,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6807 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3454,(R (R Z7521 u88 88) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z622 15),(R Z4924 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z6272,Z1516,Z1516⟩,⟨(R Z2750 u118 118),(R Z6929 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3668,(R (R Z7625 u44 44) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3996 u90 90),(R (R Z7728 u94 94) u118 118),(R u1 Z44 1)⟩,⟨(R u86 (R u82 Z903 82) 86),Z5142,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1972 102),(R Z6518 u94 94),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3080,(R Z7115 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R Z268 u22 22),(R Z4371 u90 90),(R (R Z7843 u44 44) u116 116),(R Z268 u22 22)⟩,⟨(R u56 Z1189 56),Z5508,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2204,(R Z6712 u118 118),Z2204,Z2204⟩,⟨(R u127 Z3251 127),(R Z7401 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4771,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z6016,Z1402,Z1402⟩,⟨(R u113 Z2530 113),(R Z6830 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R Z7538 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z671,(R (R Z4966 u76 76) u90 90),Z671,Z671⟩,⟨(R Z1630 u64 64),(R Z6338 u116 116),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2855 u120 120),(R Z6975 u40 40),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3735,Z7643,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4056 u76 76),(R (R Z7752 u40 40) u118 118),(R u65 Z116 65)⟩,⟨Z961,Z5211,Z961,Z961⟩,⟨Z2025,(R Z6558 u116 116),Z2025,Z2025⟩,⟨(R Z3121 u116 116),(R Z7138 u40 40),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u86 Z290 86),Z4440,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1277,(R Z5561 u90 90),Z1277,Z1277⟩,⟨Z2301,Z6738,Z2301,Z2301⟩,⟨Z3317,(R Z7484 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z484 u42 42),(R Z4815 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1429,(R Z6092 u116 116),Z1429,Z1429⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6849 u40 40),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3572,(R (R Z7555 u88 88) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z704,(R Z5006 u76 76),Z704,Z704⟩,⟨Z1712,(R (R Z6376 u40 40) u88 88),Z1712,Z1712⟩,⟨(R u49 Z2932 49),(R Z6998 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3774,(R (R Z7668 u40 40) u44 44),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4124,(R (R Z7779 u40 40) u116 116),(R u36 Z157 36)⟩,⟨(R Z994 u18 18),Z5260,(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R u106 Z2116 106),(R Z6612 u44 44),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3165 127),(R (R Z7170 u116 116) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4644,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1307,Z5700,Z1307,Z1307⟩,⟨(R u48 Z2352 48),(R Z6779 u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R (R Z7505 u40 40) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z556 79),Z4858,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z6152 u44 44),Z1490,Z1490⟩,⟨(R u56 Z2660 56),(R Z6877 u44 44),(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3616,Z7577,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z743 79),Z5065,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R Z6408 u94 94),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2987,Z7033,Z2987,Z2987⟩,⟨Z3847,(R Z7688 u94 94),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R (R Z7714 u40 40) u94 94),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z5113 u90 90),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u102 Z1906 102),(R Z6482 u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3037 63),(R Z7094 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4247,(R (R (R Z7825 u40 40) u44 44) u118 118),(R u1 Z211 1)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),Z5443,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨(R u106 Z2179 106),(R (R Z6684 u44 44) u118 118),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3226 u94 94),(R Z7359 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z402 u88 88),Z4753,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1389,Z5980,Z1389,Z1389⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),Z6814,(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3460,(R Z7525 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z633 15),(R Z4932 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6284 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2806,(R Z6950 u88 88),Z2806,Z2806⟩,⟨Z3684,(R Z7631 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R (R Z7732 u94 94) u118 118),(R u65 Z65 65)⟩,⟨Z922,Z5166,Z922,Z922⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z6524 u94 94) u116 116),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R (R Z3096 u44 44) u64 64),(R Z7120 u94 94),(R (R Z3096 u44 44) u64 64),(R (R Z3096 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4379 u90 90),(R (R Z7848 u44 44) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R u56 Z1200 56),(R Z5519 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2223,Z6721,Z2223,Z2223⟩,⟨(R u127 Z3255 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4782,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R Z6024 u118 118),Z1406,Z1406⟩,⟨(R u113 Z2535 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3525,(R (R Z7543 u88 88) u116 116),Z3525,Z3525⟩⟩,⟨⟨Z683,(R (R Z4973 u76 76) u90 90),Z683,Z683⟩,⟨(R Z1655 u94 94),Z6346,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u56 Z2872 56),(R Z6979 u116 116),(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3756,(R Z7650 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4068 u76 76) u90 90),(R (R Z7760 u44 44) u116 116),(R u65 Z127 65)⟩,⟨(R Z967 u81 81),(R Z5222 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z2060 102),(R Z6564 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3126 63),(R Z7149 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z300,Z4468,Z300,Z300⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5576 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2318 u47 47),Z6742,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3323,(R Z7491 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4826,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6108,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2597 49),Z6855,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3581,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3581,Z3581⟩⟩,⟨⟨Z719,(R Z5034 u76 76),Z719,Z719⟩,⟨Z1765,(R Z6385 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2947 113),(R Z7006 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3814,Z7674,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4136 u90 90),(R (R Z7788 u44 44) u116 116),(R u36 Z161 36)⟩,⟨(R u82 Z1010 82),Z5290,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2135,(R Z6624 u118 118),Z2135,Z2135⟩,⟨Z3182,(R Z7304 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z356,Z4701,Z356,Z356⟩,⟨Z1341,Z5731,Z1341,Z1341⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6794 u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3399,(R (R Z7509 u88 88) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z577,(R Z4906 u76 76),Z577,Z577⟩,⟨(R Z1495 u94 94),(R Z6162 u118 118),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u36 Z2667 36),(R (R Z6881 u116 116) u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3620,(R (R Z7585 u94 94) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),Z5072,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1828 36),Z6428,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2991 u42 42),(R Z7054 u88 88),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3858,(R (R Z7692 u44 44) u94 94),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R Z7697 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z5094,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6440 u116 116),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u106 Z3003 106),(R Z7083 u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4169,(R (R Z7794 u116 116) u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1048 u22 22),Z5312,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2168 106),(R (R Z6646 u40 40) u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3196,(R (R Z7313 u40 40) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z376 u40 40),(R Z4734 u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1362,Z5837,Z1362,Z1362⟩,⟨Z2384,(R (R Z6799 u40 40) u88 88),Z2384,Z2384⟩,⟨Z3420,(R (R Z7514 u88 88) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R Z589 u44 44),(R Z4913 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1503,Z6244,Z1503,Z1503⟩,⟨(R u49 Z2719 49),(R Z6894 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,Z7593,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z3975 u76 76),(R (R Z7720 u94 94) u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z787 79),Z5125,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1957 102),Z6492,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3056 127),(R Z7102 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4320,(R (R Z7831 u40 40) u116 116),(R u65 Z237 65)⟩,⟨Z1153,Z5459,Z1153,Z1153⟩,⟨(R u106 Z2184 106),Z6698,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 Z3238 63),(R (R Z7390 u44 44) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4760,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,Z5994,Z1395,Z1395⟩,⟨(R u49 Z2515 49),Z6819,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,(R Z7530 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z648 79),(R Z4954 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6296 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2821 63),(R Z6955 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3703,(R (R Z7636 u40 40) u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4044,Z7740,(R u82 (R u65 Z71 65) 82)⟩,⟨Z948,Z5182,Z948,Z948⟩,⟨(R (R Z2002 u40 40) u47 47),Z6534,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z3109,(R (R Z7126 u94 94) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u102 Z282 102),(R Z4413 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1241,(R Z5530 u90 90),Z1241,Z1241⟩,⟨Z2238,(R Z6729 u118 118),Z2238,Z2238⟩,⟨(R u127 Z3260 127),Z7430,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z465,Z4802,Z465,Z465⟩,⟨Z1411,Z6056,Z1411,Z1411⟩,⟨(R u49 Z2543 49),Z6839,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3555,(R (R Z7548 u40 40) u88 88),Z3555,Z3555⟩⟩,⟨⟨Z691,(R Z4986 u76 76),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6360 u88 88) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2912,(R (R Z6987 u44 44) u94 94),Z2912,Z2912⟩,⟨Z3762,(R Z7658 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R Z4080 u76 76),Z7765,Z141⟩,⟨Z977,(R Z5233 u90 90),Z977,Z977⟩,⟨(R Z2105 u42 42),(R Z6584 u44 44),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3151 127),(R Z7157 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4512,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1292,Z5602,Z1292,Z1292⟩,⟨Z2342,(R Z6765 u88 88),Z2342,Z2342⟩,⟨Z3359,(R (R Z7498 u88 88) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z519 15),Z4838,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1455,Z6122,Z1455,Z1455⟩,⟨(R u113 Z2634 113),(R (R Z6867 u40 40) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z727 15),(R Z5050 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R (R Z6394 u88 88) u118 118),Z1808,Z1808⟩,⟨(R u113 Z2958 113),(R (R Z7020 u40 40) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3828,(R (R Z7680 u44 44) u118 118),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R (R Z7702 u94 94) u116 116),(R u1 Z15 1)⟩,⟨Z758,Z5101,Z758,Z758⟩,⟨(R Z1892 u38 38),(R Z6450 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3018,(R Z7087 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4197 u90 90),(R (R Z7801 u40 40) u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z5429 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2172 106),Z6660,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3200 u64 64),(R (R Z7318 u88 88) u118 118),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z383,(R Z4739 u76 76),Z383,Z383⟩,⟨Z1369,Z5954,Z1369,Z1369⟩,⟨(R u102 Z2394 102),(R (R Z6803 u88 88) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3439,(R (R Z7518 u88 88) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z619 15),(R Z4920 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1510,Z6260,Z1510,Z1510⟩,⟨(R u113 Z2743 113),(R Z6899 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,(R Z7617 u40 40),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3992,(R (R (R Z7725 u44 44) u94 94) u118 118),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5136,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1965 102),(R (R Z6508 u40 40) u94 94),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z3063 127),Z7109,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,Z4328,(R Z7837 u116 116),Z247⟩,⟨(R Z1177 u88 88),Z5498,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2188 106),(R Z6706 u116 116),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z3248 127),(R Z7396 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4767,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z6004 u40 40),Z1399,Z1399⟩,⟨(R u113 Z2526 113),(R Z6826 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3505,(R Z7535 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z659 79),(R Z4961 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1617,Z6310,Z1617,Z1617⟩,⟨(R u127 Z2849 127),Z6972,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R (R Z7640 u94 94) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4052 u76 76),(R (R Z7749 u40 40) u44 44),(R u1 Z100 1)⟩,⟨Z952,(R Z5208 u90 90),Z952,Z952⟩,⟨Z2010,Z6548,Z2010,Z2010⟩,⟨(R Z3118 u116 116),(R Z7132 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4420 u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1260,(R Z5537 u90 90),Z1260,Z1260⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6734 u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7451 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4812,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1418,(R Z6084 u44 44),Z1418,Z1418⟩,⟨(R u49 Z2549 49),(R Z6845 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3563,(R (R Z7552 u44 44) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z695,(R Z5000 u76 76),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6368 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2927 49),(R Z6991 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3769,(R Z7664 u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z149,(R Z4115 u76 76),(R Z7771 u44 44),Z149⟩,⟨Z988,Z5247,Z988,Z988⟩,⟨(R u106 Z2112 106),(R Z6594 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3162 127),(R Z7166 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4548,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1300,Z5627,Z1300,Z1300⟩,⟨Z2347,(R Z6776 u116 116),Z2347,Z2347⟩,⟨Z3378,(R Z7502 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z550 79),Z4853,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z6140,Z1470,Z1470⟩,⟨(R u56 Z2652 56),(R Z6874 u44 44),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3613,(R Z7573 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z735 15),Z5060,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1812 u100 100),Z6402,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2976,(R (R Z7029 u44 44) u118 118),Z2976,Z2976⟩,⟨Z3832,(R (R Z7685 u116 116) u118 118),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R (R Z7710 u94 94) u118 118),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z5107 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1900 102),(R Z6468 u40 40),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z3025 63),(R Z7091 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4211,(R (R Z7820 u40 40) u116 116),(R u1 Z200 1)⟩,⟨Z1069,Z5438,Z1069,Z1069⟩,⟨(R u106 Z2176 106),(R (R Z6678 u44 44) u116 116),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3215,(R Z7349 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z397,(R Z4749 u76 76),Z397,Z397⟩,⟨Z1376,Z5970,Z1376,Z1376⟩,⟨(R (R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48) u64 64),Z6808,(R (R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48) u64 64)⟩,⟨Z3455,(R Z7522 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z630 15),(R Z4925 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1519,(R Z6276 u44 44),Z1519,Z1519⟩,⟨(R u56 Z2755 56),(R Z6947 u88 88),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3670,(R Z7626 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R Z7729 u94 94),(R u65 Z62 65)⟩,⟨(R u86 (R u82 Z909 82) 86),Z5143,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6520 u94 94),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z3086,(R Z7116 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z269 u38 38),(R Z4372 u90 90),(R (R Z7844 u44 44) u118 118),(R Z269 u38 38)⟩,⟨Z1190,(R Z5509 u90 90),Z1190,Z1190⟩,⟨(R (R Z2212 u44 44) u47 47),Z6713,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3252 127),(R Z7403 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4772,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R Z6018 u116 116),Z1403,Z1403⟩,⟨(R u113 Z2531 113),(R Z6831 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,(R (R Z7539 u40 40) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z676,(R (R Z4967 u76 76) u90 90),Z676,Z676⟩,⟨(R Z1631 u64 64),(R Z6340 u116 116),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u56 Z2860 56),Z6976,(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3737,(R Z7645 u40 40),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4064 u76 76),(R Z7753 u40 40),(R u65 Z117 65)⟩,⟨(R Z964 u81 81),Z5214,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2027,(R Z6560 u116 116),Z2027,Z2027⟩,⟨(R Z3122 u116 116),(R Z7142 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),Z4448,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1280,(R Z5564 u90 90),Z1280,Z1280⟩,⟨Z2312,Z6739,Z2312,Z2312⟩,⟨Z3318,(R (R Z7486 u116 116) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z485 u42 42),(R Z4821 u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1438,(R Z6094 u118 118),Z1438,Z1438⟩,⟨Z2594,(R Z6851 u44 44),Z2594,Z2594⟩,⟨Z3575,(R Z7556 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z708,(R Z5007 u76 76),Z708,Z708⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6378 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2940 113),(R Z6999 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3803,(R (R Z7670 u40 40) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z158,Z4132,(R Z7781 u40 40),Z158⟩,⟨(R u82 Z998 82),Z5263,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u106 Z2119 106),Z6616,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3166 127),(R Z7171 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4648,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1310 u18 18),Z5701,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2358,(R Z6790 u116 116),Z2358,Z2358⟩,⟨Z3394,(R Z7506 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z557 79),Z4897,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z6156,Z1491,Z1491⟩,⟨(R u56 (R u36 Z2664 36) 56),(R Z6878 u116 116),(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩,⟨Z3617,(R Z7578 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z744 79),Z5067,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z6410,Z1817,Z1817⟩,⟨(R Z2988 u42 42),(R (R Z7034 u116 116) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3848,(R Z7689 u94 94),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3918 u90 90),(R (R (R Z7715 u40 40) u94 94) u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R Z5114 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R Z6484 u116 116),Z1923,Z1923⟩,⟨(R u127 Z3045 127),Z7095,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4248,(R (R Z7827 u40 40) u116 116),(R u1 Z212 1)⟩,⟨Z1129,Z5452,Z1129,Z1129⟩,⟨(R u106 Z2180 106),(R Z6688 u44 44),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7360 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4754 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1390,Z5984,Z1390,Z1390⟩,⟨(R (R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48) u64 64),(R Z6815 u116 116),(R (R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48) u64 64)⟩,⟨Z3462,(R (R Z7526 u44 44) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z634 15),(R Z4935 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6951 u88 88),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3686,(R Z7632 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R Z7734 u40 40),(R u65 Z66 65)⟩,⟨Z935,Z5167,Z935,Z935⟩,⟨Z1977,(R (R Z6526 u94 94) u118 118),Z1977,Z1977⟩,⟨(R (R Z3097 u44 44) u64 64),(R (R Z7121 u40 40) u94 94),(R (R Z3097 u44 44) u64 64),(R (R Z3097 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4380 u90 90),(R (R Z7849 u116 116) u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R u56 Z1201 56),(R Z5520 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2224,Z6722,Z2224,Z2224⟩,⟨(R u127 Z3256 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z455,Z4783,Z455,Z455⟩,⟨Z1407,Z6026,Z1407,Z1407⟩,⟨(R u113 Z2537 113),(R Z6835 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,(R (R Z7544 u88 88) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z686,(R (R Z4974 u76 76) u90 90),Z686,Z686⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6350 u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R (R u56 (R Z2880 u40 40) 56) u64 64),(R Z6980 u118 118),(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨Z3758,(R Z7653 u40 40),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4072 u76 76),(R (R Z7761 u44 44) u118 118),(R u65 Z128 65)⟩,⟨(R Z969 u81 81),(R Z5223 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6566,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u63 Z3127 63),(R (R Z7153 u40 40) u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4472,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5579 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2319 u47 47),(R Z6743 u44 44),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3324,(R Z7492 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z512,Z4827,Z512,Z512⟩,⟨(R (R Z1446 u76 76) u90 90),Z6110,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2598 49),(R Z6858 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3582,(R (R Z7560 u44 44) u88 88),Z3582,Z3582⟩⟩,⟨⟨(R Z720 u94 94),(R Z5042 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u36 Z1770 36),(R Z6386 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2952 113),(R Z7007 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3816,(R Z7675 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z162,Z4140,(R (R Z7789 u44 44) u118 118),Z162⟩,⟨(R (R Z1021 u88 88) u116 116),Z5291,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u106 Z2163 106),(R (R Z6636 u40 40) u44 44),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3183,(R Z7307 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z359,Z4704,Z359,Z359⟩,⟨Z1343,Z5738,Z1343,Z1343⟩,⟨(R u106 Z2380 106),(R (R Z6795 u88 88) u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3412,(R (R Z7510 u88 88) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z579,(R (R Z4907 u76 76) u90 90),Z579,Z579⟩,⟨(R Z1496 u94 94),(R Z6164 u118 118),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2701 49),(R Z6882 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3632,(R (R Z7586 u94 94) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),(R Z5088 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1834 36),(R Z6432 u44 44),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2992,(R Z7057 u94 94),Z2992,Z2992⟩,⟨Z3859,(R Z7693 u94 94),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R (R Z7698 u40 40) u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),Z5096,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R Z6442 u118 118),Z1871,Z1871⟩,⟨(R u106 Z3005 106),(R (R Z7084 u88 88) u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z190 u100 100),Z4184,(R Z7795 u116 116),(R Z190 u100 100)⟩,⟨(R u86 Z1051 86),(R Z5418 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2169 106),(R (R Z6648 u40 40) u118 118),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3197,(R (R Z7315 u44 44) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z377 u40 40),(R Z4736 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1363,Z5868,Z1363,Z1363⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6800 u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3432,(R (R (R Z7515 u40 40) u88 88) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z590 u44 44),(R Z4915 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1504,Z6248,Z1504,Z1504⟩,⟨Z2724,(R Z6896 u44 44),Z2724,Z2724⟩,⟨Z3642,(R Z7594 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),(R (R Z7721 u94 94) u118 118),Z35⟩,⟨(R u79 Z792 79),Z5126,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1959 102),(R Z6494 u94 94),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3057 127),(R Z7104 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4324,(R (R Z7832 u40 40) u118 118),(R u65 Z238 65)⟩,⟨Z1154,Z5462,Z1154,Z1154⟩,⟨(R u106 Z2185 106),Z6700,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3240 63),(R Z7392 u116 116),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4762,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1396,Z5996,Z1396,Z1396⟩,⟨(R u49 Z2518 49),Z6820,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,(R (R Z7532 u40 40) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z656 79),(R Z4955 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6298,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2826 63),(R (R Z6956 u88 88) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,(R Z7637 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z88,Z4048,(R Z7745 u116 116),Z88⟩,⟨Z949,Z5185,Z949,Z949⟩,⟨Z2004,Z6536,Z2004,Z2004⟩,⟨Z3110,(R Z7127 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4415 u90 90),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1242,(R Z5531 u90 90),Z1242,Z1242⟩,⟨Z2240,Z6730,Z2240,Z2240⟩,⟨(R u127 Z3261 127),(R (R Z7441 u94 94) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z470,Z4807,Z470,Z470⟩,⟨Z1412,Z6064,Z1412,Z1412⟩,⟨(R u49 Z2544 49),(R Z6841 u40 40),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3559,(R (R (R Z7549 u40 40) u88 88) u116 116),Z3559,Z3559⟩⟩,⟨⟨Z692,(R Z4989 u76 76),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6362 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2920 49),(R Z6988 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3763,Z7659,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z146,(R Z4092 u76 76),(R (R Z7766 u116 116) u118 118),Z146⟩,⟨Z979,(R Z5234 u90 90),Z979,Z979⟩,⟨(R Z2107 u42 42),Z6588,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3152 127),(R Z7163 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4524,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1294,Z5603,Z1294,Z1294⟩,⟨Z2343,(R Z6768 u94 94),Z2343,Z2343⟩,⟨Z3372,(R (R Z7499 u88 88) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z524 15),Z4847,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1456,(R Z6126 u94 94),Z1456,Z1456⟩,⟨(R u113 Z2635 113),(R Z6868 u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3598,(R (R Z7565 u88 88) u116 116),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z728 15),(R Z5056 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R (R Z6396 u88 88) u118 118),Z1809,Z1809⟩,⟨Z2961,(R Z7024 u116 116),Z2961,Z2961⟩,⟨Z3829,(R Z7682 u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R (R Z7703 u94 94) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z5102 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),(R Z6452 u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3019 63),(R (R Z7088 u40 40) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z194,(R Z4199 u90 90),(R (R Z7809 u44 44) u116 116),Z194⟩,⟨(R u86 Z1058 86),(R Z5430 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2173 106),(R Z6664 u116 116),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3201 u64 64),(R Z7319 u88 88),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z386,(R Z4740 u76 76),Z386,Z386⟩,⟨Z1370,Z5956,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6804 u88 88) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z620 15),(R Z4922 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1512,Z6264,Z1512,Z1512⟩,⟨(R u113 Z2744 113),(R Z6918 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,(R Z7618 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3993 u90 90),(R (R Z7726 u44 44) u94 94),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5137,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1968 102),(R Z6510 u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3071,(R Z7111 u40 40),Z3071,Z3071⟩⟩,⟨⟨Z249,Z4364,(R (R Z7840 u116 116) u118 118),Z249⟩,⟨(R Z1179 u88 88),Z5501,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,(R Z6708 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3249 127),(R Z7399 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z6008,Z1400,Z1400⟩,⟨(R u113 Z2527 113),(R Z6827 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3510,(R (R Z7536 u88 88) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z660 79),(R Z4964 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1623,(R Z6324 u40 40),Z1623,Z1623⟩,⟨(R u127 Z2850 127),Z6973,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3722,(R (R Z7641 u94 94) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4053 u76 76),(R Z7750 u40 40),(R u1 Z104 1)⟩,⟨Z953,Z5209,Z953,Z953⟩,⟨Z2015,(R Z6552 u44 44),Z2015,Z2015⟩,⟨(R Z3119 u116 116),(R Z7134 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u102 Z288 102),Z4424,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1273,(R Z5540 u90 90),Z1273,Z1273⟩,⟨Z2295,Z6735,Z2295,Z2295⟩,⟨(R u127 Z3297 127),(R (R Z7472 u40 40) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4813 u90 90),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1425,Z6088,Z1425,Z1425⟩,⟨(R u113 Z2575 113),(R Z6846 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3564,(R Z7553 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z697,(R Z5001 u76 76),Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6372 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2929 49),Z6992,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3771,(R Z7665 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4116 u76 76),(R (R Z7777 u40 40) u44 44),(R u36 Z150 36)⟩,⟨Z989,Z5256,Z989,Z989⟩,⟨(R u106 Z2113 106),(R Z6596 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3163 127),(R Z7167 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4552,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1301,Z5652,Z1301,Z1301⟩,⟨Z2348,(R Z6777 u118 118),Z2348,Z2348⟩,⟨Z3380,(R Z7503 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z551 79),Z4854,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R Z6144 u40 40),Z1471,Z1471⟩,⟨(R u36 Z2655 36),(R (R Z6875 u44 44) u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3614,Z7574,Z3614,Z3614⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5061,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1813 u100 100),Z6404,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2978,(R Z7031 u116 116),Z2978,Z2978⟩,⟨Z3842,(R Z7686 u116 116),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R (R Z7712 u40 40) u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R Z5109 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),(R Z6474 u44 44),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3031 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4212,(R (R Z7821 u40 40) u118 118),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),Z5441,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2177 106),(R (R Z6680 u44 44) u116 116),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3224 u118 118),(R (R Z7350 u94 94) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4750 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,(R Z5974 u88 88),Z1382,Z1382⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6809,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3456,(R Z7523 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z631 15),(R Z4926 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1521 u22 22),Z6280,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u56 Z2764 56),(R (R Z6948 u88 88) u94 94),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3680,(R Z7627 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R (R (R Z7730 u94 94) u116 116) u118 118),(R u65 Z63 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5146,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z6521 u94 94) u116 116),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7117,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4376 u90 90),(R (R (R Z7846 u44 44) u116 116) u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R u56 Z1191 56),(R Z5510 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6717 u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3253 127),(R (R Z7404 u40 40) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4773,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z6020 u116 116),Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R (R Z6832 u40 40) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3522,(R (R Z7541 u44 44) u88 88),Z3522,Z3522⟩⟩,⟨⟨Z679,(R (R Z4968 u76 76) u90 90),Z679,Z679⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6342 u118 118),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u56 Z2863 56),(R Z6977 u44 44),(R u56 Z2863 56),(R u56 Z2863 56)⟩,⟨Z3741,(R Z7647 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4065 u76 76) u90 90),(R Z7756 u116 116),(R u65 Z118 65)⟩,⟨(R Z965 u81 81),Z5220,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2028,(R Z6561 u118 118),Z2028,Z2028⟩,⟨(R Z3123 u116 116),(R Z7143 u118 118),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4452,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5565 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2313,Z6740,Z2313,Z2313⟩,⟨Z3319,(R Z7489 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z492 106),(R Z4824 u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6096 u118 118),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2595 49),Z6852,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3578,(R (R Z7557 u44 44) u88 88),Z3578,Z3578⟩⟩,⟨⟨Z715,(R Z5010 u76 76),Z715,Z715⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6380 u88 88),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2943 113),Z7000,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3810,(R (R Z7671 u40 40) u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4133 u90 90),(R Z7782 u44 44),(R u36 Z159 36)⟩,⟨(R u82 Z999 82),Z5266,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2122,(R Z6618 u116 116),Z2122,Z2122⟩,⟨Z3175,(R Z7172 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z346 79),Z4676,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1312 u18 18),Z5707,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u48 Z2364 48),(R Z6791 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,(R (R Z7507 u44 44) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z567,Z4903,Z567,Z567⟩,⟨Z1493,(R Z6158 u116 116),Z1493,Z1493⟩,⟨(R u56 Z2665 56),(R Z6879 u118 118),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3618,(R (R Z7581 u40 40) u94 94),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z745 79),Z5068,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1821 36),Z6412,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2989 u42 42),(R Z7035 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3849,(R (R Z7690 u40 40) u94 94),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3922,(R (R (R Z7716 u40 40) u94 94) u118 118),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z5115,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1951 102),(R Z6486 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z3049 127),(R Z7096 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4313 u90 90),(R (R Z7828 u40 40) u118 118),(R u1 Z213 1)⟩,⟨Z1130,Z5453,Z1130,Z1130⟩,⟨(R u106 Z2181 106),(R Z6690 u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7374 u116 116),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z404 u88 88),Z4755,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1392,(R Z5986 u94 94),Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R Z6816 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,(R Z7527 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z645 79),(R Z4936 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6288 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R Z6952 u40 40) u88 88),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3688,(R Z7633 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4020,(R Z7736 u44 44),(R u82 (R u65 Z67 65) 82)⟩,⟨Z940,Z5170,Z940,Z940⟩,⟨Z1989,(R (R Z6528 u94 94) u118 118),Z1989,Z1989⟩,⟨Z3100,(R Z7122 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z275,(R Z4392 u90 90),(R Z7850 u116 116),Z275⟩,⟨(R u56 Z1202 56),(R Z5521 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2230,(R Z6726 u44 44),Z2230,Z2230⟩,⟨(R u127 Z3257 127),(R Z7410 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z459,(R Z4799 u90 90),Z459,Z459⟩,⟨Z1408,Z6028,Z1408,Z1408⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6836 u94 94) u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3542,(R Z7545 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z688,(R (R Z4977 u76 76) u90 90),Z688,Z688⟩,⟨(R Z1657 u88 88),(R Z6352 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R u56 (R Z2883 u40 40) 56) u64 64),(R Z6982 u94 94),(R (R u56 (R Z2883 u40 40) 56) u64 64),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨Z3759,(R Z7655 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4076 u76 76),(R Z7762 u44 44),(R u65 Z129 65)⟩,⟨Z970,(R Z5224 u90 90),Z970,Z970⟩,⟨Z2083,Z6568,Z2083,Z2083⟩,⟨(R u63 Z3128 63),(R Z7154 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4484,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1287 u81 81),(R Z5580 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2328,Z6744,Z2328,Z2328⟩,⟨Z3325,(R (R Z7494 u40 40) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z513 15),Z4833,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1447,(R Z6114 u88 88),Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R (R Z6864 u40 40) u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R (R Z7561 u88 88) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z721 u94 94),(R Z5045 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u36 Z1771 36),(R Z6388 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2953 113),(R Z7013 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3817,(R Z7676 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z173,Z4144,(R Z7790 u44 44),Z173⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨(R u106 Z2164 106),(R Z6640 u40 40),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3185,(R (R Z7309 u88 88) u94 94),Z3185,Z3185⟩⟩,⟨⟨Z364,Z4708,Z364,Z364⟩,⟨Z1349,Z5742,Z1349,Z1349⟩,⟨(R u106 Z2381 106),(R Z6796 u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3415,(R Z7511 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z586,(R Z4908 u76 76),Z586,Z586⟩,⟨(R Z1497 u94 94),Z6166,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2705 49),(R Z6883 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3635,(R Z7587 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z749 79),Z5089,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z6434,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u106 Z2994 106),(R Z7065 u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3860,(R (R Z7694 u94 94) u116 116),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R (R Z7700 u44 44) u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),Z5097,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,(R Z6444 u118 118),Z1885,Z1885⟩,⟨(R u106 Z3008 106),(R Z7085 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4188,(R Z7796 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R Z5419 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2170 106),(R Z6652 u40 40),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3198 u64 64),(R Z7316 u88 88),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4737 u76 76) u90 90),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1364,(R Z5934 u44 44),Z1364,Z1364⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6801 u44 44) u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3434,(R (R Z7516 u88 88) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z591 u44 44),(R Z4916 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1506,(R Z6252 u94 94),Z1506,Z1506⟩,⟨(R u113 Z2738 113),Z6897,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3654,(R Z7595 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3980,(R (R Z7723 u44 44) u94 94),(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z5127,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1961 102),(R Z6496 u94 94),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z3061 127),(R Z7107 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4325,(R (R Z7834 u44 44) u116 116),(R u65 Z239 65)⟩,⟨Z1168,Z5463,Z1168,Z1168⟩,⟨(R u106 Z2186 106),(R (R Z6702 u116 116) u118 118),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3241 63),(R Z7393 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4763,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,Z6000,Z1397,Z1397⟩,⟨(R u49 Z2524 49),(R Z6822 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R Z7533 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z657 79),(R Z4958 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6302,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2846 127),(R Z6958 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,(R (R Z7638 u44 44) u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4049 u76 76),(R Z7746 u118 118),(R u1 Z91 1)⟩,⟨Z950,Z5186,Z950,Z950⟩,⟨Z2006,Z6540,Z2006,Z2006⟩,⟨Z3113,Z7128,Z3113,Z3113⟩⟩,⟨⟨Z284,(R Z4416 u90 90),Z284,Z284⟩,⟨Z1248,(R Z5534 u90 90),Z1248,Z1248⟩,⟨Z2241,Z6732,Z2241,Z2241⟩,⟨(R u127 Z3263 127),(R (R Z7442 u94 94) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z471,Z4808,Z471,Z471⟩,⟨Z1413,Z6068,Z1413,Z1413⟩,⟨(R u49 Z2546 49),(R Z6843 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3560,(R (R (R Z7550 u40 40) u88 88) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z693,(R Z4990 u76 76),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6364 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2921 49),(R (R Z6989 u94 94) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3764,Z7661,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z147,(R Z4100 u76 76),(R Z7767 u116 116),Z147⟩,⟨Z980,Z5236,Z980,Z980⟩,⟨(R Z2108 u42 42),(R Z6590 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3153 127),(R (R Z7164 u44 44) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4532,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1295,Z5606,Z1295,Z1295⟩,⟨Z2344,Z6769,Z2344,Z2344⟩,⟨Z3375,(R Z7500 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z525 15),Z4848,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1468,Z6132,Z1468,Z1468⟩,⟨(R u113 Z2636 113),(R Z6869 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3603,(R (R Z7566 u88 88) u118 118),Z3603,Z3603⟩⟩,⟨⟨(R u15 Z731 15),Z5058,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1810,(R Z6398 u88 88),Z1810,Z1810⟩,⟨Z2965,(R Z7027 u44 44),Z2965,Z2965⟩,⟨Z3830,(R Z7683 u118 118),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R Z7708 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z5103 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),Z6456,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3023 63),(R Z7089 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4200 u90 90),(R (R Z7810 u44 44) u118 118),(R u1 Z195 1)⟩,⟨(R u86 Z1059 86),Z5431,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2174 106),(R Z6668 u118 118),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3203 u64 64),(R Z7329 u116 116),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z392,(R Z4745 u76 76),Z392,Z392⟩,⟨Z1371,Z5960,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6805 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R (R (R Z7520 u88 88) u94 94) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4923 u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1513,(R Z6268 u40 40),Z1513,Z1513⟩,⟨(R u113 Z2745 113),Z6928,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,(R (R Z7624 u44 44) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3995 u90 90),(R (R Z7727 u94 94) u116 116),(R u1 Z42 1)⟩,⟨(R u86 (R u82 Z902 82) 86),Z5140,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z6516 u44 44) u94 94),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z3073,Z7114,Z3073,Z3073⟩⟩,⟨⟨Z258,Z4368,(R Z7842 u118 118),Z258⟩,⟨(R Z1180 u88 88),Z5502,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2203,(R Z6710 u118 118),Z2203,Z2203⟩,⟨(R u127 Z3250 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4770 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R Z6012 u44 44),Z1401,Z1401⟩,⟨(R u113 Z2528 113),(R Z6829 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R (R Z7537 u88 88) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z669,(R Z4965 u76 76),Z669,Z669⟩,⟨(R Z1629 u64 64),Z6326,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u127 Z2852 127),Z6974,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R Z7642 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4055 u76 76),(R (R Z7751 u40 40) u116 116),(R u65 Z115 65)⟩,⟨Z960,Z5210,Z960,Z960⟩,⟨Z2024,Z6556,Z2024,Z2024⟩,⟨Z3120,(R Z7135 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4428,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1274,(R Z5541 u90 90),Z1274,Z1274⟩,⟨Z2300,(R Z6737 u94 94),Z2300,Z2300⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7480 u44 44) u116 116),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4814 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1427,(R Z6090 u116 116),Z1427,Z1427⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6847,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3566,(R (R Z7554 u88 88) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z702,(R Z5004 u76 76),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6374 u40 40) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2930 49),(R Z6996 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3773,(R Z7667 u40 40),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z152,(R Z4120 u76 76),(R Z7778 u40 40),Z152⟩,⟨Z990,Z5257,Z990,Z990⟩,⟨(R u106 Z2115 106),Z6600,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3164 127),(R Z7168 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4628,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1304,Z5662,Z1304,Z1304⟩,⟨(R u48 Z2351 48),Z6778,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,(R Z7504 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z555 79),Z4857,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1473,Z6148,Z1473,Z1473⟩,⟨(R u56 Z2658 56),(R (R Z6876 u44 44) u118 118),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3615,(R Z7575 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z742 79),Z5062,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R Z6406 u94 94),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2986 u42 42),(R Z7032 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3845,(R Z7687 u118 118),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R (R (R Z7713 u40 40) u44 44) u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R Z5110 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),(R Z6476 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3036 63),(R (R Z7093 u88 88) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4245,(R (R (R Z7824 u40 40) u44 44) u116 116),(R u1 Z206 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5442,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u106 Z2178 106),(R (R Z6682 u44 44) u118 118),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7351 u94 94) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z401,Z4751,Z401,Z401⟩,⟨Z1388,Z5978,Z1388,Z1388⟩,⟨(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R Z6813 u44 44),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64)⟩,⟨Z3458,(R (R Z7524 u40 40) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z632 15),(R Z4931 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1525 u22 22),(R Z6282 u116 116),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6949 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3683,(R Z7628 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4005,(R (R Z7731 u94 94) u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨Z917,Z5147,Z917,Z917⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z6522 u94 94) u116 116),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z3094 u44 44) u64 64),(R Z7118 u94 94),(R (R Z3094 u44 44) u64 64),(R (R Z3094 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4377 u90 90),(R (R Z7847 u44 44) u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨(R u56 Z1192 56),(R Z5513 u90 90),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2217,(R Z6720 u94 94),Z2217,Z2217⟩,⟨(R u127 Z3254 127),(R Z7407 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4778,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1405,(R Z6022 u118 118),Z1405,Z1405⟩,⟨(R u113 Z2534 113),(R Z6833 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,(R Z7542 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z682,(R (R Z4971 u76 76) u90 90),Z682,Z682⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6344 u118 118),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u56 Z2866 56),Z6978,(R u56 Z2866 56),(R u56 Z2866 56)⟩,⟨Z3745,(R Z7649 u116 116),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4067 u76 76) u90 90),(R Z7757 u118 118),(R u65 Z126 65)⟩,⟨(R Z966 u81 81),Z5221,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2029,(R Z6562 u118 118),Z2029,Z2029⟩,⟨Z3124,(R Z7147 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4464,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5575 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2316 u47 47),(R Z6741 u40 40),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3321,(R (R Z7490 u88 88) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u106 Z503 106),(R Z4825 u90 90),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6100,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2596 49),(R Z6854 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3579,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z718 u94 94),(R Z5011 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z6382 u44 44) u88 88),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2946 113),(R Z7004 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3813,(R Z7672 u40 40),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4135 u90 90),(R Z7787 u44 44),(R u36 Z160 36)⟩,⟨Z1004,Z5267,Z1004,Z1004⟩,⟨Z2125,(R Z6620 u116 116),Z2125,Z2125⟩,⟨Z3177,(R Z7293 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z353,Z4688,Z353,Z353⟩,⟨(R Z1314 u18 18),Z5730,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6793 u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3397,(R Z7508 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z573,(R Z4904 u76 76),Z573,Z573⟩,⟨(R Z1494 u94 94),(R Z6160 u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u56 (R u36 Z2666 36) 56),Z6880,(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩,⟨Z3619,(R (R Z7583 u44 44) u94 94),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z746 79),Z5071,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1822 36),Z6416,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2990 u42 42),(R Z7036 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3854,(R Z7691 u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3930,(R (R Z7717 u40 40) u94 94),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5116,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1952 102),(R Z6488 u118 118),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z3050 127),Z7097,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4315 u90 90),(R Z7829 u40 40),(R u65 Z226 65)⟩,⟨Z1135,Z5456,Z1135,Z1135⟩,⟨(R u106 Z2182 106),(R Z6692 u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7380 u40 40) u116 116),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R Z405 u88 88),Z4756,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1393,Z5990,Z1393,Z1393⟩,⟨(R u49 Z2511 49),Z6817,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R (R Z7528 u88 88) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4952 u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6292,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6953 u88 88),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3697,(R Z7634 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4028,Z7737,(R u82 (R u65 Z69 65) 82)⟩,⟨Z941,Z5171,Z941,Z941⟩,⟨Z1990,(R Z6530 u94 94),Z1990,Z1990⟩,⟨Z3101,(R (R Z7123 u44 44) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u86 Z276 86),(R Z4400 u90 90),(R Z7851 u118 118),(R u86 Z276 86)⟩,⟨Z1235,(R Z5524 u90 90),Z1235,Z1235⟩,⟨Z2236,Z6727,Z2236,Z2236⟩,⟨(R u127 Z3258 127),(R Z7423 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z460,Z4800,Z460,Z460⟩,⟨Z1409,Z6040,Z1409,Z1409⟩,⟨Z2541,(R (R Z6837 u94 94) u118 118),Z2541,Z2541⟩,⟨Z3543,(R (R Z7546 u40 40) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z689,(R (R Z4978 u76 76) u90 90),Z689,Z689⟩,⟨Z1659,(R Z6354 u88 88),Z1659,Z1659⟩,⟨(R (R u56 (R Z2884 u40 40) 56) u64 64),(R Z6983 u94 94),(R (R u56 (R Z2884 u40 40) 56) u64 64),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨Z3760,Z7656,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4077 u76 76),(R Z7763 u116 116),(R u65 Z130 65)⟩,⟨Z975,(R Z5227 u90 90),Z975,Z975⟩,⟨Z2095,(R Z6576 u40 40),Z2095,Z2095⟩,⟨(R u63 Z3136 63),(R (R Z7155 u40 40) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4496,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1289,(R Z5586 u90 90),Z1289,Z1289⟩,⟨Z2330,(R Z6745 u116 116),Z2330,Z2330⟩,⟨Z3326,(R (R Z7496 u44 44) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z517 15),Z4836,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1452,(R Z6116 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2632 113),(R Z6865 u40 40),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R (R Z7562 u88 88) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R Z722 u94 94),(R Z5046 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u36 Z1772 36),(R (R Z6390 u88 88) u116 116),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2955 113),(R Z7018 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3823,(R Z7678 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z179,Z4148,(R Z7791 u116 116),Z179⟩,⟨Z1037,Z5305,Z1037,Z1037⟩,⟨(R u106 Z2165 106),(R (R Z6642 u40 40) u116 116),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3194,(R Z7310 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z365,Z4732,Z365,Z365⟩,⟨Z1350,Z5745,Z1350,Z1350⟩,⟨(R u102 Z2382 102),(R Z6797 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3417,(R (R Z7512 u88 88) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z587 u44 44),(R Z4909 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1499,Z6168,Z1499,Z1499⟩,⟨(R u49 Z2706 49),(R Z6887 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,Z7588,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z750 79),Z5090,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z6436,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u106 Z2997 106),(R Z7068 u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3861,(R (R Z7695 u94 94) u118 118),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34919 ok34919)
