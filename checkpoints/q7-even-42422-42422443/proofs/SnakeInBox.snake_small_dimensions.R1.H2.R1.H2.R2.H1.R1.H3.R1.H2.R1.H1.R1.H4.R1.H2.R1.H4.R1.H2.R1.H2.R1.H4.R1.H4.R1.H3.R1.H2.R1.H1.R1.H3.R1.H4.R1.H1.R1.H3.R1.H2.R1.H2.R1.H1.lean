import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 114361155321906) (lf 57349)) (node (lf 1368227) (lf 119852807815184) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 74773166325768) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753663541480) (lf 103363220307976) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 127556503011396) (lf 79790579942186610048679940)) (node (lf 10994736881380318601250) (lf 136347495497752) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 50033618231379) (lf 105014769303588) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 7453367388276404027404) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 963877533915988008) (lf 5570207763) (lf 5570207763)) (node (lf 16443220147) (lf 7896026211044618059816) (lf 16443220147) (lf 16443220147)) (node (lf 778327) (lf 882810542942093372) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 1044926379994693668) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 1135039060579942512) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 837769591081353270) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108807456308923179341512744) (lf 6567707497755597504520) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408159) (lf 115459861659686) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3424599) (lf 7674737348549831868472) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1117024657037197328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 9127583752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 9002902895471056437256) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 107214597963792) (lf 127556637229126) (lf 9597722763)) (node (lf 12617859212) (lf 756690504137375772) (lf 12617859212) (lf 12617859212)) (node (lf 1744981) (lf 127550328922148) (lf 1744981) (lf 1744981)) (node (lf 16712114409) (lf 134149814779916) (lf 16712114409) (lf 16712114409))) (node (node (lf 15944596496389) (lf 1135002774548742190) (lf 15944596496389) (lf 15944596496389)) (node (lf 30239992635415) (lf 8855364989270316662824) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 1098986074036666436) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 11945787428) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 783712100156669968) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16980091037) (lf 1080966172667084858) (lf 16980091037) (lf 16980091037)) (node (lf 7315742795) (lf 882780298319003656) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 936849882931986480) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 7305793462074738245692) (lf 13221568645)) (node (lf 26940786663461) (lf 927833887449874456) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315431437) (lf 891817738975625228) (lf 7315431437) (lf 7315431437)) (node (lf 16712114419) (lf 1044909887589253128) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973575) (lf 138546787147792) (lf 134154378182736) (lf 1140973575)) (node (lf 131403384971431) (lf 9150404801462079504412) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1098983323848310826) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 97866467393556) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910023) (lf 1080971125435793466) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 7896026214343152943150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443580645) (lf 1044949469739343952) (lf 16443580645) (lf 16443580645)) (node (lf 3260675) (lf 945863679390810148) (lf 3260675) (lf 3260675))) (node (node (lf 846763051944411276) (lf 981877083783626768) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 680003) (lf 1135024762163740744) (lf 680003) (lf 680003)) (node (lf 7584211047) (lf 747672312182259720) (lf 7584211047) (lf 7584211047)) (node (lf 3506487) (lf 1044942872669356080) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 7748524331441874059332) (lf 11208351879)) (node (lf 31339370061833) (lf 837769590141796376) (lf 31339370061833) (lf 31339370061833)) (node (lf 1071970524325265550) (lf 860285395295158292) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147479) (lf 882782497342357516) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175854089) (lf 138551552344088) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289668611578869858322) (lf 9150666010240467468316) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 891817741525762098) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 909808495837659156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31338296188937) (lf 1080977173353726030) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064487979) (lf 1116988373153153070) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 1099005865245966440) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 884772) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 927841584031383568) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 9298276023513268551766) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855513644349823500462) (lf 97865662087176) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178821) (lf 1098992666072973360) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 134152364916786) (lf 155655)) (node (lf 1315106069458231330) (lf 954876376337989648) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 44535120453641) (lf 860285394489851912) (lf 44535120453641) (lf 44535120453641)) (node (lf 140753663492304) (lf 7674728314962298044424) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 9195012228) (lf 3441023) (lf 9003056050843736145988) (lf 9195012228)) (node (lf 11745452171) (lf 1135020364117164056) (lf 11745452171) (lf 11745452171)) (node (lf 50033618214931) (lf 105015708942372) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077753) (lf 882782500026875916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 1116999921246863400) (lf 10134659219) (lf 10134659219)) (node (lf 16443187349) (lf 837761894499958824) (lf 16443187349) (lf 16443187349)) (node (lf 17181573280) (lf 1044940129527726140) (lf 17181573280) (lf 17181573280)) (node (lf 2105595) (lf 101158828245028) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 95660598820880) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 963870381587365942) (lf 8389107771) (lf 8389107771)) (node (lf 136904835915945) (lf 7305577260705321746440) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 97867943788586) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3440987) (lf 891813888537444408) (lf 1089541)) (node (lf 100616656707719) (lf 783712100156669976) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 74774039224328) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 7748569334452799012872) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 13086818320) (lf 9003056051943247773766) (lf 11476787339)) (node (lf 26941189349391) (lf 9150341751067296202780) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135043605) (lf 882796792805621798) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956185273) (lf 9932406804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981044251920580612) (lf 927848737836482614) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512781245968597014) (lf 9150539916047970631720) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8929278100447367282850) (lf 13289119814) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056889) (lf 936849882931986468) (lf 1056889) (lf 1056889))) (node (node (lf 10478020867438799912972) (lf 927827290380009488) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094107697) (lf 9150539925943575281722) (lf 4094107697) (lf 4094107697)) (node (lf 16040943819) (lf 9127100424) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 891816085010481200) (lf 3457327) (lf 3457327)))) (node (node (node (lf 882786900221427845) (lf 3260781) (lf 7674737350748855124028) (lf 882786900221427845)) (node (lf 31339370061863) (lf 1080956277062172696) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929465358) (lf 945860934504169484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 7674512144379207122956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723147) (lf 107214061027352) (lf 127557442535506) (lf 5301723147)) (node (lf 1071961176664227982) (lf 9150422815860589019164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 107764957872176) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 7453367392674450538516) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 116561319460936) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 9297978763947629002798) (lf 8120639543) (lf 8120639543)) (node (lf 1892455) (lf 1044950569250971730) (lf 1892455) (lf 1892455)) (node (lf 3457287) (lf 1098986069003108388) (lf 3457287) (lf 3457287))) (node (node (lf 270351) (lf 819750793317302288) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 1135043453861691464) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 846751500763267080) (lf 7449927727) (lf 7449927727)) (node (lf 3440955) (lf 936857579513495600) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 9002902928456405270596) (lf 13356032135)) (node (lf 101716168335497) (lf 1080963973643681816) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 891817739512496148) (lf 5436465169) (lf 5436465169)) (node (lf 7986667575) (lf 1044912086343614476) (lf 7986667575) (lf 7986667575))) (node (node (lf 26940249612297) (lf 927848736091652124) (lf 26940249612297) (lf 26940249612297)) (node (lf 12282388627) (lf 6862972514117985091624) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844703002650) (lf 12819251250) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025498824900668) (lf 936830093601931284) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10330428896601853558792) (lf 981901280086278228) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104750433446281258) (lf 9298086850338686091310) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16577781927) (lf 630578717843881992) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 134148204101668) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 1116992771199516688) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 12818571312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129722695761) (lf 7231952413996934955016) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342661) (lf 15570108464) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 7305793459875714990136) (lf 1138821)) (node (lf 1368103) (lf 1135020364117164048) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 882810539452432392) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679219) (lf 882780301003620360) (lf 7852679219) (lf 7852679219))) (node (node (lf 11275411588) (lf 113262784528419) (lf 7748569368537659473990) (lf 11275411588)) (node (lf 15771984011) (lf 1117010363385823256) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020455122562727954) (lf 108864469516324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872496543863466164280) (lf 7674755338759085572108) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013723795) (lf 107214061240366) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520901268) (lf 9297996775047603634216) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 106994141370981130044981282) (lf 936856481008582724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 114354578391076) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 113254932348944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548475) (lf 8855392018564662329398) (lf 1548475) (lf 1548475)) (node (lf 136905372803241) (lf 81372987424776) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260709) (lf 114360618450986) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 909828287046959160) (lf 4630585349)) (node (lf 127005338427527) (lf 981870486713761816) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315529803) (lf 105012755988492) (lf 7315529803) (lf 7315529803)) (node (lf 68727597867123) (lf 9002947931467330224136) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1155085) (lf 117658683621392) (lf 127556905664586) (lf 1155085)) (node (lf 25841409253391) (lf 783712101901647900) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443416787) (lf 105014769352746) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 93468420816916) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670547) (lf 1080971125167358006) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 8855419032465845207080) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258181) (lf 1098987173548294214) (lf 7047258181) (lf 7047258181)) (node (lf 2105597) (lf 1098979471933243428) (lf 2105597) (lf 2105597))) (node (node (lf 88521223348365) (lf 1134992876326060048) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253529727024) (lf 9298276008120105762874) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 15772246187) (lf 747672308155727880) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 12616958000) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 111063291478076) (lf 4764803079)) (node (lf 57728185999399) (lf 837765192095219736) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300559) (lf 1044940126306500620) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461525) (lf 882782497342259212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222795) (lf 113262784528408) (lf 134155988795496) (lf 11745222795)) (node (lf 7583703087) (lf 1134992876326420508) (lf 7583703087) (lf 7583703087)) (node (lf 16577650887) (lf 115461539381296) (lf 16577650887) (lf 16577650887)) (node (lf 9298289549712696230074) (lf 8560172037099036901396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 131948912115779) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 8855274920576303972398) (lf 8120639513) (lf 8120639513)) (node (lf 7047274535) (lf 15570821224) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 13556596772) (lf 3326217) (lf 3326217))) (node (node (lf 10551960966120767406094) (lf 954858784151683088) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 97926681115941660810297348) (lf 9150666037728258162766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194343) (lf 936823494652854280) (lf 16175194343) (lf 16175194343)) (node (lf 3350935) (lf 1098987168514752560) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3187075) (lf 909834884116725828) (lf 40133315338247)) (node (lf 101166412513416) (lf 981886979388424216) (lf 101166412513416) (lf 101166412513416)) (node (lf 7583965257) (lf 945860935041040404) (lf 7583965257) (lf 7583965257)) (node (lf 16712130775) (lf 9002812825677532119052) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907429028706310520840) (lf 1116999920441557020) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16308920467) (lf 7895990182247599030312) (lf 16308920467) (lf 16308920467)) (node (lf 138003407855771) (lf 1098983324385181746) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 9932996628) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1946378259) (lf 981902379597906006) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648923) (lf 9298113871936450363438) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642343) (lf 7453115184498247565320) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277083) (lf 1044926379994775590) (lf 3277083) (lf 3277083))) (node (node (lf 2214797329) (lf 954865381221548048) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 1564767) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 111225898279995991999184976) (lf 7748461248061741924360) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3260743) (lf 1099005860212703280) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 107764488110136) (lf 1138823)) (node (lf 56628003266567) (lf 981902372551442448) (lf 56628003266567) (lf 56628003266567)) (node (lf 1663051) (lf 909832137216704520) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 7748524298456525225992) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885804043) (lf 107212852920336) (lf 9002947965552190685254) (lf 2885804043)) (node (lf 12617859212) (lf 1135043453861691416) (lf 12617859212) (lf 12617859212)) (node (lf 8043744303020015894674) (lf 115461539381284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130793) (lf 936825695555420172) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161436819) (lf 981891932828155950) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 1080956277062434856) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 1044942878508122180) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 134148203610148) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 131948911722512) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091067) (lf 9298239977124063477814) (lf 16980091067) (lf 16980091067)) (node (lf 1117024664621465768) (lf 747672307484622856) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3211559) (lf 11945787440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 115461069619256) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 783718697226534936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315480589) (lf 860285394758287372) (lf 7315480589) (lf 7315480589)) (node (lf 66528306045013) (lf 9002956938666584981512) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537246853) (lf 136350381572112) (lf 8560235120479169036368) (lf 10537246853)) (node (lf 11142328842871013457958) (lf 9150368772665060474908) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14295802005) (lf 891817740988891178) (lf 14295802005) (lf 14295802005)) (node (lf 8389615675) (lf 9932505108) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408773) (lf 927848738104918074) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 9298275998224501112872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693605) (lf 1044946177043005514) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 1044938474622779428) (lf 3162371) (lf 3162371))) (node (node (lf 6936696433977169445004) (lf 92363808899088) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1135020364117164104) (lf 1597507) (lf 1597507)) (node (lf 8389533805) (lf 7453232278088559411208) (lf 8389533805) (lf 8389533805)) (node (lf 3309875) (lf 909834881834975280) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 12617351228) (lf 9597689991)) (node (lf 57727649128485) (lf 981880382318559256) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071971074416656582) (lf 105013292859412) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298276040563618513108) (lf 76973061996556) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892968591) (lf 119859854393368) (lf 13892968591) (lf 13892968591)) (node (lf 62125695639569) (lf 8043744272225569259548) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711868629) (lf 7248535600) (lf 16711868629) (lf 16711868629)) (node (lf 70926889558125) (lf 8560181044298291658772) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759301653) (lf 138551552344136) (lf 31337759301653) (lf 31337759301653)) (node (lf 136901614297257) (lf 954858784151896110) (lf 136901614297257) (lf 136901614297257)) (node (lf 6912794663) (lf 16376127604) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 114356457701412) (lf 3490065) (lf 3490065))) (node (node (lf 1564833) (lf 1116988373152940048) (lf 1564833) (lf 1564833)) (node (lf 125357547602052) (lf 9150666041026793046100) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943791) (lf 74774038839304) (lf 16040943791) (lf 16040943791)) (node (lf 3473729) (lf 945870276460675120) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 936856481880997956) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 113254932742168) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12396716465226540187664) (lf 1044916484390510612) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781975) (lf 101164465455116) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 878304193193394216) (lf 1204243) (lf 1204243)) (node (lf 12685090995) (lf 9297942731852075089960) (lf 12685090995) (lf 12685090995)) (node (lf 137453652033690) (lf 12819300408) (lf 137453652033690) (lf 137453652033690)) (node (lf 140754468896956) (lf 828753594659684388) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 3959644179) (lf 1080983770423492698) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 9150566940944269787182) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642281) (lf 9002641686692668473352) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 7674755353052736733222) (lf 3473693) (lf 3473693))) (node (node (lf 303139) (lf 1135009369000722448) (lf 303139) (lf 303139)) (node (lf 963883583311200390) (lf 630578720997998600) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 111225898279994892218925104) (lf 9002839845076273135624) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3424585) (lf 882803390747803698) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 115460666966066) (lf 90117)) (node (lf 1400995) (lf 131948912115728) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 747672311309844488) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507124957392) (lf 8560136001704948105224) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 13154222148) (lf 79791760605864921497911300)) (node (lf 10994736874783047434250) (lf 138546787188760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63227757764691) (lf 12818186276) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528440393833) (lf 7674728317161321299980) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422773267) (lf 981891932425502760) (lf 3422773267) (lf 3422773267)) (node (lf 16443138197) (lf 8855256902879259574312) (lf 16443138197) (lf 16443138197)) (node (lf 778319) (lf 891817742196850748) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 91266713174052) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 1135043458626453624) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 7822257256844736544822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108807751456828358694338600) (lf 6789068426640514777096) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440927) (lf 11140956198) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3490135) (lf 7748524324844804292664) (lf 1597579)) (node (lf 100617059377319) (lf 1135039055815114768) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 1044940126038065160) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 7674755336560062316552) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403029131) (lf 107214866432016) (lf 13288439878) (lf 10403029131)) (node (lf 1540236) (lf 7600815248872875294748) (lf 1540236) (lf 1540236)) (node (lf 64327135158341) (lf 12818677796) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238713) (lf 81367081975828) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46731190542357) (lf 1135014320159031342) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633258023) (lf 9150512894450206359592) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 909835989198389318) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 846777889042399268) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478020867438799962132) (lf 819740897712504848) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564859) (lf 1116994970222919738) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 891787497707962376) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 12348489776) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 7674728343549600366652) (lf 10000375941)) (node (lf 31338833174565) (lf 954855485616750616) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495239061718728716) (lf 891789698409218060) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 139104664576213) (lf 9003056017858387312648) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3154255887) (lf 138551552344080) (lf 1044949470007853136) (lf 3154255887)) (node (lf 855780147877691534) (lf 837755297430192156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 105015306240048) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599003) (lf 101165002326036) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 1116999922454822970) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 8043600166933097791534) (lf 1515577) (lf 1515577)) (node (lf 15638241477) (lf 14094426194) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 13153894436) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413179532) (lf 1080956277062172688) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1614019) (lf 1080983764853276744) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 93467615510536) (lf 7584211023) (lf 7584211023)) (node (lf 3522871) (lf 107759387836464) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3342711) (lf 108864805060676) (lf 13355835527)) (node (lf 57728186064937) (lf 100060390408216) (lf 57728186064937) (lf 57728186064937)) (node (lf 1712209) (lf 860288693830090772) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 909804095509233676) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175837705) (lf 878294296783290396) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920813158002606098) (lf 9298239962830412316700) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 50033349713947) (lf 909832140035276850) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619388) (lf 9002920916466635718676) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 84626873552489231146975240) (lf 1117005970372755534) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 1135002771931070510) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911047) (lf 134153237332076) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 16375513124) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 954863182198259728) (lf 1564823) (lf 1564823)) (node (lf 56630687899719) (lf 9298276037806919712880) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974385) (lf 801715507710803976) (lf 1974385) (lf 1974385)) (node (lf 3195205) (lf 14093533232) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 7231970454783723536440) (lf 155659)) (node (lf 10773348921001831055364) (lf 963883575726948368) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259986953) (lf 801715506838388744) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 7748515291257270468616) (lf 1990771) (lf 1990771))) (node (node (lf 92368171745412) (lf 3473791) (lf 1098986069003436100) (lf 92368171745412)) (node (lf 15772016811) (lf 1080980466318344216) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222141603906) (lf 105015977410596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515496) (lf 108861046964236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10403094675) (lf 1135014319756378152) (lf 10403094675) (lf 10403094675)) (node (lf 16443220117) (lf 7822257249148155150376) (lf 16443220117) (lf 16443220117)) (node (lf 942181) (lf 891820491177246788) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 103358119936036) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 100059182202896) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 1080963973643829302) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803301) (lf 7453151213295266594824) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 107763548586026) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3473755) (lf 9002902921859335503928) (lf 872488965)) (node (lf 127005875314855) (lf 819740897712504856) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 1098983321566609416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 114358336749576) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 113260637044752) (lf 114362765934666) (lf 11476885643)) (node (lf 61026184060971) (lf 9297915703657241051164) (lf 61026184060971) (lf 61026184060971)) (node (lf 1531287650685304852) (lf 12819152934) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17249018041) (lf 1044916484390027284) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182981046450943836164) (lf 954870335600754742) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 9298113868637915480104) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876069) (lf 13288333382) (lf 1876069) (lf 1876069)) (node (lf 1056881) (lf 12348489764) (lf 1056881) (lf 1056881))) (node (node (lf 86322065875085) (lf 954848888546885648) (lf 86322065875085) (lf 86322065875085)) (node (lf 8657543217) (lf 9298113878533520130106) (lf 8657543217) (lf 8657543217)) (node (lf 16040943787) (lf 1044909887320260616) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 909830483788398640) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3211631) (lf 7748524327043827548220) (lf 1105927)) (node (lf 26940786663433) (lf 1116985074618007576) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 945832893937762316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980582645) (lf 81373255860236) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154239495) (lf 107214597963800) (lf 14093746258) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 927827290380369948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 107758515421232) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 7674728321559367811092) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 117660831105096) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 837765193034842158) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449944167) (lf 115461539594322) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 936857579513495588) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 837765192095219728) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 8855392031758801862734) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 882780298319101960) (lf 7449731119) (lf 7449731119)) (node (lf 3506491) (lf 13288128560) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 7674755369545411149892) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 1116992771199516696) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434569) (lf 909832138022010900) (lf 62127843434569) (lf 62127843434569)) (node (lf 113038991888536552793096246) (lf 76973062094860) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 44533509398537) (lf 954870333855924252) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 783718698971414568) (lf 16308953267) (lf 16308953267)) (node (lf 12765696389844702937114) (lf 11946156082) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 139105067245757) (lf 9002947938064399990804) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428900450345598984) (lf 1080980471888609364) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11585104750433446281242) (lf 7896161322331974303790) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15503777959) (lf 6789032397843495747592) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 828753594659766310) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 1135007169977434128) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 105015306608690) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722695729) (lf 7305739390291907379208) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162439) (lf 884784) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 7453367412465659838520) (lf 1204357)) (node (lf 30239724216359) (lf 1080980466318344208) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 882780300131205128) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986896979) (lf 9002893888271801679880) (lf 7986896979) (lf 7986896979))) (node (node (lf 1138699) (lf 10938941456) (lf 114362497499206) (lf 1138699)) (node (lf 102816082649227) (lf 1117012562409111576) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 111063492804644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259417144) (lf 111060070252556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 927848737299611694) (lf 14161207443) (lf 14161207443)) (node (lf 134152768077972) (lf 927833887450136616) (lf 134152768077972) (lf 134152768077972)) (node (lf 1892581) (lf 945863686705791044) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 393252) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 116553869885456) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 9150539923744552026166) (lf 12685107357) (lf 12685107357)) (node (lf 1117024664621465828) (lf 8559955857719852957704) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 11409391658) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 114361557975096) (lf 1409392645)) (node (lf 127005875298439) (lf 1080949679992307736) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436432397) (lf 76972189581324) (lf 5436432397) (lf 5436432397)) (node (lf 66528306159701) (lf 115457848393736) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1946263563) (lf 117660831105040) (lf 13556875338) (lf 1946263563)) (node (lf 61026049810471) (lf 7822203199355556839452) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916693) (lf 860285396771553322) (lf 14295916693) (lf 14295916693)) (node (lf 8389615731) (lf 882786895388868628) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295408787) (lf 1116999922186387510) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 9150566937645734903848) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 945866985240674378) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 882808885621522468) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914654638229) (lf 783718697226534928) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441222253529727008) (lf 981897974504865864) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1126030764498567338) (lf 6789149491433807593480) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195187) (lf 1044938474622779440) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 8560226102284798001212) (lf 4764852231)) (node (lf 57727112241161) (lf 95662343831576) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967751) (lf 1044912086343999500) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549861) (lf 891789696731217932) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 116561319460888) (lf 16375513196) (lf 13892706443)) (node (lf 62125695688721) (lf 9150512887853136592924) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430036119) (lf 1564720) (lf 14430036119) (lf 14430036119)) (node (lf 2072701) (lf 882786898073387028) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 131954482479176) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 9150422825756193669166) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449927719) (lf 15570108511) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 111057922768932) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 963865983540641808) (lf 1319067) (lf 1319067)) (node (lf 125908377182341) (lf 9298276019115222040654) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175194319) (lf 945830694041813000) (lf 16175194319) (lf 16175194319)) (node (lf 3375425) (lf 936859778536783920) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852209159) (lf 3219847) (lf 9002920942854914785348) (lf 40133852209159)) (node (lf 127555698237606) (lf 1080966172666970136) (lf 127555698237606) (lf 127555698237606)) (node (lf 5436416017) (lf 12819005460) (lf 5436416017) (lf 5436416017)) (node (lf 16712130743) (lf 7231952416195958210572) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849072140) (lf 1135014318951071772) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102816619585683) (lf 8043564134837543878696) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407790235) (lf 860290895269298232) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975676) (lf 134150351650836) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1946378251) (lf 1080981571400237142) (lf 1946378251) (lf 1946378251)) (node (lf 103916399583387) (lf 8855401021365870575662) (lf 103916399583387) (lf 103916399583387)) (node (lf 66527500755017) (lf 76974940848136) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375389) (lf 8560118003799113007142) (lf 3375389) (lf 3375389))) (node (node (lf 270361) (lf 963872580610506768) (lf 270361) (lf 270361)) (node (lf 118211393151111) (lf 127556167467103) (lf 118211393151111) (lf 118211393151111)) (node (lf 111225344864161882050265136) (lf 101164197019656) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3293511) (lf 134148204101680) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 8560172056890246201400) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1080981565829988368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107553867) (lf 945860934235734024) (lf 6107553867) (lf 6107553867)) (node (lf 16577896691) (lf 108860778528776) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033287691) (lf 107213658325008) (lf 115462009143366) (lf 5033287691)) (node (lf 1540266) (lf 6420223628153316507676) (lf 1540266) (lf 1540266)) (node (lf 8929188018558074372242) (lf 1564708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775456441) (lf 115458116829196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 1080971124630487086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1116985074618269736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925351) (lf 1044942872669577284) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 891810587452260388) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477269) (lf 136347495104528) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548445) (lf 9298276005921082507318) (lf 1548445) (lf 1548445)) (node (lf 1117024664621449384) (lf 74770012209160) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3309863) (lf 846777889042399280) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 127555697705016) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 819747494782369816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315529797) (lf 860288693293219852) (lf 7315529797) (lf 7315529797)) (node (lf 13724918087124272316500) (lf 127552476479496) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85771370446980) (lf 136352529055760) (lf 9002956978249003581520) (lf 85771370446980)) (node (lf 11142328842871013457934) (lf 9297942725255005323292) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16443416725) (lf 909832139498405930) (lf 16443416725) (lf 16443416725)) (node (lf 8255266875) (lf 81371108605972) (lf 8255266875) (lf 8255266875))) (node (node (lf 954848892909928580) (lf 954870335869190202) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 6863008546213539004462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 111063493083210) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 891820483057057828) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 927833887449874448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565315) (lf 1080980466318344264) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 7674593206973476683784) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326259) (lf 936856480001851440) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 134153036005436) (lf 10134560903)) (node (lf 31338833158153) (lf 1080959575597105176) (lf 31338833158153) (lf 31338833158153)) (node (lf 936862535504150670) (lf 747678908379611156) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 1098955282677268492) (lf 2023543) (lf 2023543))) (node (node (lf 927837190347636870) (lf 131954482479128) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583703057) (lf 8855401011470265925660) (lf 7583703057) (lf 7583703057)) (node (lf 2040023) (lf 134153237332016) (lf 2040023) (lf 2040023)) (node (lf 70926889492541) (lf 891794097328144404) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 31337759301641) (lf 954876383787122766) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622825) (lf 963865983540854830) (lf 16711622825) (lf 16711622825)) (node (lf 16040927463) (lf 16375513183) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 14093533220) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 1135002771930857488) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 9298239993616737894484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911055) (lf 1098953083654111240) (lf 16040911055) (lf 16040911055)) (node (lf 3506497) (lf 13959299120) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 9002947964452679057476) (lf 40133852274697)) (node (lf 127555698237576) (lf 116553870278680) (lf 127555698237576) (lf 127555698237576)) (node (lf 16174948559) (lf 105013293449236) (lf 16174948559) (lf 16174948559)) (node (lf 16577781943) (lf 828739304498331660) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 107213658587176) (lf 1543675923) (lf 1543675923)) (node (lf 12416606357) (lf 819747495990444072) (lf 12416606357) (lf 12416606357)) (node (lf 137453651968154) (lf 1044940129259290680) (lf 137453651968154) (lf 137453651968154)) (node (lf 1056891) (lf 846767993437601828) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 1117012567442522202) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 9150666020136072118318) (lf 138001260044443) (lf 138001260044443)) (node (lf 62129453998121) (lf 666607514057605128) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490077) (lf 111061815083046) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 113254932742160) (lf 319523) (lf 319523)) (node (lf 1035941177349128326) (lf 860268901815189512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192074449) (lf 7231970428395444469768) (lf 132507192074449) (lf 132507192074449)) (node (lf 3244363) (lf 108863597101106) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 127555295051826) (lf 155653)) (node (lf 1466531) (lf 136347495497744) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 860280996443275272) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753663541456) (lf 7305793433487435923464) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 134153572876356) (lf 79791760605869319544422404)) (node (lf 10994736881380117200906) (lf 1080977167783411736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033483997203) (lf 105015306240036) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528440393785) (lf 107761535320076) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570256915) (lf 1080971124227833896) (lf 5570256915) (lf 5570256915)) (node (lf 12685090965) (lf 9150404808059149271080) (lf 12685090965) (lf 12685090965)) (node (lf 2105553) (lf 945860937725395004) (lf 2105553) (lf 2105553)) (node (lf 974959) (lf 11408850980) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 85763786211344) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 8855274924974350483510) (lf 1548349) (lf 1548349)) (node (lf 136905372803303) (lf 6936642379230459625480) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 134151559610406) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3359067) (lf 108863999754296) (lf 1597587)) (node (lf 96218610196615) (lf 1135043453861691408) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 1044909887320743944) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880243) (lf 111059801817096) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 10939334672) (lf 134153707094086) (lf 11476770955)) (node (lf 1433647) (lf 7895963154052764991516) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 7248535588) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114361) (lf 882786895388770324) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182728842672787832836) (lf 878304194132918326) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258007) (lf 7896161319033439420456) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925315) (lf 945864786217418822) (lf 1925315) (lf 1925315)) (node (lf 1056893) (lf 882806686598234148) (lf 1056893) (lf 1056893))) (node (node (lf 10478020867438799962124) (lf 837755296490422288) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564855) (lf 1135009369000837178) (lf 1564855) (lf 1564855)) (node (lf 8255266859) (lf 909801896485879816) (lf 8255266859) (lf 8255266859)) (node (lf 3359023) (lf 1044936275599491120) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 107764756545596) (lf 13221601413)) (node (lf 22542605918217) (lf 963862685005709336) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254455284170764) (lf 909832137485139980) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16980549875) (lf 666609713080860684) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301739535) (lf 107212852920344) (lf 9003056057440805912656) (lf 5301739535)) (node (lf 1071961176664260774) (lf 7822257242551085383708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 105015708942384) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980598971) (lf 103364025614356) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 1135014320964337722) (lf 5838675991) (lf 5838675991)) (node (lf 3825655849) (lf 8855256906177794457646) (lf 3825655849) (lf 3825655849)) (node (lf 16443547845) (lf 14093639762) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 1044942872669356068) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 1116985074618007568) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 1117024657037197384) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 765686710691774472) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 1098986069003108400) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 8560181070686570725444) (lf 11208417415)) (node (lf 57727649128457) (lf 954863182198259736) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465225) (lf 860290892853379092) (lf 5436465225) (lf 5436465225)) (node (lf 7986896983) (lf 936825693676109836) (lf 7986896983) (lf 7986896983))) (node (node (lf 44531361882121) (lf 878301993364799516) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 9298275991627431346204) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072694811) (lf 936846585403932722) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227553852) (lf 7748569341049868779540) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10330320810210796666888) (lf 1135020368882270286) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 67623924949035) (lf 7822347324439237607470) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911015) (lf 5460866824533992112136) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 127550597431332) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 963870381587218448) (lf 1564815) (lf 1564815)) (node (lf 47833655336967) (lf 105012756471820) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129856946281) (lf 9002812823478508863496) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260741) (lf 115455969345584) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 7305757431078695960632) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 1080977167783411728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874309) (lf 860288693024784392) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986913395) (lf 107761266884616) (lf 7986913395) (lf 7986913395))) (node (node (lf 92368171745412) (lf 3506559) (lf 7674755370644922777670) (lf 92368171745412)) (node (lf 12550758539) (lf 1117009263874179096) (lf 12550758539) (lf 12550758539)) (node (lf 102157552558725185994768402) (lf 107764957872164) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 113643749955258445950943288) (lf 8560181039900245147660) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 878301994572759086) (lf 12013707411) (lf 12013707411)) (node (lf 103366442500244) (lf 8855274917277769089064) (lf 103366442500244) (lf 103366442500244)) (node (lf 942183) (lf 909834883244310596) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 107756703318052) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 102258473893904) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 1116992771199664182) (lf 8389107741) (lf 8389107741)) (node (lf 132506789388457) (lf 7674512142180183867400) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195173) (lf 9002893906963499352106) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7674755362948341383224) (lf 1409359877)) (node (lf 100617059360903) (lf 837755296490422296) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 860268902083624972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 8560226073697495678984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 113262784528400) (lf 936859780415881290) (lf 13624369291)) (node (lf 26941189316623) (lf 6715398554930970476572) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531287650685190164) (lf 11140849702) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712016057) (lf 81371108507668) (lf 16712016057) (lf 16712016057))) (node (node (lf 10182981046451145187332) (lf 963877534855512118) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 101717107957911) (lf 8855401018067335692328) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315726437) (lf 108864469827654) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 1044936275599491108) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186389) (lf 1080949679992307728) (lf 103914386186389) (lf 103914386186389)) (node (lf 8657510449) (lf 9150566947541339553850) (lf 8657510449) (lf 8657510449)) (node (lf 16846250187) (lf 74774038741000) (lf 16846250187) (lf 16846250187)) (node (lf 3178801) (lf 936852081955274800) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 108864268189756) (lf 1006706695)) (node (lf 57727649128487) (lf 1134999473395925016) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858300615) (lf 12818939916) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712114405) (lf 76969035464716) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301723143) (lf 107214866432024) (lf 134154512400466) (lf 5301723143)) (node (lf 3288719401) (lf 1080949679992668188) (lf 3288719401) (lf 3288719401)) (node (lf 16577650899) (lf 108864469516336) (lf 16577650899) (lf 16577650899)) (node (lf 16846250171) (lf 7748515297854340235284) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 119859854393416) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 7822257252446690033710) (lf 3825541145) (lf 3825541145)) (node (lf 7986815079) (lf 115455969452114) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 13288128548) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 95662343831568) (lf 221199) (lf 221199)) (node (lf 5704851525) (lf 8043744299713359953998) (lf 5704851525) (lf 5704851525)) (node (lf 110620845065368920025317422) (lf 891787497708060680) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3522875) (lf 1044943972181000240) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3506553) (lf 111063828348996) (lf 1122313)) (node (lf 128104447402121) (lf 1135007169977434136) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523123217) (lf 936853735786283028) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130803) (lf 6789203536828359393292) (lf 16712130803) (lf 16712130803))) (node (node (lf 82208726765350394861289480) (lf 963877533110681628) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12550824083) (lf 7600842277067709333544) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855819) (lf 1044940128856637490) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 115458653700116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330428900450345582600) (lf 1117009268907638868) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11585104750433446215706) (lf 8855392014166615818286) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 9076870068535266164902) (lf 7231754255613330292744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 882796790993518630) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 102259413696528) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 107764958093380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722499121) (lf 7453313342881852227592) (lf 62129722499121) (lf 62129722499121)) (node (lf 3211591) (lf 16375513136) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 7674728341350577111096) (lf 1335429)) (node (lf 30239724199943) (lf 1117009263874179088) (lf 30239724199943) (lf 30239724199943)) (node (lf 12101532530700077023300) (lf 891817738707189768) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986896947) (lf 7453376393276635529224) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885787659) (lf 13086425104) (lf 8560226107782356140102) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 1117024657037197336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 111057050353700) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710125199416) (lf 909804097791148044) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013756563) (lf 954870335063883822) (lf 12013756563) (lf 12013756563)) (node (lf 134153036513428) (lf 954855485617012776) (lf 134153036513428) (lf 134153036513428)) (node (lf 1925349) (lf 13154902084) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 127550328537124) (lf 2056383) (lf 2056383))) (node (node (lf 15944730714125) (lf 117653515730960) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 9298113876334496874550) (lf 16980091067) (lf 16980091067)) (node (lf 1080992019110461608) (lf 666607518889443336) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326245) (lf 134151828045866) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 8560226100085774745656) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 1116978477548142616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315480645) (lf 860280996711710732) (lf 7315480645) (lf 7315480645)) (node (lf 68727597867109) (lf 8560235080896750436360) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946296333) (lf 119859854393360) (lf 134153975529546) (lf 1946296333)) (node (lf 61026049777679) (lf 7895990175650529263644) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319253) (lf 882810541734133802) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615723) (lf 936830091722620948) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312389) (lf 1135014320695902262) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 9150666016837537234984) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 13557555274) (lf 7852630117) (lf 7852630117)) (node (lf 2105593) (lf 891816085010481188) (lf 2105593) (lf 2105593))) (node (node (lf 103914654638221) (lf 819747494782369808) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441222253529661472) (lf 1080977167783411784) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7584194667) (lf 7231871349203642138632) (lf 7584194667) (lf 7584194667)) (node (lf 3227955) (lf 103361341259824) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 115461338054716) (lf 4765048839)) (node (lf 31339370061861) (lf 954858784151683096) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912858267791) (lf 105012756578316) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549845) (lf 909804095509135372) (lf 16980549845) (lf 16980549845))) (node (node (lf 11745222791) (lf 117658683621400) (lf 1099005860212736104) (lf 11745222791)) (node (lf 3288670225) (lf 8855392004271011168284) (lf 3288670225) (lf 3288670225)) (node (lf 1108003719927611542) (lf 127556167467056) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727732084845) (lf 7674737328758622568468) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 963870385950048390) (lf 136352529055816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639145) (lf 9297996778346138517550) (lf 12416639145) (lf 12416639145)) (node (lf 7986798663) (lf 1564780) (lf 7986798663) (lf 7986798663)) (node (lf 3440913) (lf 13959299108) (lf 3440913) (lf 3440913))) (node (node (lf 1319063) (lf 981880382318559248) (lf 1319063) (lf 1319063)) (node (lf 125358554259650) (lf 8855401042256591503444) (lf 125358554259650) (lf 125358554259650)) (node (lf 16175194287) (lf 9127198728) (lf 16175194287) (lf 16175194287)) (node (lf 3408193) (lf 13556596784) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 114362363281476) (lf 13745036271621)) (node (lf 127554691580040) (lf 1116994970222805016) (lf 127554691580040) (lf 127554691580040)) (node (lf 7583965201) (lf 9932890132) (lf 7583965201) (lf 7583965201)) (node (lf 16577880279) (lf 7305739392490930634764) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072136) (lf 878297596123529256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 133603213598867) (lf 8855220874082240544808) (lf 133603213598867) (lf 133603213598867)) (node (lf 137453652033738) (lf 882810542673657912) (lf 137453652033738) (lf 137453652033738)) (node (lf 140754468946108) (lf 1098959680724369428) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 3959660571) (lf 1117010368419266646) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 9150548926545760272430) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642341) (lf 8559919828922833928200) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 107763280150566) (lf 3391773) (lf 3391773))) (node (node (lf 270353) (lf 1080966172666970128) (lf 270353) (lf 270353)) (node (lf 127007486173319) (lf 134153237332063) (lf 127007486173319) (lf 127007486173319)) (node (lf 111225898279995991998988336) (lf 8560117987306438590472) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342663) (lf 7748515314347014651954) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 882806689282687032) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 1135024762163740688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7181393995) (lf 945830694914506760) (lf 7181393995) (lf 7181393995)) (node (lf 16846332147) (lf 8560181037701221892104) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885902347) (lf 95668450738192) (lf 8560235114981610897478) (lf 2885902347)) (node (lf 1392780) (lf 6715371533333206204444) (lf 1392780) (lf 1392780)) (node (lf 8929206032956583854226) (lf 778276) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130745) (lf 127552744914956) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220629) (lf 1116988376039227438) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 1134999473396187176) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990887) (lf 107764958199876) (lf 1990887) (lf 1990887)) (node (lf 1153058960071049406) (lf 909824986230177828) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 33537050976269) (lf 138546786795536) (lf 33537050976269) (lf 33537050976269)) (node (lf 2072765) (lf 954865381221662778) (lf 2072765) (lf 2072765)) (node (lf 1925227) (lf 828737101985251336) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 882806686598234160) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 12348915768) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 837761893560287256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436383245) (lf 860290892316508172) (lf 5436383245) (lf 5436383245)) (node (lf 13724936101522781798484) (lf 9127690248) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1171471) (lf 138546786885648) (lf 127557308317776) (lf 1171471)) (node (lf 11142328842871013425166) (lf 819740898920677404) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134704470204565) (lf 945860936517435434) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255135803) (lf 1098959680723877908) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 963877535123947578) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 819750794525327406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 945870277333106768) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 909834881834975268) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228692) (lf 954855485616750608) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 581699) (lf 1135023662652096584) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 91268592222216) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 945863679390810160) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 7453376426261984362564) (lf 11208302727)) (node (lf 57728185999397) (lf 1116988373152940056) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071971074416656526) (lf 860280997248581652) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121147507) (lf 91268860657676) (lf 8121147507) (lf 8121147507))) (node (node (lf 9346855575561) (lf 136350381572120) (lf 9346855575561) (lf 9346855575561)) (node (lf 11216124826914795094032) (lf 9298122869240100470812) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 2040021) (lf 860290894866645042) (lf 2040021) (lf 2040021)) (node (lf 68727329366077) (lf 9002902902068126203924) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143619751945) (lf 963883583041880142) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475176) (lf 981880382318772270) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577798375) (lf 127556167499880) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 1098993765584617508) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 837769590141796368) (lf 1269903) (lf 1269903)) (node (lf 1026937276495052932) (lf 8855419057754612645974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 7231925392399170682888) (lf 16040911023) (lf 16040911023)) (node (lf 3522881) (lf 1044949469739221040) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 115461874925636) (lf 40134926016521)) (node (lf 1400875) (lf 119852807815192) (lf 1400875) (lf 1400875)) (node (lf 16107839694) (lf 81371108990996) (lf 16107839694) (lf 16107839694)) (node (lf 16577650871) (lf 9002839847275296391180) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 927848736896958504) (lf 1812111379) (lf 1812111379)) (node (lf 16443187379) (lf 7600878305864728363048) (lf 16443187379) (lf 16443187379)) (node (lf 1126020317460381850) (lf 1044936275599810616) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056887) (lf 882796790993436708) (lf 1056887) (lf 1056887))) (node (node (lf 85232590957988797898440714) (lf 1135026965952036954) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 7010609527555859234970) (lf 9298239972726016966702) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66527500509225) (lf 6272559592575707807752) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522845) (lf 114360350015526) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 116553870278672) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 666607518017028104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141303419314385) (lf 7305757404690416893960) (lf 141303419314385) (lf 141303419314385)) (node (lf 3375437) (lf 891810590002561074) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 11946262578) (lf 90119)) (node (lf 1315073083908046852) (lf 138546787188752) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729796874311) (lf 105012487651336) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153054011731804368) (lf 7453367386077380771848) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 92368171745412) (lf 3408255) (lf 1044942872938086468) (lf 92368171745412)) (node (lf 12550791339) (lf 1117005965339246616) (lf 12550791339) (lf 12550791339)) (node (lf 63228026216531) (lf 97862910623780) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621122617) (lf 8560172032700990390284) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5570453523) (lf 1116985077504344104) (lf 5570453523) (lf 5570453523)) (node (lf 16443220153) (lf 9297978760649094119464) (lf 16443220153) (lf 16443220153)) (node (lf 1712289) (lf 12819333180) (lf 1712289) (lf 1712289)) (node (lf 14093889000144529899614) (lf 97859890708516) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12550627475) (lf 92361661284368) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 9150422830154240180278) (lf 4094124061) (lf 4094124061)) (node (lf 132506789404841) (lf 7231790284410349322248) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 882798990016774186) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 8560181064089500958776) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 756690501989793816) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 105012488142856) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 909801898767892488) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 4832387088) (lf 1044943972449714246) (lf 13624254603)) (node (lf 26941189349415) (lf 8855193845887406506012) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 134153237332004) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018089) (lf 945837291111481364) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182981046451145187346) (lf 107214598111286) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11437512781245968695318) (lf 8855392010868080934952) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1990851) (lf 945864779774967878) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 891813885987192868) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478020865789331144716) (lf 85766739034128) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564847) (lf 8855392020763685584954) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 936823494652755976) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 882808885621522480) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 8560172059089269456956) (lf 13221666949)) (node (lf 57727112241189) (lf 981877083783626776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 936853735249412108) (lf 1695823) (lf 1695823)) (node (lf 16443662549) (lf 7231790286609372577804) (lf 16443662549) (lf 16443662549))) (node (node (lf 3154239499) (lf 107213658325016) (lf 1098992666073202768) (lf 3154239499)) (node (lf 1071961176664260750) (lf 8855274910680699322396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 105015977410608) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 7305793440084505690132) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659591) (lf 113262784528456) (lf 5838659591) (lf 5838659591)) (node (lf 3825655833) (lf 9150404811357684154414) (lf 3825655833) (lf 3825655833)) (node (lf 134155989721284) (lf 1044950575089516626) (lf 134155989721284) (lf 134155989721284)) (node (lf 3350935) (lf 107759387836452) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 1134999473395925008) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 1135039055815114824) (lf 1663171) (lf 1663171)) (node (lf 7449960527) (lf 828737101985349640) (lf 7449960527) (lf 7449960527)) (node (lf 3391803) (lf 909835981346619440) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 891820485607211076) (lf 13355901063)) (node (lf 57728185999369) (lf 963870381587218456) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965263) (lf 882810540257738772) (lf 7583965263) (lf 7583965263)) (node (lf 7986798679) (lf 9395634188) (lf 7986798679) (lf 7986798679))) (node (node (lf 44533509398541) (lf 107212853280796) (lf 44533509398541) (lf 44533509398541)) (node (lf 12550856883) (lf 6715398561528040243240) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002698) (lf 945860937054306354) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14020088513050675347516) (lf 114359142055956) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10330428900450345598996) (lf 963886881576763476) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67623924949019) (lf 9150512897748741242926) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577781959) (lf 630578717038575624) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 1099005860212703268) (lf 3375385) (lf 3375385))) (node (node (lf 855771900466610318) (lf 1080963973643681808) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 56630687883271) (lf 105013293342740) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129856946225) (lf 6936804508817045258248) (lf 62129856946225) (lf 62129856946225)) (node (lf 3293509) (lf 1098993765584617520) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 103366441533496) (lf 1106053)) (node (lf 1315106069256880132) (lf 1117005965339246608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535120437257) (lf 860290892048072712) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679251) (lf 8560172030501967134728) (lf 7852679251) (lf 7852679251))) (node (node (lf 11275411590) (lf 3539327) (lf 111063962566726) (lf 11275411590)) (node (lf 15772115115) (lf 1135023662652096536) (lf 15772115115) (lf 15772115115)) (node (lf 102158438002440724053245970) (lf 107758515421220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515448) (lf 9002902897670079692812) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161191059) (lf 878304193596047406) (lf 14161191059) (lf 14161191059)) (node (lf 134153036562610) (lf 9150422822457658785832) (lf 134153036562610) (lf 134153036562610)) (node (lf 942187) (lf 936856487451033668) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 108856349163556) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 4832034832) (lf 14698373275) (lf 14698373275)) (node (lf 1423205656064114716) (lf 1135007169977581622) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 136904835899561) (lf 7748299118475156291592) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 108863060230186) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 111063023042616) (lf 2483101701)) (node (lf 127005875364007) (lf 85766739034136) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 666609717040283660) (lf 5436432453) (lf 5436432453)) (node (lf 2007157) (lf 936823496532164616) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 116561319460880) (lf 115462277578826) (lf 13624500363)) (node (lf 61026184060967) (lf 6862972507520915324956) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916741) (lf 1044926379995160614) (lf 14295916741) (lf 14295916741)) (node (lf 9445854497302812360888) (lf 1098959680723779604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312403) (lf 981891933365026870) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 9150548923247225389096) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852597349) (lf 108858899685446) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 101162317971492) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914386186381) (lf 1116978477548142608) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441184869865881632) (lf 9298239979323086733370) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16846250155) (lf 1098953083654012936) (lf 16846250155) (lf 16846250155)) (node (lf 3244337) (lf 945859281344233520) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 8560181066288524214332) (lf 2617319431)) (node (lf 31338833174537) (lf 819750793317302296) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967755) (lf 9396019212) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712114389) (lf 828739301008506892) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301985295) (lf 13086818328) (lf 15570141288) (lf 5301985295)) (node (lf 3288719377) (lf 1116978477548503068) (lf 3288719377) (lf 3288719377)) (node (lf 14430134423) (lf 111063492804656) (lf 14430134423) (lf 14430134423)) (node (lf 16846119099) (lf 107762072190996) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 131948912115747) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 7896044228741662457902) (lf 8120639529) (lf 8120639529)) (node (lf 7047274567) (lf 1098993770618060882) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 1044943972181000228) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 927837185984806928) (lf 188431) (lf 188431)) (node (lf 6778593349) (lf 8855401038958056620110) (lf 6778593349) (lf 6778593349)) (node (lf 16175194347) (lf 909801896485978120) (lf 16175194347) (lf 16175194347)) (node (lf 3277117) (lf 108858899480624) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13745036271623) (lf 3539321) (lf 8560199085085080240196) (lf 13745036271623)) (node (lf 128105521160329) (lf 102259413696536) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434513) (lf 936830092729516052) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130791) (lf 7231925394598193938444) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907356971112272592904) (lf 1080971123422527516) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16308986035) (lf 7822203205952626606120) (lf 16308986035) (lf 16308986035)) (node (lf 120410684874907) (lf 105015306715186) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468946164) (lf 127553281785876) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 9150539919346505515054) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908841) (lf 7305541231908302716936) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 11140464678) (lf 3522841) (lf 3522841))) (node (node (lf 270365) (lf 927843783054671888) (lf 270365) (lf 270365)) (node (lf 98531217821732469624815622) (lf 115461539487826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454063665) (lf 7674674271766769500168) (lf 62129454063665) (lf 62129454063665)) (node (lf 3227975) (lf 127550597431344) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 7748515317645549535288) (lf 1597573)) (node (lf 56628540203047) (lf 1135023662652096528) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532530700077023240) (lf 891787499385962504) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8255332403) (lf 7674737322161552801800) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033271307) (lf 89620666875920) (lf 936857581392625734) (lf 5033271307)) (node (lf 12684976269) (lf 1135039055815114776) (lf 12684976269) (lf 12684976269)) (node (lf 8929206034056162730178) (lf 114355585286180) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130805) (lf 114358605185036) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161240211) (lf 963877534318641198) (lf 14161240211) (lf 14161240211)) (node (lf 134153036562580) (lf 981877083783888936) (lf 134153036562580) (lf 134153036562580)) (node (lf 1990885) (lf 13154115652) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 7248150564) (lf 2023663) (lf 2023663))) (node (node (lf 33537051025429) (lf 119852807421968) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107357) (lf 9150666024534118629430) (lf 12685107357) (lf 12685107357)) (node (lf 1117020816129425576) (lf 9002677715489687502856) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 882803388063301680) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 936849884811231288) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 1134992876326060056) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5033730061) (lf 105012756086796) (lf 5033730061) (lf 5033730061)) (node (lf 68727597867093) (lf 945830695786921992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246859) (lf 131954482479120) (lf 115462680232016) (lf 10537246859)) (node (lf 11142049619144025096206) (lf 8855220867485170778140) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16443416773) (lf 882798991828877354) (lf 16443416773) (lf 16443416773)) (node (lf 8389615707) (lf 945837291111579668) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295474325) (lf 107214866546746) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 9298239969427482083368) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693637) (lf 13556768842) (lf 7315693637) (lf 7315693637)) (node (lf 2105585) (lf 12616957988) (lf 2105585) (lf 2105585))) (node (node (lf 103914386137229) (lf 837761893560287248) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441222253261226016) (lf 1117005965339246664) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 8389501035) (lf 7305658325498614562824) (lf 8389501035) (lf 8389501035)) (node (lf 3277107) (lf 891820483057057840) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79187223900077411688054791) (lf 3539313) (lf 127555966140476) (lf 79187223900077411688054791)) (node (lf 26940786647049) (lf 963865983540641816) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813078204559) (lf 1098983321835044876) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547861) (lf 9395535884) (lf 16443547861) (lf 16443547861))) (node (node (lf 13892706439) (lf 117660831105048) (lf 13892706439) (lf 13892706439)) (node (lf 7583703081) (lf 9298113862040845713436) (lf 7583703081) (lf 7583703081)) (node (lf 1761493) (lf 127550328922160) (lf 1761493) (lf 1761493)) (node (lf 68727732019261) (lf 108861583835156) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13745439023113) (lf 138546787188803) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 927837185985019950) (lf 16711622839) (lf 16711622839)) (node (lf 7986798631) (lf 884831) (lf 7986798631) (lf 7986798631)) (node (lf 3457297) (lf 1044949469739221028) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 1080959575597105168) (lf 1319055) (lf 1319055)) (node (lf 116561454579844) (lf 8855419056655101018196) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943823) (lf 1044909887320358920) (lf 16040943823) (lf 16040943823)) (node (lf 3440961) (lf 111057922768944) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852209157) (lf 3391869) (lf 8560226106682844512324) (lf 40133852209157)) (node (lf 1044936279962468488) (lf 1135009369000722456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843385361) (lf 1044940126843371540) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880247) (lf 7674674273965792755724) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849055752) (lf 878301994170105896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8929061901273685835922) (lf 9150368779262130241576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410617757850) (lf 936849883938816056) (lf 120410617757850) (lf 120410617757850)) (node (lf 139105000128700) (lf 91262686642212) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 6107144219) (lf 1135024766928781398) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 8855419035764380090414) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642313) (lf 630578721870413832) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 7674737338654227218470) (lf 3440925) (lf 3440925))) (node (node (lf 1319069) (lf 1116994970222805008) (lf 1319069) (lf 1319069)) (node (lf 1035945575865442498) (lf 860264503768612872) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 111225898279995991730552880) (lf 828737105475076104) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375433) (lf 107764085456946) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 9002893914660080746552) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1117012562409111568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521035) (lf 12818907144) (lf 6107521035) (lf 6107521035)) (node (lf 16443662547) (lf 891787500258377736) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033517067) (lf 107214061027344) (lf 945864780647383110) (lf 5033517067)) (node (lf 12617859212) (lf 6862945485923151052828) (lf 12617859212) (lf 12617859212)) (node (lf 8929206034056095482002) (lf 127556167467044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 9396125708) (lf 17249018101) (lf 17249018101))) (node (node (lf 15944596496403) (lf 1116999921649516590) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508531) (lf 7822347321140702724136) (lf 65424767508531) (lf 65424767508531)) (node (lf 1892547) (lf 107759388057668) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 936846584397053988) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 756690501989793808) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 981886979388538938) (lf 16980091037) (lf 16980091037)) (node (lf 7449976939) (lf 846751500763168776) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 891813885987192880) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 134152767569976) (lf 10000343173)) (node (lf 1384489) (lf 92363808899096) (lf 1384489) (lf 1384489)) (node (lf 7315529741) (lf 882810539720867852) (lf 7315529741) (lf 7315529741)) (node (lf 139104933028083) (lf 134149546344456) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973579) (lf 138549404860432) (lf 13959528528) (lf 1140973579)) (node (lf 96218744414351) (lf 8855256896282189807644) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098995421161226388) (lf 12819185706) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599027) (lf 7231925398996240449556) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910035) (lf 981891933633462330) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 7822239238048180518958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778560549) (lf 13959422032) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 936856480001851428) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228684) (lf 963862685005709328) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 614467) (lf 1080981565829988424) (lf 614467) (lf 614467)) (node (lf 7584211051) (lf 8560036922513145774088) (lf 7584211051) (lf 7584211051)) (node (lf 3424567) (lf 13153894448) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 7674737355146901635140) (lf 13355786375)) (node (lf 57727112224777) (lf 1135002771930857496) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071971074416623758) (lf 105013292957716) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121147495) (lf 828739301008605196) (lf 8121147495) (lf 8121147495))) (node (node (lf 26939175854093) (lf 136352529055768) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 16644751572) (lf 882810542271004722) (lf 16644751572) (lf 16644751572)) (node (lf 14020102025499227619436) (lf 111060607123476) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 31337759285257) (lf 981897981551394894) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1080959575597318190) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 127550597431391) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 15570108452) (lf 3195157) (lf 3195157))) (node (node (lf 1564827) (lf 100060390408208) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 9298140915524447191126) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 7748434226463977652232) (lf 16040714415) (lf 16040714415)) (node (lf 3547567) (lf 114356457701424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 945863681135755332) (lf 40134926082057)) (node (lf 10994520702000933650442) (lf 131948912115736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 1098983322371915796) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 7305793435686459179020) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 954870334661230632) (lf 3422724115) (lf 3422724115)) (node (lf 12685041813) (lf 7822239234749645635624) (lf 12685041813) (lf 12685041813)) (node (lf 778331) (lf 1098983324787834936) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 11140382756) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 1117024662070427760) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 9298276001523035996206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108807751488355205487820840) (lf 666607514862911496) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 936839989206581286) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 117653516124176) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 105012487553032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153054011731804368) (lf 7674692286165279014920) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3490125) (lf 111062620389426) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p34323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131628084c489931404264444b8a06112a248c3c1092146ce1d191b287b70f0c1ed43dd87860f728cfc203233d463e1d1918ea3330f248cc51518ad645428bac5a722e945361e3914ca29f0f1c8a751558c5645528a1c3c72285447e29c911e9d330f1c74c5137877a44da0e1c3c30385440e1d39102a3bb01143da50f38a8643ca3d9c0470f650b161d382c485970e9c16543d787860f5a1eac3c307a910b61e3842c884f0f1c2134425878e109219dc3a506750cfe1d2833e86830e941a044978792125a1bfc3a306fd0df61d1837c8477080411d4237840208da11ec2010479127e1e4849e89330f2424c4235840208d21fec3c507f90ce61d28338867b0e9419e42f7840a0bda14ac20305290ffe1e283fe87f70f141fd43f7878a0fda1fcc3c507f110a61e3842888570f1c215449d87921272871c3c721c5445e1d29116a3b7011487a46098402182225ec04709791dae434876a858f08d411d8565058d1e063c081d0a3b300e41e848239066208a3dfc8690f7d475e03081e6a3ab175430051d3850e0df28e8c0791b8d473e0c181b8a39b18ec1e887e710b9472e07f919ca3931d8c42e51c780c2470c11c45698ad2158435751c5840a1b1435f82f6a3870354068802687a30eec1e851c18a3e007411c5189a31228fc8dfc34715f546261a69188a37b1b0c379449b8792126a8ddc1ef070e46e60ba81a2a36f129c83e477d8fbe1df28dac17b0d7a120427451b38d8a0dfa8c6d18d1e850f6e02083daa36315842cb51af8ba2173c294486790d2219a8d6c34f06a20d2451d51ab869e0d4446351a99de6421425290cca34f1c2c38886eea33b0eec01c812922de0f4224dc62b0935466e8ce919aa34b060405b81b89fcf1cbc3784ebd9f8a3af42528fe68937046424d51a3950201e450251a1816a266a484c909069a237a8cfc3c70b6214a21c0c3a3070146761a683471609466e535834514954666087849ca32f005c00e8086a32b15a42b2871ca3270a1c1bf42e383fe0b8a8c8c3c9021e126a8c7c6c50701463675484a51eb5462e1e4849aa3130d14531484390861d3e418874ea30f23f41a688d0a30b0f142af83fa8fd708042b082368f4b1fac3d2518381860af21c1c3a307050b261d382c8a30314c42c145dd858a17662ee85d90a5145fe0fe8095050945f67498e85086a3a7a8bdc4110a620f428bccb61059e281272fd1791b8e039472f517981ce03ac6b55177886e420a8bac1fd013e0a123f3c8310fcd45ce0808037094e44448b8c76102511d8e4188762a2df1fa43b2c7d10ec945b67198e3f094638328b5ce33094e38fa8b4c51b0a3a1b428b3c5150a2e1b42748c56b1d2145962e282d301860aea8b1c72507651be605b86f900c2009a8b0c535005e446a8afc5390b4607f404a911f050645763cf878a8d5341ac396871c8d371a6c354871ca2b7027c141515985120a2c21547b190e21ec2845d1590a7a14e484551599e8e14d47a44efd84ae092c77e51579e1a09147b651558232127a8a9c74d0fc545461958e90a29f029c213514d830a060421350eb829a009c0bf81e6a15b22143d2477590f21dd2835c6c10d7e14a211cc20104713a6605384289d2308048754e839d2241e4741906a9d233a4421b84351d313a4685684411d21452e2d68429084a008436385289c47382471784351c4545260e680f2a28f1b0c37a514582ee13aa741c439086a3a0a87cc0d921f1450e053842aa2830e8437b513f9d2e42fc2209074a27b1af40bd836aa2770e8c36685cf0e390f661d186cf0e39070e02383d8838307040e981c2a27312a407f812a841b14cc10651378ab201541f75135848a44ce1059131810644be3c6874d90e61d32896c5d50c0944ae0fc878b041944a639786eea24f20744428766a24b1cec3f0512384b2082a890c5190a260fea88fc1f9006a083a88ec1930255446e0fc820e908f218442351198dba18f23a1c74310b618f288bc67d02a60cf288ac5e308f9444e25381010255444629e820ea21f04ac3b0c791109a1d82886c1450cc2442e0b591098d26441e3b6883310d944162e98604a207175416451018286198c194869321ff1ef4442886481231b0c27c408f8122003c04750fd8d321a9c38e50fb878e43ea304c56104d60cc4032823a8c07180c3868608a1f716c405784288217042c08481e6a1f3177c22e50d7874e0b1a3cec5df08c11be60d581b1016e079c084879c8def1bdc38486f88f3b080405d8027035606c486b47478e8e1e723cdc79b0fe720c43f947eb910a213a39dc73b0fd512f61e184bc8f3f21c43cf48138e86204a420c54f07d91cfe39f88408f6f1d0c3db47ed8e7e1fb23d9c3c309720f5a3ccc79910e61eca87bc8730f3112f62a284bca1eb0f0c2a183d8897b12f41ed42c3874e0b0a879c4b921e30f0c1ed479790e21e5a3dac3c307b11e863da88610f411d5e42a8756829b05340a88026a1df053c0a58026a1db030c16780f4a1d701a411d50e98f8a221443a50e79cf2038c6f950e583aa076c0df50e38302061421550e18402007428f823c841707e410550df8e1e1c240c18380a1b7436c48d82cf116d437616882db1395436e16882db113d436603090d780ca079a722c2d105b627621eec04507b9359e6b390d7005600bc72250d79ace35ec01a8d649acf00b401980371acd) (ReplayFast.packedGroup 6 0x2884507846b14094b8e3848604a5c301ec94352df8bbe036422f52418292490296ec36d25b71f1c3ea52d98f8a0db2905c6bd2415166e0fa91650e5642b43e983b68b331664289859aa29307b43ac877b22914b5e143838290c3177c8e680d905922184112822707fa118296ac0d5045a0b22940d28101e5037e0ba81ed25aa067c06f80e30e921dac0b152d58eee1dcc3b5874501c2058a969c04f04414ade2ef92b6a5a307841a052cf80f605aa966c47d0a114b2e35b86e4a5930b4c2fa5217a42e06a2963d2b103454b162dc9210a5871c4433b867d232213e2960c03f01114afe06280c316cd4af624f84bea577470c16452b987920f1c27b52b781b20b2295ac183037949063348326900b490440251dfa3be03d2959d20f03494ac63bd87caa42305d435c921103494abe90786e2a55b0a2486b52ab8f8a1d141b5813d05be0cf2953c223058a0b0c38b92a6a5530b24953c1e1067d4a9614391cd81b247323d1c00d0f454a8e0fb924ea45b1c9491683b6a4df0e8c93752a1807e4564013529f80820f5a94ec76b0fae0eda3b4c1eb024605b43b481a0a5371dd40d25299831e0e0294bd25d08914a563e884eaa5270ed4948c1a5251f1dec3ed528d818a03ca91ad23507a14a2e39892008f6f1cbc89647418e26486a0a0c141027e0b8c3db8740a51309f4928c17524a106060bf8181004d49461c59250a50f050c0b55285830a06fa941c1e706660b2a940c7570efd49fe4138802a4fb15ec03e9192a4f705fc09881bca4f31c2c38886f4a4ef1cc436286f4a4eb19d438e5273883649c62e58448a4df1b241c086258c4a1c72936c73f0f19495e0c19256a4d7017c04452699f7e10dc7ea52678b5e0a52932c6cd0705498e3c5911aa28b030c2e29144a4c305d41c381a4a4bf0e3439283b4a4bb477c079525b81860b3c07952598b1a180292bc28724ab486c3898382a4a705d4928c6b906d9493e39b8508a49b1514878524b8e4a49261da92478dca491642687d4a487088c19f81e12205490641084c8a47f01ec07a523d817a07342fc523b808a0f5a91cc06d042209d291bc1cd243948d63ca87e8a46742b43a952318d7a106c275522f876648b68f2816aa45743bc19f5229819e112a913c6cf09f948960918166a44705242645221859e030c90e521f808602ea90ec3b523da03ca90dc28721ad48662dc872302ee1adc20d86e523ee13aa90bc7770ed6059a90ac8250ee5484e3ba8780a4231b94907c77d110148360bd86bd06d9482e0bd84eaa4130a5414e520784fa0a728a4d149034948162b08238a40705140b5520183ee14228ffc55f08b147f60c284faa3f715ac1fe51f98d6e13aa8fbc7d110fd47d60c786cf09f547ce09181a28dff1dbc41745f986da09f486b45f38bf21bfc2f951f183de47be39583b4a3db1d643ed51eb8a82165a730c43b1cc147a636184faa3cf1f7442b47698eea1da28f2c76d0fb5478e1f08416a3c3456404551df90021d4a8e9c5d521ad47362ef90d6a38f172c15e51b58abe165a8d5c0b10539466e2a183d4a32703d43ad85f6a2f7204c3f251778d6e13a28b9c2531e291e0e3f38782a2b705140b3515980b2016c0f35157801a1e0a8a5c1d11071451607985f50eb71d6c42b40878032021a89cc53b239944d635b885aa257031407a51238ba6181a888cf0d0a763c62880c4a31d6543b62ea82c48df3010c37c4efd8a7644aa163c201058d17761d385dc921300bc89a488f8402471a446cefd22ad222e29e911891130d2c88048878746474a442c4ff2369220e21c917690f300c48bd4877a3562422439c3a7232521c68d6919a90d307e48b948638b4e456a430c3c722b1216e27f914490830ef44204855806e4442106c1f9041920ce1e3914a906300e489c482d8a66448a170c1ff05c1081e0fc8206850307f4140428583fa0a12141c1fd050510861df84208fbf07d487643e9877a0fa21f7c3bd07dd08860fd8220843b07ec10e421f83f6087a10dc1fb043508260fc820884ff07f413f42e583fe0b92247c3c1091d0fae1de83ea87db0ef41f643f1877a0fc2245c3c10915124e1e08492891b0f0424644eb89fe13aa224c5030891139e27f84e68ee31f7c3b847dd8fbe1f723e6c7df0f991f0e3ef87c28edf1f7c3b7475b8fbe1d6a0e8c83303a11dee419877a8fff20cc3ff4809906620223e8c83310591d6641987588edb20cc3b647958fa21e523a8c7d10ea11eee3e887ba801b20c400648159062205202bc85500ad214e42a8852900f215440347a990aa1ea240cc8691031208643488208ff321a43fc484d90f221da413c879104d1f1e43c87c6906b221441a4745910a1d12412c88510492076442881c9003221440047c5910a1f123dec8850f7905f6426817c9097213442d47cf909a1f3a406c86110191fee43087fa8f5f21843d745cd90e617323c3c8710f0d1ce64388738901f21c4407470791161c1a41ec88f0e0d20ee443870690732234383483791121c1a41ac8830e0d19ae431866a8b9b212c2e64511907214423c4c8370a211e1e41a85108f0b20f42884783907614420e8c78703a11dfe3c281d08ee31e240e847498f0607423a2c77f03a105f63b8817c80af1d2402b400d8e8a00323a0c74100191cf639e800c8e731ce4006420f83f214d410744e989fe13a2263c501098d)) (q (ReplayFast.packedGroup 6 0x1cfc2c085eb19854e0e01d805d1812097c9c94d2387460e941d38d231a42337c31082f70602007c00d823d0a36357614a829a9a474dcc2018411192233846988d2d086a0c0460c9391053531461d183a51a32327c6b08d5d19da00ec9a9862105ee0c0c6a3801301f2007c63b84a522361e4c3b1812b0882064c05d8c5087df0fbc6a84cb1814a0a521f7c3a5074e0fbc64d9397196234846088d1d264e09a402e823f199233d411e85eb0a26146c28e82090f161e3c3c687b1108e1cfc2bf86811a46128425884bb1a26319c30c8107006e31b41a582e29a47347432c86d3270616ec2d18cb499634dcc1d283a7007632c46138d631a5a4c9c02e8403047e08f4289851d041a1e4c3c687e70e7e0f4499e84a10d02348c32c538387460e9c14a839d014a0a8a691c7150e1e32e61ce86f4996300ec9cb9373086a30649c88d230b4630149938cb10bd632e4201823f2706446a691cc150c1618649cd4c1980764e5c9b98c191a464c9c201823f27194e6e9cc823f264e307a9cccc1f00764e5c9b983a5074e017411e851304161e3c3c688470e7e4e642f58cd2a73316042bf85bb08061a043698d311a4a12c432c4c15886a00ec1dd939703fe1e243c287ed0f2a305411f820c982b4dcc1d283a7046a08dc993804b0032146c60a8c190852100c2238840a72f4dcc1d283a70a92153c11e805d18290fbe1f7825f19350fbe1f79395a6e634a21f7c3ef19354a5e28d823c9a1f00c421d8441086a4a5a1f7c54f081601441de93730e360794017939517da347410683ef0f161e4c3c68cb50e761d3c39f93911082020c2c084610bc611bc23e8d0ea72b00bc6aa93938876110421a820d252f153c20580510f161e4c3c6873b0e9e1cfc4208085010616040f880c50bd6179494b539187460e9c9c7c5b1015e0a529c6c20b0f1a333c39f938b8bd616029c4c7e9270f1e5410643ef8a9e01440ff85a304161e2c3c9878d0e761e1c3a7873f10820fbc30c86170c2a02142c085830b864bf4393882310714e169bf848ea6ab00bc10645a78a9e0ef42d34c3199564dcc618852b0a8615141d383a50a2608dc11f823d00ba0e8c28a8019052a145c00d82f7270a012c00783d726aa4e1c6945355993e358467684af0972351c9aa8c76a70f0e8c1d38295197e326c0fe840b0a9e0ef4017938719e2358c25785a31a9e082c30c92faa70f07f42a783bd270e08343c585a78e761e1c42085a70b46111c2148d3aa70f184430784af19cd4e166158c27182a308c5ff8c051812168c1de854f03f218443c3878b04114e0e9368580a6f3168c3c353758a3610a29a1c51d05ed30c6655937907aa30c43da51158202183c2474cbb8a06033c0e84c938692262a636c0ff268530c69b983a3074a0e9c0078011002600a40238041008a08d411e823f0a3614742a4856105ee30c46948c9318ee31b45fd8c590a66102c028820b0f161e3439d873f07da160422391149927307c1d183a505ee0e9c14a93750856324c04b8c9b1976102c6a84cbb83f201441de83a3074a0bdc65d873b0e720fbc08080ff0982127c673537d8f161e4c39c8763016604aa618c3a3074e0a546288c4117ee30c49be840b00a210a410684470f161cec420538189224dfe40a879299771e2c98c4c9398d6348c65d8c191926338c1de81fd012a014407f937b26314df66288c2d188230e46228bf7186230d41de81ff01fe014404f820d26f700343c9537988c64dde38781d90a114dd638a81df095e13e29b9c3a5074e4dc62b5806904794dbe01b815f26854db6044936b803202ea9b4c79522354d9e26583fca6cb113487d53638a9e0fa29b0c4cb26bf017c1fe535d8a8a0f529add17122354d663e0876d02cd4d5e30f8658a6ab184401b911b0f161ec407f82e30f22212c25388690c7a18ec3908888a6a70e8c1d29351823218ac17b534f8a864cb29a6c54307b94d2e3b981a6a1e7011c8795349908e16ea9a3c003000a0a143d082e4a68b04a48e4863aa68704a43b0820ca683102c2a7805107dd4cfe01b81290ec2082a99ec4030a9e460299dc4cb23214ce626593378abe0ff299ac619020e123a1edc545096e0f6a999d11b266318ec997c84b0f214cb602087b4a657184431d53298a860f6a993c3a5074e017411a52c98b8a4b22992c6b910694c8e39581f505b64872990c7dd10794c7e101820105894c7639985910c0118963148624a6371ae437252ad804e470c9565319806e081a98bc0b503da069298ad0d705920a2c1138528a627198434553118b8a11dc16985f6a4e3033c938530f8e161c5c300530d8cc20514264512fa25e082a985c18f0d9e13e2984d1ed076d4c1e059817303494c160ba93038d720daa980c67b06814bfe334814906514bf60a28661098d4bee3ca8784a5f33f342028fc0a5ef0b7c3178314a5eb2a649088a74a5e73fbc72082571ec93c5612d8f14a4230e2c90852f1a5e24bcc79682571f494bce132825f1e114bc66e38df504b23672962c38b25894bbe877802705d20cf2976c2ed07014bae1a581430cc60ca296cc17507161ae496c52e98aee2ce2973c15309a945f6330868e910745f4441906d088242ca089c1170226079a972cb0d166e494c55340878022021a924c7250d6e49225e8c3a30306079a235c46b17a22f142378bb697a311b423b8bd088d7) (ReplayFast.packedGroup 6 0xec1dd83ef0aa2091c9a981fb041a1e2c3c987910ec61f9c4258cbd095221e41e8840d0806310437f8c1b1a4a311e01e926a8dff203c080860f222604a43c3848f092218ec31e81eb028a107435b885b0d121bfc0b54c41901e0fbc0fd8c4917ee311c62081010c1e017c3c3848f0922130420e83f9089a311265ec03b07de091c10687930fce0eec2b7935304220e8c1d28cbd1892315c252862110f20bdc5fb801300360bf4139808c997b00ec1f78247041a1e4c3b193531a0232f49c88d33094a34a2699cd33086a352a694c3a3074a0e9c05282950a460bdc07c8013272a04aa65ed35307460e9465e8cc102021294310812b05ee34860c98d129a0300ec1f78247041a4d4c6a187930ec60fbc2a883a3074a0404252812b0326340417b8d138026007c05d4d018c1618841dd83ef03f61e2c3c385a31ac533d61f7824704121e443c6884b0e7e34749c18d1d07de1544123857f1a26348418082fd1a0233d41d48cc89a274d4c68986890c1e33d417c82fb1a02319c253888a9a071e3439f87930e9e020c04285810b060b4c06181f102860d2c2f4866301e60c9c3df87549087020c4218580999b17bc2c04cab86c24d1a61acc3527223112648c5eb0afd31662a78580986301749604c1f8c3e462a608c541096e43c21f7ccab074a0e9c61883ef0fd609b477e8c591822324460f803b00622ffa60fcc9b0a7e0e941d38561047a012c3f5823f04da4dcc10587930e9e307c6668c0719b6101404286a1171b0d1c1a88b8c983f14fc1d283a70fd608fc10587930e9e0e941d38561047a012c3f5823f26e6340c60f93430109340e6818c1f874a0e9c3f5826d183d340e6ac93731a52101418583a91a0534a61d283a70ac208f402587eb047e020c1d283a7068e0b3c1a886a1168d32466088c591dfa3324690830b07523402646c5230529304662c8efd074a0e9c2b0823d00360064025800f0fd608fc135826d192232346088cc91a524c9e29c8d1c8e9b1d343c68206a3971a842c94d29991a319c0af802f04161e4c3b1874f0102038c61f80bb03260e6c092830d1a1f04046944c91874a0e9c3f5826d03b2158411e80190096003c11f937303be326c29f803b19222fec6348c5f080a082c3c9874f0106038c68780bb22a70e6c0de4c919922057c60f4d2987460e949a982f70c42353a648c03b0a7e082c3c9874f1a52307c202878298b33bf41d283a70ac208f400c804b001e1fac11f826b04da4dcc9c693930a76472c6488bff18b21014018815f09521e0c8a983d0a39714ec317803b04161e4c3f391cb183e057c634840507a2128c9938c70a72f1a0431d5327a6a60c4a8e5c53b0076082c3c9874f0ec6472c5fd84a9025a4c9c9cac1930175472e04291cb080a02ec6348193095204b29c9cc8d18223324633853d005e057c10587930ec61d3c04080e3187e02ec0c98869024a344c07f935319bd4e3668a862f074a0e9c2b0823d0036012c00787eb047e09ac13693730a764e3425084a31936307c6698d291a8600ec202935304161e4c3a7813b01060c3c07181b718994e3629d8c1f00624d0c1e887e90f2a082c64d5343880a34a299ec03107a2454c041532797ee110461351cb810a02042028ccd01c6310277ec3a5074e1fac1358cf89a6312c48c54d2d8e861fc2691c0b30e71343e6168d0f18810fbe61883ef1a4614cc2988c8c9a47346429f8c9e87df30c41f78caa9a171efc3a44ca7807a0222651cca310bd21164228ca38f2a082264cc3a3074a321608682f6990305148be8c51a20e059a60ac4c109bd301625491ca8b6b00ec2da820a8f07014404244b598561a2460644838c3e043c25a918a87df0fbc9b984831a1634646468d1d0a9e1e0c608840b04be00bc9c6820a8f074dcc685854f264e09a411f8cc919ea17ac34485a7841249b42bf448387de169c9ca84831aa916d63c6873f2679120e6a88c9b0c220e8c1d283a7090608fc12f8235046e4c9c60a80190a36168c14a8c048b4f0fbc6a883bb26e6169c6488ce11a5a07e401d93530b6a349411f860f0946082c3c587930f221f9c42588790c7a4e5c2db87868b4f100c64293530b6a08fc2d38ca31a9600ec2518633a46a082a2d3c5b5047e4d4c201854f07760e8c1d283a70906326430784a30b4e08f428d851d05ee007c086829518b2320401c81fd0b461e0c1e845a788060eec1d183a5074e012c00c801b00ba0bdc5ff852310f20a543f08c8103fa169a2dac3a3074a0e9c11a823700364d0a241c03b03f2100c2a783bb04163bf43c9878d0fce1cfc1e8933d0b0218cc2da878687df4dcc1d183a5074e0fbc6288d23190a120c00d805d05ee147431082371a4234c46158ca71ac608fc0189392890732141d283a7046a08f411f85490906323468e8209271b1e3439f8581270717ac6644d0f80a2057c042448387460e941d3823d0a3a0bdc0868235047e4d4c9b99383090632446928d0f18d14e0e6518d4b18f6343e01d820d094a48d260cc7e707a1120e1d183a5074e08f428e82f7021a007c2a4851b046a08fc9a9848319323164252803907a21f8c39f85810bd6320a241c3bb03f200ec106878b0f261e34687873b0fce1cfc21a83d10b0230642da842927321e1c223848307d132169b983a5074e337c6708c8519de00ec9c18235047e083411f854f0f1a))) (q (q (ReplayFast.packedGroup 6 0x215430bc61101fe1e2c3c987910f621d8c42582e305ca20c4094863d0c760c6c191836303d61c840d2869310ce1dda1c7c53f00760eec1c283ef03f60e8c1d38be718fe184488d8c7b18be1e443ca85a3054e212c3c28b4d073618f42ab855306c60d9455986d9106a4d2a159c53f17f5084e0838212856314fc01d911a84ff0c1c1f783a5074e33a467c831b167e08561538cd28427186424840c7818e341a0beccbb1071031e64d8085018e30fc61c8c2d007614fc88d878b0f261e443c78763108e0c3462a87b10f3e2f940be84351869066e21a8c54818f326c04280c718ce00dc66f8bed07de0c3418a82131a3a14e488d878b0f261e443c7878d0f3e1ec43b188470e7e05f465a8cf50a2a148c664865904821a043518d190aa232420bec7cf068603fc1f783610b46066c17282e105020a1436d86d70c2a0c8415382b30562027441c8bf103a207ac0be421398ce1b4c329864b1a3a00dc5f6853922361e2c3c8878f0f3e1ec43e78847033632d467a859d0a3633242dd85eb0bc6164c68c419b81fe0fbc1b085a305020a14172838f05c216ec15982b1013a185430b872b03360c848a540c7861a0c54063821304fa0a6a109ccb32722338c21a8cee818f00ec29f911b0f161ec43cf862f018e084c88c8361042a0a0413f850f00160b9210acc3707dd05f61b081f30e4a0edc3ed87d303a220d4081809d0d6e05f2109c03b0a7e446c3c6873f0f221f3c3c987630f161ec43cf862f06860fbc1d180ff042a0d8417082e506420c8c287850d0c160a041428213054e0ac404e8d550d4a2e0c32c854117521b6c5f881f3076e1f5c3ed876b10ce07440b5868f17e610442c14bf1871a04925d4c38f024629da5c1c7150e1e1bd210ac03b0a7e446c3c78847197e4e4467a859d0a3614542918d5517061b4c10a4b838b7610d42f18ccf0d4a17ac2c98d38842b1a9432c40c78a7e00ec635911b01fe0eec3c587930ec604ac0cd8197070e0d0c1f781fb07460e941d38b83169a0c84191821504261ce458580c706b62ea4394868f10da2fc40e84c6b87de0e8c1d38c6b18ba0d845a68c37854e317a611c7290d1e0edc5fbc7dd10dd2126425884897df0b943dd878497d31ca41db46ff8e8a1dcc0d2460d821e04ea25ac5150a461962042c0851935086e3cb821e810b021429f9326810b4d4c1f783a3074a021437f8d150076086c6248c2d0202129425a8c570c420bf417b8c3b0026006c121820b0f261d8c094815f01122fda25acd150dfe021410d8c2d26a63124252810117ca00ec30784b5041634943c987910ec6212c77e44b587de090461b421ba6a60fbc10d84b51a8e18345f4824119a92fa6252810117e600ec1058d250f261d8c094812b02be064c60d8c228c1b4d4c6a384a5020200ec1f783a3074a358431082fd05ee33ec009801b0486082c3c987630252057c0448c22896b0fbc25a868117d218341208bef05fa336a306d3530c1a343c01d83a3074a082c3c98763025204ac0c98d1318360bdc3108c2b02be1ab467f4be980764d4c1d183a509522fa410587930f221d8c425863b0c160bdc07c911d1a252fa601d83ef03f609041218be910a930f601d8bef0415183625286a11a9d12d69a984b5094a350a25ac60d187a18bc25a8c6587360c5a25ac3ef04220e8c1d284b4987b2fbc01d83ef04220e8c1d28d0f04161e4c3b1812b032612d668982f70a3a145c25a8c1b807a4db25f7cc3d07dd183630682fd1ab118361a1803b26a60b7c1f783a3074a3194286860b0c1e183417b8bef01f20be4682933d047e09bc1058cd118361e2c3c9804f0f2e1d8c110821f025204ac0a18327055a05740cb8d0a98cb0e941ae834300764d4c11f820b1a661e444258d4b11160be4682421b80764d4c63b8c710436318c17e8c7f0946183c17c8c650d5a4cf411f820b0f22212c4458c7aa67b0e941ae421b8686086c18b83a3074a188417b8013003e02ec0ec81df0379086e9a9830107de090c638803b18fe128c307820b0f161e443cf8797109618ec62f83ef04860fbc14b8c5d18f60a9c2d182830692001e003821aa2333174635d39118d610d463d4d0f81f2343a77ec12906a218ea699c20b0f16203c0808d250c1e14042474d259a4a082a694c40f26792fa66688be91a4b183c253810107820fbc0fd878b0f261e4440787631096123c2489113025218ec31e8661028a1adc0bb81eb0e421a4c886886d009e1f440e88739013613aa680c4a70c1e446264cc30105351bfe64c852305fe1bfc61f8cf505351bfe17d83ef00761bfc42f8795041630f6120824319891bfe17f8c990c160c0c9a986ff1892315c61e84a31116315237fc2ff05f6326429186ff19ea32fc1f783a5074e34046798cc7054e340e1a48351149d340666983a919f133d61d183a719611bfe9a9830319ea326430586fe99eb35642518d428dff18ec6ac44b584e2165a042d35305be0fbc123855119ea00ec37f83031932182c17d820d0f161e4c3c8878d0f2e1d3c425873f1a0212d402784110106088410f80852302160423a8d0305a607c43939144896b306c61584b5094618ea680c56f07de084465ec273011d31a602f92c098831a2431d46ff8dfe31ca5fdc03b07760fbc1238c4117f64e2443c4c41807a00ec1f78247041a1e4c3f383d1080649ac63446ff99ea) (ReplayFast.packedGroup 6 0x447a3aec80f0eb920561fe8d888f7320543dc4c5d87a60f5261dc6c309e906760ce910f22352fc62d8842a87a70114020804700520044007847f0a8a0f4c2a1851117e245ac5f9c00f002200a45f884a717e63a8261ac3a105452fce007801100522fc42538bf31ec52fd61328f1897e7003c008802917e22fcc25390d297e7003c008802917e2129c868825f0a56082c3c5878f0e761ebc253851517ea10a4223885d087e2fcc28a8c351fc217ac16e82a5186f0a741518391052930d65f290a497e7038c5f98be51fa12fd621c90b497e7038c0728fe097e33bbc6c885150a26392c5f88bf30a2a14ac7548bf51dbd30560c284fc97eb10a412f820b0f161cec223885d1dae10fc2268ee697e73bd47568ee10c1e097c341842b08521e2c3c984e1088e1cec407874f10ba3b6c1fe844d09823ba4249841301ca00240414bf188723bc23b2c7310de11a0e12f93548a2300a4008800f17ea14443418e4b1de2145429585131d5210fc12f820b0f161cec3b28eeb08723b8c214844d088e217476e47658eca10e476f47658c1e097c105878b101e1cec215842909c2111c248848b001213041fe8c3b1dad1a0e28a852b1b2a35ec6cb8d650c1e447c3c58791101e212c31d888b0d1236146c182f91b02084c270842b0872362a288c52b005200440078c370a222fcc6d445118c1e04042958c5d0eca2fc430781010a56144c1e08f610d0607fc2888763102a444c61a805101660032341c43f0a2a3c7c34188110fda10e478e8429089a111c78d885d8a9e102c02883ec8d071244270842b08723c72288c85d0c1e18ec34085110eba203c630451190ba183c31d86830d121a047b0863d18ce04041e09113025206640ab8c1510263c843dc81ff05c61c8463185510b6e1442631c32918bf1ef43e983b298ab18ec3408c608ecb14ac2898c5f0eca08fc133825318c63cbc62a8f0298c7094c133823f0a56319c6368c6318d531b6289823b18d73be417c8efa98cf34040ce885d0ec6444a631c32b25e130d624784c107fa3d323b2c5130a56317c30781010eca216442e880f0ec6123c88981290982067461a815f07fa102c79382f91e691d962958c5f0c1e18ec340868918c2205c3b29113033a3cdc17c8f2a98c3183c0808c15982a123a62fc60f02022fc262ec60f0202395c5f8c25f17e2082a62ac32b047531362a892d2987f1d1c3c24c37820214ac2898029001e30dc72d8d7904be30fc738861904161e2c3c6880f0e7e123c26083fd09be3a3c3408c498a9e102c2c14c3f8202396c12f936f1cfa30f617c82a28e7b43dc39e4c379c7e14ac7b1810100520f040fc825f186e082a61dc40b108130de3c98763025230dc9be4c398e4a4b6c1d94c3780de01cc4fe4c35962a0a8c616c2f904f52fd677790d10a562fd260cc1f9102e2fee3ca885497eb3d7c5f9c60f020207e442a8bf18f161e44407884b091e18ec260868109bd2fb6388870b17d7194c3784be78cfa4b9a5f2c5150a2611341fd86d7803210a21c7c28d03160df210ac10705ca085488d40c78482082a003cc9b010a031c68a8007062a341c01d853f22361e4c3b1878b19d231cc3d884a101fe04ac2588d430c320e1c17242b385ca20c41c5863c800f34540638c9b010a0acc189853f00760e3c14b86d718c2001c62e46d797ca1b5c6744be58a7e30f236bc0ff07de1e2c3d88cf906360b8c30c84b11a850e3e1f78c39185a30ec07f831b0486082c3c587b105c618642588c488567326c68a80c7094202141598c39185a1b5c1c2853f00760fbc1c78c548567326c68a80c7010a0aca30bc72907662fdc34742b3852e0d0c29f803b077612841f781fb060e185c6308be718ba31ec63f85a30c22446c159878b0f221e1c42585570aa618f431d86d50db22ea641a86db90ca1a4a30bc307052e0e1429f803b077612841f781fb19d203fc30b8cc117ea446c3c587930ec604ac094819303d61b6c02781570e72026404e9213260d185e6aa83850a7e00ec1f7838fa236184407f83bb03f61e2c3c987910f621d8c42588310c7a16dc3c385510c2e0e3a170c78b0f620b82063c0c71a2908563d8878a818f031c64d8085042a313236bc30718ad09fe92f821d8e8a1f4a10acce904fe1b5c10a8c73094a12a46ac8d511a86150430f86a1073a1962003c53f00760fbc183911b18c631ec62f878b0636090c2d182a70f3e1e5c0038282842b31cc1f782470a7e00ec254820b0f161e5c6ac830707de154467c831b042a08723e7c1ef252509fe13f86d7852e32fa1c7c61105c60b9431e863b06360c8c92986d90d26219c3e4427f8a7e00ec1f7827f071e1b5c67687cf18120914105879318320fbc13f86d719da1f3c604824518c233c45f5853f00760e9c2028ce119860a9c577831306860d6c69284df0996339a3e7ccc307de0e9c12082a715de09bc18946d78a7e00ec1dd83ef048e082c3c987e707a221e42018c09188e33821c7c27f0a7e00ec1dd83ef03f60e3c07f86d7048e1544636820b0f161e4c3c887b10ec61f9c425812b10f2064c0f586db0c2218f431d878705ca1c842d192108db7306c61546d784fe0e3c1c286d71ac203fc13f853f00760fbc1d3911b0f261e3c3b187e70f5e358c66d839d062604a41e88241054e2dc457785b904de0b7403d8c2a8daf14fc01d83ef03f6)) (q (ReplayFast.packedGroup 6 0x4b860e581a2a5a70fec06a82c2a55b498403485df1ac54a565c5834714fd4a4e394922e9ee7019411d424d9ee637d41268db29ee709941258f72a50b29241a38b029b3309841248d98a4e73d946d684111e8d48be0f9922e9ea701040444e599e8e396421b8f52a4d3016c26a5263a1ee3d82930c0690471497e6cc824d1b554876032921ca213198c8848f1498bf1ca40f98c5ea4b707cc659516b9b4e45ac79f52579c42390c2018e12a4a7019c26983fca46f01ec8b652318cc6050c8a552218bbe11f290ec331047545fe90e85ed22fd48767b285ef1eb1485e21c8448a427114c8fdc06907f5472626b83f6a2ff17ac7ab5095802242528b5c4051e95317e62f92eaa2bf1c3438b864d0b1e1aba694c0eb1a5145760168da0a2ab1ca40fa8cb3876632cc3eb514587c21322431c79f10c5419e205841120cd44be0f59216a23b044c24f511984460cfa887c6630d2543de7a184351ea142760c1838090a31c9c4284ba98cc62ea2428c6630be21a4c43388509e7b1ab42cc4e5585821782728ce551e7a10e47284e55888210d472a50958032022283bc44f1d31419601c84a90c2244e282fc05f07f53f8630880ff05c933c607f8cf08b030b4c2c046f984021be267fc72519fd085630c821498c300d46304f35a63e4ab2797c5d926293c7e38992e29e3b0b4c8a24f1b83ea4872620c52f1881014e29680528b6b14c42da4f1583e24b82781c1f524413bf601a820a9df700dc1054cef8a6233ba2cdc2db0b353bd606792729dc70e5c92b4edd82f648c276dc1f524b537161368dc49ab3053c6ac4c4d84a63132756c38b26093a3e259933a9ce307bc92f4e5b83ee4a1243cc3bb10f1218e0fe886290ab07e442a4e1d880e103479d4e17802a005c8d747e5894e1f92131d2f104aa098c6d54e09812a168c1414dc58a821a848d84da58ab6157438e4d958cc60c9a6c5c2870431361605280a121ad360e0c284f89b031c5c389862d235d35f628f85190b2535e66bc8413080e38626bcd09d081238d26b2c06707f1358e2b183fa9ac3018c0f34d5984520cfa69cc26104ce3c52699c4a91ddd34c66ac8d311a72102c6994d319ab234c470484071c1d35666b08d391ab234ca6b0cd311c09356669c841320bd35461ab835b046d353e7ab84091e9d34ce69990769a73103c69c4d4b880610347a54d4781fe33b26a1c551043d34e62088405212934ce209840920c934c66988e2d0806385a698c40d08023872692c2fb05f206f268ec3ef048e090c67d4d19a25e0202603c3ef048a090460348d783e6059a46ac8d511ae14a2687c1ef03ea07cc4c24d0ba08a10d48284d078bae14a2682c0c508de170c22546218c421962680c70d0e261bba67fc6b72596492443f81c5252917e60b781dd0bf133d60f792608fcb00dc3f24cf18c220b8a677c40323b133b601b910f041533a640e886499cf07e442a915d10c51fce3f9879299c71d84422463b8afa18ea670c4a70c7532fe0208cbe99bf00e41e887e10f6203fc17192eb23393356997820a908b00dc0944633807618ca3a8c7510fe9160e4228582999b14cc12c8ccc999f07f429693788efb1df441e4909809e2422416c035105933261c582e4998715440278253043d33063b3816a997f09a402e808c996b1a2c433883698ff01542ac83ec8fcb183c63f91128e87184431e40cd8e861f92064c0c9019a1ce2659c8670d25324692286e098ff472431e4c7b826e06f263bc22b0a5131ce1cf86f298e30e8437a4c6da48a1b8a635c3f907ee003c28987b498cf0a9c10f4c63821e12625fdc3c922a9205623a80b503da1c8c1c682db246e4a4a333c661028a1ca41a883b70fae1dac410886702d61726264840b0d250866367818f070506769348e6683330804139410580d247ea059c395231d015e0898d3080a709949c5400d98ce015c6318c5d0166003430784a10082004488f878b101e1244270842b08723892006c0290166318c29e8c5d094204140ce81f90c1e0f0442a88690f161e4c3c8880f0ec6212c248848f222618f431d84ff028a06640ca87210d6e1984372887b10fe20843e884c909d6025c006805303a1051e02a821e820b01040238d9081974da440b40b3808e010405940578082011c02b80b38202364202bcc5d18c6015c30784a10082011c014800f016635ec6c581f90a7a025c931851b0b3a0f0440787870e72123c26083e7102902ce6318c5d008202cc0658c6717f6319c29e80410166032c2ce860f094200a41e088170f0a123c08283e726fa2152082c00f0a3613041fe80411c35032e0fc8dac8167010405981f91b5102ce29a859d0c1e0f0406580b30f0d032e020878b10aa36a2059c02900ae146c30784a10082003c1e0880f091e13041fe80b30e720f9c70d40b3812e36940598c6080af319c06582df0052011c02084a10b62167430783c103f214f402b911b020204143c5879117fa36546be879f0f0e212c445915f22fe18f431d85c90d721c8432f883b0f8e0daa065c041008e319c02b81070202360202bc4a10a7a003c01480410c1e16c488d8791109618ec31e872103f216741e0878b0f0e203c28d8491091e13fc26086b707fa31ac6e1866703f202548af87390b92051c065821907ce015c3834c6b9b8a387c04a83e70e71319e0208da898c7010471f4c61a21e) (q (ReplayFast.packedGroup 6 0x1782a42c2cf168950de16889c89a4b175c389839b053632c40c1838103ee34921f9c3f300d517862b7826f286e0d0c1aa9473059e178284ec39b213a0a6aa41c9db05a2288a84ec2031962427429454818cc2295aa3fc2a719cd51ae00b80baa8a332cca2786630fb62774a2889a2a8cb0d0c1aa8fe713d228940a1838d22c61f6c3bd8cbb19ea05dca2fc9f728be287aa26c2db28d5178672285e105b62d7c5a28ab716fa1ca403d814328c950de722834306aa1784a2682d113ce26b4511943728fd51364eb89a11392276ca26947f8cc60e346595477a8ee280aa3ed47d28f751ec4e9547d859e0b6c5b9547b85a2286aa3cc2cf14b951de16889cc9c8b51dc72282cf16f551de7228a20a8e751cc16d82d1131151d6349910f0cc22792a39c999059e296aa38c663196551be05280ba8043005401080ba916322e445893cd115551b6a3482a2a6d7003c9b5546b859e2d7a321c7130e1a190aa34c391286a0a7400c8d06a8cf0e6c14c5411957250445bf5465871a48baa31c40318b151862c6860294570d245154a6186922982465c3491195517e1c89298a8bb0e74151545b870a0a8a499c347126551661c882e7071d4d5632282eb061d0446088935498e31c4c3868c70a8af0e6c15152d9a5b21f4aa2ac72b0765514e0558d06a8a31dec67a544f8e520eca561c38915853b4e21b8ed28db7198436d92fc99671ca4659544d85a207cc0f78a28a8970ecc3eb8867272a1a4459f86371691512638982970702341a029c54f00a5511e0289133805e44ca534c34914d1496e394925aa88b0194a0d5443978a0d4453f52ed8e260a6c9768d06a88335649774d078b560a522f0c7130e1a0e742f0829b038e1bc41018d070c8a50d400e85daa87f1504683543d8a86341aa1dc011241150e62b183f68bc30e742f085ab05354b1639292c4a86f07bc0f98a3305a228a2a1ac27504f60d54a0d4b89828a050c5c44fe7873a19147f3543380320a52a16c203053917862f0942b285950c6394872b178950be2ad942d8aca09d2a15c71b0e261c346d28d070a2a17825d6c17702ea2eb2816c4352059506e38d87130e1a506aa14c5a90851509e2bb94259c76508e850840521015086389870d0de9507e05180a103cd507603183faa6e719841f093730991506e8ca823ca8330b9c059941783b60cf2a0ac5a91d31504e00f813aa8170d2ca055411a7f62dba2e4c3510b91503e1a893faa1d343a498d47478e8e217aa06c8230fb544be091912ea8171c840f58123281318dc628522583d64892a03c393213b0bbc84e54058e2e356488b81531ac64f4426a54038e261c5c175862d09660c4aa00c8090fb54f860f7838d22c62fdc9f053cd8e524f322e4c1450cc207cc394838d22c648bc3eb882110ce17229f2c5031dba1af49f252e183d64b841d953ff83aa14229fec14302ea08729fdc12303e60e348b192e18fae1f6c3b5877b25c131460a1866318a14fe61aa93cea7ef05d465d529985de4a629fac33d0676053c11c53f390424bf29f8c2df09291fce34187f326814fbe01191aea7db08f413846438c861bba428c5b908e221429f5c18307264fa61738380a7cf0804102833aa5c34b840b353e5904e20ea9f1cead071605d49634d078ab6164a255c62f0955176e2ed8d06a77307c49dc53e18e4218dc34753df88da20129eec10b02754f6e88388d6a79b4f349be53d386aa4f4a34ac8670d2a18bc8be53d384464f4a24ac7130e2e1254323862ca7b315dc9ca53d7808604ea3ccc79905c94f56111835904f14f4e175833aa7a308141e4862b0a514f3e175833c8d2b19a40a487130e2e20843df8694a79b198436dc81d0db51a56263924108fe0b7c31646918d2a1bf434853cb8cc21a4a131c26304c24bc29e4c3890d724f1e31b86e2a78b036c0f353c39dba49fe93f8ef4900b0524402520fa41e068a0bec66102f94f061088272900b0f8433488049b7f09641208dbe9e03099412582571e014efe39086370dd111161e68444a77b017404446518ca234020d3c123034d457e1ad915ea7770d549d853b980f64e6a628cc510d1d4ede1a1827aa76b007c00d80daa7670b9c4db53b185ce445a9d7c15306813aae12b8eaaa75b052426353ab82ea0742580c143028a2c029d4c22304e51d463a88082a74f0bdc18948518aee21429d2c4d716514e8e2008f44a7430b9c18a4805900a112a9cfc481098d2e5e1a88347172d4e766a58f56a73705149be9127a24e05aa9ccc355062d4e561a4910ea7270f34742538d84463cfe1aa82729a97352c79f537d828a4df2707cf4504ae383a9c1d38304ca09646d3538b828636529c4c2df1b294e0e7ab82571c594df61f0866109914de61e681231d9d4dce0e7844aa0f3369c79f84111ead38be83c8e2ea6df198c1a58692a6d3195c2a35355822a079a885c6630286442a9a9c55907e14d2e0c7818709394d263d984af1dde04048645131805e1a0c205805122614d1e0b591070d1d4d0e0a9833ea67b00ec105421b84361e2a99dc01b01114cbe31b8694a12f38bc861840b212d4c9e7209087080a429a98ad3490f1d41e683c8405212d051e2ac8146a60b07bc1c69162a5cf209c3ea52e382ee4acc96541a9904a3b720d3c1a7038a06a25f5c2df2481071e389870d17d505b634a886d0eda05a60b681c702d1) (ReplayFast.packedGroup 6 0x21463e2940f0e4207ac2de885128ca12569928ead13c6198416f849513c921468eb89dc8f5b0b744e587ad10c649423ddc1eb113e228c0ba86b928ca5264450466b8a061c840f585bd019e227c44e89cb06a2503c8b191af0d7227443e988350f8a198475693f113a518560f585d30e2e273c1a891630fa61f141518391064a27bc0ba86b928ca49444f082a906aa33dc95544c383d6174c38b88bf1186276c5088351019e140ca2d944f0fa60a8c1c889f9064a05d4a308745235e04f40a193f913d504fe09f84c3286a2474458819905460e441929461235e0d0c1678347168e155617593fe898704fca1a85d3282e2d9c23494350ba64afc5b385030332516c1518391064a155439284c28aab0d5405a8e7689870b3c0f58b53168e4ff41d943258b9e17eca36829d212a0a5209fd4351162173c0cc8717117204fc1a186db1ab21db4a1d82a3011251a42c68a1514e246ba09fd4350ba62d9c4ec80cf282e0e3439288b90a0622c40f583b30fb604fc2319461235e07ac389871710a207440a189ab06aa27a209fd417071a07ac39283b30fb62024a1a85d316ce276406785030b7a112c3e987c50fb607ac0cc85bd05460e444fb8175264a3ab40e886150aaa130c192813f0cd61eec1714b67941e0b3c5b35417a82e2892110c055044152661aa92aaa5334a642945497859e2d22a4ad38f0539524e1c882a2a923107c9bd5435a86a523e0cc9456a91b07cc1c491d6a88b04dc0e0543583325174a399445286a39140cc82db28e20d543b681f106a20b3c55b8b51071a458c3e987c52901522ea4094898f961deca42c17507164c5aa22c19928ba51cca1a948303e6391439483550eda2694a2289ad13ae27d41a8916325b65212a22ce4506a25112a42c1750d7216f438b8ead24a20b7c1549117067a51f409e85010cc2452aa22c19906aa1db40f9829d134a09f4a225481a40e4942a3dc7c5251151d62dc931aa8cb1ef43e292eb054e4942874d0e924a15116168916321ba4b644d05435a4720e14a17d47303e639140f491d78cc60d2c659856f02860d2c8eb523983320a8a452c645062907a6a2288a4833351940f481f7016e02e40cc801d247145f697e917d08fe18bc6c052ed807a02ea328c27b066209d2321c6510c8646ba4d2c389071a269291ccca72869475e62f9239252506660cc835507361c6c14d82031a0e060c976802722b209d4a1791d6a8df0b6ca375471859e2df2a37c2cf16d951960f49464a8d7284c16889d0a8cb4dac60d9434a8bf0e441c1545183060e5c1c0544ba1ba27d20ccc1990e2e510413d827300ba506aa22c2db290922c645888baa3af1c6ca2291d70479512601e93bca86f0b3c55c542ba8f2266aa0bc2cf16fd50463898fe727be46baa01c2d113414ffe38b870d27fe0cf29f6c11909394f366fc8405203d4e9e83d9099080a38c29a9d41d09a94cbe2328a10a20f51bc14d48c987224e9a3b6c7130e2e0e4437fc2e7282e0e020f4c1e90e2e1db42c685d30dfe441c9f38a1514e246bca4388b1059e2324489891706a24ee2883c76d0b9e16340f4855b220d293e2b782cf03ea28a45278a5f071a4276331834919651bfe3b685cf0b1a07a42ad856f0e261bfc9978895112642748d789851a1e3f9c4ce838d26a6285453853538db651c44c5532f8eda1bfc2e9858d03d2156c2b78717265e4f9c50a8a71235e0d449e64a7194e2137a997c5cf220f1c4c997909d220d4cbe00e90e1194e09c2883d36b18364fb237fc5d30b9e16340f4855b01621c4c38b899b1176276450788b903e646bc84e8503019e3f9c4d78a25071a214437f89ab827a050c9e789e890a305dc0ba945e8edb07a42b787171c8a51cc3b6944d10a23564653835100f637ca428c351289a0b6c167872922122d123b6c55b0b2650fca1e942b28e639140f4856f0eda0d449ef85d70e5202c40f9948310a251ec26b911705ce32c414d83850736513c3eb87db10ce1dec99789ab19ea27c2428c661028a1a4c88393528edb3914a3993df0eda135c1a894770b7a2144a4153df873a071a428c85114260f3431b901e90a30b4442889c88edb3914a3983510e5251d4a3d886d0cc205143b6935383e632cc46b83851c2f047418b4c9380aa4d4a538c647280528562ad858d0b9e174ca0248a5a86e279a36dc6db06a2324a36dc99b068e27a22f0c6b70d7229c20f4c1e90bc217ec95141e9868615bc05881e909ae1b6c1c28355073a285445281f50e520b3ca2548a5914a51e250ac38506860d541c8839d142a343ca284a15933626bc51293fb14291b6e2f085fb0b1a1b6c14d48b1859e247a452c2cf28211b6e05286db1c2e02ea36dc5cf19620294386944883d317842fd858d0ade02c4a35829b114a0e142e983430b7a0d5417c8307004222c40f48017004602ea0f4c70d1b02142423f81e90db60b3ca408cb28db71c3428481e90e520b3c65986db0cc62d02458c2cf257e2d1c5b08b6727be2dd2452c5d306864f3445291af070a174c1a187130e1a0d5428481e9116251944cd48b186aa0d0c45894658e52513c5fb9474916326bc4ec9465141d229644988b1114951ae052946b0bf61634a4453cd916622b445d88a9279a2252a44c5cf19620294101870d235e51261778d2528912476167891ca90f0b3c4884d2583a614222f0d42b1a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1eaa9bdc5870b1a41aa3a6c53f094a04b6080933e8103038c3a68080824f04b40028126a68707e4122804f255b4dec103528380a217ac29682650a9e102c4214ff5820203fc7fa4a9f87122a7a7d9cb09070e2a82571c38915c53ea625492349d4f3e9c7d984031f511f9629e87e4851b0a347534e558b5639527b2c53f1ec93f9e35f8fe6a4fb19dc9e9526986964e2a914c5cb24513bf629c8efca4c31b24a0351018cfa4d0a85cc56b24c141de2d4907697df07fc5f7509188ee49f2838c3a7250505060a18140a027017c9344e898aca4ab2741c4531ac53a061a6834f151939ee7418e89087610fc2188e809cef39ec73b843b087e39ca73bce770882405273dd037203a10f473d4f5d8862404a75ec97312f212044b54e958b521092744ce89086610f48384e899d1210bc74a4eaf9e2248d47dd4ab3969a0e1c5594ea78316517a714ce291eba3aba714c4a309523a9a4f7d10113de3af26bccd79217242442058e28a757159411b4dbf850e517a123cdbf048d4cbe58d8351147d17d62fa89f2a5f30b9c8d94e558aca3952970cdc71f4a094c7b5506f879a15dc20d906ea57f0bf41a0529982464b8292fcdd904be3c5a909c56524263dda6bac5f523dd35be6b784031ae948e620884052151199e0f986668beb479c2fa4f0184060a6a6dfcf011b7e497a91ac2b10a7e00ec91a5173a2e60d726d8c25b1b61467608084a52339483e18b89e1061d45f618b917386560c5286ac53321a94446711842f0876389a7b2c5370a623d92843c5330a7214fc8434f719fe612a475d460d896618326efd1110a7a14fc7e24d978c1e18446ef4d8f9ee2361c6c784a31b2d3dc67b884a9094a38e27b8ce13094e382a7aec4a51eb9091e7b88dd7048e366a7b8cf7122e63bda7b8c25f048a3dc289ccdd704ba366a880cebd094e12a47de424784be091c6d84f498c1e18f27a0cf411d4a129c7a44b6796ce3eec8808dca96cf2d9c88084011b992d9e5b38dd0a20310242078fb699731c4c3868cb8a0a72c341c38aa69f9f3f3c16b82cd12353f3e48282d111e93f367e68dd11fba10447dd4fcd9f9a10342098dca9f9b375c2078fc09eef3ddc6eb8dcd0806372a7bbd2f9081610447db4eb79632119c5894e8d8ca63a320e3c7130e1a1bc40e38e8d8c8a46ba539c38714e539f680a8def082240d263bcc771c0637ec2068dfe98ef31dc2098411208531de823840f20a52fde01c84a922712ec631593ec973f00dc6c34b878a72082a5c2c53721152da6028804f1eed2d9e2028fc8969f3e747cf84051b8d2b967e18fcf080a37624f2cae513ca3f042008fcc95cb3eec7e484031fb92b065e28349171529ce0ba87ce813f027c9bd4a2b82ee05d45cf489d945622720bec72902fa0eda538c661196528ae1a88a2a949f15dc2fb47ad91961eb250aceed09463b3a4fbcb85068e29ca4f9c72b076d232e1a888ca80ef01dc0b545f58e5617d24f7d1011d6d2796203840d1f6d278e0f9816493c3043409d49ab880a3a32499c8210eed248632586ae923b1c041b648c986aa4f9c0a99343279e31da45fc2ff009122e61438183072e0e0a455c6b902ea22aa458c28707320a6a455d20f0dc9227656083471469225e0f981ef1469224e14383910535218e1ce87130e1a214637893df0c8a17623ddca75068e2e1a3d6c93311bd1a5634a8389071a2b2234acae5070e2ec2335c8c9062d185654c8347173515561d09146898737e40718e7c864b1c6c2d5829528a602a40f3419985b651c209fd48f0332517409f417d97ee1a4209fc199286a04fca49817d064a51e42aa871706aa4f9c0cc943509860a7433593ef1a0d1556527860282fb04fc4c2899d071a343c4cd9435033215542e989910a061c844c48893112a17442e785bd0e2e130c1aa876d0a524f3ca02898d027a26540ba86b902f91556a1a85d31322140c4cd8721112622540cc85bd13161b6c331944f0fa620d499286b7131a265c2e885cf0e26130c1c89298827f06641518391286a130ca1685d10b9e0a7468380230a5219ac1aa8385027e1554a1b81f1059e475c5564555827e0664a1a84c3112e17442e788990a5226bc0f982a3070a0e44335835523ae268a24ace7701c637ba09fc199286a04fc24a86150aa919ae0cc94350b9e0a7414a8019212a09c4a0d82eb222e29c230ac1eb06a20b3ca07838d22c61f5c3e9866b285a1852335c02305460a741c88d068c2b1f1439084c305460e44a4085d10b9e14a44338821169a135c5a7917d0d2a0bac59d4555898607ac2e985d10b9e1c5c1a882cf1242248c5b485290a060314a2d944f0fb60a8c1c88b5502ea074409e814327f2525a261d46105460e441924495a86a04fc261846328c218541c681eb0ba2173c0cc871706a2458c3e987ad0a0648e41c8866b285a1eec294849506aa155224ac1eb06a2458c3e987c5281e1c842de8851092a2772428c1eb23ad1eb60f5835122c61f4c3e287d710ce208439085d3139e22ac45682a3072227bca328ead13c20b7c1aa911722fa282a30ad4350986174c9978a06898704fca1a81990986516c30a82a307220c941a8943528c250d411f819903d60a8c1c8866b0a061c842e885cf0bc616f438b91630fae1f6c3e9882110ce20243e284490f7650b429487ad10a20d5417593cf222e45f409e93ab13e5) (ReplayFast.packedGroup 6 0x32e292cc85113360b6c54a82d5149607d4392873711be237453a925907660d0c44b828b053549663ea884d2635225e1d388971972089c2c38272997349642944897a982189418748818736266c0fa8a990e4a28d48d0839125e921464288cb91531214642883850baa2a542ef8a870b7a16e4233888114960b5c6ba839b112d22069448a35112e2202944c39b10a1220642885d5152a177c54384670b7222041c88a749103177c54385d5152a1cac42883850a0616f498d887510fa22043e2932510a61f7475685f128aa0c7c2b78343275229aa428c5d5152a177c543872b10a22a64a8e8a35112e0e34a8f92191526362c53a92f5263602c443a87c525120a62a8fc5d5152a21442dc8a98aa3b177c54385d5152a214454c87130b7a22e453a85b90712119ca8c8d7503ea266a428c7130e1a237c46e8850aa370e4414c551985b6266aa8bc5b91529545639b912ca68b183c080934486e30dc417b55138722362a07bcb97152903c607881c901ed32ee39387d70fb2219c4298cbb0d2554460a1877099070fbc5ff824b1905477e0ed83808f9f1c940bb87ce9a0b07d416d80c523be3412a3ac4351f7d4b761c391f102ea4b721b5c70106d53dae12782530d25091639194748487090c1228dc69b6336c47b5550f97622f9a0b4c169253b07cc94e42e3820e0b8aa52c1f3294954362c4858f0a5153ee21d94faaa1714fc299901aaa130d3454a55078a260ff2a82c51b0a2a164aa81c3a70e6e175438e55018ce60cf2a7fc2e9067146d62a191b4a7b71ca40a293db279553f68d786008e7b11ec951421f8e7a087aa7dc3cb227e10f474f51eb8d4247aaa7cc1fd012a1ce2941c0e32505335629e8cd51e91124608084a70c1e1242624c53304be1a0c9368c488437086c10554f7a1720364a6d54f5830a53ce0fb81bca9e3030c94054e98dfa1bec24084c709d2207e413881ea9cb0c0488b418d8abe0fda0c4c18d03114d8601e94e4a5674acc37143d387a653a49b052458dc64914a2754eda48a0ed2a75c0b50f9d45c698c803701fe45c29b0d36107a553a625b94e8a7c30d249f05413831e1b3c1c05387871a4aba9b3c55f26bd4abe95791f2a6c34d74a7452478a821962913c51707a906260c48026a2130d2c88450ffa48e0eca6a6d28f076513f60ee84fc9a5f063c9134cd9a6de43fc93446c78d8e1b2c2944c7d8022504a1e9cd570876345c6ab83d3087e1ed40228c4e90b3011405380ba8c771a0c64e4479854a4dc21e9cd5b0a2653a42a1847907a6357c6528407082634bc61493610082017c6a6929f094212e4a738c7d011a205c01b823f270d0f4ea758413080e144c42c83d30c7612bc21f8c4a982f12bc60e463b87ae4a7c0078c1726ce30721e9c52b07a60f5c31d8c9c90b314ac91d8c9d0c7648ec2578d448c77128430794e7102e203c3ca88590c7612e463a463b806e18ea23cd4e929da150c23c8cd908c6180c2f494f099b311e42a1846319b2180c2f794f18a022efc26b923aa9df006c09d447988f2329421f8c3288f3313c23c843f19b1115e22b941ca9db53a4a75c5431aa511e628185ef105a039c23c54e99a2e10ec6ab54e789fe1404307848a8c7718ec106475d8eba444aa72c0a7004d538e0528026a6c7140c2809362a2f745eca70c4ff0a020404246480d80a20faa23cc479101a1e3a0bcc79f013a0a140bc873885c7186417140c78a7e031aa6fc6dd0a6a16ea9c5c0cf271553761d286730e39527e16a872b293d2fc60578bf0a9b701a4a6954d98b161614294445f8e6e174c28481d708bd535e86c823ca9ab1ecc0dd54d38ad60feaa68c51b0a2a165a42dc6b7083605dc42d9215262d4ac60ba925125624c5a999c53d2665533e5508079145d4b1e0ba92c724a1533687d94c90851532e7f58fd50872399a311c6270c461c7233ac6750e3a189c26a54c981a2435aa63d1850abe50740349102a98b0184a61c5610475530630e861b0e3952fe134808ea97b09ac8d854bb87aa150c8ea54b98d6e1b7aa5bc12f026a470aa5ac7332259471e06791c6a967050c0d187770eea1dac3df87d502c60ecc1d7824b0dfa0ca2336c66f0cda14a23adc4770e561f7c3ad9310a9630edc0e787d70ed64b3aa57c1f5068e4a7478a54ad8b8a460aa55c35b04f54c260fa9308a32707d4062872b0b8611bc8c95309a61203d2a54c2db13e5529e23d85d30e6e181aa52c1450cc21ca41db87d70ed6208443388d725fa129c34752cf83e24b3aa51c81d098947968f289f2a943164413d4cbb8e0a17da272c5cb09fe1f5c3ed87d3104232ec41a84e5098d527e2e280c321215276a408af5059e270aa35d46f28d5526e1fb94392933159c38e54979b4a164aa3bd4370b315136a269476a79b4f34815548f880a3f12a40c2db05a226caa3cc1050592177ca1c5471a63e009c8e1805d059151b64e282db166951a603183f8a8cb07d41da47a58b8a0af43d28a4f8e4e293a9c5c5cb24e24e2c15e5453a61203ca3b0c03704161d84092543b83ea05f2a1bc2710ac2164aa1ac51d0b25505e28e941ca80f3efc7f684a91d714c8e2379322a80b3efc2088dd4a7ff3efc7f184a51d714ff602383d6a7f316b421253f18e261c2430053ef8e261c249bd8600a7db32c414d53df8c964f4e1ce86f69abb00646ae53cf8b161614835538b9012)) (q (ReplayFast.packedGroup 6 0x45d6339833a8f43041c1b082e50f4245d2aa5c18306f9124e28084ff09254bee0fc85390b424bec88d554992020f8447e554785ce0cec19c871123bd247ea93891e844315641105545844609c2aa1c93517ce25daaa0c3cd1f7d54fe32a86f6aa7b0f141e385d308f61162a9dc0b104fa0a62466c8d91a5e2332a9cc3c7079224dc697894caa6f22845f388b2aa6b42fc83a9533886a42aa2fcc0bb0bf130ee1e383c918754c8e99188e6aa633a8471f80e31fd954be01183c3002e0f1c0c9952d8176220aa95c137097d54a6173830eaa4f177c1e283c701b21182a91c3c3079240fe80c9039094640faa90c1db03aa06f247ac8f505aa0b3444f48f591360b3c47a551d878a0f1c2e98460a647231400e83c3002e22640449322aa370eac012801d0786005c39e889911ce0224462813b264701ec9918e0d094a3642991c3c91c651cf600e801701124a0439e87ad079a4c8c45a83c31c1a01ec46c5323879a0f0c1e38e0d20da106c456807b11a11eb61e183c5078e0f244a3894d083642bc83684a3094a120485a8edf1296136c5f387ad061240ba940c18525713c761e683c3078a3146840893b9c1a1dfe2059062875723ac1d585f987860f1c44143ab98a202c40c1893b03ba22bc2fc84630756547446945f99e3a0f141e3928b2546116c4b7896b12b60e2499143ab82de07d40c1893b03ba3c740c2896909fe1dfc3ab81d110da1f2c05886bd25023b6c16d82d5122a25ac47f91030baa1cdc11185f923aa4c7449583a9075615bc887896c9e3b0f141e380c3018a546a628d2b912d254840fb81bd18a225bc39288d303e6547405884ff078e0f24457952712d616e423a82db1e3a432c859891509c6106c940895b0bbe548aa93c01d078e1cf44ad92c10836252403d8e2498a3234c0fb81bd023a549c37b81f3078a0f2462855278e5225b4a92c64b0ded54761e283c902860514a8e5523878a0f1c05e84610836256a3cec0d90f3954860fb81beaa3f0b9ca804c518c5e192c4b6835118a23204a8ec92b17ce259aa8dc95b0f3a245289ed2db22795466289851d0b0a53f22b4c673067615a49fa551782fe04bc0de46278c4e125a9fed23b27fa06ea674c66106a24bf4674868e9cb30e2435c85f89ca3394472c54f7a9ee435aa71d25125b64c12a63c71d09da51b2a3dc307054543a61c590e8a8db188c24e53ef859e2baa85dc2e706813bae77584a521754f161c4931a9a77110421b8d3a86eb16bc1ba8294a75f507c9e2508785ae421a9c0cb0f07122ce297ac2d514454b8e143951aa5070e6c0e04bafa5062922571c64d0a8d2b1e5718ac7071a2eba571c38715c54a1e95b9429250d4b264d682cf156d4a26097922387360c52893c669028a449c9115287a1f60b12941c2d51331421e4c382db14913d9630f849c9e8f421c7b28f470a5a3d1292cd46d05ae0b54510522794260b545935209a56e43ea666c713058920b6666926d105947b6101805f078a00f4a7151a7859a0b544e84e098a4638228d0c2d7059a0b544eb51318c420c32801c61105c940062ea813e9fff0d244da4fe78546029414d46338a7e18ca62ecc5d07ad3e2623a92c89e4319f49d74e0985161772667c02b2505318622694da97e72fc48e6842697cb147428b8592806711040198ff68fe716c414e451184761fac03090d6806700cc3d98ec0832b2f9422687b5001e00449ba83fa806710e421f8511002200cc3da87f3200100ce0ca8033096e4022019c51108723ffc0578f89077a06540198c610a863c8480288550a9e1e2c667860f17e500ce0ca84a100a23c840198bf28a2306542578fe7200638242888051032a128425b900900663c82288cffb0a2214543da800f0872146c1fd844d1ffd413622683fa9fcf10fc8004e098a221454630d32d1bc11446288819517e712bc8014511832a128423f8101096e14423f9cfff17ca3fea019c101078200cc0fc885518c2348c3c5451188723ffc7909009200610ac307885509c24e020cac19500260f5a0cacbf3244e065408e80b100da38243f9856f07aa4d741eb851120052fce913819500da047405887f3200638242b783d526ba2fcc1eb47f3a316132c3f98e09a33640123f9d18b09823c843f98ffa832b4a7c6f040ed832a03b26c5d1ed01e132e6543877328f60a6a548c38723e12a1e0ba838b034929d6008803d241129ae1a3928691bb097c898489785ae0b6c4e34881854e3822428c4bd1a2902460489519152902460488a4b05aa266a18ec51d0a2e165a048c31d0e5e21441d388df11ba4fbca81888103ba034404894c1234d02463db847b27de540c39791d50b0e32e414585b3058a109c1118091099a19fa440c31d0e5e475446e88df0b1a3f9c797431d91022a64a8b889314ea266c54c88510e6e181423d872503ea0b541c48a871496140c062889715220b141118a6b053a02c41cd8a3502ea33d43b987750f8a1d143ea8ead063a0eca549c62505ed2a4654c838904fa0e6c54c92b11469225e39b91d50b1a161c4288605150211eca638a8707120e9c46f88dd05360a2c29488972206078433a8a9107c2413244bc58d297a225a440c99b15321c940fa888124b228d41c691a125c64bd46c58a92a4b3266c16d8a9505aa292c39b885111be23749448a7507124962944c8b9050e1b3436482c5044e) (q (ReplayFast.packedGroup 6 0x25dc45d83cf12de0ee44be8885090220a441092fd11c10ee603b952f250223ca0d4c0772a5e23cc940897d11760f3c1dc8935090a25940d4838509121af4a8d89808d7b1c9c4ba448589fe1224a93953d1246260435e8727107a1dbc47095430696256496788c2835301dca9788f3250201dc49a952f11e622ec4be872909fe0ee424481a912461af441a84848d7b172c2e289652a7a2602242c86502f613fc1dc848907860f1441e87c30f9a0db41cd88e112b24dbc975856f054e3a9a0d4d52712ca0d240d487d3076607d446143b9878e0f2435886bd182a25f21cfcf7711f5087e685905880ef30eca978077079e23ac1cf83aa80ef22ec394896302f61af400e8017078a0f244bd897f00ee20bc4378c731dba2214274813d12da2f9c465821f0fae1dac1dc953d011235f446a8f1d094e235c46743b991761ca41e183c50f5a2344ab183cd03e605ac3bf910e843f22ec39483cf043e1eb4468956303e64f64a278961070a546a10fc8bb0e52007400b821e80ef22ec39483cf003a005c1e283c90fba137c65a8be7027a232c03b821faa4e54f486d80891afa0edc78e81f3119d01de45d83c507920f3c26f8be7119613043b787dd0f861ca427f83b907860f1c3d683cd12e241b483e9063203222444689563083e12141ae81f302d601dca8892eb047e0edc02882ad0ab2087a65ac76f0fba1f0c45d872909fe0f3c1dc83c3078a0f1c1e484df09822f9c26a88cb0e2e11843d683cd12e241b483e9063203222444689563083e12141ae81f325d6050ca88823f076e156402a8077055a087a4bfc96302f607844bf8c7391761ca44b18731078a0f24417886f110a25b45f384d51196196c388868f0c5e31ca4b6c96d129525fe0fb84ff0e6225fa527c35103e652a24bfc1e103ba02f445d83cf07860f141e484df17ce1354465871112fe0f3480c839f037a0c24379497f919e249c0f9951092db22ec1e783c307920f344b8907d09022574a9e8ebd1afa25b24bdc3cf004a005c09d932292f31ca41a8929892eb170c9f2496392c625e41e7896911760f0c6be894d079a25b62bb908092c70f3c4b480230786005c1e388830e7a02ea4aac4812759246e2e185c5115a549c44f48f19d0a3a6c2518ea09177246ca9e8963079e25b44aa88bb250225c44bd48bb879e25b44aa88bb00460f0c00b88f1017602d49c9497187860f1c20d83cd20d9247e7068e1b080638ea48dcd7d12aa0f3c4b6801d002e23be0448f1c91bf249c03d88a091ab1a3c34886632abd233620584c8918b400430043cf879e54b2435c52f1a5a21021e7c3cf07860f2432a952a89130f141e486612ac110761c882e706190b6616c909087cb08448e343cfaa5e0f3c00e80171afa022446683e5118a239c44c88ef0aee01ec71d43e5919a007400b808909ae54bc43583cf1afa10741e183c5079204dc25f83e5091207c445b9427115112261e183c50912233a466c4d710d654bc1e7841d07860f2446f88f1117604dc0f883e5097d1076391872112fd0f96940841d078a0f1c4b881dd07ca16f4230896111a222b44ae894712c615dc03d835122190f9694088cd11b2107431788d5123e0f9465a891b116e15dc454491b8186246ca93896111a225744a382db0ccd246e48d85771221247e45d89630186247a46ad281119a25c40b788d911aa0e6c0e080b107ca237c4aa8975117625fc0a2807b08ee1d144c1c75301dd0f9600e8017011235f433083e5129525c60fb915292870e4c95a48d98a0213fc4b848cd8d621ae435b955527d623344a688b512f225ec497857722112356940841d03ee0f141e388350fa6213c8a9816f03ba060c8a588d52a4e116c23190db076a0e2449b8943149e250246ac8d1028a257220ec01d002e02246be8503083a233c4aa8953129622a44a681450e4219842e1846f018a07c435b88392296208c40492fd09c6112220ec3c3078a0f941f0841d11aa01ec45b9427117523561e183c511be1226a1388da883b0f1470d43e587860f144ba942712e50f3e1e283c72a7a0f3c44c88a9115a4a0426b88b507c622ca1e7d53d0a4e1464292851f078a0f1c1e788c5119e234426b928111aa23641f1c3e10836423a1e7d53d003a0ee41e18017078a0f1c1e4808909ae260c474895d1122251c940813700f6257c7128e331c363644706841f083a122424383e307ca00e41e79156930712841e183c71306239c940894d083641b471280790c663d424c1c3c500f6260c1f08e1a9307135c1e388ed250225c420d8e2490d754bc00e83c3002e0f141e383c911c2260c4799281026e25f425f862f09ae25644bb886b130254f44b288c301120f8403d886d88363852435c6610e4e15dc345886d10d6208c429937d12ca549c4919311118555961a89304919b0f1c1e488ccaa5b008c1e18017078e54b28dcc38b2371558e1e283c912522f9c4ae5537878a0f24a9b5543878a0f240a281432a85558633195428dbf1adc2dc86deaabf24c42bb8926922f0f141e4890d17ce245aaaec07902d5556e1e283c912022f9c47b55599d9e3b7c21a8ef08f4318643d055578e4a4c22aaac6b90d6e24faaa9c72b05a217daaa8d28f2609553e39286deaa9b106c89a493d927a34bc4b846e38d6e1c9437152dba5b63ab243bc34322ea21da99ec53f26794cc699e84a32661) (ReplayFast.packedGroup 6 0xb544634525804603d429285910686007400b87a88a4b225416d88da89c703d444a44c580461ccc2c891d4895703d446743e3a942008a1cfc21104e10b4639985910d5d0ae639991d484ff1cb44904161848636c207ac0f502c20d3444d807b11f505860b080f5003a005c04485190786147c1e2827f0b2a3f3c1a6839e84ff03d40b091c1003a005c044834300460f141e48347069a23d447b88fb1b9a2f9c39e954903c254720b0c0f5003a005c044827f0046149c29283c52a4e0d1c0f9834d230e23dc47c955b113623ec28180c508da0f840a2807b1a0a241439985d529ba37341d48dfd07360e7447186d1121605d40e887cb1cb24ae207ac01d002e022413f834302c20d1c07a954511bd03d600e80170112008c07a953709b60ae215ec0b128ad0ae6a938023125a2574339924312e60b6c8c9856f27a903d607a952700460ae44518925127219cc921846d07c234144a042b981ea07cca93801d002e02241e183c5078e0af449488a1018a11b41f082b91c0a385421b80ee857b007400b80892a8903d60f9952700460f141e48937124e22a44a38be70ce6490c28180c5129612ac4a981450e8a0b6c23780f482c309fc1e283c905a22f9c0b082bd126e22a4488894b095607c40618501028a1d143b88767105e059401184dd1292048c4739281110a253215ec161003a005c04483e30686008c350823f057a008c34083c30792374c6e58ddb1b36377c307933087c7007400b808906860f0c1e282bd1eed0b4e3ef923323050af6011827b0b22436a0b0c161113e01ec488416187c6007400b808905a6131486d807b098a22dc10881610b8a09fc451802307860f141e38f7716ce15bc35386a108c6554c4278857215a1f748e382bd23de22b405e83850712118446187130de513160118591276d0b4e1f1821102b605841e283c905a22f9c13f89371152252c061850105a6254c25581d10f56521c01182bd0b7a4c72169c0c305a6171415e87ab03a212ae0bd8175129a4a0447343e38686007400b808904e103d63a980f485a309fc00e80170112008c1e183c5068e249446f88a1124e24343c482b90fbe118c23b8d310b2224c215cc1f300461d4c26d892d0a0205143a2817b02ea24bc94088e484ff0d1c13f802309b624b446f88a107920f1c697892f05722434167801d002e022426e892b0902374a15cc023003a005c1e283c72a4e24a426d88df125a249c04483e110d909fe13f82b90686008ca8f81e1078a0f1c16888ac857309fc1e483c71a5e22d413f8343004619cca0c951f069a0ae444d84dd078a0f245f383e3115e0d1c011834305ce45d411183c5079254dc44f88a9113212041f0839320960ea425543e3827a0f241e38d2f11b207cc1f181770e922084271897712de256424083e10989138e0f9813d02ee1e04413954c87c7009400b819302760f241e38d2f06be0f1435989692a72048c1f08ed684ff008c1e283c917ce0d341e38d2f06860f8c223827f05ce45d411189031202465c26e88fb11fe552403d84811c3109fe1f183c9078e34bc1e28be711b2008c33982b9069a07cc1a3835f0686547c17385f9283204f48ba82110dfa245c3598977059e1e9c13f87ab11da07441c984dd12ce252c255846d09c64e2a3d3c2cf238d1bf601183c9078e34bc00e8017078a137437e8919122a1204044891100f60f8470c46fd804619cc26e82e722ea0844a8f813d28320f241e38d2f003a005c16791c70f4e42b441087d30dfa51941c2830f0d421ea6044827a8dfb1bf439284c712fa12044b743e385720d341a183e300460f141e3951f03c20b4401182e722ea0844a8f81db027a19cca0c83c9078e34bc1e28be711b207cc489895f12ca0b3c13f88e907260df413e82b70f4e10743b5811d02ca01ec4a3427f82ee09fa255c02305ce45d4108951f03b60df413e82b70f4e10741878819023a12aa1f1c0232a4e1ea215cc34d03e60d1c1a180230572549c1f180c512521ea647e822305ce45d21f1c7a9068e07cc15c952712520f241e38d2f125e008c1e2892709b60f8c49647a9868e07cc1a682b90686008c17391750446226a15cc34300461e2433987a928320ae23d4c0bd078a0f1c06180c505a2244a15cc0bd11860ae4a8e889f019e22b215cc789017a0d0c1e283c7113e22dc48d82b905a31db423042b98e4a008c0e683c9078e34bc067895f2ac62584a8f82e709ba0b440ed917512b608442409177105620bc3d487dd05720ed413e838506f91e2648680c311411cf6339833e8d6b0844aa346b3878e0f2449e45f9a38223e4173887683531ad4359878880ef131c0e591768047008c00b807703521cf42fc47c38cc60d24347407780ee06a400e801712a635f4477407780ee1d923d6c3c307921dbe7f68fe309463efa3b2c3c3078e1af67f58489a8ea3f521e7c6c5072a1d9203bc1a900ee22ec1e785270a320f1c1e484890cb20b4435e8d2f0ede251235ec5270a320f3c32c81a911761af43b7c6370b72434a35ec92312fa549c4b2897112b1122603b8c3b090a24fc0d4807711760f0c1e382d1121e549c6be893720de24e2242c39924ed0eae39886f480ef01dc0d4c3cf2a5e23ac1cd83aa80ef06a445d86370a4e14641e780770cb20f0c1e390b5210a10d486943b992aa207c44241a980ee0f141e481a917ce)))) (q (q (ReplayFast.packedGroup 6 0x25b633493ac92d71934320852892d31cbc482860492cf057c9a24965820212942474963895e466a4b0c62f0625257e0fa909c92bb0ff4698495b8e4616e47c449598d4a09ca4aac5b90be9254e05a87ce929b49fcaa6494b80ce35824a4c0b52291251e0c786cf07224fa24a2c18f0d9e4c2c24d8380928310ac2d686f4927f035c013493d839e05aa49cc39d2a7d0e561ca828f17da14a20a6c0b9016e053249bd34b231d24d629e825d19463102000c001001204a2498c601125f1c5c38686ae925b07e4956492b818a051403d844b130524a61d081c08f37158ca4c40558ab2015415383f10f36051a493c48119d1005e00b9518924b005c95d4863802e218a491c0171c11248600b950c9237005c9b046c7802e1b1a48cc01729f9062600b8188922f005ca384181802e060248ac01726f5244e00b93ce8cdb005c3364911802e52da487c0172455243600b94d89217005c74641c7802e071a464c0171191190e00b8642920b005ca084903802e51022edc0170bb5240600b8d8091ff005c79a48fd802e3cba47dc01725dd176600b85d891f3005c950488f802e223a47bc017235d177600b85dc8df3005c37c46a9802e1aa247ac01721d523ce00b906a91df005c877414d802e0532013c017004d14a600b852891db15dc98945f18aee11c42f887050d150dae3eb87d30f7e1f141b548eba1f62fcc74a94c891d30b0414e48e7806e4d6a472c03711c7184499948e19a9e36aa46fc20504020d5c8ba48db8af232ea46cc0ff0c222fba46acf2106b909461f78c9f04a23222303c7130c0d234e0ef871c8f5b07d43d647658e4a1d92468c72527891f3e1c687ce919f118ca7d42438482090a377c6c30ddd031e01d80c6919707d4a4f48c785ae5202461c3572a3d22ee6038c8286e304541b848b7896e4d7245ac1f52951052e0a594fe88bf11ec22f48b3872a4be2457c3d318dd22b61e98d1091570f4c6a048a987a634fa451c3d319c922861e98cf6913f0f4c64b489b87a634f244cc0170042470a44ac38b115505060ff814091230f2c888487783d647ca436c35124b5213e39493d8905f1c949e4482b9c3a352a414c3512525015e30f805690330d1c62f47df8e524e523e6c1611dee3c241278d9a80673fe40198e6e8f5b0b3c1db47ab8e62451a3d4c7db075d0d96017934286471864655821486430d94190832322951e9e06293088f133c8426f477183c20b2a3b2c38928c90ee633483b88dfb1c3496640218dfa0084a1646fd87363c0237dc1f100f2058a1b5c36b064d1ba61028203072a46ca373c6e90df61b9a225c3e110022074225870522891a7e33181430ed61efc433816724d21a3c08e92f68bf3132c08245a78d2e1a7c38e4525814e487a28fc4a520711466337856c89c71c9463683b0898b3f6c7ea842f1f7d0f8e00b86c90d9a53621e2cd971bca186471c40f5a3425272046d22705b60b5c4de4025a10e2eba011c47508ce264200ec01d1bf6102c823401d880a100c7014017804a178c07a8023003a005c1e2876505b6436c16b88a92a4e226c26d88ad06b622cc044827b07c21a840468dea878701ec984408d81ea008c34083c3078a138c9e6860f07c640447938031011a4cca1f1c0f50786101480c43c983e6479446b43c78a760f42045c40b2021009601283e300460d6c04583c712a609cc26290e0878f022c1e38023004a0d6c2fc80f5003a005c0448df2878f03d41e283c3004600941ad90110116406c2a7823f0d023c94a8585a68117008c01286a106b603d4a91808a811b03d41e183c5279a128c271408b804600942c884dd12d5009600e8017011a0f8c29286fd004a022c1e3801d0a3e08ec28c8595048d0f1e00e851f0476228407a877111ea22b487691030a060a1c05e81dd114622540a181f302d61d9c3a2817b0f11022e0128525003a008c1e18017078a22a404583c6804b1bf4292801d07c6008c1e18017078a022c012892705aa0f1e1e386ad1eed0f1e07a8dc6804b005c00e808b0dfa14941f180f5078e0b546e380230d4a005c00e808b01ea008c01283c3079207d426d84dd119e252c4a48b8902d619a46c7876702762074940895512990f1e00b801d01161bf401183c3078a0f1c35682d51eed0f1e2928017003a022c07a83c3078e37a46f684351bed1bf629283e3120a23dc44d88fb01ea008c46381f109b654f44809549224d0f8e011835707c5149637e88c70a4a233a3b8d52711e91bf637e88a900f223ea37ec07f00f6226a1f1c3e30dfa241446d80f5003a14641e1851f002e0f144a9808d0b2a01fc3598de88dfb0f8c01183c507922f9c3b8873d2382549c37e477183c254741e283c917ce1bf68cb80f5078a1e9c37e88c7113623ecaa487708dfb03d41e282d51166225445686fd11511e9e8cb80f507860f145a78dc7115223ec03c88ce8dfb01fc37e4789a57222d23b8c07b1bd50f8e1f1801d002e22dc04483e311b60f141e48be701ea008c01283c3002e13744a9896b09c601ec75e8de92502129409d8ec28dfb0f846f543e3803a005c04483e28d6737ac2018df48bf303d41e28527880a104481344e381ea0f0c1e283c92046405c2028df0895719a44aa40f5803a005c044802309561a8427180f5004613743d688d28a4b01f444a44ab89c612ac1e183c51eed138e271852501ea) (ReplayFast.packedGroup 6 0x37da126c24d25c12a7e5888a9e960f2c1c5264b11871a0e1c5884a9f953e2aaa8d4c2ed06f943fe0f78e26a0d70e24713c72521fd32463928c9122c535de6838019283535c6058906b1c290bd614782f507012b7e29185af223a1c72569c38717492b265648ad327862b7a21bc4371ae210d46bb4437888210dc7134f2f81560a5250ad1a91e5e46dc50a5227822651b28fbc2571ebd3c267159075082242f277cc2eb11ed36ce17591748cf319e438e40178e66005a6cec1611e1236741258ef8848717549d5416182c2090c12b82551b6547ce30f83149ffb10c47034dbd9ffa36f41208da89bcf379c36e93cca3b304bc09a8026a3af101c71051c7828a05ac22587669e771ca41d84e0b88123cea6eece0b05c637728e1d315223547061088237232b0fbc8ca50218f3640828d9c3bf25f546be1a6834f1501094e2978252a32f102c6d341c19e0206fc0e0803f030106260c484f6a3273cdc8c7ce0104be415a8b7d16f1fd12bfe1a38afe97db2fb4978518786a252928bbd4c10cb145be6ea840b1f95455e0a288289cfb22346e54d19944e29343e78a46908700bc68c440d9cfa1034209840f203510366f4840d1be9094e1298842a293144c28e8658a14f104c6d15097880e10246d54e1fa12e452485384131c3d452620384091c81259e0168966a28f10a473d514586ae237c89dc733002e4c3c30086af0b9e25aa89cc5450f6937f61bc8dfca243054c33e90baa23b157433f4dcf880a373a51bc973146d44466cd840f1e193c3e6cd8f0f080a3c325c6cb8d15020d2453150ef80723a8a53eca69067928be5418a2f0f9e29f2875cea7067943860a1935925d54186502881913bd3b1e6c7840f1b1e10248348ec7094e418286dc1e10c120b22848c99f00f62a82843c9c500f62c6a83cd2d122053c9ea608f26a0cf419c1384ffd84ae092c77f4ff9a3624c02349c7270d25378e6f18ffd080a3fe25c2c53b0a7e2e147b4506f814e1182835d1db000d419e2b094d68e9b057c3a6504f858209c2825c67d1205412636486cd12413cb61d1871d22763cb2823c133004d410e3889042a05340746fb84052051410e2d98ea69e9f4d4425f482b90564e749d18f4ea0731cbc3004e73803239ca811c623231524c639989308c0f1c24303502192960ff280bd0d9046940468ca94d6a01b198c9f04e7f86ae25ac3574db180c208ea6b7c0191b6126ae73f8d6f082226aa7f8c4db12960fe27e7d0fb11053d16339835704fd3ce64c3834713692c1e1a38b069d0f465411d4e7f9cfe3a1c2058d6c9e6b3a248694f2f942a12a48d449dd931a0d1c4ee4f2d8d9214a26d8c00f1b6119e693a86790a513c9e31184be9e4b1b342944f1d8c463b86089918a9da73b4c7704ef795160d1c5c84ed98f360fea6c3cd871da2364c2028ed89b0f361c20884031b11361e6c3840b1d8d3b5e76b8ecf080a364275ecdef206a102c8104ea78cf619dc2944a678cc6299a74ac5ad0e393a364b583129d1312a48414e759e4a3cb42018f269ce7007c0aa4dfd8d3a1aac38e46298c521b426a5cd4b1ce637f42008dfa9ce7102420790409cdf245437a4e599e0223cc6f24de79bce402c202900c9c7335ac73984051ce9387605480da9c332d1c1a38a5c9c2b1c3c38d86009a9b4c9c8338e110806387a00ec01d1a9a4102704d0fb1cf538166f28dff8e2209fa6f8c6730d5d37b678081dd03ae24440dc41c79e021cbc0e386009bcb192c6efc72d0de1373611d818111de079a6d8c01b122d367e26c81049b2f07740eb81bc9b03134438e4d7d8e221c243574d61a0f235846d084131e893586206840f1b55353ea6086250629353682784111bf90bd617a85289a9741246ff84052085350679c84111b3d34fe020926a9a7b0d549b84d3986564dc2421c04f0aa2210a697c10d004d10b6363842c9a5b277c1a48a0499c7338c98c4b978d8e13d2534c70b0e2e181207bcb9714d203da68ec29d06e60a8a351c6a30b2e0d742ae92be9a2314f477d4d05a6164e3a67bc2cf13fd33a61678af099cb273416689b8885b16b421644f189e2234a65ac6c709f50dee1bd82949957165ca688da507460a52651c3a307c61c7264fc187004d15fe28686310afd325e1ac92a6843308645d844fd8abe494a211c4230d9613f42304293a59647dc8bb418b8526062c92a4c15982a095c12c8e4299071c744a58e8298e7183c4b24c6f8a764762636c4a9106245bc1e34c5f9d1253dc85c4c418356079a50aca151de530ee05581e685b303142e182d8982b3c647f8825f1bb5240e1aa8902980f10a421385ad09f130161608d0697e719645f7861b0c3a17ec2fe871c97df50d432c4bed868634e41319138975f1c849e34b8983de0e1c6a691ba969f188c88e466592960fea263c0b30cb1121e2438665098d2b0e28e85170b2928b63c6873f18b1260e29d8c048f4726945034095812a07f402787a311010ffe2af83fe86c315842ca432386c20c8a4c0c53d0e8525fe2bb857b155125f65618ad09257100c31947fd8e2e4c72275c3a30e621b143cd444987ae0f540079120888705dc20d84430ffa200441284490e0613aa3ccc1f112551326334924112da132430c8799028d25ee06285cb059e0aea4bbc1f323ad25d6397860484a334741284973871a0e245164971860e53924b7c5d91249)) (q (ReplayFast.packedGroup 6 0x49c439481f528020eda127c0a71e81022e04585270d650926301814b8e6e008452385910b0a162c8f584db09ba1a6473b824908f617ec651824f074a45d4a6e86a90d8e41c49fc83f30936052c0c683b9270e4f5c50a8ce51b9d0ee605887b9270e28bc1a6926a849f47ac0108aff23120f3468a824f21fa3ce43638627246e0ee2124ce77148e164426d858b0e6e0084a5a8605220a23dca1c9227016236cc8c48b670492419479c8a410f3233a2838c02120e139de523869909ba136c2c2858b1cee11ec2fd939d0e6e02c41c180a71d3220cc8a78fd70a46234c27c9191000d39de9db8e76948f291c9d1827127591a5634a934aa7474e8c9ce4e6f804239ba9d1ca4704e24eb49d193b78e6e18142e791051d3210ba9d6c8712202137a5c9c34717254dee26694c69f73038c7064a47948e3ee47e3c47b244d3ee613893ad148e11ec0b094d110e246bc74c814b0ace373c7dc90ed050e3ffc14b953f043e02e454f4fb9a6f64d2a6e7cae528ea3ee46e78fc6a75b291c13893a388f653449d0ce990705291e1388a471b131cdc8829226948f058426b94d10e6e1814882912d28723a6421791af269611cc5b38e2300f64192522c4011b110ee651d8a3d148e0ee45224fa195060d1c5c74e61938e0e244db4dbb86f23e821f9c73300421894730890c82a305441f94db787225252124cb67049e09841248dbb080236da710c4011c4141c68ba873d0c4a076c0ea81e1121a16bc83852f788823832837c0a120dd406e05792f69bd306dc90f43f381ae0fca6b5c99f071a271a588cb111ad5022e80d808b1bd10c4631294c106214e7680c93959cf2110481e456d8e2215b29c5d36912314e1e05c80b7121d4df6a0f80baa0cb40744c347b98f7241929bdd01d06a216ca935cb1715422c7483287ce9d033a0493553758c46125a9b0d4c1248d1a561a6834f13350d4e34a835312e54d6e147945ea6630a4405d5315851e14a2642c30f190a0c5a127c24f049209846da424f9b96093c7b65065a7de26e280ec2cf1471405609786f88b670b3c57b4291814e0a442d94fff8baa24927aec00f07f929de19a8312946f4c54105442f885e40747ae901492e725cc51b838714ed2c1e00d9330868b0d145834fa18b5e1b422b3d4db0acd397e7ff89c49b3b530c0b04d999b3648d46e547cda0ca079a0b0c7cd1b3a05846cc44959cbe12547d04d659d4e0cfa2b3d10107ee35942b3833ea6b3177c06c82caa697261c1a889c4a68b499429445118ac214429a1cf1304b63752998c01903224362997cea706754c9e9fa87eaa08f0774165503582220bda085c10b27ad3ca60f989f2827304e48234defa06a37bc12f8f28a647436490251df8bb61162891cb1d07122c2287fd1df07f92eae1c690fe919f44fc4679122958b2b141c6838717554c7e1c893a0a247420c21f8e849e8317fc89194289c5338a47a04a0988ce11d45044c7f8e7631fa8efd1690f3542ee17391df21751bae3758da4a62717a47f55311836a06bc0f350438e2e410a980c111004d489e7e7829c9da73b4c21c84411d9110962d48424a0cb13c49134fdf8b5210aa74acfbf1fd611047334d339a6642022d4c5a91d293f5ea1490649d0f53747434fd388b6116496f81d703c20c92735d2b7186d399621f84311d25398e7328e631fae39aa731c43f0862398a732ce651fa610e47ef4fd788663f5a97dc47108ca2c82699cd3321a14be6381924aa0bf11349ba905e868b0d341a28a6ca5ef4a1c59552f1a9264e3a832c8330e39239647292351d463c1c8328f1886ef0ddc646cc8d05ed4aee14592baa5df0e7470248fb8ce623ea965d2ef25962922977c34f2a11165628d85150b294b8618282a2a36f060c7974b2b97e2504c9c74afd8e2e1c4c31685da948329041a38afc961728f41c48a4c95ff46dc57f4ad796160e245954ac5958a0e2456b497f92fe2b842be8aa6a5a3176416452cb86a22cd28d7d1af265d4b1e96a88fea57f07ac0918894a57708bc29452b98e4a1e9a2bfc52f0afd328e3998ca292cf129c4b349278e52249a3ccc46d0f314a6639092988103095c0404c6d807231b23e1c7290f8523b639388ec924b4c7c49248638042218a491c51512454ac61a893da919319f446448fd804223f22eec0210bb9108e2eb8422831703440c5519584224652957c34d29654ab60f592aea5431c949c35299869650220bcc1fd02f10206017808085a70b3c169503787164b1a818c38b256123ee9f388faa05b12c49ab442f885e10ec816442fa06210bc81b42f5830e0bd28d3c137243d33968d38ce491cb3f147cb8f0d11ca3aca672c9bd059e2bba3dcc2d519c90dc61898371062d0b8e10987b905c54a4e7ed8e2b04ae3d52940c33d27ce23ba875d0eb04020ce27fccff90b2d39862d7829c909321242dd443d887a39ac7308e64887b10f47dd84411fbd10f621f843d1f8549fe14e836f054549d687d829ca4d72ca41a88a42a48b1c84922490fa7ce243a49ac60f1269496e5e483511505495600d9184a487406481284051be548ce84290a5080a38fa915c351069229b2495cf2b20324094495903aa05f0e746f2429f873a0a7a1c1d019207a10d481742f59e020bd41c15033a07a406421d903295ff2bfc52151b7869a0d145324df795420e3458e482d8a9e20b2588cde90882) (q (ReplayFast.packedGroup 6 0x3f765668bc30f9e2f1a7e4c4311fa931ae7888dd11fba23747e444498892135c635543989ae2ec20c5c18b004d50d67af840b1e9950b62f582dca79310e472b53b78bd638ea129c02d04a53b862678ee0a4e33fac36e8fec9b7718946dd871c8f371e6c1fe4d6d9ca2095c21bc4371ad9333e703927091a73efc84085eb210513ce70690631d0a4204667908286f7113c05684f311a502ae05588d30b5e0dea9dac3cd1c19422e24d8312a0cf543c88b4ec3a0ce09ea5c2cb852115147e80c851f1d8513ce279842aa6b73cd477846798cf2135276ac4051da930ae704829c98134e4414e4bff981230ac4718bfe8597041416593592871033629d80cca5a33a74867844121014abe36e8d4c9ed314f48994defa7b237ba296c5330a5e14b47b443238b460c8a65dc57719753ff658c85b9163939f60f3811106ed38467e186331e2d2d3e147829a893f2d3c9da849e9c1f1c049224a678cc2299a6dac4ef084d15b6378856d083136867fe8e10911b39f44468da1048236d23afc7ed0ebd381e9db8e0e9adb384470384391ad947de11192b6a2d73efc3198f12a263301c27b505da3a636c41624f57a85a12fa716c3bb077a417270ed46b033218dc7224defa3ee38ea64fd19504790bd600f82f5052903be0f880ee85333a6414c438f86fa0e3c64f413182621be2072d3c9284e03926bdc25904ca35ea6d3c2bf1c39099e898831684bb37bc1338e2d04ba369a133c26704b63d5a2c1c5330b05250646f894084f309e48b5491ba6d6246a1bbc0ab06ed23ee1ab88faa54300849684ea78d9a4d6a00bc521002d248e01089229cff0d540474d2f840a34ba264c149099137361008dcc8d3f0d2c34f46a38a821a8a2f8c7270be12fce0f792ae95bf16ac56f49418ce639fa04ac54117e500ae01580948dd3029c4a043958dd20e522e0c1f3254116fe2df85c10f0d318e631851723211dc61758ea7067e17643b84fb99f723a12a16c1bd02fe061424f542781d6039c6b95417823227ba8dec7312379402e11191009fa7147433b93f49e93128c7a44f23a5aa08b438b890e8df308441f786f88cf31c2c33c49f994720d4457b49b19e4648d480549a58db602d444e445b934a27e41c389b088b3116422d870d1fa5414e16d9052846b3a443ce8234a5eb282c3338990979f4bd423a8469179d4bd650d84671415225e44b92f5166d48de8558f551f2243046738ee681cb37540728e66989331247f44c6398c6061491b53db844a4f6aa08c22511fd31266ea8f1318923f2aa06c8ff04795026137808ea80b06cc0d69158a8030c94230533b80264cea9fcd01309bd2836238846508e628323e6c4cf099a1f327ddc4a51f754d1e3318143268d4fbe14482c28f4f1e9c5654fd186b6023a48dc0211a26246a6edcfd1291e376a9b8c5dd26e14fa65838238a7cf34f413a41998332520a2eed1cd0bb94f96a3c80d501b20fe29f0c38916194b4ea028fe88bbb1774a6d851325a54af61d188bb153d482626b92bc9fa7075c2844f67870e2e9a6d7d38f1fa53056904938e97eb30547b38bf51b5d0b0e44c82c2a7b70b0447f53ada75a3ae29ecc26504b236a29eac5dd21710a6687d8298a79f02d454d53c99fb64f1e74b80e31c554f1655480b513894ede13282591b414eb66c880e31c954186830898ea747343ca27538b95160b6c4c9538397c60b6c512534b85f6504a9a2d2b708f9495e92b82d505ae280a98ad1cd17e21e72980cbbb05b627f2974c9fb08ce280a018c031007235ea938cf0d1f82097c6e5526f84220fbc10182bf044a0a24980525d816e02e4013501584220fbc80a4d3d9a7a42e292bc9b905b62c6291cc72b171148de8c88c630a3a32d22eed1cd29b61774a0b82c2a3e7088c13a51e7a7063c447ee825f1ba1422644c90d695a73c4c7f4825f1ba925f64be838d15a524fe5e3838d159908d685c82352756018423040d381a624fa838c5db08f9403623884731385138e1c484e28f131e241ae4d2599763ca2384c7091a493d065038475178d39de31191909c173804822841120ad373ea06930c8f4338cc6f08e011b861e847124db3a5d22cda6d1d0d12102128c86447a392e62a7c03f80790f4530ee61d89f294f729ec58a807913f9328e00794ee98af02d40784c518712492261dd1e70be519e638887170e3219e210cc21926a12bfe5d891f3093928d61a78a3495f7495c91c906908164222523c2cf153529061e68ce4945f242c8944905920a18024d5ccdb18ae038c615433ba4de4c5419d46eb88aa199236bc6eb23d51ace7f3921e8c4f3efc6ea84051f9516b69a886cf1761149e7b682211f6d106647986f0881b252c0f3866501a6009a1fdc72f1cdd0fce58d8afb163a2a848068b14877302a461d433ba4de4d1213cc2791c16368213cc401081e368a127c6890a5e259a126cd4d13561104628424987ee0fe428d86d68297052c13c814b004244ec0a5930f04921cdc0108871275a0cec175938a8493052c39b824909b60934206808b08f650e4300424da73a052c13c873723aa02c412689b9147e2bac0f880c3049e118c23d8b13070610643dc925d24e1093e127842e8493052c124840d011611ec9ce83831d32453c28d85ad07ee0fec2658d8326d509260a582790e6e4754124846308f61ee41c1824d083226e458d8b1315d6) (ReplayFast.packedGroup 6 0xbc01b8d8c88df00bc10589090f1611bc63f48bb89ba1662428c23f011d1bce3568312841b00ec2998259041a49b4a31464f83ca1c6c230464989963a6a2c1c737118913ce52f82cf13390c6e0f0833d1b610b2e082935928d20b2a163d1d3058e423411e427fa10638f420290a284a33e3c6e184051f15078e57e846083b349c47d8414f829e0ce2063c3511551021664d87b31a2a09441f7821103c60e8c0f2870f03b2010c3248f0109e6021413f835b1fa2136c35684dd0636193c8a0812f0a122b5c0638e5f18c6148c0538e99004e113403540c79a2a0fbc2c1916d018e368a327c7b31a2a1924042827f1fa21ab418d835b04a21bcc95e431b87de303c68480c7198d09fe1d183a7063602141d2835d07de084413f82752a0a32c4324829a84ff0c6c38d81e50e1e07642848c6908fa09fc23040858c9202c43d9808504a20c3a324c1b707de08441d2864909ba0c1467c8871183609c2324c1b70c7f31f490f458399b6128c66844f3847e023c45d431b8e361c3c30091db1a2a09fc69a84351aa909fe2929391036e0a6a128d37304fe0c2c128427f86124c8467d8c8907de303466280c710a1094618192db26420c2418d82510e2a0e8c3878719074e13cc13f864d0c9e2a7c324808f0c7e03d4669431b84a20fbc1d28c8b1a1233cc66e8551235a3ce418d8583147601ec0478c0ea6e74b6c0475321a5b61c5438783a7011e43cc350863f0b314b6e96d86a109760c242a083ef04221c64021827126424fe40a89356a5b70c2496d532180864cec09d52dba7820fba94bd1f524ce47f2945d2970529485e25c929ea3f3329c8f0c05d1979472e99d8ca727ae016c02c81f71881471ea1f85410c3e23da81ad3e525bd24a6088903512520ccca0f519183d64fda875c2eb1fa521ce2d792530d521b1c6dd90ea8e831d044394ce18c1e3382899c72b0692198c99088b4a1cb106470248a5914a0c5432988fca11b161c13d5049945e15840b04c6f895231ba69dc26b1a751d3612d874ca043461413591cd24093d762a091ca9cbf12cc8c84cc38b3246c40a54367805a097c66a42e586ce0b92638c0eb18e116061c88c14818f1544063878d0e7e1e2c3cb853f0482104466185811211384601f860c9b1701a48264d2584da023a516c533145a3bea638c40922651bae082911726e106d60da86eb26211ace18286b2986b0b6c6c588b495cb4e1c872833e8a8b450461a8545096e19224b7c2bf05351066780872d0b12163c20c4929804e08a417b4649817243c231fc3a5061247040a543f58612052a1d0d1b102ff023c0a541518e620fd4010815122821a84324863f12310546945817f02a2141c39883a118e206f493c80ab053505fe1fa8021251605442838731074224a405c91d5037a1bdc737854123d60c742b0817f12dd12262448ae51c2128de29c8a3691e7150c8d843f582a20fd449446e987aa0f5c2898f5c8aab0b2c3ce43f5a516349401081510a0e1cc48a08555074231c405c81bd0dea1ba40ee818108c20fd432988f29b0313448104d3b8a860d82692c47d2515311601e91e097df1e749ac85df1b0204125c1cee103cd05461d082a307424a2c2839517026e04d49ef8bef1e0206ac05b90152476009c5c188f90296137c0a8847c97df0c248a04be78ace2f9a517c23f011e2fb23d3c7290f4d1bce38787150de5270609a8048922b150438e891522ed26d623d910492ab0b6c23b85d092830ca410892b6920b0b6c65d88b4907341244a0482786aa4462411c145259d206e0f9866106a2308a402c0c5238d200e2e1846712a919961a88d248ba307c403d872906a252c4984444b818a44ac225875281e717d43ed87591012485c07944f3874a21c2273d2db1ce107061cd81c0833734ec0cd8c44895b14f429f901e870315045f740cf887610d48464087819e26fc04384db1389021e39b86010b9e17442de930f27e2540c4d9860308f626ec06789bf1c2a0e044e384ad010e2702256c7210a06118c20d8ef50d6e200c4048839104e198c8fc954d09ce26d40b7899f08fe2f9c0fb8c82810f26e426b89bd079a12b44cf818503ee47f4332907708524ff47df808709e512b64dc83cd0c6e20142568123130d201640d87dd2aca261a1c0c021145d033e01080cf138e1cbc48240cf819e1b4c1c087c18e6e1802067c73323aa26cc30085d31376033c2e785bd002e180c23189b9100a25044da43818b7a271c30193f10f820e049b9899e8f8327142e989bb0b7a208a1c0c9c50cc21c8428087c110721ae44db8183138a4fac1c989b51cbe0e040a49388a6e7271433087250baa26cc2e989bb0ba216f4280930f26e6520c41c83431cbe1ae49d993f4a6e7174c4dd85bd0c06208e231882310124dcc4dc54838c06118c98287db101248a41f089b8a09b157c82653f9a7f20222a40c6a101294d2e182934a948329043dc4cf799ee2d6aa3ccb09154226e48188b1ca8eb294c167898ea8e313741ae400d9c6600346b94dfd86ba37f417b4e6993d6289440c899c9c9b01ec4e34d699c9a35a412f8e68846b3a4411a937b09a93dc67088f711f855106658931f06b94c4e14e938f1105475eaa88a8691033dd44408f8aa18b101484950a9897e2b1284cd5070f6917be2f793129c87390c20991d69c8742a42048e429c6338c4862840b2131)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f92316c405288d13ce2a191dd0545129e20c8f44882b3c0433995472a521bfc115864d0c823c921f7c3431c4d0f1616d8e70874f183c2538c54874b07c48f292ce8747285c2dc8a1285870a1c1be81dd0e81093e003804526f9087611282c283f74bb415141e5a5f63ada0efcdd91fde3fcc7f2824f1d75066e0cd8351069229920cdcb931519021694e88d6800f1bcc00383ef04220e8c1d3808504ea476c14e938f0de60fbc108808504e20d6c003827523b6150c2b7802103be0a8c1c281e50b0e32d400383ef04221bcc042827523b6515c687856f04e20d6ca2e82a3070a07942c385e3060a359c1838c3d0a8600841d38cd30282066c2508715074a1c64257862d0a5216740fd821d082a01ec4d58c27078a212220ac9eb213a289210eccd3074e13ca0fdc1fb043a0fbc10886f304e20d0c13a856f03360e9465984d714cd087666983a7285507ee0cd83ef04221bcc138834304ea15bc9bb8463047e0e9c669814109420e8c1d281fb17fe01ec4d789d913d2287c5d69305055a050c27f821c83f7001c1e583ef03f61c8484e83b310da1f5c32e865f0ff2219c20a8691077a088431a8c3e83cb0e9c66983a503d251cc72281f3213902169bb80070e36079469f864f010a47743678c1b0a2a11f41cd94f522861182327c0071a7e4ddc38d870f1812193c9a787c78c0211f2379ccd3074e03d436780070e2a0e8c38d870f074a180414e854321ea43cc0088013195632340cd8007096e1bca0cdccd3074e1f1c07a819b000e0fbc108929f04e91f1e70a819ba336001e0cd80b1000d066e68a83a3074e52540cd4007810a001a092c0ff0249179630f8e8e8b9b057c40f459f8ac24c9a2acc20111ee17547e98242856b132c60f40cd810e270a064c5350c2200b40668c6f17ee1b6436a87e101921f8a125c44d1d3107fe02885590496319a064cc6d130607ac3d88fe102ea33c430880ff03fe12a401c83bb01920db42d18787013231042a592308133013404c87388193198c0a180ff03fe00e41dd87c90f961f1c3df886703a220ec66f936f0192152c2f2859f056a173266ec17526364844874887f29f201340e842b389520aca663ce4d1639322e6d98b1c92e725cc0918ac498f70c748d88ff9028207849504c41aa2221bc9b74b15962a0b544fe4c1985aa414a523c2d5148d2d5e0f78be8856714ec07f8611056529164dc84691625033606683c6936b533c4d348df91be103c76a48df948a3632424c535109218f2453c331202d216e13f8e0d088235ca421c84b1115107e74e843f077e42f40ca90a0819714e406543238a720c8a1f3c25b267d0efe7af853903f242c421c84350b420efc8408e9d008a48ec3d984a1095e12dc9a48eef2192434401b88550ffa183c3c5841f0f0e203c39c848f009613041f390992141207e99f80091085201e09b8c1a8ffb306424843998c960e6219dc8df067514c629894628aab03642aa47b9887654ca377c7310ddd1dc639b89b486ef0b046bb4187830e46a2056c0ad1b6901860308da6822b04541bb4707877e38b2264c1b1010a31021b1c4c925fd0c861b18320840b08143b846eda6f6408a36bc6ed0dad1b3e0428d708d1b0d2c870420384064aea0c7c18f0d9e517a2e0c47508d22ed2274c4e9103e4bf21ccc35b073a439219dc67312050506a2687b919b604d68bc8729289a1ee480087370c0a118c23d8399067627344fd89a70a06172c0a88a07026a280477a86b7100e4f0c645870713da05044ef433b873251343dc90010e6e00841678ab102a22d8c663839b1696060c2c1858d0b0e0cea1ccd44d0f72400439b860508f6118c2e0868d059e31ec05a8b5716ba2d8c20d858307322d2c67a921524151a36a2687b920021cdc302846308f617044e68a0713f6160c1cc89ed0d1a4f0c500468da89a1ee480087370c0a118c23d85c119a2281a1ccc3991cdd170609a85c1139a27ec4a68a008b830e341678b5710b62d72168c355083905063308355276233da09ac13507220e6c3dc944d18f6269c4f686b902ea05043fe835b09ba51d416889fd0c5e17020a0c135072231ec4f6839b134e07bc3dc944d139a229c39283850e6e45e4a3a83512aca2e2434687db0fa60484318877b0f8a26d49838ead13f605048c841358f72513466e8c7b026a273266ec59106b6058e13d91f9054504d663d87b9289a08fc8bc947503e60d4409a89a7071a4c1434687d70fa618d43b587bf0f8a403c79b83550412277c830878b24d2050c48482a70f62058c9288fe0826b0084a7a8e5b023a04dc09a80b713fa137c825929913bd31ee1678cdd19a22d8c6638b4b128e2cf463d947499bb1ee4a268cdb804216441ad913a928b0e5c4a24cd1873a1eaa346c38d0e524c1492287d70e02219c2c1856f0d19331ea3a87b9071245e40fa82cf06a231eca278b3d0fb60d543bd9485156233161cd900e98f745e41678c7b198a2d2a63dc14306a20b3c63d8ab1260a0e343eb87db07221efc3bd8d95262e0b7c0bb941316b931ee16781f503ee060c1cb8c7b16b24a6408e894298f707dc63d4cc5a91a1ee264dc60328c2161c2944c8b8e42198c3834c89808606dc9be4c7fa8722fea607ce431c6123864708c0f212e429a607d1971e9530366069027081237d2606c407082637aa56bc4d127c928eea1b827a918b) (ReplayFast.packedGroup 6 0xf1c5b884230a8a20346178d5b09fe1fc22a2c3c70a8a0f1c8ed923b095e1d746a28d5b29ce205c3ca863b1aa51d764068c75078e48ec4098c9d078e48ec2578d5b1a8a00dc3ae81931835204e1e38d5b09fe204c60b480d8f660f1a264c5030a0220321e3cd1709920f1c4548d5b0946355c6a28c9d22c21e2c39d83eb086a2872264cd17078e32746ad8d5722c21e2c91a880f080a34aca7388a91aae351421a8b6f1a6d0f1e68b8d5b14320f1c2518b6b184235149608e1100b6016426443c7943200846ab8c21078e31d421a8d37014e14940d581b1025e23e21e3cd571152356c01c84351a6e029c82f8d2b078e354c6928cad19261fd43ca88551939287669b8b6f1a5528662118c4e90271ff460047f18ffa30ca2a2c4a12475108e4548d570882355c68b8423095e349a211cde51a6e345c6ec8d571ab606543f885451026135c21148138a02466c94f8c5d1a9231c460e44238dde355c0589275032a02c4280842308f6204c50c8a1d0b72286a50cc501016a2b742dc8ada9027438c0fb94d48a8b140c27f850110262f3423d8bdd143216e405a8bdf0a8a2b62409cd4509ae31723f8c7f11026539c6a24de58872355a649c5030a02324a6eccdd91aae110468b4d278a063274693911e9bb312846ad8d570a061ecc64e8c7510aa349e21c878b1a6e1cec0ca919b253e34ac6a9885d184131c69a08d268ebb1d74a734b839a36102c6094b71895e312a5b7c4cb04910f1e20183c716db44949b14b6b895231d25b2c40326c50fae281850100a210141f54b5984ae082a106c5eb04192d362d7891c967f0d345414aef80a231c2559c08f198529561df90c28c0f181c89449d18a2a148c56f8918929713dc228913090af1c4c83b91fc89db114483b84ed08fa302438e87c121da088c88e46a99a6231746bc45898b120fdc5c1818322d119760fa94528bef1e7432e458992960fe22b3c58919ca159c1ad856700421624a35913b0b12159c2f9cce50b2251aa2c4c9d114aa159c0108b6506862d641a3834d167e2bbc3398b6b16da1cac5b7856f0b12163c2f98b7128321aa42de85f710ae2acc3ee94648be72dbc2b78b6b16da274452a8b65069a2bbc2b38347167e2d6420a8b4d0eca1f6442985b90be52dbe2b38a5516ca0d1c59f8f4516e22dac5b6872b069a2bbc4e88415169a0e243b286b90faa21345b7862f0b721b825b7c56716ca29541a38b3f0ce60d0c39a86ae96d7159c5b28a55069a336c5774b5993a211cc5ac4b6593a229540f8856716ca0ebc3eb876b16d52d965b287d70ed6274452a856716d72d6441184db16d52d961c289d114aa07c42b383b70e4a2dc455986c51bc924f649e93088e374004302456796de27445ac8a550ace25545b6456796de2d644e88dd916ca11b452a85d119ca1c6c39b900106a24ee45b587290042160c2b7858722122cfc33e83551192159c5f385a920ce13c465a41c7873a0fec0e34ab3969a2acc1c4815116e137666ec877116d937ae39b86049bb327445ac8b6f12aa29526e6ce3d276e37526e3c6530c8a23f2436c38510d91d4642e80510ea1370e5018a211332199c50d4d3d9b8e3e942058f9e914f09d469e827a800f001c4534c89800e3222439c00710e536ee00393dc858f001c1634929800e24a26dac007239536ce0039404836b001c0da4d81800e3602622c0071889369e0038ff0922b001c48a4bef800e2fba6d2c00729011e6e003879a9b47001c6fe410b800e042a11ac0070469364e0038ee09b1b001c6dd4d77800e3b0a24fc007093d35c60038e7c8f9b001c3e64d55800e4df26a7c00727d134d60038e768ddb001c3764d15800e4dd236bc0070dad34260039360881b001c2064311800e0c4267dc007264533e600390fe99ef001c8114b07800e2c1a67ac0071fbd0446003811099e7001c9884cdf800e3f5a2d4c0070b511096003842499a7001c7434adf800e2b7a646c00722ed320e0038d4e98db001c7934c55800e3b62620c007202130fe00390d8984f001c6414c0d800e373204ac0070129252e003894a8b4f001c2d34c09800e4eba5ffc00728d92a4e0038a928ceb001c33a4bf7800e525a5d6c007283d188e00386229727001ca604b83800e526a546c00729ad29ae0038da480af001c02b4625800e1892089c007022523e600388f894cf001c8ac469b800e1a6a354c0070d5123d600388f48e3b001c38e41e7800e079a532c0071e39287e6068ebc8fef001c5c146c3873653d230dd1e307c2528c3fb43dd800e1cbc3618da48703004461b42f5800e06ac8ec81b11295099e13d854107ba1a842a080a5229212d4923861d0c360e040a5829704ce010c80a813b2a060bd24f4c1e126a50ee600383b9052926be0f8923e8b8707cc53540f383ea0b6c2e180c501e622d24d5cafb255e00724c1c6c5205d247600390fc8de70044379483b85be49a23f1c3970efb0a1c14d474186a2513a194c7d70fa61efc3e2891d06511c6e2c685828e33191432985288e2b47e4a2b470f84464a9c144890e8dff4054a2b46f3803e4fba18fc1ef0d724f8c5c491bb063e1df2367d41112491b261c882a31fce2d3c294864705de498490f831485e7004c1799280882b0d6c1c884148493113412446919d56364a32ed38f2801193e11f808f048d0bd67808529052a1b2417a463589b6)) (q (ReplayFast.packedGroup 6 0x175425a87e10f02506c0078c108fc3232426f47818ba61a848008da5098a505421e47618042242c39783fb0d4215041ce8c8c8ebb0b6ca0145b385aa16ca3a4c32f066a09c23a2cbef08f919268ca82388c77114c1fb45e5804223da2ecc0210bb10c7e139827b00ba327a001c003063d176e0018ba88193000c064454580063372298c0032265143600194f08643000c190450b8006452a281c0032649037e00180de8a03000c95544ff800620da277c0030e911326001878083a3000c0e8449380061d12246c0031079122e00188348847108c8778f0c884700ec01b8eb288433fac7df843b1fb51036697928087e309cc618827a87d70afc60643dd94f637521e9c35b1c090c6e22a81e6856b12c460f4007800e30fc604425d8636435c2cf40cb819611ec0c640cb87ba045c12e80cb1f7e17f42d08f4311060ad429c8c471c1a095c105878f108e1e2c40785e3146e1b4c2af92530bf61304265907d07a60fac84294df208a06bc14b936b243e3e2c8108ecf28fe3dd21f5c5411726196417e84a1266a3fda1e9c5fb0bfa134438e84cb07ba045c12e80cb1f7e16847a18883056a14e46238e0d04ae082c3c788470f22212c3c5880f0abe00841c1814b07d606d42d7937107a6445a1f5d07d0a72494c2f1908529be41140d7921f1d9e12fc1d343dd822e097406588830abe494c2838bac87a70c041d4821e805736a47828f5b1e263bfc7548e57020200aa065d34f0a86477487988b721ea466c6b3800f09424cdc26084391c96192472b8ea10202183c065848e84bb045c12e88830a8643cc45b932d21ea466c8da89631ace003c250823f266e13047a8853904161e2c40783c7a16a42bc88a8ede836b15045c98528835f06bc0da42b5805e00dc7068c692ab1097608b91db20d9045e2fe904d089a00640c684d1102500262688248800722a40048003078e15042af86a10b26008440681170bfa17ec5c9852904ba2e5c363904d1b06003c998425d8012000c1e385410abe1a842c991eb0bf617f40108a1909a2135c48a4003800634aa004c0031a56103445583eb0a8a22b444f853307e2228403683d304ba20341e380091136179415a88af01f2057c690876080130f744578009267a4dfc249440d9aa632743ae83f107d601b4281841104be103469b84351aad10362268c6104ee2c4a15ac4b105690fc61f8875c822f0f1c30f84b109960ad45b784970036045c8f4914907f90fc66a983c706121a941f583f11a8a0f7463a43f187e20f1a1f5c3eb18410fc625884cb09bd0fae0018d2b188e20321eec4a522f621e21e8c0190042487c02ac0670036010c0d581b10819001608786f9243d000e1e388a907a2001425880030eba1014610880d078e00f484a84230175000e1e880030a8a0f72001c0550a8a0fac68683f10fea1fbc3ca87fb00050fae1e8805508060efa02ac00507a222a402a83eb0842100c2028c24884315145c143eb878e12c46d2861f101a108c1ce8d130f5612721eeca1d1a3d015640688a9014e00141e384b11236108c2a285030a020f744288ccb07d632a49438055196e0a5c59582fd23f10faea24880c87bb203445483c7000a12c448d842307a2100c6a943d187ba00160028d448007140c27f85a10842000c64783d122350f762a28d17078e12c4454880d07ba00f484a80bb07d6108e0a88da487d7122c6a943dd89160f741f584c90fea1e5424643eb878e12c4211848b09de4d5c1ee88a90a8a2034282815118420fac3fa8795267a008468991c70dda498a1eec3c70962108c24584ef26ae0f7c28184ff047e142c8f5859907ba117c5d9450b89163094650825719ad13be1e386a50d4233f42648c250fea1e54246826119ad123699e8ca0891712345b2873b107e153c21183c70962187c45483df101a00f44288021091512366108b650fea1e5431d448b8a6246042f1868108fa4d5c0a885db20de02ea211c423078e15046a9442396ca1fd43ca842305623292211cb650fea1e5421a842305623252211c3c70a2a12c430f88a9101a450c74c84ef08a2141c3fb4005901a00140229139078d0fc66498ca9101a140c68d885d182652fc8fc4005800a345a1e8c5391a3d001600284a507a2124c40b88110f2a1fb456c400980120f1a1e8cc75078e0c0c67540098606228a002c0050fc21fa439d880f0f2a538456c4005878e140c27f850108465384249848d09160014004850b0a1a0f441f884050fea1e5456d8bfd0606302a56dcc75078e023c181823f267a321a211c81710221e543f6842315b32d94649880d078e2b6456d8dc518b612ec6da4adb98f230c46574ad999260fac6018ad9184a100c2644ad9878e150435091b11852300411f803b170d108e40887ed19260fac40b8795078e108c56c8c251806150435091b1185208fc29b8efb18012b6621188110fda205c3ca8ad91942023c29f823f1df50f0e1a383c295b30f1c1f58c93184237146564a1d8806357a50cc50309fe140423d8bcc902716a4214480d8eba313c2208d568fe3467c14e41bb830a07dc0dd475d8a8a345a264d36309923092249c619020e124a2a2c8b7078d108e2018b6d19dd0f1e28184ff1ab6108c1e38545101a30bc3ae919b253e30cc6298bf90d061e2c39d880f10ba310c1eb83d5001e144c1fe84910996312a3aec4230a8a) (q (ReplayFast.packedGroup 6 0x1e4c3b1803702be21148b8881f024e03ec0b880e901c2124c3b987ef0b6e142c0d247ef946e143c2ce863d27a24022096c12d073a0fea096c7e90b22400400687ed094204b429c8f42825b003480c800d1e8616442c6902d098a0034142823f1c1a41f40af812c8fdb164439b8d088fd300347df44c5898a1f860068f428ceb0c143b884f0898b00341428771098a024c0a58309210619d40a546859f7e22047424675860a2e1411f85e309e2342c706802f04161e3c423850b0b4241b2285d4df210913c687d829a898b003476744a5805e2e7a24fd07b20d21024709443181720122213c77123910f9e0108968858f38ac2188e2480571bb467b8bff196a1334278400da33612848ed90f3050a359c45b896321ea08fc2b7800d005654c49d6849f094a14f468883c10202183c4348cd519da4ccc3c581f102be01bc0ab8721101e24b42478173017e4f2c43384ee8057466c1f3877112c622dc87a800f094213148ed8285001a17f400890f300563bc4725843924ea3b7a015c771050a359c11f802b21a63a848668f63214a10e41e081010a723bec02890b50f1643eca7c8f948057109c1428d670b1a16442c3850b1cae3d847ad843907823d4466f8c0721f6077401594bd14ee0b1a285c23f0bc614f4688881f0f1e1ebc16e82a5028213b48658e9b087249d485744ed9a221e4442587930ec61e2c407853d0202183c66a848f2226172467044279fda3ae47f18f1329961ff42708426898b43cc1e58591047e4cdc06584c11ec2432c8698ef11a2204043079384894b3f8c0718e9a893f395c0718f1287cf43d400891db0b1a16442c387710e6e29a438d8cdf1cc50a162c69095050a29a42c885870e6e1dc438d934f098a1cdc66f433789aa11544f4429180b233ca142d33b0bf617f404a826d04de16441428c47194e016c14891010cea19ac154c8071b690a46653805b007a137c2838d55100e3192142d34f1f8d0a0693f8a9284271c6c3029415098906462c6859104da52f402b80ad8e6e1c6a02bc5912002052ca6d80930b1a161c01085fd067a490c0c8862300ae02b42944191847e16442c6814b012640042fe94db0b0e0cf492185070042084c111822917ce137c2508c6d097e14a40569559172e0a0416881908503088c05c80b70501015e30285070c46015a140c021045223bc0c08c0883234c643c987630f161e7c01b859d0c5e02c42f18d131a1e09fc29c8a370e4a06442d782810536049c676830102be03fc6f041918e3a0a4419b819118110a062ce86b10b5e0a6c1288385256605d40b98284842716442c6826d297a024c80085fd29b60aa42c3833d248600840e382131b4a135c0da82130c5e0cf405894db200208fc01085e30b3a148c0569559006e4c643c5879f0cfe274438e829b0d620e141cd936b1a1e227411e82a5075a09fc1288a37050205d49594213942a12fc0cd40578b221634a5e90010126015c0e3902d0626046433540578b221634a5e85870042088c02b871d0d8e31fc88b849e80af024c2c8858d297a008482184cd066a018402b8312815b148c28394db047e029c41990fb19be453c10984cd015a19fc61f8223066e3022109c4e1014e13e46c181dd26d602ec1638029063219f419a84df0942084c6f182e320fe38dc202909e8427138429c820b0f161ec440783e71dae12946f082131c651296202874d21350f9e6ee83e71d7e084c76643e782be3fd41f3433da002141c09a833d0706088c1128d8521f6337c214914f058e148c0ee81e112961334276433d826a088c5c642a98bfa164480085870042220c15487f303690aa644185fd0b224004049858d297a161c18986250fe1024e25287e121e616442c694bd04da161c3b89227202a010c3b894db0e6e047411f80210bc61834687936b1a26149490f87e927ae2e5c04980a51fce516425084bb20860bfc5c289010e3a0cf430286b1027a118c313926304121e2c3c8878f0f3e212c423923304a209fc2d182850b760a0c36c82a905561fb434283510a1605ec0ba8a308fdb2b2499593e28fd308f42ea8d1328191f8687985910b1a52f425287e1008608fc3b88b8d04461bfc0a0860d17ce137c250916a8fc343cc14e87711f9d1296252859121e61634a5e939c894b12947f38781a02a487a252d0f30b221634a5e8de9042b029c1c14095842a129404a8587047e12ec25884a107b61504151829b1fce4bb40c992a30bfa17ec641919f2ab2498c01b82070f261d8c0958101219641f421a90ae894b12943b0d09507364bb2310d013194d129610a83db06cb1a84191c29d0b0e150474a88cf110640042fe8b93233d0856350854107b650241d04095a8120f6c350854107421a8439b87611a121644923861d0c1615049ab8621012a08fc38690010ba617543f0878104de0c1c18484df098222dc21187e906ca2d9c62a8019094a085499e87ef0f163f643f68eb4842b3f0c7cb8fbd0a720c8c10a8f8706be341a3f7d33d081e1e2c6e98d7f0fdb203c4b244a5a2223c421b2c423094a0d9478b843b1e1912967ec8eb51f763aba1b2c7ed094a0d946e547ed9fca10ec7de4365878212947e18f971eda14e40838323042a0d947c3835f0126341a252c633094a10ec75d47e99e163e9c7628dc91f5e3eb4252840f0c651e063f08271269e1e023f0c5910a82) (ReplayFast.packedGroup 6 0x3a448087c081d334d4a0a8c6281b7215c69a409387220bbc18a40818d5a1ccc30085d30572005c6a8864f010e48ec3529415011e01540408a410282419403d8e0c8103501c2444067845a23ea031c54f1c35015639980630f660aa402a8067036206ac61387130102052c08294db09a60c6a040c7330d5a1802033c0630e66015404982a90f66010c010936b017618fc30680a5014613649ef84f7020a33e40a5839105f60e3a02ac0210cde020402a936a80c7137491d80630036344c6238e83263a1ccc00d80810e3a00840098181002e054430092530b161ab499c86c70296046c6c693d480c7018c91d873300423a0c040871d188e019c00485850b164614356933724a6052c11a887327a9019e39980631d061802031d23b00ce018c02f806926d633cc0a587330d4a1bdc26d850708f653d42c440cb9ac6461430040938b52092a040c7110ce21e6a02bc71d0d8e33d2006d01b053500262c8800d00ae0c8c06d800900ae024c00680cb025a020411f84a10c6600341428587084e09fa06dc23f0102002402b809305fa003414285910b0e008421a80cb025a128425886331bd617f40da8b93060e0d5421384d7223a2b7c2d482490f41032e2c8870d0bf6174c10940099ec2020400480ad88763d52004c285001a0204049826b00ae161c01085fd0bf606d49318da9014e16a40048f4d080a036a049c0cb1ec2032c2c88093015a4004142800d0296015c040858d0b0e14dc6d48ea91e56057c21d92631eaa17f463081271e9a3d6c202919c819702b4142800d02961dc40c840ad850a024c02b80810b1a16442c3823f0042178c789853f267a1e3c4238dd51fd63ae47d1874d1fc640b48e386d30e5e06d42ce85ba8127015c006828501260fd202bc057001a16342c387370ee2498c0658f4d015a0fda065c00d0ee23c4c9318f610102110472b8737014e0a146d484050196036e78992870281032e2c8871b001a0a142c68587297a0cf202bc081047e04ac99e80cb088218cc07484350f16203c3cb800d050a16342c8858700ae12fc26f87370ee213041e390fb015a3b5c919862702e2094463981911f0238cc0ff909a815b13448c2801919bd015e006859100ae02b42104057810208fc095933d0196110431980e90bc61e2c3d8803b03f200345c283bb050a16342c380210ade17f42fd86230a52167451b80db0ee2045c2138ed7246605c436c86d50226189c02b861111c633c48b883430f0e22242a985da822737842028ffa81b700842c3858d0bf617f4311852901020034142859109be00ac3b885070996133400f801b0226189c0b8871d01b606442d790ec825703a4006858d0b22161c01084a1280e285480084df0e6e1dc4266871b0056188c38e8507003e006c0898529106616bc06d8883032243b2074c285001a024c0a58081019610d40748675216903a6142800d0126052c11f8081019610d42c6858708761104095863309461cdc3b8830505663a5c47885fb01d10ace006858d0b22161c10985fb09e203a4857412b850a0034049814b010204ac182877109e23894124c405211d05c6745840510b504ae2c6858702e23a5c74985fd0255032e0068b8501020a142c685910b0e08fc0658feb1de238f48699001012603a47c190cb009e128c6948633217e09fc2fe8171110604ae8268249089a006409541718b0e0f443b8918481d30084259810f01d1032e11f8081001a0a1479a80cb267a1e4442587930ec61e2c3d8803b077638f48699007056620c4471898119e23f8407f917103d61c840a18544819708fc040933d0f22212c3c5880f001a2e142c6858701961cdc0b890d3074e432a0b8c02102324f442e7802a8257134466f41178b1a161c00684bf27a2173c3158119050a1644010873709ae4824363871d0e924472065c081047e1284319800d023a12fc14280cb099609fa065c00d023a12fc142858d0b0e00845fd86c727a2173c39b86c90e3a1d249a84081801a032c74a800d02e22e1406588cf1106045c09584c5050a08fc2f18f431c1a3a147dc90631df601443c5878f01021e7c3d7815f05ba4e74152826b25e21a120b8c00d01960d92095c00d2105032e00680cb210503a639b802a819716443f4900101d2032c09684b1047e161c06587e1098a00dc2c887e9200203a409682fd094214e477d87930ec61e2c3d8800d0b1a00842f18171060e191c09585290b3a28dc83e8ff7208a1864664417185fa3fd2096c7ed060e0fea093c021205a12c40a88d130055032e0068f43001a1fa42c89001098a04742c685870196285439b84a1004200ac68981192511032e262823f001a2e1477d878f108e1e2c3cb80e904d61fa414285e31c1a049c2db850b1eea411406581ff052e3e2a065c00d0b22418c06580ac824f131411f800d170a3bec3c8884b006e03a4135858d0b0e00842f18a370a1e16742d085a30c7a14a48398f8d014e4a1c14b8c1505de2caa074c00d203200347a18127001a04b45c2828502961fa42c89001098a04742c68587047e008470680e9142a17e48318aef20ea0c4c2fe8119005503a626285e3047e0a14006812d170a3bec706815f0f261d8c3f480b10b1a161c0748845020241f2093c00d025a2e1414287e90162131408e858d0b0e08fc2f184a1097e1f8470680e99df61e3c42387911096)))) (q (q (ReplayFast.packedGroup 6 0x48da04bc007052e02c404b84611a02027c06bcb1d163216e401a409f81ea45ba04bc34308fa079407a839d025a34646e8807b18d5001e9f8930f0c06529ca81912908c6026c2838007027a193c043809715422c5c58e8aeb129a2c4a04bc38500e745bc2d9906500f620a2035c021175a009c14d806b01aa32c2000c1f9005a446c3c587930e721d8c0398000806b428c7b090cb1de2433c71e90b31f260ef402881f9006e040404f8682803300d48ee851324a6145491d84d708920ff406b80190a0e4dac5e881af05364f946584019889200d48ee85132476135c1fe80d70032494c28a80450f6602ec67981f729ea14248a1845c809b11cc0a04035832e013445b8e9f1ec2434c8658c5d0c1e128425c84d91de2433c08080350982123c40b87950d0634444288e3c806b04041e08f61006a07e4082850b1f06091c71e804f1a221e2c40794f90e7212447c9809709c22fc48594197899612bc374404d9a7e13b4026923b18ba0f5428983d7001e0ff4265852c809b22dc0268f6309da013428885a109b23d7c2578f5b0c1e128478985eb032e3cdc36e8848832f01342768f550892115420f91dd0a26494c0cb404d916e13b425084af0972136420f91dd0a26494c0d2804d089211540cbc24f035e065a127d2530135065e0e9824e8137141c0f3404d916e12e404d804d0629026e45b84b9062d013645b84ed094212bc25c84d9083e47740d2844908a6065429580450a6a0f041a182df03f212841ef83671de638fc85a90d120b6040401b85a104be4cfc676911b02ba055c0c981970f161e5c27f8613009a13bc3df8327189a3e140348d391a2623fa026c04d013624b227fc80f07821e1c2478551098204147c24367878207e430785371d8a3804828919320ae040434185a106ce1e2c3c887870db21b54407884b0a96153424784ff10424cfc9868ce08a6f222c42f879522c221546c84535a1923bb48668e33215e415412f80370b421b7451b85eb1fc5069685b91dd0a5602c41ef88c5217a38ac8608ee704be082c1b3860f020233b43c587910dba4cfc0f5880f109612442478ce102ee4c3449981a4883f12bc276841f0a5b3a6c85b8439032a42ba20fc8b707be136420f852d0972359c25084ed0782135c08282470a6a10e428881f91dfa1e2c3c987950ec614dc2a88545032a38ac8608ee72226013c0808d228a8b07e41e08edf1c4a42d41b3860f0b6e1e1229bcf7d032a3dea29ac3c11ace3a5c6b98e4b1d42395c72e81950d0604040fc87fd009e524474945119eaa06547a8450ba65a144c9af44ed89da135c08284d91a7e09d427684d709b21444224850b08c640d407a843f1ccd142e28584ed09b212e423188b7008a477428992530c06135c224810526be426481a827501ae4dac07a819319e63c4c7f68eb903b21f92288d4a708911176386845c8a1713b426c84af1a7e118c3018fe30bda4324719841301d6280a26cc5430abe43d4268800f09b24cda276d23b07aa0f5c62e8513001e0ff4265843f1d3513462cb80090b250bbe17787ba898b0114883449f8a7a14d47b0402380462a14234899889134b7c6d7444b8a8650f48ff8592886304141384427852e22fa1fdc17503a21f2c1b643f7944e261c526903114790fd6583823a87bb023c58a83dc87d729342dc8a4887c7392476584411dd10f46020934f277a32f21e3c55f07410e9e379928687433d7400491ea871f124c660436597d60c5219ec3bf25e50c8e6bd86908637127c2078e2086230e6ca2b8fe70172240a142c2850686092413d824906861c52177c35114c10a161a18249004244ec4388343050a0924987938728ad0a16438824927e24fac142839b1fce0a6c148cd070f810a161a18871045a00841cd829b0512476418682e924ba515a124c00906860a441cd8871050a023c124814b22fa15041d042b3869e0d44526429186220a14004808f068609240a5856102a20a4418d82ef045a0acc144843107d50ace39994dd05663c7a177c67300120bbc2cf431b8522162c1a18009011e09240a5802111ee0bac2ac43118b16002404783430492052c010815103aa0a44a808ef905df19cc2c587330ac20084a6e86c71e3e3634159c05528cd0a462c58733050a0d0c004808f0492052c2b08021046e090c288828b07360c4429442858012023c1a182490dfe052a124d0f323b64a0a11ac145273d053e114814e8427340c70c4171828a07c403d817081db01e40f587d70fb61dac3ac81d101da1bea0ffd29b099106d60048606832300243014181922624720b8c46d089505660a281f3068e19a479487d70ed62084466816a825b2c6c55089b916261ca405a80c50cb904ae0478dd6824f26b45118a031332172450d411b84aa4c6208bc00904e9044e5a6892081d323a409f405599b60152040d36b00b60a4202ac081004244ec07480550bf641bc8ed858b002e1ccc010891d0d321b1c02b931508c207740eb8c4519f6052a074c021010244ec2fd91db0b1615bc00b84dd00aa1ccc231891d0d42141c26d83e310661b1c0bf808f1a2a03a49b58d131a9e18fc47f8a150052045c58a81130706498caac8a43163e2c9491984ed02be056430d41178c4e29ec6cc41138706095493140e98736405418b408189ba02043d980810c7e008418482fb0d5a1ccc57184db08f6) (ReplayFast.packedGroup 6 0x10ac1ea92e300060eb4023863524850eb64f689a72472280a001c00f07e6005400891d91a1e010c08e842d00060b6ca2e83ad068e2afc2248b98875b28cc2248a9680070eb4687844b131626644c2945d133a000c2f388948897343c1a389a328ba27ac224d207206d10b64fb82db13b910661f9841901ee0b6c36d4419808610ac023939c87e710ac00780150022476409c803f008e010c0a5843305460a74a2e839105fe0c2c602842d0832530c748913b07e510b688b84df1262005c2c5891d0ee210b444143f390e2022c1f94433801209ea215c04325c10cc619882bf03cd0ae635682b8883f3054441441b8b6239ea20ccd9d04c50f5e34d85d31ac50f5607a827b04e2158411e43d39b1a0a721bfc009011d0a3e147837e822730dc14e85230bae044a1e0c3f1011d0e8e6df8287208d0e06325841907a50dd6004858286cf1c94a7686e2867f267403f8a06867b118c022431b811e3d4c02e8272858f001c151425f8a821342127c27b0012091e350854128ed0856879842084030f2c21041e58abe13420efd4170629074e1a389de83734c540a041b3940a0b6c5e241098ac21342032c06500861824879939c80cb18240328109021643cc9028201004e0a2410a829c821709b430490f30216074c588410b8c123cac10081d503c21824032826d036608fc2b083a124a643cc0dc810b03be3da4028902483bf09b4304856124a643cc921410b840207540f0860900ca08fc13681b30ac2494c87980e3021638e40e9c201021201940218027014e182487983828217406407186330942042c73c41b99e6237e480f93cd205612b4319862d0942130c085c10b016e47620d9c6091f4506b60d681b303cd06d61a88a8a807345340fb94f5229e06e2018c03b006100de01c803722b906be7d58fa7086a3ed20d2c0c507f5062628d851509a1035e18d93a6813f476c2a181c30f6a0f54008801301ae027c45b85fb0bfa0024151829d031213740d2871123620b240f0833f05020c4a0d2c91d032f29ac268418986ea2474655409f8a860f5426e809e82ab0e043da41358d4e1a6402b412d8e521c945f140ed952a2f1403d8a20813f027c06bc5430f6a00448ed86ad297a035c9a284f3053a0dd42828bf681af13cc2a186ad09a217f453580090aba52f43da801107aa476c17c829d06ea41e4a38409f8a864cb4a3b409b808a4a7c8cd8019116e0f5c35483d5181e004c28b8e1f2316127430184db0dde013404d863708e611c4510409b88e60e8a026c47308e2288a022c007096e12bc022804d0136135c26e92a3249e1cdc0e9809f01ae06d4076847308ca4bd450740eda546035c8d7808f1a1e291407689fb140228144ff898f0e522fa4330814509ca1edc4e640ed88d22b2c53c80b500f235ca06bc0a301ae27ec5008a07134e1f3c20d838d087e33fa06bc46915962ecc4a98bb8814711cc2328a0f1416264450885c91351027e89884f900221c4c87a85fe8137013400c845e812f2474268406b8c92193a026c04d09ba135c02280070032343c035844725be025c04d8dc3134e28144c789ff0e4e05141a883b707921f5c090876b1042219c901930d279615e43a8409b88ea2d7c5e28a7f177e2b34a188351076e030c0a280b50fae03b4042882110ce4c349e58a2d1cad025e23984711b8501ae26e84d7008a28342e089fb08ce370a022c045009b12e40039282808b0114035800921ea005400880070a86006426e924f08be1cdc8d8831d09a253440eb842914d6440c47b8e650d6204d4026897508ca1a545088bab135101ae02290f50022001c2b784af0032135c26e950500d610ac225846b00462f3c151866110d90116257800700320114035d30b012e01ac93a409789ee1c2427a406b89120a72022c4b709ae13749e98603008a11cc238812714410116003801902824c544758e65008a10cc858908f105a3d42022ce9f000f01ac003804526d901ae00391db23f201ac00391dd0a2a485c02294bf1ea64cec0408fff00e70a6c8db94f280d7001c8ee8515242e011400c90951ea64cec02c805b01020a6c0fb94f514ce2f448a191b70bee1bf448b4035a02a24441644007806a001c02291390f66319201ac00723b62fb413d8035008a44e4058801910b202ec9b584c501460294050838500d61f04a53860327e2021c8e98d010a0e13ec604926b027a01ca035d23b23ba216402280bb014612bc27b84b909420294262800723b62fb413d8035227200649e9839101ae459c04b85050e8a03d469e81df00d64b2a04bce1f1af223846078a1f126a0efa035c5b919160efa003c007006b137491d4007800e011489c91db003201ac04b829710b2344c05d936b01460284182923b095e135c8ee85130a2a145c01a809b0ca2055201ac2750042326c22c839d06aa08f4152809f246e11ac01a82c70bda03ac093409f9fb63f247f54097873601ae26281f7000e0084022913923b61ecc8ee82752a42365c28b8bd112520c52003c045227200643d9923b23ba145426e8007098a54846cb81f722e649ec5e8806a800f0e6c91d84dd09ae477428984af0f660084022913923b6006414b885901764dac05180a10312001c04b864f243a08e404d855523ce11ac19e857d0af2170450140978176028c050802126d606240038297012e0a942aa847d03ca)) (q (ReplayFast.packedGroup 6 0x39621c7c5a70cb10b9608189e4855f1d7496442ada1ba2d4416789f4820734c41568ca70206478469842ad853a0a8c1c884891c11040e6988fd102064b7c6989095055a154c14e42ad9a620ab4386920118350ab669890952676040c96f8021011e52fc26c82c5007a154a081c6031a62023c09f882b297e21441a190951e8e0d5410481e91c8a51cc3c587970f6215543178547095a040c14e841b186d040e0368ca7009607cc0a1866302d61d9c3de8d9525d618448858d43055a0abc1c7848b02060b92256c71f0e4206641ce84ac8aab34c4047947306aa07a403681f30e520d2a2a9c41b228d153618281e30545152e8b991028a8b0a8c14d8189032e52f436292b7196100fe01f81888a6f307c8454535852e0c5a299c53921a914b61a88bc48a2314cc473422b8726551c17393eb0456437c366883889c71ae42714363904208d2129c35102861f7c3e185c325d6094c46b434b86964d1a19dcc7d00060cea083d24112da041c1b1450b88e6174227fc1370d8513d608e838529e913be51384dd09dd13b623184ed133e11ec5509091100a2a8a277c4ed133e135c06083511542424433393b909ea13bc52344fb8caa1bba27cc7ab060e1bba27ac1f1018213d49cd8aa708f62a8a27bc35101e513d639385e303e201ec4bf910c89df40d455144ed89ae2a9224cd2e7226911561808f4e86834c141c6929084cb497c13282591b590bd66828bf083c70034359414da25a481202bca6906810036006813700ae4a8c02a84de80af04dc006805709bd036e22a847c80af1a9435680070a8e02dc34e86ab008604dc17d800d036e3c040d8850908fa04bc80a82f501a6015c06d849880af2bf40f1851900ad045e02a8602801b0aa40d881ab036e3c040a681e7016e010c27684b3021e001417d889909b61e2408b827517ca0a6c0069297233113b615481b1035606dc780814d03ce02dc02184db09da0d7417a812f202a045c26a80d30e164b32276c2fb202a3c82272cd7325ee38f2270c29b036e0a7226cc027044a2492262c6d10e39119e6d98ca2885b0e44216409b88c6026a007c00f1e45014e205805281e7119c079421d801e0872261c4730b811276388849c851f1b34147412d8e5604b2252c5630c750bce0178b58807700ec252401f803e0bca25bc1f30e810d4e0f08352895b3c042b6446f881211ba24ec70b1b010dee2d4837a8923175482e44178f9a2992026c04d1e810f7e12b8aee86a707546c9416586a62a7a077c4b10dd90306077925902ca105c06041658182054455483df070e49dc58740c1963603bc59a8b3902ca292c06089c487bf03bc1ef8b35070a0e7459c8a4b03e6123e2dc845fa5f235d220bc0ef166a054455491f10fb61d6452583df138a421c62b43df81de2cd458d8477138903be4e2841707be27142d98fdb01de2aa40a88b3907be2bdc4e285b308be4e041c280c3149611ec8438b232aae172c1a188710d6a0b4a22fc9c50186054459c8725149607d41da87db0eb24a8c23189af16350f7e0778aa902a22ce452589c503ea1cdc2488285011e458c3eb876b1636421c4118b2f09ae2ca4a5d83cd073637ea077c19307be2ce422f848f01de292a247c193278a1c943e78a73091d117e1ef8b3903264f141c68725138a2bdc781841788e62c6a1efc3df1646271424e8193278a1cdc20b91d515ee3b6c3a988011dea33445994417963627141ef8b23093a064c9e28a4b011e421c3cc8b2f1c56027c70683cd27490f7e4e2849d03264f1423d94a70f6e15bc57b8edb0eaa1fe422f8a4b07be2c6c8438416893b2714234877116450e56459867b0cee0e52248c907070a4e041618ee305da035492e8dec81df05944e285b30baa2ce455480ef0ade1f02077d0871636023c2ea89c5071a11cc0778b0f07220a1c161921b1c0643b417394c481df02d4a4286b90ee61de43e28757247a03ba0b2c1651551123e58795131665059659c89c5102a2cd2060c1510e56496423b807b295e2c140608343091e0e6c0b29547085a084457b85c505a505960f88b0f0eca1f5c3ed876b0eb20594078811d01624a0a247c47703e2073c0a289af165e1d5c9d887d9270247ba060c47700f6555c0e783a4817f1e2c06080bf0e71117652489c300f62c6222cc6410c9a23f2229c317008e483a225ce71071a4a3c43b444987365112216c18305ce221a215c39d26aa5064459867b07290fce23b8904808b466c0228fda875b0f84849430b8a7a14e486342618a0a31da032c0b513d9011e0218003008e3a5201fc5ab0b5e1a6a00ac189186d004e687842d112d000e021803f001e004400a813908560fcc001949300ca47640238013023a0a8c17f830b073a343c130954503320eb416782db156e11245a843ad875a1124a2543ad8eba26b2130cd0f222e023444b83ad1586462c14e827d085a09848b6442d87aa40dc213caa708330b6c4cf43d5936e0b6c58643ad89be042e39a8df080cb010c15183ad00060fcc215803f008e0bfc085925701161664a80806522e9042e21582ff222e003c0088015027200fc138827b0216540426f43ad800610ac01f804700860eb49f285dd222e109c15143ad80060fcc215803f00860a8c17f9117086203d2001c043001e00fc21583f307aa4b8c00190e7023a003c00a801123b20fcc20c8043007e) (q (ReplayFast.packedGroup 6 0x4dac11d92051b0a487c1ce917c830317ec010818083971fac04f814a839312a446f40dd81ba067a078c1b5020e03c454541b5839206d41a181cb15aa284c0108a8b1dee13243398235082a51bc5d3838702ea0cb41948bda839307245ec835b03922f6401081e506531cb41ce864b01f61bc20f2c1cb15160ebc5ea8ad514262f6c98287d70ed6208c5dd41c995160ebc5ea81cb15aa1ca40f287d70fb61efc43381c927960ca42b784ad17b50ebe50981cb15aa07b454584db17b207943eb87bf075e112c1c043af89b62f640f287d70f7e1f6c5458bdb0652072650981cb15aa07b4225835503910ca65458a1303962b540f6844b073a0ca40e4cb91028607240e841e58e52284c0e58ad503da2d5c98283b328d60ebc5ed41cb951603c40838bbb142601ec0a88bdb0e4a00840e5835b08562f540a283e104562e9c1c481e5245d0f860a28bbb142601ec0a88bdb0e4a07d45c88ef7224e52bc91783e128d60e242768bca8857136c0e5cbbb0856284c5ec85d128d605445ed8725142607c41cd81e511260a6c5d3827d07121ae41d987d70fa61dac3e2836d241a072c5eb855511ad13be3b5882110ce06a62ac920300a206a2276d2a5174d10ae2158a1289ab0d5488043af91623d9a078c3af01e22b545098079069a0b540fa8151245a2f6a1d7c0f115aa284c03c834d05aa073c0a88bdb0856555a078ca13016a0d3450982d503ea03c43ab87d91ce20ebc5ab8bdb070e2f644c18ba681e3284c03c82d501e210ae2398bba870302d41a04329865210ac5d3432982a22b541c383290fa61f1414d827d241a1eac5eb4329951612dc5ec832907020232194ca8b096e2f640f983af069a0e0408341c98392073450980c30ace03145e592a5174e4adc10891cd04fa135456a8319070e3bdc1949163289e2f6c1cc8bd889ab07940a88bdb0e4a0e2419483b2895b1f5c3df87db071a284c0fa844b095a2e4426481d1028a2f5480593b10cfa51ac1968ba68993030c062856723ee2f2a256c7d70f7e4f04975444b82ea05dc5d38bd70722251ca09883b172106d60da8bd8865b07d435c87650a021f4a11ac02106860d341a8810717b24e34953927d051624820f2c0211dee2a2c1a68351020e2f64339831083531c949e5930d103619842978c590a9e18c441f873f0e761e1c0d488410b8e12320c6c227256d05ce6998afb1b0e12a449d411f9bde2b4a07ec54303c903ee36086bf124235f2070c27d031d01c622584dd0312166423d845d244e3a64931825709ae06342fd831d0a0e023c25680710a82330ca5e835d0d460c1c19690db0caa087ca908c7b20ca01ec6b54071a4c611ec913844b170a01c41cd8f5680e30bccaac82570e0e02c42258d131a1e48248fa86ef0f46087c14b807101c213b408f80fb0682331a07dc17302ea000458440e199c6289c52680fd068101c6687878b04ae0304017844b235e1a540af82b3046a09fc128807101c2338c2db817901f607fa256c1e30086052c1c18131235e1a544388d1300f64b1c80e445d8d7a3a6474a444b94f610c6218807f00fa264a218c9bd00f6290a217d1b10fd61ccc87585e529b902a605480af08c110b6004801484db4d9c218423582260d342774113946a289a00ac08f085a4d3c11a826d256e044c84a842d09b60052089c26d256e4254216811309ba0052089c4df04da4adc84a842d0042044a216d409269e00f46929095017607dc6538a6700b6017c02c808103060a6c60a85f708fa1424a9a870b0e6a130c48786db085d0b0e0fb90e303cd08d614e847d1c1105a605c80b711f5041e08384ad011e1174700410788962a9c25681691492132459389c30e4a0e245868107085a251c1738af501ea2cc4aa580c304fa0b0c3d687d70fa6208485682bb056e1c14108823522422cb2161d3eb0e2251640fb82e703060d0c94080470379041e5248b0302864a140b48389161a1c942258aa7095a13244e18b19259e52bc3b380f5059e1ef440e82c31dc60a1c45c81070b5a07842ee871109aa2cb22aac11d29e9112e0b4838d095a29242648b2702463b140c981690aaa2c342c1844b02ee2cc44a3934b250a3e6a2c1c0f500062784161455582d229242648b27281e0304392819318fa328c09181751712112c942800311f512b60b489c3149207c42648b27070a0e6c1c88aa7161a1c94091940f02ea1ae481b91b917120304225827d0ee60d0c94280f5239a19cc59080c50a0105a659b839d166e05a432584c9164e46f459884db165a1204256845d011e125c719416982d229242648b27166e054455380c101ea15544bc4169949213245938b3702a22a9c96580c10e52048c22e81688af34b9c3b244c988ba023c2648aa703ee054459b81370736250c9f08e008993375407a84c90aaa0e7470045558326270c4588c1889932cdc2aa8b310992270c05a8e6701ea544c4e18b3729162c322aac9c3166e0e340c981770aaa4c5c3b987c5104a553459080d90bbe473490d827d25c913261c689c309ae2cb42648579161a544c07a8fb08af302d40f68cb88993270c1c681ed07220a5c5868175290a15543ba91cd164203142648145149112661c684990f9e10e4924456d8d720e24922456382ea112a2acc1f31b9e2fa224cc4991ce1155607a872529d5154e856953b057512b628b851d073a) (ReplayFast.packedGroup 6 0x5040bf82b91126175409081d303a225f40c487370ee2062c896809f299a087a0c5c0350a4205040bf812103a607442ea90db05720d7417c8ff90a8614ac182818900e2343c0c58893034a0d0c3b894cd2ab2498c12387930fce0b044da825713720f1c58442c19c1a31bc71f41d3873600d4290814102fe1754151800d0f82365c35680710a9504862ea87b7207201c409092b721da074c14b86f683a7027c91341d1806a0f840a041a5806a1484047417f806a14840d281d10c9e0504876827d050e05fca3c910303ae0774010891122a507460a080350a420694491808f22060784010814b02c2027c2a191db137228fc6b291bf092905fe0a08035034a175429087b72072027c0bf41b393720d344c741a5806a14840a085d500421cdc0d284db09ba0f74a5d83e10b0a162c038891d0d321b1c68a903f0baa0a148c492d5142a011c63e840c834b050401a8521235e17541f0818911e61dc4a668382831700d42908b1d05aa281a090c5d5207201c419440df873a25bc6e340bf850e333445c40358042050492b818b03ea0b6c2a7854503a60dac5e380df006a1f143e99163034a0a2c1f784ec806b037c0c582db24ae05040908035034a413c1608540806b00840a0925703160b6c05f80df0242153c2a281d306d62f1c01a81a5a54e4a5201ac6b904fa0a5c9288369159a0b7c01a830c8243062c2a7854505b60dac5e386b903a60504090836d04fa47345da80c50282495c06f818b0a9e151416d81d306d62f1c35c812103ea1c941d987db09da07441b6814304fa4a9c5c5412181be062c16d854f0a8a074c0ba8cc51599037e0c5854f0a8a0b6c0e9925706aa0d6c2768b8b12ee06ca05fc18b05b60dac5e387250a9e15140e981f528ae0b8405f8343053a156c1d940bf83160b6c0a0925703ea153c2a281d306d62f1c35c945705c2154c0d28b8b073205d43928951129e08fc276929502860ecc7368e4f01be1f6c07f9319024202fc0e841a5844647dc9538339176a09f409e81a487df4a54296938d24fa24821ccc0b503150dae1ce82a302a2062c16d854f0a8a074c92b8141073206cc276858306aa25dc5c541d387120e1c5e381511599062e0a0818b112627b20c5c1d305c2155450183ef0162062c9628a0683170fbc0e982e102ea0e1c27685551406495c0a0839d0b060d0c1aa835b28aa277c0c587db02860dac0e882df017a22922c1c5831b8e194c32580d5194e28ea2c1c39d062e000c88343ef87de5174503455d870e0d0c14e94550ab709f496c43ef83a60b840ba838709da0a7413e92510f961f143bd87d310ee559498084dd0365074e92b814100420fbc0e989ec87df4b8c05c818683a7280c0a88a070b72155435c838907de054450383890d72280c2dc84ed0aaa495c0a0855b000604bc36787170e1e074c713455b82a2281c1c486b9073613b4501872b0aaa495c0a08c65061a18bc16f86e1192221d41a883470f8a06cc4ef836904fa325a2aac1f309d9062e0d98003023a495c0a08021030e062c2a281f505b62e2c560855505c20e1c0ba944f0fb61dec05a819e8aab04740a88137178e13b494c9300831700840a092570006061c0d989df1a5a27b40c589a702a2281ca4684ec831700840a092570006061c4f681b30cc650c40f78387289e1f5c3e9876b03161b3c09984ed2602050c912418b8b7a140c4318a06830f0a1c1c88187043a062a2a9c2df070e05d4a4493028a9f0e443be81408a8b0b6c5d04541802a09ca29cc17503a114860a0851d8baa00243e045018f8a2e049288abc89db29fc16d898e89a3405409793db28cd132638584cd19ed065e36e81968393072406b44c7800e41d2261c347169112ee81d8fa30bd640f2132c26525e512b62bb857b0181120e2dc8fea88d3001c7bb41098a860422141c54309a1002e2d1800b0505112e933871c871f45a41c7442b808e34ba20dc46925190f9e7bf84391ef10f862ea87c0878f05d41c043a19ea24f247b042e1959a0b6c4d342b1a3aa3cba14cc48309360c3a12ecfdb013e0672123c03b223508d606187ad0cba154c3e941b992921ea20cbc539238502ae01b8ea4812b29a412e40718d4201c418382350a820054a3b40718742158445b86a10a8201c41848ab3046a005413840718742156c35083c7116e01c46f58561031200542cc88cf053609c404a85210a3a15040c691df05fa2caa04ace992a6a01ce2618a0d25d101c60388073002a091a039c6a10a0a0e841e3807108fa166411f8561268a00542a0819700e622dc14d8fe70a8a499c816914905fa504c17a84a1012a189c0cc82af071a087a04ac1b922d501c61d0855b0ac2002411a807121b61a8a038c2350d42062423d82991fce0a6c17e80950012150428281970742156c28e855d116e499c055835f098e1284a3880710632498caac8e0d1bc20ac407f82e080e71a841d081890a3a0f842b0854107ce4a8403943e787421a846cb83e1897605448a442358742158411a4249849240ca1d7c41b05390cb633987ea86530cb4194826b073a4394151829b03120f3c658432d83ca0ca4135822311620cb45f2839d19090cb61cc832983ca4f7c2cc423b9c4622446d041e583ca0f9a11ac095116e052a0f2d3d303ca027c004808f0296060436b953f05fa1e220f2d45d0ac20e8400481510bf6))))) (q (q (q (ReplayFast.packedGroup 6 0xc6450383b506ae28044d38035140e39c43eb8821131e2814a0789fd09ae27fc97e847f05c64c2c1c94153812e0d0c01a803f08f605440d081a902a61ca40d782bd0cb906be0d081f5012e0d0c01a803f08f605440d4815317d21f5c3b58065039e031453c955d162506a61ab80968343054401f847b012e06840d3c35702a506860a88a070e4a025c1a18035131e07cc1db87d3215a00fc23d89fb0e6e1a040d08189013e11720d0c065137200d48ea864f07ca2732070c035073229e403c8b12812f025c032868101c1025e032803f0042025c5028055036613749ce919b2275054e03291af0341025e0328035011e025c06081a71501025e0a980970e661abc01f8055006a13749ae8e94812f00fc02a8733006a00842c585850bf6025c363847b084a09720d3c34d23a1054e3398152834300d40608a051792468c95c8bb682a70194070d1af006a3e8a032c1c700ca281c07080b128ae02d456840e1838e336c5e482c1006a281c0fa8be90fb61d640c8846300124c3c9f88edb2a062d8a032c009261e4fc439280650e6e1f04a8185bd01c20e1414d8fe71a0e054c9f5945103ee083c17d894282a706442318cdb058200d44d3823515610386004930f27e2540ca5380650e4a336c160803507621f4c85680e128ae0a744d38ab1159609f44bd40e180121f042e7930f27e2540c0c894a700ca1c9423180b11d3203841cd89a71e062ac2070c035000e06ba032c0351ce21f4c3e2819108c6002498793f119b60b043e095030b7a038405882a3053a0e4413e925100c9038601a87cf1ce21f4c85687db03de0e343928341129229cc0e689cd140227b407082ba803f29fc0d0828d178e054c53f81eb004200d40d381f7056e18bc320864d0456138c5d081831d4e14a433681a917160ce400f9459046649748ec91ce835329fc0f9828d178e1c9401a83b70fae20840f581a901e2136c5df894509562f0a115c2b70c5e29fc0a9828d178e069c0f981eb00424a541a68673020e08ac6ac8ba102d20e2415342b794fe054c1468bc7034e1c940f587350352008401a84db177e051415b9295069a19cc08386af273235648cd816923b20a84057c0af11050ade70b8084851b29fc0f581a901e200d40a88acd0246192c26d8bbf028a0e748de8bc302ee53a40429295069a129c08341eb978a1ca40f58acd02a606a4078803514fe0db40919187010a2efc0a18b8b27622e245d041eb86da2f140d480f102a629fc0a88bc70c6e00d426f81f3184607ac331838917164ec45d041eb835203c431b8a7f006a3cec0f98c230faa1c044268bae82a729fc0a981a187362b340d480f1006a0e741c88bc70ac62e820a9c1a914fe0adc5e28153178e054456687ab178605dc078812303d61cc41a1803528622fa45c480850fb62e840a1877b079e1b145c581a106124d74146839519ea3b4a15bc153178e054456687ab178605dc0d480f114fe048c325835b06ae377c0838b8b0d8a2fcc1c38ba082a706a40788a7f068600d40f98725076e1f5c3e987d5215a21340d381f706ca2f148c3869f105e2efc5c58ba105ce054c0c191212a962f44108827d066202f415b8b5e86cb29fc1a181f3006a1c941db87d70f7e1dac53f83571716050c1a186a509b6235c5df811d06c90a9e01a8e5b02a22f0c1b38bc68353280c26e8bc5006a06a456683c706da2d5c3eb886710421dac3e98a7f03de0a9c5e181772862128426b8bbf028a206c2ac9203090e4f2c249806f018a21aa1e3c1a9159a0a9c5e18035076906a650184dd178a29fc01a836d02a22f1c4a789510352135c5df41a983e62fa43eb886710421dac3ee920300f206a21dac1ef09310a9e15384fb178d0a9e26b8bbf14060ed426e8a7f178a1c840a2803506a20a9c27a8084876b069c53f42a7978a1c8453f81f1129e254401a836d28ca455c3eb87dd00f213ba0d3c1f30e4a00d4369893f076a1f6c3bd8acd054e069c0788acd006a0a9c3e786d31fba07cc392893f076a1f4c3e287d710ce1efc410876b0fba253c4a884a109ae2efc26e8bc50a5a455c0d492fd00f211fc129930b05c63ab45d042a7959a02d4501424988263832056c3c7011e002484a80ad08f61cdc30091f92852220a107c2e100124fc418f40ad813e0c6a049ceeb094612a4772403f8c0601c4056860309e629a478f80ad0c0644fc124829b0126540c01f8cb08127064430180ad041e09240108b4f263e024c486835c849302b418b820f815a0a8c301820f20ea42fc3dc80a7008602ec0068248841f43cc30140ad815a3a5c85f8439215602b4a8a8db6815b0e143018191041e0a5c7ed8f1f098e0f2ca9a80ad0a7e3e441e38e2b25260bcc3c58797006a1014849855f09fa177422b90b919e6052c7be936b06860f5c02782a718ce155c0609155136502b626380ad1eb10f1e1bf8602822700240a58cc30fd61ccc2b440c782260d34063420f8ade180a0cbc20f032e1e442878842876710b40474399816a106a1c9c035140e27b427389a687071ae45d7436d8582510a1b5c343171a088c1608271002a4e3219cc3932a8d0b8600491d4858346bc0048b8d06860b0479f87c1045209ec2e7876d14ea0222160c0092719074e48f81d1a84610443bf41a593d60d1c4ce418b85ca00d20bfd3431f45050629e85328243000c2064035806a) (ReplayFast.packedGroup 6 0x2266a591af1361020e004808f21e6052c03884df0106022402192a3241d022639b856103120024041912d054208dc11c93b12865020e2b082ff222e530c7b98db1035a328a027c56100120bfc14b8a7d23a64eac04a402d815621bc40589eb0112230451288bd070a39a44ce84b70fae02cc3df92690ed6050c0f9872910de198c0b3816b221e1a3c12980ff009e3dac01685510a5e1844041874b0f6216fc3c390030d761232059c4b70fae1dac0a181f30e52213c9b78a2302d615bc2be840b0826271c39b94a705c2284491489da815728941c287dd096e2672044c349144900ee15f88fc806f195432584df02a200da018c031007602aa01bc00105360294976803705fa192c322865300e200041d592670112080c06f835c811309d446a40378caa0bf43228653000202cc49b828f03b608d427582b0805306d4238847513f900061cd8007060e000401481a7011208fc18283851ee200dc1ce835b0b722f245c78977150500de1aa8000805302240148c1b000209d414b846906aa4dc2014c3050112306c000936b00e200a4313933700124ce426b89ef036a11c47ed904d0d7900a6044800100e22e1413583050846306c11f829726d60e1405881a7006e3c5c7518f0d1e3200a46cd403780e2082c3c5880f01963acc7e280bb266e4ce426080368197501c31940bb84161e4c3a7878b0f2e1cec7e18f871d663edc7b68dcb0a4e168c1de80510f0644dc0a3890908de05240bc815d0a1902261ce8088814711f45069074811302ec044803d0022001c000829726d60e141ad835506ea50bc8e680a302ae09d2051c35b06aa0dd4a1791cd04d60ffc943847d047600d405180ca8177022401e800700020a5c9b580b107220d6c1aa8375017609d408b818682af00d49b88156830f534c01a815788fa34c208bd1cd114e033e0e9803481770dd4687834304d602ec8e682af0332475c15640bb819e51cc15781991c8a07a4a0580ba819f0e9c162870d0e2646143a2803504762834065ce2f20ea101406740c9822e0dd205dc4d728d5022605d800700024dac1c2835b01120d547398bad06ea50bc379826904d6089c283895d0069022605d8307000e00041ad8305052e0e141ba80a72ab2135c04480a701620d0c01a84712a6a141c23e8bad239a04f41579473225e51aa044c4d7036a022450a84cf006a2eb41e684730a0e41d204ecabf1466206457040379f7a27bc88a40298952032417c8f068003023c14b936b070a001c17c8307060a061c15b808f26d6001c0008029006e047c6de9205054a47348c28035031209449198e9924c6339c12b8e24806f023c0008029006a023c0038099013a055c2f180c1006e2e149b583430ee21cdc06581d304a248cc2b7818903fa168c74c92630e0e446c51b87950c621e1432f8d0f1965055e23e91cd01e9027601f8f3d1e110266806846508e61dc44dd4029800e2e149b595591de6029c05d80291d5236447588ecf1d8207e488d843b04ae168c1dd86110f163b9c0608787006a15cc76b904d1ddd00060038b8521a63bc4003803701623a247b090071f2638f484181f922363ea407f825707761e2c00091711a8e026404e81f302ae07fa15bc3850d7a10846ea8feb280e3fb475c8fbf1f320324313904d25a5061e3568117060e4f4c1828007011e061c44b84dd011a34cc9ec81070b724d6a0c3c681060a0c1c17c8007011e501c6ea88e509ba10c2010c021030d03ee01080fa856b008426c42b180421c6209ac02102690a9e010925c851b0084188425d80423a3212dc02123b108d6010867884670084825422b80424cba069c02101a504e60108138841f008479641fb804225aa0f5c0210d8d071e0108910837f008432141bb804223e20dcc02111e9009e010802683673e74786825b1b9502264cc8123135900ae040947b0056020403883db035e023c65e80e91d2900ae04083db1106141403880891ade4b045c9808100560f6c0d7808f053a2fc40dd81b3256e03648fb94bf11fa4da40dc93ff0a3e00d44d293928373066c9ce41b38a0a01c43e34089810200ac17a829c810300ac99d808f007a329c04490770d9e020417a829a811301c42838ca714ce016402d8c470a0a306c0408bd1053617dc23e87c10b9e0ac2015c50500e24cec01084b10c3e022428d851500562464838408980e2023c044827306124cec2588f65212a0c1ca7a81fa81134cec2588f650a0e0ad4266850500e2023ca5f805d015a47e404481b3082e0f6423e80d914e906ce0388713054625c4910831e835f023c0d784db26760ad434b81b3008200f439a9095110616a467a930b007a0a7453a82bf08b106ce047808900ba06be0388958835301c418a41a780ca007a0d0c32d0b3d01ae9f8806a82a70e7437b942100e240e2070c39b03ee061407081bd026e4b0a070c39b037e06f4a8b86f915c9025e0a98d0f012e0d0c0328035007e11ec0d081a901c21d5c3ec8be9034d038601a80e1136a44ac56540e1806a038462b41a9812e0d5c0d0803f08f6054c04b834300ca00d40d48acf136a1e9a0d4c09700ca13e40d081531a1e0d0c01a80b5090a06e41c283871f6654fc5378b9d00f228ac3b441a1807e11ec0a98d0f012e0d0c01a89fb03420d5c5028be90fb61f4440484f914023bd476e89cd116227b20d0c9a7006a)) (q (ReplayFast.packedGroup 6 0xf446f9416b963a2054550416788b611cc4be41618d7248f20afc09b1f99005e6a0801682bb0e2c1c141578a763d220a6c0b9138105261a88558828f1c5c264413f8036087209dc00f24b104c609f8014822f0e14642411385b60e9207ac19312e50356102822a819f0d54aa240cd83c20cda062c99d00fa2932010c047004102ee23392c08107072483a4017858e3cca00ac0bb01ea4c3c9f8801705363f9c062801521760a4200ac0bb002a020c0628e7f2172033a035cfe700d60a6a062c015001e0d7205dc0bb002e3f9c151921f018a0054038800f002e0a6ca2082a2818b003c0c440bb802a005c007829b28ae003403881892881025600785988107005c1634015802a0b3c0078083002e03d4038808f09e606240a587eb240a54a46ae40878dba3802041c015059a021c07a40158106005404a8a2e8107003c04189d9002a005c07a8095069e00d40f289db015a02ec85c8561021240a412f8de6817702b40b04095801e03d400a801705363f9c151806b00e206248ed8295012a023c4468a41234e4c7ca38409580e20a8c7f387eb0f0245f2035c73727e2193c3e0806b238230149f5936a81070b5400ac9b3002e03d43b88aed018a1cdc01a8083002a05443d5811301aa4f3c57981bf1482110a00ac035002e03d43b88aed136607d400780c10e5202540478a3913f201ec9dc8e01002a0e341c48a9b15d207dc26b818319ca18dc1a58ae727d6448467d93f0802f003c08b8017019a05d405d89b303da0e7404a89f90701033608b839b01a9005e08b8391002d02ee1678117118e03342b7839b01aa0e7404a800f01821ca41c289870d2a4e8ca0787d7137a219c9e580ba822f0b54166839d07220e6c8d08385001e26844ed89cb13b20d3c98287d5109a0e0c2b384d7260a1f4c0f7800f13b21ca44e986610a0616f43e0856f1965044e0f29038821b1ae43e2848b0556494206fc4d713a5035654d82cf133d02ee26b8014812b2be416789c6802f2ba416789b6802b33a44df400f802e03d404a800f0736005c0a88897011e1a943568015006a18d44d54095802e02540838419004a02ec00b800f011e1ab400a863509ba023409180de8177003c0018305220e0a8a04ac00f0a9a003c356801506ae023c04a8e07002e0c8c25494710119025635686a517e9005600a80171e7a003a033c2db137d00560078017011e00944498013000e047ca2e889703e6041c1ea855d0831004e0039456801f003c00a86410c9a17642d3400f802a003c38980131246019c28c81fa80cf004c95b8713059207740eb8da6802713740098067002e11f2033c8930176005400780670026193430e8713071e47ec04a40bb801e005436581fb0ad6025645b818a802747341458287002a187403386d10512004c0fd839b0462096ca7a4013a39a0a1c033827d011e003c00b8025145e041c0098dcd02be12ea033c00f1bfd0056007892f002a0c3c18b8003021a4b1c84482870e6a2a4a00ac017001e28bc0838015004a4bbc44b892f1afa0e141c8839b07aa10640ba806721ae09f404a925080cf035439a8cd2802b005c012800f25de225c4978d7d0de6193c16282c90746041c13e80bd03c203541ea873d0d7200541c2839b0832343c1fd84db16010056187842b062d003e00a806705fe0a6c00a806705fe0c0c00b8289050e10ac0078ac31909019e03380bb01ff0a5c03883168177005464c801500ce476c26d801709ba0234059c49b142902ae049907480cf005c0388317073a225c1c28c6525c6005416f8d0f004a0a7413e806705ae0b544fa86b906d20d3461c40958f9613743bd88770119019e00b81070832005c1ea81750d72009416f83690f961dec43b88bb0119005600a8071062500560388067002a0c3c1cd8d130006137409d40678c960e741874015802e005414e827d28ae4b8c08e801700ce05840094067853a0a24a2b800300ce530c00b88bb1945005e39980170156015404a858b030217ec1bf80b305721a6404f891d041e052c0f5829d05120a2c6c6945704ba000c033850707e902ce0558055012a17ec038837f0302162c00b87330d5a1a6404f891d022607ac1e940958166025404340b3817602ca06fcd87006902ee0558055002e1ccc2c581810bf60dfc35680bb0d3201c404f891d041e052c0f5829d05123634a2b83130a0e011c58388fb07e902ee35680ab06fe17ec39980bb29ba072a05dc05506fe17ec0c0858b002e1ccc38881eb053a05846c681a081671ccc300864f228a090a055c733007e44b4882803501560b3416a8465139d02ae01f80990069025639982cf012a00fc0418034812b005c3998055012a17548ea858b013e247434c81eb0ee210944414095859e1dc4576803500aa516c167808f20ca01ec700839b09b62bc49e787988107118c236912d220a2bb2031c0010535015e0318e3a809f013c970804f0d5a0024006804300ae278439b80830f11015e02780ab012a0024356835d05f6493c0ea80568157002402186ad0baa0d7409992c6812b013c2b08009001a4dac11c408995062c7403c8a0681070024651814c809f43cc027858b0d4e0024047814b0c0a1c4c2ea842e809f43cc6c48009011e43cc0a585610086020c099888f0262054c25080710e6e135c927912d020a075411b804f2a5202243d181651be5) (q (ReplayFast.packedGroup 6 0x272051c009014508b600488ba803f002400f422b80120ab2110c009141903c600480f0820f0024083421d801228ea10ac0091c39036e00480da841f00247fe412d801204b2102c00907d507fe004938a81db002407641fd801251da093c009024d008e004802283f3002464541ef80120aba0f6c009112d07a60048d3a83cf00245f24199801206620f2c00906c10136004804c83c700249c141e180122b0a0eec0090b290236004808c81ef002407b413b801204ea012c0090049075e0048e5483ab00240f441cb801251aa0e4c00928f906fe0049472836f002456341b5801239120d9c00908d506c60048598835b00244cc41ab801227d20d0c00914b506760048b72832b00244d6419180122dea0c0c0091441059600489e682c3002451141538012275a0a5c00916a104a60048ab6824300245a2411b801211f2087c009152d03260048b98818f00245be40c580122f8a056c00916ed025e7f58097013e3f6c21f80071ccd025e0038e671e263fa445b8fed012a025c2a68eb8812f10fc7ed88550f1600243cb873b299606547e5847d0a0a141c223885d1baa32fc4288f53253e4cb47b7822114ce135c26e85130a2e0c6433f837a812b0c6c7f48fed012a1a247d1409580323122039c0091e7901ae0fb92b480cb019400482d705aa26b2032c009084d018616d8a1680530024014405980ca36a40308f6300e2016401a4065801200d404d8f55000e0a741e894bf253e12bc23e83a1256e0bd2030cda9006a016487980551d5201847aa8409093e3d3407e86810d5a09c479585f912ce3d6a030cda9006a027c02cc0192869010e00494731c8a1a340f4403f842a43cc4678055006a43cc0388043052e00fc0f1827105fe1baa01fcb8504f2016401f840f0802386a02cd075218a38aa021c04300ab002404a40438086078c138404380064054883403f9c1a0f7c8314039801201ca013ce9508421af40538525007e4a1c0db81b103561384278901b05ea1144259862b0fed00167df8e9500723fac3178043004e1dbc087814700aa076437b84351faa029c0f180051f46243c138834480ab010c0db860c8073128425c80391f7e3a54013d235004e189a01cc4b905523a52013c6bd0a4a13849b28420801727bc6c782571c51002601c800900aa002ca654009804e0154005800900b2027c5348f1f00ca398a02cc07100160a7413e82a300aa00242f18437033a39445c28015006a35b417982a5050e0e6c0f2878f07ee1ebc03d82dc80ab1dc40059274809f0cf48cd40398012023a005c009011e002c2a6800b007201c4000804f00aa0c5414d818900b217f42fd91db08c6054c004847b1d320d7404b931f065e3634a7a821f158a1e8c9da40598072013c2fe85fb00aa01c4004831d0312018402c829b196201ac18a931f06f21c7426b911c80d7153400540618016000402780390016015403891db0312002418e815308f6141ca3884d71126078c74c917d1eae117410f92630f462a7c1208e0d1b8210d46dc404f8072002c35681891e3e01645349503053632c40278071263e00241ae40598002002a01cc6030a0e01640058001294e1cdc030806b001a365c01c952117a24754005800100aa118c003815300120054060821f1cc21744585406b8c0601640058001294e0154003815300124dac1ae81d31c16536c1fc9121153d018639b91d500160024000806a80b3002c02a84630012025c1ae4017a31e005a005c00b00aa1ccc302800b00c2162c00487130baa10bc8ed814a807f4054292400b815a00248d7800b00c20024003814b0ac2097c056828500b2128405885e3007e06cc6e58fc51e1a3f0c060802f0d0e065c06386951f4e01ec1c88a73147900fe0058061015a3754142815301620024207803f10e2031c34a85fb00fa01ec06080c51a321ca41c68e71128e3c0c78d87d3147a27e43e28160815b3e8c005c007029601842b08009002a01c40058491052e0a1c18e8c848017002400a85d51b0a01840388007029602b4142800b066a487c189400b80c202b4003818900e2002400a85d51b0a052c1168121006200d41528059094214d462f91cd1d3255649318255023603043c5879306a2094413f879f0ec6002c09440ad800e052c0048015045a17546c2806100e200d492180150bba2b5c14b8121062d018698793f100120184032d503002901863018463000e052c00487710f82536c1218f77012d016600380610c7e344c02c815300123e8c4388e81083a4ffca0381650a6e25c47d8406180b20a147d140598012005402c81532292175412f87c080b301641428009002a009c9a680590baa36140a982c1243e3a0406383cd26f2421470680910c6e031202cc027269a1dc40c493a0804f00241f080148013060401380610322002402c827500ca48ec3e080c9242501660308c1b04d200f40f180010012425499d80631b2e54847ff81b4804f01840d0803d035a4254013805d1ffe016402d80ad0012306c03181b58f8207dc5e88d06835b4cec0d0c061000e06840c8800900ca3ddc3e084d7094906860c8806100aa0dd2030c51d00124fc40c887c10e6e529c2e78061212a30da030c29d054609d40308507034219440f38d1d064906861bb837318810606056843282f337cc1d98179030237ca0c3c2a5285906068fc939c82f3) (ReplayFast.packedGroup 6 0x34606a899d00ea261401181bf1ce21f54426838d048a06b2011c02301aa2672011c0232a262632011c98f00ea26140d685b900461c8c874827d01a2135c4ca82cb239a264408d83ac81a301d44c2838b035a091443f87ff0e4616e4874827d131e264c8d58444804706b401185b9017f177c06c81ad0e4601d44c291cd243609f4874898c80eb03544ce807509ba264c26d80d080eb266c1cd80bf132604dc0d685b90e4607dca7a84d71286265c4ca898d0cc20e244688f371d8a01d443d81010a2221a4433868a817f06b42dc80bf0c6e4efc43d887d10ce214c2f8898e81a32654068898d017e07dc25081ad048a21fc3e88885132e06144c793fd079a0e6c82240d18fc602fc0df83971f6102fe1c4898d035a02fc24140b983064b5c389888705da0a1c7719089017237b205fc893037d01d60d6872300ea261435b8293038a05bc0bd92491c4e26340df802506860a1c05f8ee3254e0e5c09f9265044e034436d81fb04b6319203ac38d02ee0a4a028c1f5076e1f5c43388210ed6051490193cb1036052497e83c900a201d42b883ed0ebe444a082c6b925b903ce707861680ef120440e882500ed0356398839d24ee1bd43d586f701aa24e4079829f17e2499c008924d110503ce398839d0dea1b0493b93ed01ab03cc1ce89390e62054437b86f50d82194c1588105021e344c31f830d238a08bc06a410f853e04161ce86f70ca61cc437a9279284203cc0a882a305121afc689921f061a471410192a881e70e7437b8037054503762be809c8193220c030844d049a00d2062d22b0c2902be0cc81e3021e032444981b712ed021604b843c80f3088c0848189053a02bc61b406f950601e4037925b167e3e8420a8b1c80f301bc50381f1003e00d45d2804715a2496c59f8fa112fa2a4458e87d70fb61f4c26e876b215a2ef406e81231782051406289e280df01bc503801f006a1cac026812e80df281c037801f006a1cac45a87d71042219c0828bc900f202145e0881b02924bf49e5860f01e621aa042c07909ae2ef203cc105179200d400f80790b8a281c45a87d3215a460c10887d710ce1efc2cd872b018602240f88957230e2f0426a8b8f0f86050c93482170a6218e404283210b4a2362082ca07003e22d43eb876b03e2136c26e8bc1177a044c8ad4079809a007c3958b63011200d403c8bc9020a021426e8bbd0227048c0894079803e00d433280790227011c5684079803e15d450388b50fae219c3df876b16c601bc044807900da041491280cf171e198c3e1832725d61d0c3a38d42820b04f40a18145171e2f0433e882681bb281c00f803506b244048058211295a2d8a062c77b02ea037429c40bb812e1af2023c151008e02ec0828113144a03145e4872b00f611dc09780c5144a2f2423b807b06860d341a380c1173604ac5e991f716fe17143ad82d30ade4f02095c0c5144a11dc03d81f102e244ac5f087532016440485683e516fd044e023812b02a204141a880bb025a07cc1db81131976199446d81f9008e025c0a88a071fb602ec096810503e60edc3ed875903ee018405880b701723b6c35e8b6320ee0e6ca8b82b4825f07cc1db87d70ed624f2095c1510099044e0a88047020a0584285801e820b011c0a8810f1506267423b8fdb0236011c0a8810f1506267423b80bb153215dc082834305660d2453691f714be030c3ad87a500da0e7a082c151021e2a0c4ce80bb07e62a6205dc4dd008e054407f8bbd0256025c08281131baa137405d82a90545044e0978d7e820b011c0a880ff012e13745de8105023a04bc089412b80da1374082811386b60e6c14d815104e2515c37f82670a6903fe082835b022601b4082839b04e2515c13d829b0dfe03fa089c04702263754082835b025504be0d7940682571374023815107a206bc09580f1142e1caca578b950766042a089c10509ba011c0a88a8f022606bc1ad812b26520252095c1af09b61374a0380bb05321dba089c15109ba2a3c0238097079a372a082c735008e054404781a5020a044c0978df3068a19cc0e1810f133a1cac2bd88cb03ea038416c812b14be2a240ee81e1239a177c14384c4838705440478105034a044c097834d1be5044e047804702a229344e3807b1ba904160478047034a01142318151068604140838a4d138e1cac03d9309039e044a082c1a5008e023c03984db0c9e04148b741a5811e011c0a8801f163a281c0448b3f1fd6025c0268dcb088230d2097c07d067d018604b8e94808f05440f68199008e135c030408ba39a046a030c1f70736112409b9517017253d436788610e1a08d2023c151033207b4030821d006a011c04586730519022e11b8347034a0b6c064404786b60e6c26d93e50116011c09781c705321b3c22c915f038640fa045c39b05460c5c003807123f2022a11bc10f05b6267210ec151033207b411b8239043a0034a2b421d808e04bc367871700420e6c3878c850a2e079c1e0821c84730c2403883f0846f08e41cd823684730544030839b244653d40098bb11429018603080f0846f05440f681f703320a8c05c829b29ea4694038823704ea545c57f86cf0e2e188426f4237817207dc11282bf0372137a11ac1f7023614220afc0971fd601147ed801f0bd210ec7e040459fb6057c02284208463135c136822c813b12b408340098012)))) (q (q (ReplayFast.packedGroup 6 0x11d416d81f50b72009c010806f156213742b38a53091e0e2403c841501f62cf45ae834709b622d42fa8b5b0fae1c141b1407d89ba159a037c04f00de007c40a847505b607d439580270042123c1c48079082a2ab4a578a2880df007c23a82db03ea16e4013802109ba159c247838900f2105407d926109b6125c03e8a5900de295a03ec567003e0b6c39594af16862d04037c4812195013e9ef801f009e276c0cc806f03ea47bc23b87db14be1d6403d8c5701fe2aea027c3852a4a01bc52f80ff070a549403789db00f6007c23b802700422aec05a8387186a01e420a84c2803f007c06a80c6803f013c094839b0342013c094801f09ba06441a881f702a607d4a2284ff026e02b426b8943037a1adc0ce807902de13a41c4847f01e6001c317952a803f013c09481a10e4a054c0fa8567003e06441a8863700fa15b403c407d8ace064401380210c6e01f408e9299190204849dd819c80fb07dc4a1401f804e00841ad804f025207dc0d08153004e008403e8121082a19cc03c8d590712007c0b4807b0382380203ec1a102a60d1c00f807b02f1013e0d0804f02420d1c98287d70ed6054c78a807c809f01f40488087071a064c0d0872502a607d40138021009e159ca0781230322105419d80790d7205d49f192ad05be2582027c1a102a601ec26e819122ae013a048c02706aa0082043ce710fb60e340a9801f08e6252203ec027034e008203cc07916a629440a589cb12aa2d2a03cc027004203545aa835b14a2272c0fa822b029616e423a848f070a01e459d834702863ca42fa87d70faa1c1438187bf109a0c9caa782df0c5e0c3a03cc0d516aa01e455784dd0ace272c013802106b629443398d5902d22d2c03d83cd03ee4a0c0e087b31c1901e60a5881513950166173945905a2053c12d4027847e009a027c4d7033900fe0018316804f023c0108027007e01f400a8dd4807f0354013801f007e2d8c40a8ab08087297c40a8a28807f007c00a8483008d009e00a815301aa120c4ed402181aa2be408380150905005e152938e802306540d594e302c100169a780110a8607f40028271001e025a008c09f0d5a001c00882830a92062407e8073047e4d3c8798d6700e200142a1804f1c562da400b82a502a9005e02c830b04363df2008c00705460e44039835528ba515c3568385053a09f41a1934f0ade00440378021002e008c4af8a628043007c56781051745005e0378f3b12ee14043e94011813e0112002c543000a04246cf90f1002207a487980710626001c0f28561002e49fc0688c051239001604f854303d204240f290f300e20c4c18b8005002f001c14e400580e215841b7848901a2075c48e4003802e15340138271000a000c02184d10086009c2a6801704f600fc04680270a9a005c13d803f0a0e0014001860d0086033c0108271006a158403890f30ade04740f38329022e01e46dd84df017a036415f941d019a0a7432d80b1012a0244043889d24850246177903f01e1021e68780cf02ea067c3bb87730ef6219c249887f010e02bc0f180c50d25021e0438090812b37cc8b6819a812302440ae81fe810f056c9214079800a000c09993db0115010e013854d002e09ec01f82710ac20014021823d0dfe01fc09c84dd026201e47f380a7014a0bfc050811b0dd6118203fc00318fa0cec11984de8087153400b802704e2010c37f8ca28087005c2a6802704e208a41088005023a04dc68784dd0085009e2a683b30781005e002802702761ca4007811d01aa07b401a805501ba00940478695002e098c03f83051c82021c0b64017800a04ec00a803501ba047401292b1011e015406a8027001e26fc26b8065038e3b8c1cd8e61002d009e16a82db020d001600284bd004d0016002854d012a009a04ecfeb01aa044a002c071000a0764023809c800b0ecc7f580d501520014089c01f0b7201ba054c3b3007e141c87984fd19123a5204ec54d0766035403881d900de00141188452800b01c48798ddb000a3c3a04dc07d00fe008a00bd057002e0272046c11b09b64f948e6818d0bbe1e7405494ab0b1e04d2026c463009a136c046404d809a118c02281a70bde026c08992b704224b7c81a91cd0516134c95291f721f2036406a82c302ce11d4830411381aa01bc0d381b3141218dc1b5943b02fa07cc011409b88c6135c046d0350071013601a846301aa0134110847108e6026c81a92b723ee136c26b821102ca060401180290e4222241e6824880cb0194046407780ee2192087c287036d0196032813b03da503c0124101852e0b7c17f8007021e04048e6936b1a2600041c88113254e115417b819b0a464e82089c08d0276009411684d706a228bc1fc892a82030e44080410f9a260a5c00382ff000203542508a15280e18ac8c584cb0ec200d40b981b10cd64a9c10a92328203035411581cb03de06fc0da819909ae12fc75681c908fe4fcc3e440f181e227c416d8fa281f7137426d894481bb1a0406e40d181f616bc0f58628817f1274613407586e22a32011c0d5133a06b42dc8023132e01d44c2838d076a48640df80bf1321008e06a899d00ea261401181bf1ce21f5442687d3215a1f6c3bd87d70f7e0e3468781ad0e4626242e280d1131a063c1c88947282609f44c582df057607340e785b90dce068c372862f023a1c0418b8343064d) (ReplayFast.packedGroup 6 0xf3414b806280b700ac3138d8b017500a6027804b00a20ca414b8059170a0b7c0158391073600a402d80930bf2020a02dc02b008a00c41058791109602c4689805b0056088c2ee866b01ae182c9cb81e68053012c14b83cd0051016600f839d072201642509407142a0464315849b06a6051c9a89119210a136c10a40598096016429a8fbf00c7022c1cd81cb09ba040202cc39d07360e440258535009e02c416f802b20ea01140148059254e016e0cc81ef04563ab43e5877b03de343c5434059a6a24dc47634029805601141ce839b08e211cc1108029239a135c26e812703690146015854704f6041c028802b1a9a3ddc2f5942480a342e47488c5f05d6080a027c02b04e2007a025c2f90095013606e813a809700ac025823f17da015474a404b8096013401a80ca809b00ac2729395170a01241e680610822103c026811b0a0e220c9688451089e015408886cf00a1013674b83e301c61732025c04b006a0182025c02b0092028c030804b20ea141c44180c908a201540888271053a4f6c028404b80560264026927f26250106226811a8057000c0278851003e09a4015804102364cb484a92b70a2a39ac60d876100c601ac6584041805601040278851003e09a41d990951ea644e4996804b02821454104878b0f2e001c14e8e6b186e43ec01c82a514aa3a5c6a183e6807b343c00681bf03aa06d40f781990456050c3318721021a3302015d33b009e214400f82691cfe0ecc02c811b0a0e4adc0158051007a329c0318c1b01a6016c6b8922280b3425402c8fdb00720214653806318361d8402f806b0911016613480350206017c6538c2b075e39aa027c3d1076647e4151839b01aa0ecc8fc9493009e01b402c81791a1e2694062889d05de4b1407b405990a2007c1d993a923f20146a499312809f4cec0d783170722010a023c0b30625010e189892f0e6a042c5494027853a30142a383130502189410183350895009612a82d505ae515c151839128ba0042011c34328ba515c00840218c9e007e012800f003e120c083401f808e009c012800f003e07cc06a8107004247bc3ed8043003e07cc012800f0042009c0838475091d00860108027004a003c00f81f301aa041c1c28a9f050e008c027838d153a11d42dc8347028617d44f988030e0a1f5c55187bf1281013e1c2802501aa2a7c01082870046009c00f810715560d1405a8475186a01ec0444021804e009400781070e56035400f800d0186013c54f8051155602d423a865d1db60d143a990ad00410146007838d153e0e1406181070b8a1cac6fb909108ee0f0c1699557153a0d0c35a404f804e0034012800f003e07cc06a810723de1f6c3ec8853020e256c021caab020e11d44a44027804a26e426e89bd001e025caa04025803e07cc06a810701820d440128043011e06c44dc80dd00a235ac027802723dd01461cd80b91cc2415a027c0c101aa009400f89b901ba0d440f981071ad6019453884d700cd010e012801f01820d440f98107002a27cc04789b9004f32ec2318044804b00940608107003e255406a8b1d149e1f6442982db03e61cac1078f8908ea003422f83850172448a012c107003e03044aa80d502d500861c8802100470b9c46181db06f9008613e828722ca003200fc0d5004a08147f5400d801a007c06a80270042008c0df8a5f03ea010c51481f7026e13fc4a180790bc216e41c4924a80870034011801f01aa064c0214027801a013c52e4021801a007c010802707e6008a013c00d14a5008602782130686159c0108637001a007c0118a530aee009c51480e114b2025452b866100ee23b2013c72b078a0e3431b87d70faa219c426868b0e022eba010c0d514be003606a800d003e276c027806e801b007c03e8815001a008400f807d05b607cc027802712aa2ae409b839b00d616e46288078804f013c5b08021003e01f452787d5109a021c558400d804201f4013800d00b2135c00f895506a20b6c39584ff156a13dc0284059803e25545ae402780fa205400f4021803e01f440a8567003e01f416d81f300b200341a889550c6e308c3318b3d16ba2ac4013802106aa0382006c01f00fa0b6c0f9804f004e008455c8b7903ee0e6c0c294f51cb6545c05b9015001a06ec13b80e108ea16e42b782131875016600f807d05b6013c3958091157201645a394af16c10166027801f05b6009c0108355012a2dd404f805900f1027e2bc8884812b009c0108355003e0b6c9dd911700f20b7c1c4913d0ec9024600f807d0e56293c31b87d5109a1b7a03ec1f3009e007c3958027004227641a8807d0ace503c31b89a1073602444ea86b7124e49144e9838913964eec4e485b90d3e21eca5c4091873653d472d811d001a4a6407089c880fb013c4ec8351003e01f479487d5109a02444d080df0b922732048c01f010f07dc09b89430b72234403c407d809e27641a881f3003e16e403e81ef03ee13fc09b89d512861adc835807880fb013c4ec84d7006a17240e4406f96fe25545b1404f80fa01bc02780871342007c2dc8023003e1cac0138021257e4fec4e58347082a2722043c087003e16e40fb809107364162048c02700420e241d489cb06b6060c20a817900da35da043c01f139a11c42dc80270042008c0f9845f0712272c20a89c9068e136c61d815913a501be00f804f102a)) (q (ReplayFast.packedGroup 6 0xf6c00791f9119d003e8fc827300160f6c0198035001a0a8c14e80e9072214145c9888318c2005c02d80570076195c0cd8037267603ba005c06d001e00841348d3f00160d0c003829d04fa0a8c1c8945728ba00cc01a8027008a004401180e7080e00ba013c00705460e44a2b800d28ba0d540198343007a009602a811a80430c6c007c033001e329c02f800b006a0094201802a801f003c13480290545003e8fc827300ba42540078505119d003e14e8273006600340748547062e0e4418980270c4a018a006c00d001e00ca006c04f06b6003401f8020801b008400280470086019c006803880cf136c1364047804200141d9827100e611e4313800309ba136c038804700cd01ce1d9839b000a137426d826d0c4e019c03f8071008d010e1d9802182c60e4413d802100ba4b0499d81af0085018e01d82e900c50086139802080df509c9e34059854a016201ec2a500790036046800c80d70a9403a4069854a4f9a01dc03b0019019e15285f280cb0a941dc4063854a4a2a004c00911c10186937800c80b7002473a4057a71a003202ad2b70019014e449800c80a300246b0404b801243da022c00922fd010600492728073002413c403780124632019c0091e2500c60048daa805f0024729402b80123d32012c0091e85008e0048f54803f00246d44015801250d2005cf5f0013007c004804b003e002c00a401f8016153400f8023035200ac08f40238046000414e827d0049008e00f800b0056000c011831500e2047a011c01f1fd60024000809700e600ac6b48441199d007e004801e8037026c00f401580060c4a004c003001200ac005824f06250026004802b002a38f2004c003001201c400d804e8013002400583150002008c016c26b00530a741c8841e8047008c027401b8036005420890ce8047002c18a80010036002420892d0803700540049082802b000c015801b004610d4712823f005600240188b870f161e4c00a801b004600a401b807106b60c1c700802d0c5e00cc31984a1005e002c25a9143282603d40538429088e092c3b1873b1bc238ec70d8057024a08342da881b07d100ce21a802b1c4a046c22681d2805f00ac6c8402d8046006c21d802b1c55008e00d802b0012383200dc009005e00cc038801b077e00b4027401b8036008a019c029002900be0118015005e00a4038843b217900a60058028805f008c2088035040100b602081d080470054005802300e200a60008314804700248408009047e00ac0188b870f1a1cfc00a802304ea1e3c3d78029053600b47f3800b062a00bc2f58053006e418c45380690ad6036c08783fd029a07dc0dc402f80123efa016cfa700a641049b2821e8053002411f802b02be062c83a88a701d6061a011c001002b0a8c00a80230882002421d8e9725a209ac08d8391256e4c4a011c015060e08fc015800900622e1c3c587b100464214005800900663f841af802904d6107c14e402980124b42011c01500123b44723826b08720a742c08ec8802b00ac00484e5002a006e208804e802b15bc0048391053a09f4015806111a63ee40114009800600ac00a8e3d002a002401580051c75002600382a3002a0014015827504220d541ad8343070a025c2f5945728ba0a741c8800904fa004401580b51ae500560038005002a006c867401d84fa004200dc0151fd6006c07188dd0032428a00dce9f002b0a8c183823f005e081c3c587b1000a0d541ad800b002a006c8028e9d21a23bbc7f080e306be517414e802d04fa16e4011401b800a3fa200ac015060e08fc01782070f1a1cfc1aa835b0056025c2f5945728ba0a741c880af04fa008ca9880e30afe3a4c8d980350ae603b200ac005005609d414e8391271e0a9411f802f040e1e3439f878f0f5e025c029942d01c63a2c63080e48017002c0038015001600140158c3d17da007a00ac00b000e0a8c0058005005630b2005c0290036007411f80730052005400d801d047e018c005889326a1002e015801b199e00a48c9801d04ca0bf45fa86dd05f62e1412387911096055c11f800b008a095c12c8e34803b00ac01f8bec8037007c0288355002a224c9a880290546007413592b705fa2e141ad82fb0056079c17b80f9003646146898193023600e47ed80ab20ea00d467688de80a3014400ec01d003d0116022805a803b0054449802b002a47cc9a8827b05fa151c13a822505f600a41518fe70536301401d82f119060a9c027802b01aa28548548260802b007402a807300aa007400a804505f60bf4014805b094227bc0ef8063043218ac031801f06ba368c32785651aa1018e195802080b700ac91a8ccf003d011601580731eee4544010401d809e01541ad835505f60bf416f801d008a15bc02c9406808b00ac4538172803b015417e802905be0d541ad802b05f600c4022802b114e3ddc57d8d4d003a01642f58196808b01541ad835505be00ac2b7818900b20114283850500560b7c02a835506b60164022802905460a6c08a8cb106f202fc3134059837e06d40ea872919b100fe038803e80ab000c02a802900960c5a02ac02b04f60146038803f0053000c014404b8056007c5f6904923d500a6180804b000200a4027c035013900a60158029047e2fb402a817e8053013c02880590052015202cc02b00b60112014c059009e0144014805b0096) (q (ReplayFast.packedGroup 3 0xd5421080350072000418a82df00b2014c02a925505ed002e005800f8012001c00288ce8013001c038800f06aa001c135800d0ade00cc004831505be0164012400980120004007c00900170c5c0068313073604040194009800e01c400382a3000a00b4006800700120a8c1c8829d000a01240fe82710a26141c189800d000e06240f3806100d60ccc03240098766001e005827b06aa0d0c13a8033006a003c0288009008a001c009806926e2517403780530039003e0058033006a003c00a801e801f00640058275006600d40e9804118c2012a005c00b006600d41ed800f060e51ec99d829b23da0204172400f8016) (ReplayFast.packedGroup 1 0x1c0008033006a00340d880030009001e0008033009a00d2002c01b0061000e04780018006001c0388009001a001c0f380050ade003c005826f04d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34323 : (runProg 6 (evenMask 217) (s34323,get4 s34323 0) p34323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h72 h76 h82 h86 h88 h90 h100 h102 h108 h110 h112 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R (R Z7614 u46 46) u110 110),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4863 u72 72) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1819,(R Z5963 u82 82),Z1819,Z1819⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6835 u46 46) u110 110),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z162,Z3879,(R (R Z7763 u46 46) u110 110),Z162⟩,⟨(R Z1045 u22 22),(R (R Z5019 u76 76) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2084,(R Z6174 u82 82),Z2084,Z2084⟩,⟨Z3071,Z6993,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4232,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1321 90),Z5241,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6494,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7185 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4728,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R Z5588 u100 100),Z1496,Z1496⟩,⟨Z2670,Z6735,Z2670,Z2670⟩,⟨Z3462,(R (R Z7384 u46 46) u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z7653,(R u65 Z29 65)⟩,⟨Z941,(R Z4901 u72 72),Z941,Z941⟩,⟨Z1897,(R (R Z6015 u46 46) u110 110),Z1897,Z1897⟩,⟨(R u113 Z2947 113),Z6855,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4000 u72 72),(R (R Z7791 u46 46) u110 110),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5063 u100 100),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2136,(R Z6223 u82 82),Z2136,Z2136⟩,⟨(R u108 Z3111 108),(R (R Z7033 u46 46) u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z470,Z4366,Z470,Z470⟩,⟨Z1355,Z5289,Z1355,Z1355⟩,⟨(R u113 Z2533 113),Z6566,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7223 u46 46) u82 82) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4753 u72 72),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u86 Z1546 86),(R Z5669 u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2706 49),(R Z6754 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7505 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7688,(R u65 Z65 65)⟩,⟨Z971,(R Z4929 u76 76),Z971,Z971⟩,⟨(R u38 Z1943 38),Z6066,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u90 Z2995 90),(R Z6881 u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4047 u72 72),(R (R Z7829 u46 46) u110 110),(R u15 Z305 15)⟩,⟨Z1168,Z5125,Z1168,Z1168⟩,⟨Z2189,Z6346,Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R (R Z7103 u46 46) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4504,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1393,Z5437,Z1393,Z1393⟩,⟨(R u113 Z2569 113),Z6643,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3323,(R Z7251 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z722 u110 110),(R Z4779 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5778 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2811 63),(R Z6777 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3578,(R Z7528 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7735,(R u65 Z126 65)⟩,⟨Z987,(R Z4979 u76 76),Z987,Z987⟩,⟨(R Z2029 u111 111),Z6118,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3024 63),(R Z6949 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z359,(R Z4120 u76 76),Z359,Z359⟩,⟨(R Z1256 u26 26),Z5190,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨Z3199,(R Z7150 u118 118),Z3199,Z3199⟩⟩,⟨⟨Z582,Z4640,Z582,Z582⟩,⟨Z1452,(R Z5471 u100 100),Z1452,Z1452⟩,⟨(R u113 Z2624 113),Z6706,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R (R (R (R Z7288 u46 46) u82 82) u110 110) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R Z4830 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,Z5862,Z1770,Z1770⟩,⟨Z2855,(R (R Z6814 u46 46) u110 110),Z2855,Z2855⟩,⟨Z3632,(R Z7551 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R (R Z7629 u46 46) u110 110),(R u1 Z9 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4876 u72 72),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨(R (R Z2911 u88 88) u118 118),Z6841,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3883,Z7767,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u86 Z1052 86),(R Z5035 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2096,(R Z6186 u82 82),Z2096,Z2096⟩,⟨Z3086,(R Z6999 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),Z4248,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1330 90),(R Z5248 u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),Z6522,(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,⟨(R u127 Z3248 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4736 u72 72) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1504 32),(R Z5611 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2682,Z6739,Z2682,Z2682⟩,⟨Z3467,(R (R Z7419 u46 46) u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7658 u118 118),Z35⟩,⟨Z951,(R Z4906 u76 76),Z951,Z951⟩,⟨(R Z1920 u102 102),(R Z6023 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),Z6863,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4012 u72 72) u100 100),Z7795,(R u65 Z232 65)⟩,⟨Z1132,Z5071,Z1132,Z1132⟩,⟨Z2156,Z6255,Z2156,Z2156⟩,⟨Z3115,(R (R (R Z7049 u46 46) u82 82) u110 110),Z3115,Z3115⟩⟩,⟨⟨(R Z483 u26 26),Z4440,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1366 u31 31),Z5296,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2540 113),(R (R Z6586 u46 46) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7231 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4760 u72 72),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u32 Z1617 32),Z5691,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2738 113),(R (R (R Z6760 u46 46) u82 82) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,(R Z7513 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3814,Z7698,(R Z87 u82 82)⟩,⟨Z975,(R Z4934 u76 76),Z975,Z975⟩,⟨Z2001,Z6078,Z2001,Z2001⟩,⟨Z3002,Z6894,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z315 15),(R Z4064 u76 76),(R (R Z7837 u46 46) u110 110),(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),Z5136,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6362 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),Z7129,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4564 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1401 32),Z5442,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2594,Z6663,Z2594,Z2594⟩,⟨Z3345,(R Z7256 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z728 15),(R Z4800 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5788 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2824 63),(R Z6795 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3593,(R Z7532 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,Z7740,(R u65 Z130 65)⟩,⟨Z1004,(R Z4988 u76 76),Z1004,Z1004⟩,⟨(R u38 Z2034 38),Z6134,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3037 63),(R Z6956 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z370,Z4160,Z370,Z370⟩,⟨(R u90 Z1264 90),Z5210,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2318 u46 46),(R (R Z6434 u46 46) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3203 u46 46),(R Z7156 u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z589 u44 44),Z4656,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1469 u31 31),Z5487,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2635 113),(R Z6717 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3433,(R (R Z7292 u82 82) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z758,(R Z4836 u72 72),Z758,Z758⟩,⟨Z1786,(R Z5899 u88 88),Z1786,Z1786⟩,⟨Z2871,Z6819,Z2871,Z2871⟩,⟨Z3641,(R (R (R Z7561 u46 46) u88 88) u110 110),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,Z7643,(R u65 Z20 65)⟩,⟨Z917,(R Z4882 u72 72),Z917,Z917⟩,⟨Z1834,Z5990,Z1834,Z1834⟩,⟨(R u49 Z2921 49),(R Z6846 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3942,Z7776,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u86 Z1059 86),(R Z5045 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2108,(R Z6198 u82 82),Z2108,Z2108⟩,⟨(R Z3095 u44 44),Z7009,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4332 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1337 90),Z5257,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2524 49),Z6543,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,(R (R Z4743 u72 72) u76 76),Z669,Z669⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5635,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2691,(R (R Z6744 u46 46) u110 110),Z2691,Z2691⟩,⟨Z3493,(R (R Z7470 u46 46) u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7665 u118 118),(R u1 Z39 1)⟩,⟨Z962,(R Z4916 u76 76),Z962,Z962⟩,⟨(R u38 Z1927 38),(R Z6034 u82 82),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2966,Z6868,Z2966,Z2966⟩⟩,⟨⟨Z247,(R Z4026 u72 72),(R (R Z7812 u46 46) u110 110),Z247⟩,⟨Z1141,(R Z5092 u100 100),Z1141,Z1141⟩,⟨(R u108 Z2165 108),(R Z6294 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3124,(R (R Z7078 u46 46) u110 110),Z3124,Z3124⟩⟩,⟨⟨Z492,Z4460,Z492,Z492⟩,⟨Z1375,Z5304,Z1375,Z1375⟩,⟨(R u49 Z2544 49),Z6598,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7237 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z708,(R Z4767 u72 72),Z708,Z708⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5707,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2745 113),(R Z6765 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R (R (R Z7518 u46 46) u88 88) u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R (R Z7708 u46 46) u110 110),(R u1 Z92 1)⟩,⟨Z979,(R Z4954 u76 76),Z979,Z979⟩,⟨Z2007,Z6090,Z2007,Z2007⟩,⟨Z3008,(R Z6907 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z340 79),(R Z4092 u76 76),(R (R Z7850 u46 46) u110 110),(R u79 Z340 79)⟩,⟨(R u32 Z1191 32),(R Z5156 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2223 108),(R Z6378 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3175,Z7134,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),(R Z4579 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1413 32),Z5451,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2598 49),(R (R Z6690 u46 46) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R (R (R Z7268 u46 46) u82 82) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4806 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1736,Z5835,Z1736,Z1736⟩,⟨(R u127 Z2837 127),(R Z6799 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3613,(R Z7538 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z148,Z3866,(R Z7746 u118 118),Z148⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4997 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z2042 38),Z6146,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3050 127),Z6970,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z376,Z4184,Z376,Z376⟩,⟨(R u90 Z1271 90),Z5216,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2340,Z6446,Z2340,Z2340⟩,⟨(R Z3225 u118 118),(R (R (R Z7168 u46 46) u110 110) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),Z4676,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1479,Z5493,Z1479,Z1479⟩,⟨Z2652,Z6723,Z2652,Z2652⟩,⟨Z3446,(R Z7317 u88 88),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z763 15),(R Z4842 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1791,(R (R Z5939 u46 46) u110 110),Z1791,Z1791⟩,⟨Z2880,Z6823,Z2880,Z2880⟩,⟨Z3647,(R Z7565 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R (R Z7648 u46 46) u110 110),(R u65 Z24 65)⟩,⟨Z936,(R Z4889 u72 72),Z936,Z936⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u49 Z2932 49),Z6850,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3980 u72 72),Z7781,(R u1 Z206 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5056 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2131,(R Z6210 u82 82),Z2131,Z2131⟩,⟨(R u108 Z3105 108),(R Z7020 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4352,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R Z5274 u100 100),Z1341,Z1341⟩,⟨(R u113 Z2528 113),Z6558,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,(R (R Z4748 u72 72) u76 76),Z682,Z682⟩,⟨(R u86 Z1535 86),Z5651,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2698 u100 100),(R Z6748 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3500,(R (R (R Z7497 u46 46) u88 88) u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R (R Z7674 u46 46) u110 110),(R u1 Z44 1)⟩,⟨Z966,(R Z4922 u76 76),Z966,Z966⟩,⟨(R u38 Z1934 38),Z6050,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2979,Z6873,Z2979,Z2979⟩⟩,⟨⟨(R u86 Z290 86),(R Z4042 u72 72),Z7820,(R u86 Z290 86)⟩,⟨(R Z1151 u31 31),Z5100,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u108 Z2177 108),Z6314,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7091 u46 46) u88 88) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4484,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1388,Z5312,Z1388,Z1388⟩,⟨(R u49 Z2548 49),Z6618,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,(R Z7245 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z718,(R (R Z4774 u72 72) u100 100),Z718,Z718⟩,⟨Z1659,(R Z5767 u100 100),Z1659,Z1659⟩,⟨(R u38 Z2767 38),Z6771,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3560,(R Z7523 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R (R (R Z7728 u46 46) u110 110) u118 118),(R u65 Z115 65)⟩,⟨Z983,(R Z4961 u76 76),Z983,Z983⟩,⟨(R Z2024 u111 111),(R Z6102 u82 82),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3012,(R (R Z6915 u82 82) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z346 79),(R Z4104 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1201,Z5178,Z1201,Z1201⟩,⟨(R u108 Z2271 108),(R (R Z6395 u88 88) u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3188,Z7142,Z3188,Z3188⟩⟩,⟨⟨Z568,(R Z4588 u100 100),Z568,Z568⟩,⟨Z1429,(R Z5466 u100 100),Z1429,Z1429⟩,⟨(R u49 Z2610 49),(R (R Z6698 u46 46) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R (R Z7276 u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z745 79),(R Z4811 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5850,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z6804 u88 88) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3617,(R Z7546 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z158,Z3875,(R Z7752 u118 118),Z158⟩,⟨(R Z1021 u88 88),(R (R Z5013 u76 76) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2055 u48 48),Z6159,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u127 Z3061 127),(R (R Z6978 u46 46) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4208,Z406,Z406⟩,⟨(R u90 Z1315 90),Z5221,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6478 u46 46) u110 110),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7176 u82 82),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z630 15),Z4700,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1491,Z5501,Z1491,Z1491⟩,⟨Z2665,Z6730,Z2665,Z2665⟩,⟨Z3455,Z7370,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1813 u100 100),Z5955,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2885,Z6828,Z2885,Z2885⟩,⟨Z3654,(R Z7595 u118 118),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R (R Z7619 u46 46) u110 110),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4865 u72 72) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1821,Z5967,Z1821,Z1821⟩,⟨(R (R Z2908 u88 88) u118 118),Z6836,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z164,Z3880,(R (R (R Z7764 u46 46) u110 110) u118 118),Z164⟩,⟨(R Z1046 u22 22),(R (R Z5020 u76 76) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2086,(R (R Z6178 u82 82) u88 88),Z2086,Z2086⟩,⟨Z3073,Z6994,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z423 1),Z4236,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1324 90),Z5244,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6498,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4732,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z5591,Z1497,Z1497⟩,⟨Z2671,Z6736,Z2671,Z2671⟩,⟨Z3463,(R (R (R Z7393 u46 46) u110 110) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7654,(R u65 Z30 65)⟩,⟨Z948,(R Z4902 u72 72),Z948,Z948⟩,⟨Z1911,Z6018,Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z6856,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4004 u72 72),(R (R (R Z7792 u46 46) u110 110) u118 118),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5065,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2144,(R (R Z6226 u82 82) u118 118),Z2144,Z2144⟩,⟨Z3112,(R (R Z7039 u82 82) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z472,Z4368,Z472,Z472⟩,⟨Z1356,Z5290,Z1356,Z1356⟩,⟨(R u113 Z2534 113),Z6570,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z7227 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4755 u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5670 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6755 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R (R (R Z7508 u46 46) u88 88) u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z7690,(R u65 Z66 65)⟩,⟨Z972,(R Z4930 u76 76),Z972,Z972⟩,⟨(R (R u38 Z1946 38) u46 46),Z6067,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2997,Z6882,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z308 15),(R Z4048 u72 72),(R Z7830 u118 118),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R Z5128 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2209,(R Z6350 u88 88),Z2209,Z2209⟩,⟨(R u127 Z3153 127),(R (R Z7114 u46 46) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4508,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,Z5438,Z1394,Z1394⟩,⟨(R u113 Z2570 113),(R (R Z6658 u46 46) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3324,(R (R (R Z7253 u46 46) u82 82) u110 110),Z3324,Z3324⟩⟩,⟨⟨(R Z723 u110 110),(R Z4781 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5780 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z6789 u46 46) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3579,(R (R Z7529 u88 88) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R (R Z7737 u46 46) u110 110),(R u65 Z127 65)⟩,⟨Z988,(R (R Z4981 u76 76) u100 100),Z988,Z988⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R u63 Z3025 63),(R Z6951 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z365,Z4124,Z365,Z365⟩,⟨(R Z1259 u26 26),Z5191,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2313,Z6418,Z2313,Z2313⟩,⟨(R Z3200 u46 46),Z7151,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z586,Z4644,Z586,Z586⟩,⟨Z1464,(R Z5472 u100 100),Z1464,Z1464⟩,⟨(R u113 Z2632 113),(R Z6710 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R (R Z7289 u46 46) u82 82) u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),(R Z4831 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1773,Z5872,Z1773,Z1773⟩,⟨Z2859,(R Z6816 u118 118),Z2859,Z2859⟩,⟨Z3633,(R (R (R Z7553 u46 46) u88 88) u110 110),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z7633,(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R Z4877 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1828,Z5979,Z1828,Z1828⟩,⟨Z2912,Z6842,Z2912,Z2912⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3884,(R Z7768 u118 118),(R (R Z190 u72 72) u100 100)⟩,⟨(R u86 Z1053 86),(R Z5039 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2104,(R Z6190 u82 82),Z2104,Z2104⟩,⟨(R Z3092 u44 44),(R (R Z7005 u46 46) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4252,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),Z5251,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2511 49),Z6534,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4738 u72 72) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z5614 u100 100),Z1510,Z1510⟩,⟨Z2684,Z6740,Z2684,Z2684⟩,⟨Z3488,(R (R Z7449 u46 46) u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,Z7659,(R u1 Z36 1)⟩,⟨Z952,(R Z4908 u76 76),Z952,Z952⟩,⟨(R Z1922 u102 102),Z6026,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z6865 u46 46) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4018 u72 72),(R (R Z7799 u46 46) u110 110),(R u65 Z237 65)⟩,⟨Z1133,Z5072,Z1133,Z1133⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6278 u46 46) u110 110),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u108 Z3116 108),(R Z7050 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4444,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1369,Z5297,Z1369,Z1369⟩,⟨Z2541,(R (R Z6587 u46 46) u110 110),Z2541,Z2541⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R Z7234 u46 46) u82 82) u110 110),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z702,(R Z4761 u72 72),Z702,Z702⟩,⟨(R u32 Z1621 32),Z5692,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2739 113),(R Z6761 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,(R Z7514 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3820,Z7699,Z88⟩,⟨Z976,(R Z4935 u76 76),Z976,Z976⟩,⟨Z2002,Z6079,Z2002,Z2002⟩,⟨(R u90 Z3004 90),(R (R Z6897 u46 46) u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4072 u76 76),(R (R (R Z7838 u46 46) u110 110) u118 118),(R u15 Z317 15)⟩,⟨Z1181,(R Z5149 u100 100),Z1181,Z1181⟩,⟨(R u108 Z2217 108),(R Z6363 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),Z7130,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4568 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R Z5444 u100 100),Z1404,Z1404⟩,⟨(R u49 Z2595 49),(R Z6666 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,(R Z7258 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),(R Z4801 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z5820,Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R Z6796 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3595,(R (R (R Z7535 u46 46) u88 88) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3862,Z7741,Z139⟩,⟨Z1005,(R Z4989 u76 76),Z1005,Z1005⟩,⟨Z2036,Z6138,Z2036,Z2036⟩,⟨Z3042,(R (R Z6957 u88 88) u118 118),Z3042,Z3042⟩⟩,⟨⟨Z372,Z4164,Z372,Z372⟩,⟨(R u90 Z1265 90),(R Z5212 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2319 u46 46),(R (R Z6435 u46 46) u110 110),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3210,Z7157,Z3210,Z3210⟩⟩,⟨⟨(R Z590 u44 44),Z4664,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1470 u31 31),Z5488,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2636 113),Z6719,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R Z7308 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),(R Z4837 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1787,Z5903,Z1787,Z1787⟩,⟨Z2872,Z6820,Z2872,Z2872⟩,⟨Z3642,(R (R (R (R Z7562 u46 46) u88 88) u110 110) u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,Z7644,(R u65 Z21 65)⟩,⟨Z922,(R Z4886 u72 72),Z922,Z922⟩,⟨Z1837,Z5991,Z1837,Z1837⟩,⟨(R u49 Z2926 49),Z6847,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z194,(R (R Z3974 u72 72) u76 76),(R (R Z7778 u46 46) u110 110),Z194⟩,⟨Z1063,(R Z5049 u76 76),Z1063,Z1063⟩,⟨Z2109,(R Z6202 u82 82),Z2109,Z2109⟩,⟨(R Z3096 u44 44),(R (R Z7012 u46 46) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4340,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5269 u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2525 113),Z6546,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7211 u46 46) u82 82) u88 88) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R (R Z4744 u72 72) u76 76),Z671,Z671⟩,⟨(R u90 Z1532 90),Z5636,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2694 u100 100),Z6745,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3495,(R (R (R Z7484 u46 46) u110 110) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R (R Z7669 u46 46) u110 110),(R u1 Z40 1)⟩,⟨Z963,(R Z4918 u76 76),Z963,Z963⟩,⟨(R u38 Z1928 38),(R Z6035 u82 82),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2968,(R (R Z6870 u46 46) u110 110),Z2968,Z2968⟩⟩,⟨⟨(R u38 Z256 38),(R Z4028 u72 72),(R (R (R Z7813 u46 46) u110 110) u118 118),(R u38 Z256 38)⟩,⟨Z1142,Z5095,Z1142,Z1142⟩,⟨(R u108 Z2166 108),Z6298,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3125 63),(R Z7085 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4464,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1381,Z5305,Z1381,Z1381⟩,⟨(R u49 Z2545 49),Z6606,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R Z7238 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z709,(R Z4769 u72 72),Z709,Z709⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5763 u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2750 u118 118),Z6767,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3555,(R Z7519 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,Z7715,(R u1 Z101 1)⟩,⟨Z980,(R (R Z4956 u76 76) u100 100),Z980,Z980⟩,⟨Z2009,Z6091,Z2009,Z2009⟩,⟨(R u90 Z3009 90),(R Z6908 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4096 u76 76),(R (R (R Z7851 u46 46) u110 110) u118 118),(R u79 Z341 79)⟩,⟨Z1192,Z5170,Z1192,Z1192⟩,⟨(R u108 Z2224 108),(R (R (R Z6386 u46 46) u88 88) u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3177,(R Z7135 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),(R Z4580 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,Z5452,Z1414,Z1414⟩,⟨(R u49 Z2607 49),(R (R Z6691 u46 46) u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,(R (R Z7270 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),(R Z4807 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1758,Z5837,Z1758,Z1758⟩,⟨(R u127 Z2840 127),(R Z6800 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3614,(R Z7539 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z150,Z3868,Z7747,Z150⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4999 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2043 38),(R (R Z6154 u46 46) u110 110),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3051 127),Z6972,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z377,Z4188,Z377,Z377⟩,⟨Z1273,Z5217,Z1273,Z1273⟩,⟨Z2341,Z6450,Z2341,Z2341⟩,⟨(R Z3226 u110 110),(R (R Z7169 u46 46) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z620 15),Z4684,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1481,Z5496,Z1481,Z1481⟩,⟨Z2655,(R (R Z6727 u46 46) u110 110),Z2655,Z2655⟩,⟨Z3451,Z7340,Z3451,Z3451⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4843 u72 72),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1809,Z5943,Z1809,Z1809⟩,⟨Z2882,(R (R Z6825 u46 46) u110 110),Z2882,Z2882⟩,⟨Z3649,(R (R Z7566 u88 88) u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,Z7649,(R u65 Z25 65)⟩,⟨Z938,(R Z4891 u72 72),Z938,Z938⟩,⟨(R u38 Z1873 38),Z6006,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2940 113),(R (R Z6852 u46 46) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3984 u72 72),(R (R Z7783 u46 46) u110 110),(R u1 Z207 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5058,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2133,(R (R (R Z6218 u46 46) u82 82) u110 110),Z2133,Z2133⟩,⟨Z3106,(R (R Z7023 u46 46) u110 110),Z3106,Z3106⟩⟩,⟨⟨Z455,Z4360,Z455,Z455⟩,⟨Z1343,(R Z5275 u100 100),Z1343,Z1343⟩,⟨(R u113 Z2530 113),Z6559,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z7218 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z683,(R (R Z4749 u72 72) u76 76),Z683,Z683⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5652,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2699 u100 100),(R (R Z6750 u82 82) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3505,(R Z7501 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R (R Z7682 u46 46) u110 110),(R u1 Z45 1)⟩,⟨Z967,(R Z4924 u76 76),Z967,Z967⟩,⟨(R u38 Z1936 38),Z6054,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2989 u26 26),(R (R Z6878 u46 46) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4044 u72 72),Z7822,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1153 u31 31),Z5101,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2178 108),Z6318,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3139 63),(R (R Z7093 u88 88) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4488,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,Z5431,Z1389,Z1389⟩,⟨(R u49 Z2549 49),(R Z6622 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R Z7248 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u110 110),(R Z4776 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5771 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2775 u22 22),Z6772,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3561,(R Z7524 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R (R Z7729 u46 46) u110 110),(R u65 Z116 65)⟩,⟨Z984,(R Z4963 u76 76),Z984,Z984⟩,⟨(R Z2025 u111 111),Z6107,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3018,(R Z6916 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z349 u72 72),(R Z4112 u76 76),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u32 Z1202 32),Z5180,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6398 u88 88),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3192,(R Z7143 u118 118),Z3192,Z3192⟩⟩,⟨⟨Z573,Z4624,Z573,Z573⟩,⟨(R u90 Z1435 90),(R Z5467 u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2621 113),(R (R Z6699 u46 46) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,(R (R (R Z7279 u46 46) u82 82) u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),(R Z4812 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1762 u100 100),Z5851,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6805 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3618,(R (R (R Z7548 u46 46) u88 88) u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z3876,Z7753,Z159⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5014 u76 76) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u112 Z2064 112),(R Z6162 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 Z3062 127),(R Z6980 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4216 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),(R Z5237 u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6482,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3232 63),(R Z7177 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4704,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,Z5506,Z1493,Z1493⟩,⟨Z2666,(R Z6731 u82 82),Z2666,Z2666⟩,⟨Z3456,(R (R Z7373 u46 46) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4860 u72 72) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1814 u100 100),Z5958,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2891,Z6829,Z2891,Z2891⟩,⟨Z3665,(R (R Z7601 u46 46) u110 110),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R (R Z7627 u46 46) u110 110),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4866 u72 72) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1822,Z5970,Z1822,Z1822⟩,⟨(R (R Z2909 u88 88) u118 118),Z6839,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z165,Z3881,(R (R Z7765 u46 46) u110 110),Z165⟩,⟨(R Z1048 u22 22),(R Z5033 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2090,(R Z6182 u82 82),Z2090,Z2090⟩,⟨Z3075,(R (R Z6997 u46 46) u110 110),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z424 1),Z4244,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1326 90),Z5245,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6510,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u63 Z3241 63),(R (R (R Z7198 u46 46) u82 82) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4733 u72 72) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5595,Z1500,Z1500⟩,⟨Z2678,Z6737,Z2678,Z2678⟩,⟨Z3464,(R (R Z7394 u46 46) u110 110),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R (R Z7656 u46 46) u110 110),(R u65 Z32 65)⟩,⟨Z949,(R Z4903 u72 72),Z949,Z949⟩,⟨(R Z1918 u102 102),Z6019,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2953 113),(R (R Z6859 u46 46) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4010 u72 72) u100 100),(R (R Z7793 u46 46) u110 110),(R u65 Z226 65)⟩,⟨Z1129,Z5067,Z1129,Z1129⟩,⟨Z2145,(R (R Z6227 u82 82) u118 118),Z2145,Z2145⟩,⟨(R u108 Z3113 108),(R Z7043 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z480 u26 26),Z4424,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1357,Z5292,Z1357,Z1357⟩,⟨(R u113 Z2535 113),Z6578,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7228 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4756 u72 72),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5671 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2718 49),(R Z6756 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3536,(R Z7509 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R (R Z7693 u46 46) u110 110),(R u65 Z68 65)⟩,⟨Z973,(R Z4931 u76 76),Z973,Z973⟩,⟨(R (R u38 Z1950 38) u46 46),Z6070,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u90 Z2998 90),(R Z6884 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4052 u76 76),Z7831,(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z5131,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6354 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3154 127),(R (R Z7124 u46 46) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4512,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1399 32),Z5440,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2575 113),(R (R Z6659 u46 46) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z7254 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),(R Z4782 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5786 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),(R Z6791 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,(R Z7530 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,Z7738,(R u65 Z128 65)⟩,⟨Z989,(R Z4984 u76 76),Z989,Z989⟩,⟨(R u38 Z2031 38),Z6126,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z3030 63),(R Z6952 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z366,Z4140,Z366,Z366⟩,⟨(R Z1260 u26 26),Z5192,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2314,Z6423,Z2314,Z2314⟩,⟨(R Z3201 u46 46),Z7152,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z587 u44 44),Z4648,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1465,Z5481,Z1465,Z1465⟩,⟨(R u113 Z2633 113),Z6713,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R (R Z7290 u82 82) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),(R Z4832 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1774,Z5879,Z1774,Z1774⟩,⟨Z2860,Z6817,Z2860,Z2860⟩,⟨Z3637,(R (R Z7555 u88 88) u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7634,(R u1 Z18 1)⟩,⟨(R Z888 u26 26),(R Z4880 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1830,Z5982,Z1830,Z1830⟩,⟨(R u49 Z2914 49),(R (R Z6844 u46 46) u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3885,Z7769,(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z5040 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2105,(R Z6194 u82 82),Z2105,Z2105⟩,⟨Z3093,Z7006,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),Z4320,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5255,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u49 Z2515 49),Z6539,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4739 u72 72) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1516 32),(R Z5615 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2686,Z6741,Z2686,Z2686⟩,⟨Z3489,Z7452,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7660,(R u1 Z37 1)⟩,⟨Z960,(R Z4909 u76 76),Z960,Z960⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨Z2961,Z6866,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),(R Z4020 u72 72),(R Z7801 u118 118),(R u65 Z238 65)⟩,⟨Z1135,Z5089,Z1135,Z1135⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6279 u46 46) u110 110),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u108 Z3117 108),(R (R Z7051 u82 82) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z485 u26 26),Z4448,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1370,Z5300,Z1370,Z1370⟩,⟨(R u49 Z2542 49),(R Z6594 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R Z7235 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z703,(R Z4765 u72 72),Z703,Z703⟩,⟨(R u32 Z1624 32),Z5700,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2743 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3545,(R Z7515 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R (R Z7701 u46 46) u110 110),(R u1 Z89 1)⟩,⟨Z977,(R Z4936 u76 76),Z977,Z977⟩,⟨Z2004,(R (R Z6086 u46 46) u110 110),Z2004,Z2004⟩,⟨(R u90 Z3006 90),(R (R Z6903 u82 82) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4076 u76 76),(R (R Z7839 u46 46) u110 110),(R u15 Z318 15)⟩,⟨(R u32 Z1187 32),(R Z5154 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2218 108),(R Z6366 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3165 127),Z7131,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4572 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1411 32),Z5447,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2596 49),(R Z6667 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R (R (R Z7261 u46 46) u82 82) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4803 u72 72) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1723 38),Z5823,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2829,(R Z6797 u88 88),Z2829,Z2829⟩,⟨Z3596,(R Z7536 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R (R Z7744 u46 46) u110 110),Z141⟩,⟨Z1006,(R Z4990 u76 76),Z1006,Z1006⟩,⟨Z2037,Z6142,Z2037,Z2037⟩,⟨(R u127 Z3045 127),Z6959,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z374,Z4168,Z374,Z374⟩,⟨(R u90 Z1267 90),Z5214,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2338,Z6438,Z2338,Z2338⟩,⟨Z3216,(R (R Z7159 u46 46) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R Z591 u44 44),Z4668,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1471 u31 31),Z5491,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2645,Z6721,Z2645,Z2645⟩,⟨Z3437,(R Z7310 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4839 u72 72) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,Z5915,Z1788,Z1788⟩,⟨Z2875,Z6821,Z2875,Z2875⟩,⟨Z3644,(R (R (R Z7563 u46 46) u88 88) u110 110),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,Z7645,(R u65 Z22 65)⟩,⟨Z934,(R Z4887 u72 72),Z934,Z934⟩,⟨(R Z1839 u44 44),Z5994,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2927 49),Z6848,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3976 u72 72) u76 76),Z7779,(R u1 Z200 1)⟩,⟨Z1075,(R Z5054 u76 76),Z1075,Z1075⟩,⟨Z2112,(R Z6203 u82 82),Z2112,Z2112⟩,⟨(R Z3097 u44 44),(R Z7014 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4344,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5270 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u113 Z2526 113),(R (R Z6554 u46 46) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z676,(R (R Z4745 u72 72) u76 76),Z676,Z676⟩,⟨(R u90 Z1533 90),Z5637,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2696 u100 100),(R Z6746 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3496,(R (R Z7485 u46 46) u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,Z7670,(R u1 Z41 1)⟩,⟨Z964,(R Z4919 u76 76),Z964,Z964⟩,⟨(R u38 Z1930 38),Z6042,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2976,Z6871,Z2976,Z2976⟩⟩,⟨⟨(R u38 Z262 38),(R Z4032 u72 72),(R (R Z7814 u46 46) u110 110),(R u38 Z262 38)⟩,⟨Z1148,Z5096,Z1148,Z1148⟩,⟨Z2172,Z6310,Z2172,Z2172⟩,⟨(R u63 Z3126 63),(R Z7088 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4468,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1382,Z5310,Z1382,Z1382⟩,⟨(R u49 Z2546 49),(R (R Z6614 u46 46) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7239 u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z711,(R Z4771 u72 72),Z711,Z711⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5765 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u38 Z2756 38),Z6769,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3557,(R (R Z7520 u88 88) u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R Z7719 u46 46) u110 110),(R u1 Z104 1)⟩,⟨Z981,(R Z4959 u76 76),Z981,Z981⟩,⟨Z2010,(R Z6094 u118 118),Z2010,Z2010⟩,⟨(R u90 Z3010 90),(R Z6909 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4098 u76 76),(R Z7852 u118 118),(R u79 Z343 79)⟩,⟨(R u32 Z1199 32),Z5175,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z2241 u111 111),(R Z6390 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3182,Z7138,Z3182,Z3182⟩⟩,⟨⟨(R Z562 u76 76),(R Z4584 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1422 90),Z5453,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2608 49),(R (R (R Z6694 u46 46) u110 110) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3394,(R (R (R Z7274 u46 46) u82 82) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z743 79),(R Z4808 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5840,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z6802 u46 46) u88 88) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3615,(R (R (R Z7542 u46 46) u88 88) u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z152,Z3873,(R (R Z7750 u46 46) u110 110),Z152⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5000 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2046 38),(R (R Z6155 u46 46) u110 110),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3056 127),Z6973,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z378,Z4196,Z378,Z378⟩,⟨Z1280,Z5219,Z1280,Z1280⟩,⟨(R (R Z2342 u110 110) u111 111),Z6454,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7172 u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4688,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z5497,Z1482,Z1482⟩,⟨Z2658,Z6728,Z2658,Z2658⟩,⟨Z3452,(R (R Z7358 u46 46) u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4846 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1810,Z5951,Z1810,Z1810⟩,⟨Z2883,Z6826,Z2883,Z2883⟩,⟨Z3651,Z7591,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7650 u118 118),(R u65 Z27 65)⟩,⟨Z939,(R Z4893 u72 72),Z939,Z939⟩,⟨(R u38 Z1879 38),Z6007,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2943 113),Z6853,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3990 u72 72),Z7784,(R u1 Z211 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5060,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2134,(R (R (R Z6219 u46 46) u82 82) u110 110),Z2134,Z2134⟩,⟨(R u108 Z3107 108),(R (R Z7031 u46 46) u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨Z1344,(R Z5276 u100 100),Z1344,Z1344⟩,⟨(R u113 Z2531 113),(R Z6562 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7219 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z688,(R (R Z4750 u72 72) u76 76),Z688,Z688⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5665 u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2700,(R Z6752 u82 82),Z2700,Z2700⟩,⟨Z3506,(R Z7502 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R (R (R Z7683 u46 46) u110 110) u118 118),(R u65 Z62 65)⟩,⟨Z969,(R Z4925 u76 76),Z969,Z969⟩,⟨(R u38 Z1937 38),Z6058,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2990 u26 26),(R (R (R Z6879 u46 46) u110 110) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z300,(R Z4045 u72 72),(R (R Z7827 u46 46) u110 110),Z300⟩,⟨(R Z1154 u31 31),(R Z5117 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2182,Z6326,Z2182,Z2182⟩,⟨(R u63 Z3140 63),(R Z7094 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨Z1390,(R Z5433 u100 100),Z1390,Z1390⟩,⟨(R u49 Z2550 49),Z6631,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3319,(R Z7249 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u110 110),(R Z4777 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5773 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,(R (R Z6775 u46 46) u110 110),Z2806,Z2806⟩,⟨Z3572,(R Z7525 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,Z7733,(R u65 Z117 65)⟩,⟨Z985,(R Z4964 u76 76),Z985,Z985⟩,⟨(R Z2027 u111 111),Z6110,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z3019 63),(R (R Z6928 u46 46) u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z354,(R Z4114 u76 76),Z354,Z354⟩,⟨(R Z1205 u22 22),Z5182,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6406,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3195,Z7144,Z3195,Z3195⟩⟩,⟨⟨Z576,Z4628,Z576,Z576⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5468 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2622 113),(R Z6702 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R Z7282 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),(R Z4826 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u102 102),Z5854,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2850 127),Z6808,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3619,(R Z7549 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3877,(R (R Z7755 u46 46) u110 110),Z160⟩,⟨Z1023,(R (R Z5016 u76 76) u100 100),Z1023,Z1023⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z6163 u118 118),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3063 127),Z6981,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4224,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1318 90),Z5239,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2347 u111 111),Z6483,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3233 63),(R Z7178 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z643,Z4708,Z643,Z643⟩,⟨Z1494,Z5507,Z1494,Z1494⟩,⟨Z2667,Z6733,Z2667,Z2667⟩,⟨Z3458,(R (R Z7379 u46 46) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4861 u72 72) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1815 u100 100),Z5959,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2902,Z6830,Z2902,Z2902⟩,⟨Z3671,(R Z7603 u118 118),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R (R (R Z7628 u46 46) u110 110) u118 118),(R u1 Z8 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4867 u72 72) u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1824,(R Z5974 u88 88),Z1824,Z1824⟩,⟨(R Z2910 u88 88),Z6840,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3882,(R Z7766 u118 118),(R (R Z188 u72 72) u76 76)⟩,⟨(R u86 Z1051 86),(R Z5034 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2095,(R Z6183 u82 82),Z2095,Z2095⟩,⟨Z3084,Z6998,Z3084,Z3084⟩⟩,⟨⟨(R u1 Z426 1),Z4246,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1327 90),Z5246,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R (R Z6518 u46 46) u110 110),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7202 u82 82) u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4734 u72 72) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1503 32),Z5596,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2680,Z6738,Z2680,Z2680⟩,⟨Z3465,(R Z7401 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7657,(R u65 Z34 65)⟩,⟨Z950,(R Z4904 u76 76),Z950,Z950⟩,⟨(R Z1919 u102 102),(R Z6022 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2955 113),(R Z6861 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4011 u72 72) u100 100),(R Z7794 u118 118),(R u65 Z227 65)⟩,⟨Z1130,Z5070,Z1130,Z1130⟩,⟨Z2146,(R Z6230 u82 82),Z2146,Z2146⟩,⟨(R u108 Z3114 108),(R Z7047 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4432 u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1364 u31 31),Z5295,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2537 113),Z6579,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z7229 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4758 u72 72) u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5690,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6757 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,(R Z7512 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,Z7694,(R u65 Z70 65)⟩,⟨Z974,(R Z4932 u76 76),Z974,Z974⟩,⟨Z1977,Z6074,Z1977,Z1977⟩,⟨(R u90 Z3001 90),Z6891,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4056 u76 76),(R Z7832 u118 118),(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),Z5135,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6358 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z7128,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4560 u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u32 Z1400 32),Z5441,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6662,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3328,(R (R Z7255 u82 82) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),(R Z4783 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5787 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2820 63),(R Z6794 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3591,(R Z7531 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R Z7739 u118 118),(R u65 Z129 65)⟩,⟨Z990,(R Z4985 u76 76),Z990,Z990⟩,⟨(R u38 Z2033 38),Z6130,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3035 63),(R (R (R Z6955 u46 46) u88 88) u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z369,(R Z4152 u100 100),Z369,Z369⟩,⟨(R u90 Z1262 90),Z5209,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2316 u46 46),Z6426,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3202 u46 46),(R (R Z7154 u46 46) u110 110),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R Z588 u44 44),Z4652,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1466,Z5486,Z1466,Z1466⟩,⟨(R u113 Z2634 113),(R Z6714 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R Z7291 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4835 u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1785,Z5883,Z1785,Z1785⟩,⟨Z2863,Z6818,Z2863,Z2863⟩,⟨Z3639,(R Z7556 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R (R Z7639 u46 46) u110 110),(R u65 Z19 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4881 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1831,Z5986,Z1831,Z1831⟩,⟨(R u49 Z2920 49),Z6845,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3886,(R (R Z7772 u46 46) u110 110),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R Z5041 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2107,(R Z6195 u82 82),Z2107,Z2107⟩,⟨(R Z3094 u44 44),Z7008,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4324,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5256,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u49 Z2518 49),Z6542,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4741 u72 72) u76 76) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5616 u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2688,Z6742,Z2688,Z2688⟩,⟨Z3491,(R (R Z7457 u46 46) u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R (R Z7663 u46 46) u110 110),(R u1 Z38 1)⟩,⟨Z961,(R (R Z4911 u76 76) u100 100),Z961,Z961⟩,⟨(R u38 Z1925 38),Z6031,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2965,(R Z6867 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R Z4024 u72 72),(R (R Z7804 u46 46) u110 110),(R u65 Z239 65)⟩,⟨Z1136,Z5090,Z1136,Z1136⟩,⟨(R u108 Z2164 108),Z6283,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3119,(R Z7052 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u90 Z491 90),Z4452,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1371,Z5301,Z1371,Z1371⟩,⟨(R u49 Z2543 49),(R Z6595 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z705,(R Z4766 u72 72),Z705,Z705⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5706,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2744 113),(R Z6763 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3547,(R Z7516 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,Z7702,(R u1 Z91 1)⟩,⟨Z978,(R Z4953 u76 76),Z978,Z978⟩,⟨Z2006,(R (R Z6087 u46 46) u110 110),Z2006,Z2006⟩,⟨(R u90 Z3007 90),(R Z6905 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4084 u76 76) u100 100),(R (R (R Z7849 u46 46) u110 110) u118 118),(R u15 Z320 15)⟩,⟨(R u32 Z1190 32),(R Z5155 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2219 108),(R Z6370 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3166 127),(R (R Z7133 u46 46) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4577 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1412 32),Z5448,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2597 49),Z6670,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z7262 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),(R Z4805 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1724 38),Z5825,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u127 Z2834 127),(R Z6798 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3602,(R (R Z7537 u88 88) u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z146,Z3864,Z7745,Z146⟩,⟨Z1016,(R (R Z4992 u76 76) u100 100),Z1016,Z1016⟩,⟨Z2040,Z6143,Z2040,Z2040⟩,⟨(R u127 Z3049 127),Z6961,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z375,Z4180,Z375,Z375⟩,⟨(R u90 Z1268 90),Z5215,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2339,(R Z6442 u118 118),Z2339,Z2339⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7167 u46 46) u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨Z1478,Z5492,Z1478,Z1478⟩,⟨Z2647,Z6722,Z2647,Z2647⟩,⟨Z3439,(R (R (R Z7316 u46 46) u88 88) u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4841 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1789,Z5931,Z1789,Z1789⟩,⟨Z2878,Z6822,Z2878,Z2878⟩,⟨Z3645,(R (R Z7564 u88 88) u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,Z7646,(R u65 Z23 65)⟩,⟨Z935,(R Z4888 u72 72),Z935,Z935⟩,⟨(R Z1843 u44 44),Z5995,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2930 49),Z6849,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3978 u72 72),(R Z7780 u118 118),(R u1 Z201 1)⟩,⟨(R u86 Z1110 86),(R Z5055 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2130,(R Z6207 u82 82),Z2130,Z2130⟩,⟨(R u108 Z3100 108),(R (R Z7018 u46 46) u110 110),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5272 u100 100),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u113 Z2527 113),(R (R Z6555 u46 46) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z677,(R (R Z4746 u72 72) u76 76),Z677,Z677⟩,⟨(R u86 Z1534 86),Z5650,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2697 u100 100),Z6747,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3498,(R Z7491 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R Z7671 u118 118),(R u1 Z43 1)⟩,⟨Z965,(R Z4920 u76 76),Z965,Z965⟩,⟨(R u38 Z1931 38),(R Z6046 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2977,(R Z6872 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u86 Z281 86),(R Z4040 u72 72),(R (R Z7819 u46 46) u110 110),(R u86 Z281 86)⟩,⟨(R Z1150 u31 31),Z5099,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u108 Z2176 108),Z6311,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3127 63),(R Z7089 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4476 u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1387,Z5311,Z1387,Z1387⟩,⟨(R u49 Z2547 49),(R (R Z6615 u46 46) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R (R Z7244 u46 46) u82 82) u110 110),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z714,(R Z4772 u72 72),Z714,Z714⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5766 u100 100),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u38 Z2761 38),Z6770,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3559,(R Z7522 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z113,Z3832,(R (R Z7727 u46 46) u110 110),Z113⟩,⟨Z982,(R Z4960 u76 76),Z982,Z982⟩,⟨Z2016,Z6098,Z2016,Z2016⟩,⟨(R u90 Z3011 90),(R (R (R Z6913 u46 46) u82 82) u110 110),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4100 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1200 32),Z5177,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6391 u88 88),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3186,(R (R Z7141 u46 46) u110 110),Z3186,Z3186⟩⟩,⟨⟨Z567,(R Z4587 u100 100),Z567,Z567⟩,⟨(R u90 Z1424 90),(R Z5465 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2609 49),(R (R (R Z6695 u46 46) u110 110) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3395,(R Z7275 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R Z4810 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5844,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),(R Z6803 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3616,(R (R Z7544 u88 88) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z156,Z3874,Z7751,Z156⟩,⟨(R Z1020 u82 82),(R Z5001 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2049,Z6158,Z2049,Z2049⟩,⟨(R u127 Z3057 127),Z6975,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z379,Z4204,Z379,Z379⟩,⟨Z1287,Z5220,Z1287,Z1287⟩,⟨(R (R Z2343 u110 110) u111 111),Z6467,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7174 u82 82) u88 88),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4692,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,Z5500,Z1490,Z1490⟩,⟨Z2664,(R Z6729 u118 118),Z2664,Z2664⟩,⟨Z3454,Z7363,Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4847 u72 72),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1812 u100 100),Z5954,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2884,(R Z6827 u118 118),Z2884,Z2884⟩,⟨Z3652,(R (R Z7593 u46 46) u110 110),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,Z7651,(R u65 Z28 65)⟩,⟨Z940,(R Z4896 u72 72),Z940,Z940⟩,⟨(R u38 Z1880 38),(R (R Z6014 u46 46) u110 110),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2946 113),(R Z6854 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3992 u72 72),(R Z7785 u118 118),(R u1 Z213 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5061,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2135,(R Z6222 u82 82),Z2135,Z2135⟩,⟨(R u108 Z3109 108),(R (R (R Z7032 u46 46) u110 110) u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z460,Z4364,Z460,Z460⟩,⟨Z1345,Z5285,Z1345,Z1345⟩,⟨(R u113 Z2532 113),(R Z6563 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R Z7220 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4751 u72 72),Z692,Z692⟩,⟨(R u90 Z1545 90),(R Z5667 u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2701 49),(R Z6753 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R Z7503 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R (R Z7684 u46 46) u110 110),(R u65 Z63 65)⟩,⟨Z970,(R (R Z4927 u76 76) u100 100),Z970,Z970⟩,⟨(R u38 Z1940 38),Z6062,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2992,(R (R Z6880 u46 46) u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z302 15),(R Z4046 u72 72),(R (R (R Z7828 u46 46) u110 110) u118 118),(R u15 Z302 15)⟩,⟨Z1167,Z5124,Z1167,Z1167⟩,⟨(R Z2187 u110 110),(R (R Z6334 u46 46) u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3151 127),Z7097,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4496,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1392,Z5436,Z1392,Z1392⟩,⟨(R u49 Z2551 49),(R (R Z6639 u46 46) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R Z7250 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u110 110),(R Z4778 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5776 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2808 63),Z6776,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3575,(R (R (R Z7527 u46 46) u88 88) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,Z7734,(R u65 Z118 65)⟩,⟨Z986,(R Z4965 u76 76),Z986,Z986⟩,⟨(R Z2028 u111 111),(R Z6114 u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 Z3023 63),(R Z6947 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z356,(R Z4116 u76 76),Z356,Z356⟩,⟨Z1235,Z5185,Z1235,Z1235⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6410,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R Z3198 u46 46),(R (R Z7148 u46 46) u110 110),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z579,Z4632,Z579,Z579⟩,⟨Z1447,(R Z5470 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R Z6703 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,(R (R (R Z7287 u46 46) u82 82) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4828 u72 72) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,Z5856,Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z6812,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3620,(R (R Z7550 u88 88) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3878,(R Z7757 u118 118),Z161⟩,⟨(R Z1044 u22 22),(R (R Z5018 u76 76) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2083,Z6166,Z2083,Z2083⟩,⟨Z3068,Z6992,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4228,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),Z5240,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6490,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R (R (R Z7184 u46 46) u82 82) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4724,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z5508,Z1495,Z1495⟩,⟨Z2669,(R Z6734 u88 88),Z2669,Z2669⟩,⟨Z3460,(R Z7381 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4862 u72 72) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R Z5962 u82 82),Z1817,Z1817⟩,⟨(R Z2906 u118 118),Z6832,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3677,(R (R Z7608 u46 46) u110 110),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34323 ok34323)
