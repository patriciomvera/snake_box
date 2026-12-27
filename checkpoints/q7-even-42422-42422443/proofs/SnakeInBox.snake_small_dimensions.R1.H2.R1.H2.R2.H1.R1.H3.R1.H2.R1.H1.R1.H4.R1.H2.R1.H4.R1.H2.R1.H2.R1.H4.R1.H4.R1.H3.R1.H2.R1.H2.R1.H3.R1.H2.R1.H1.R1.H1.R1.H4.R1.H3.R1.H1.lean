import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s36375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 13288128548) (lf 57349)) (node (lf 1826959) (lf 1008919577168183374) (lf 1826959) (lf 1826959)) (node (lf 15772377291) (lf 8265123242996786741326) (lf 15772377291) (lf 15772377291)) (node (lf 16040943787) (lf 1099000917779185732) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454789) (lf 3178857) (lf 8117459196424061763622) (lf 92918464454789)) (node (lf 101166412513416) (lf 7600923328666862616592) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206034056095482002) (lf 860268902083624972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 81372987424776) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 107212852920344) (lf 852048) (lf 79724123619464)) (node (lf 30239992635415) (lf 1080981565829988376) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 105014500835364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 882782497342259212) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84628054252200188107194376) (lf 819750800632234030) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1581247) (lf 1080956277062533160) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 12819300408) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 9932767252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3260743) (lf 101160438923300) (lf 1597579)) (node (lf 12953329809) (lf 131952334995540) (lf 12953329809) (lf 12953329809)) (node (lf 129757137682628) (lf 8265123247394833252438) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177957) (lf 972888576562495562) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 3277173) (lf 891806191687614506) (lf 11476770955)) (node (lf 7315218469) (lf 8265105194513416765456) (lf 7315218469) (lf 7315218469)) (node (lf 64327403610133) (lf 1004411577950584844) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 74773770305544) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 119859854393368) (lf 16375513192) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 837755298235498524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 122608834625572) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 108861046964236) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 1080971124630487086) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 963865983540953134) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 14967046232) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 828743700665794580) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 990907372917112868) (lf 10000343173)) (node (lf 30239724216359) (lf 1135030262339436640) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 1004379691844468744) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 1004421478253002834) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 3473791) (lf 12348686392) (lf 10537279629)) (node (lf 131403384938639) (lf 963862685005709336) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038389123694614) (lf 1099000914021089292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248755897) (lf 9127657480) (lf 17248755897) (lf 17248755897))) (node (node (lf 83418980732527781374738436) (lf 927848736091652124) (lf 9002956965054864048184) (lf 83418980732527781374738436)) (node (lf 12416639145) (lf 8265123215508996046876) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218653) (lf 134153237332004) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 1062926485121794060) (lf 2056431) (lf 2056431))) (node (node (lf 10805813397) (lf 1135014320695902262) (lf 10805813397) (lf 10805813397)) (node (lf 56630687883271) (lf 8855401025763917086774) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443547845) (lf 1004418177570586674) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 909808495569223700) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 111061815083046) (lf 11208351879)) (node (lf 1384489) (lf 702640712344371216) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 909832137216704520) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 122610311299164) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 13288210502) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 981890277923356696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348761) (lf 1004410478975811604) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 666609713080860684) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 878304193193394216) (lf 8117540285406610391122) (lf 12282159239)) (node (lf 138001260109979) (lf 837761895305265192) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555735073) (lf 1062972118746890278) (lf 53332555735073) (lf 53332555735073)) (node (lf 8657838145) (lf 1098959680723779604) (lf 8657838145) (lf 8657838145))) (node (node (lf 516119) (lf 963875884313002048) (lf 516119) (lf 516119)) (node (lf 118760544960648) (lf 1080969471202066496) (lf 118760544960648) (lf 118760544960648)) (node (lf 1621357445551800420) (lf 122607895380024) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440943) (lf 765703198936973348) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 14496235556) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1135020368882270286) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 9298167932724164952142) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224444023324234301610) (lf 1004418178912763974) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756683911430455428) (lf 3342697) (lf 101166478721066) (lf 756683911430455428)) (node (lf 3959808043) (lf 9298023783451228373008) (lf 3959808043) (lf 3959808043)) (node (lf 48933972369429) (lf 122604942032908) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056519836713138) (lf 7453151213295266594824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 107214061027352) (lf 120960372670546) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1135026961187029016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 122606955348004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599005) (lf 972854491231846412) (lf 16980599005) (lf 16980599005))) (node (node (lf 3959644179) (lf 878307492130979886) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 8265123222106065813544) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 14966882372) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 9932963860) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3195211) (lf 972885277557686308) (lf 1089541)) (node (lf 1335331) (lf 981902379597906006) (lf 1335331) (lf 1335331)) (node (lf 1062970471896088716) (lf 8855446081551400173658) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1957999) (lf 111057654505546) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3187075) (lf 101167015591986) (lf 13624500363)) (node (lf 164933992267812) (lf 9298167898639304491024) (lf 164933992267812) (lf 164933992267812)) (node (lf 64327135043605) (lf 945832893937762316) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023607) (lf 6789149491433807593480) (lf 2023607) (lf 2023607))) (node (node (lf 15944596496403) (lf 131954482479128) (lf 8117396152626348228658) (lf 15944596496403)) (node (lf 4362543159) (lf 8265006121918684200988) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441861204) (lf 14965932068) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056831) (lf 118756651761676) (lf 1056831) (lf 1056831))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 1135002771931168814) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 15838576735) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 7969876226739257507860) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 1062968266563715108) (lf 13221666949)) (node (lf 100617059377319) (lf 702640708586242064) (lf 100617059377319) (lf 100617059377319)) (node (lf 999912930287337614) (lf 1004393985495842824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856913489) (lf 122609640210514) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3154255887) (lf 107215269134371) (lf 12348883000) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1134999473395925016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 860278798225293332) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753998905528) (lf 828737103596027912) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 10000416900) (lf 981874339434151964) (lf 7969939303522319876164) (lf 10000416900)) (node (lf 32439015923739) (lf 9298167905236374257692) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 860285396503117862) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 1098955282677825548) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 102265520816186) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430101703) (lf 927843783457488954) (lf 14430101703) (lf 14430101703)) (node (lf 7986815079) (lf 122607492726834) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 1098959680724140052) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 120957419880486) (lf 13356032135)) (node (lf 31338833174537) (lf 6715371526736136437776) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618214931) (lf 122604673957896) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 129755190755432) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 89619862028304) (lf 13288407110) (lf 1187857)) (node (lf 3422855189) (lf 963883575726948376) (lf 3422855189) (lf 3422855189)) (node (lf 15101272279) (lf 1004413777510744084) (lf 15101272279) (lf 15101272279)) (node (lf 9298289549712696230074) (lf 7231790286609372577804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48929945346069) (lf 92369916166184) (lf 1098993765584797778) (lf 48929945346069)) (node (lf 16980074653) (lf 864783493069537320) (lf 16980074653) (lf 16980074653)) (node (lf 106390194929471084095471648) (lf 14966669354) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050817) (lf 7969741118750436147220) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 1008911880586788928) (lf 1319067) (lf 1319067)) (node (lf 14497120392) (lf 8855401031261475225664) (lf 14497120392) (lf 14497120392)) (node (lf 1621357445551800360) (lf 1004411581708681284) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3375413) (lf 990883183660941348) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 16375513124) (lf 1335429)) (node (lf 4362346521) (lf 119852807913507) (lf 4362346521) (lf 4362346521)) (node (lf 13624713357) (lf 1080981565829988436) (lf 13624713357) (lf 13624713357)) (node (lf 7584194661) (lf 1004423676470984774) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033271307) (lf 3375473) (lf 11409162282) (lf 5033271307)) (node (lf 58827026554891) (lf 8265069165716397735952) (lf 58827026554891) (lf 58827026554891)) (node (lf 64327135158341) (lf 12818939916) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 9002677715489687502856) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570453523) (lf 107215269134360) (lf 120960775323736) (lf 5570453523)) (node (lf 101717107957911) (lf 6715371533333206204444) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 105015306240036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 91268860657676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361555) (lf 95663149309998) (lf 10537361555) (lf 10537361555)) (node (lf 1441222253865320480) (lf 9298167911833444024360) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925351) (lf 14966931530) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 7231925398996240449556) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 1098986069003108388) (lf 4630585349)) (node (lf 417827) (lf 1080981571400237142) (lf 417827) (lf 417827)) (node (lf 61028331806795) (lf 14965792804) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194347) (lf 1099000918181838922) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957189) (lf 3416479) (lf 118759201898546) (lf 1140957189)) (node (lf 11142112669538808283150) (lf 927827290380009496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254355) (lf 990868890211549196) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781943) (lf 8707628889501600137224) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946361877) (lf 783715955829489692) (lf 9002983983354093436978) (lf 1946361877)) (node (lf 35737953558553) (lf 8855364982673246896156) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305051) (lf 118753631862820) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 134149814779916) (lf 974959) (lf 974959))) (node (node (lf 10478164982626875817996) (lf 100066497560630) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459221259480481796) (lf 864791189650931766) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852630117) (lf 16376389748) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 9002893894868871446548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 129749620686884) (lf 4764803079)) (node (lf 100617059360903) (lf 79170474541072) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 14966390792) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242088) (lf 990910671653404760) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 878287698908119056) (lf 111063828348996) (lf 5301723143)) (node (lf 102816619585683) (lf 963870381587218456) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 12819005460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 7748515291257270468616) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910023) (lf 1080971123422527516) (lf 9002983993249698086980) (lf 1677910023)) (node (lf 11585104751532957909018) (lf 8855220874082240544808) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843423) (lf 1004411579695415334) (lf 1843423) (lf 1843423)) (node (lf 1827007) (lf 882786895388770324) (lf 1827007) (lf 1827007))) (node (node (lf 270363) (lf 1008908582051905594) (lf 270363) (lf 270363)) (node (lf 14430036103) (lf 1080966172667183162) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 882810542673657912) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 8117540251321749930004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 9002812839971183280166) (lf 22541666230281)) (node (lf 57728185999397) (lf 756683907872915472) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 990866691188293640) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332435) (lf 134155384815720) (lf 8255332435) (lf 8255332435))) (node (node (lf 10035172900632860393480) (lf 981874338628845584) (lf 118760812511306) (lf 10035172900632860393480)) (node (lf 7852204069) (lf 1135020364117164056) (lf 7852204069) (lf 7852204069)) (node (lf 51133398278219) (lf 990873288258060308) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 7969660049559096819724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945329673) (lf 981891932425502760) (lf 48929945329673) (lf 48929945329673)) (node (lf 138551351525532) (lf 9298023796645367906344) (lf 138551351525532) (lf 138551351525532)) (node (lf 9445746397716005191840) (lf 891817740988891178) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248952545) (lf 7231889370199221420052) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826977) (lf 1135012670153392192) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694914) (lf 963883575726997582) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 972885278027612228) (lf 7315742763) (lf 7315742763)) (node (lf 3473719) (lf 882798990016725028) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 97861903990820) (lf 1335431)) (node (lf 6510092321) (lf 123156241842260) (lf 6510092321) (lf 6510092321)) (node (lf 15906611397) (lf 1135026961187029076) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091627) (lf 1099000917913403462) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033385995) (lf 3482023) (lf 11409358890) (lf 5033385995)) (node (lf 1053937981793255562) (lf 981863889644453904) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672078421) (lf 1004400582834143244) (lf 64327672078421) (lf 64327672078421)) (node (lf 138554908754148) (lf 828737101985251336) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161191059) (lf 5637693464) (lf 14764802140) (lf 14161191059)) (node (lf 100617327796375) (lf 8855193845887406506012) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 107764957872164) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549869) (lf 765688907835981836) (lf 16980549869) (lf 16980549869))) (node (node (lf 12550627475) (lf 981880387217866798) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 8264979110216524578862) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 1826896) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 801722104512135188) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 6979977252) (lf 2483200005)) (node (lf 335909) (lf 1080983770423492698) (lf 335909) (lf 335909)) (node (lf 100949364644900102929465414) (lf 122609103093823) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943823) (lf 14966128720) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 3539325) (lf 134152364916786) (lf 86321394720907)) (node (lf 91277957943849737030778894) (lf 819747494782369816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 47834326425623) (lf 122604942589964) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577667257) (lf 111059801817096) (lf 16577667257) (lf 16577667257))) (node (node (lf 5704458261) (lf 878304192388087836) (lf 9002893914660080746552) (lf 5704458261)) (node (lf 3825541145) (lf 1080949679992766492) (lf 3825541145) (lf 3825541145)) (node (lf 14832853149) (lf 122610311200804) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 8707745985290935238668) (lf 2105583) (lf 2105583))) (node (node (lf 10537361557) (lf 1008906383028650038) (lf 10537361557) (lf 10537361557)) (node (lf 1613957) (lf 7896134305132256542774) (lf 1613957) (lf 1613957)) (node (lf 7852564517) (lf 1004410480989077554) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 9002902902068126203924) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 97867675353126) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 1080943082922508304) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513271053890756686) (lf 882780300131205128) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132188991568) (lf 1062968266563772504) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 120959433146436) (lf 11745239183)) (node (lf 837769598262853778) (lf 1008908577555300376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 828743701672427540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 8117513223126915891208) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659591) (lf 878297596123529256) (lf 1098986069003403332) (lf 5838659591)) (node (lf 16845856947) (lf 7896026211044618059816) (lf 16845856947) (lf 16845856947)) (node (lf 1843297) (lf 1004421475300212774) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 972858889278357524) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 927847087293972544) (lf 221207) (lf 221207)) (node (lf 13356277897) (lf 9298086860234290741312) (lf 13356277897) (lf 13356277897)) (node (lf 16577781959) (lf 1004418177973239864) (lf 16577781959) (lf 16577781959)) (node (lf 3440941) (lf 9003001981259928535060) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740061028098951421958) (lf 3539297) (lf 7969876236634862157862) (lf 9740061028098951421958)) (node (lf 101716168335497) (lf 9297915697060171284496) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089990970954113218) (lf 1062954524547579912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 76974940848136) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724190736521) (lf 1080953530431176720) (lf 134153975529546) (lf 79724190736521)) (node (lf 1387172460663029780) (lf 131948912214040) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 51133398212635) (lf 1062954525352886292) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227553884) (lf 747674506507878412) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84628054144109948558278664) (lf 1080956277062393896) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 532543) (lf 9298086847040151207976) (lf 532543) (lf 532543)) (node (lf 876647) (lf 122606955855914) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 101165002326036) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 113262784577614) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 1135020364117213262) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 107759119622212) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 945849385739436068) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 13556596772) (lf 90117)) (node (lf 8191210140627507527822) (lf 1008919579315667022) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698504331) (lf 8855419053356566134862) (lf 14698504331) (lf 14698504331)) (node (lf 16846250187) (lf 909835982755938374) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731907717) (lf 3211625) (lf 9002956955159259398182) (lf 9731907717)) (node (lf 101166412513416) (lf 864770298930003984) (lf 101166412513416) (lf 101166412513416)) (node (lf 51133264076883) (lf 666609717040283660) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315731) (lf 6567707497755597504520) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170764) (lf 92369915805720) (lf 15838576720) (lf 87970662170764)) (node (lf 65424633258023) (lf 1135024762163740696) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 122606686879780) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599029) (lf 891789696731217932) (lf 16980599029) (lf 16980599029))) (node (node (lf 1269787) (lf 878301994572759086) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1134999473396285480) (lf 1564859) (lf 1564859)) (node (lf 876579) (lf 14966784056) (lf 876579) (lf 876579)) (node (lf 3293443) (lf 115458653700116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3293511) (lf 990893079265738788) (lf 1335443)) (node (lf 15100813457) (lf 131954482479188) (lf 15100813457) (lf 15100813457)) (node (lf 120959836651660) (lf 9298140915524447191126) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980517101) (lf 1004421477716131914) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624254603) (lf 3309941) (lf 909820590197129258) (lf 13624254603)) (node (lf 7315218445) (lf 8855401004873196158992) (lf 7315218445) (lf 7315218445)) (node (lf 64327672045637) (lf 909804096918732812) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023667) (lf 1062924286098178056) (lf 2023667) (lf 2023667))) (node (node (lf 14161436819) (lf 123156241842200) (lf 134156257230956) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 8264979100320919928860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 111063492804644) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 111060070252556) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 1135002774548742190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 981880382318870574) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 14967079004) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 7305793440084505690132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 1098993765584617508) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 1004384089891045384) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 990907373118521426) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 3506559) (lf 115461069619256) (lf 10537246853)) (node (lf 855780147877691534) (lf 981877083783626776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 105013292859412) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753999134936) (lf 129751499767816) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 85771907383428) (lf 89620667334684) (lf 990893080071340088) (lf 85771907383428)) (node (lf 12953526441) (lf 8855419025868775440412) (lf 12953526441) (lf 12953526441)) (node (lf 16980353181) (lf 134155384815652) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 8117513225325939146764) (lf 2056415) (lf 2056415))) (node (node (lf 10805813389) (lf 864793393975787578) (lf 10805813389) (lf 10805813389)) (node (lf 12027736550504854511682) (lf 8265123229802647207990) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 134156258156740) (lf 1004421476105519154) (lf 134156258156740) (lf 134156258156740)) (node (lf 3440927) (lf 9002920916466635718676) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 11140726822) (lf 13355835527)) (node (lf 31338833174565) (lf 8043483056850111528976) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618231379) (lf 909801897895477256) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181843694) (lf 1062970465587028060) (lf 17181843694) (lf 17181843694))) (node (node (lf 13892706439) (lf 878307490117713936) (lf 115462009143366) (lf 13892706439)) (node (lf 3825623077) (lf 1008911876090232856) (lf 3825623077) (lf 3825623077)) (node (lf 53332287332377) (lf 891794096455729172) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250203) (lf 6124985642184786214924) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 864783498371137576) (lf 9002984000946279481426) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 8264979106917989695528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537232) (lf 1098983323579875366) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105597) (lf 91269397528596) (lf 2105597) (lf 2105597))) (node (node (lf 516111) (lf 963877535526600768) (lf 516111) (lf 516111)) (node (lf 13289160840) (lf 1135012667535818816) (lf 13289160840) (lf 13289160840)) (node (lf 13282160193960349040680) (lf 1062972119954849848) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457327) (lf 11140382756) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 14764703780) (lf 1106053)) (node (lf 4362346525) (lf 117653516222499) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 9298239990318203011150) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 972886377539240006) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3244397) (lf 107763548586026) (lf 1138699)) (node (lf 7181033515) (lf 927820693713305616) (lf 7181033515) (lf 7181033515)) (node (lf 51132995625029) (lf 860278797688422412) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 7748299118475156291592) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 100066497314840) (lf 14093713490) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 1080987063388209176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 1564708) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 76972793561100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107127827) (lf 927837191689322542) (lf 6107127827) (lf 6107127827)) (node (lf 1441187619047669792) (lf 8855419032465845207080) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990885) (lf 13288333382) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 129752305074196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3244363) (lf 990899676335603748) (lf 872488965)) (node (lf 303139) (lf 1008923975214694486) (lf 303139) (lf 303139)) (node (lf 129757137633420) (lf 9298167939321234718810) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584211023) (lf 122609103339594) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 107764085456946) (lf 7453250302387237781643)) (node (lf 164933992267788) (lf 9298239956233342550032) (lf 164933992267788) (lf 164933992267788)) (node (lf 102762089264516544363790356) (lf 1004418175020449804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 8117315064743311228936) (lf 16577880279) (lf 16577880279))) (node (node (lf 46730922074131) (lf 138551552344088) (lf 9002893911361545863218) (lf 46730922074131)) (node (lf 3825655849) (lf 927827290783072284) (lf 3825655849) (lf 3825655849)) (node (lf 12839366271999406669852) (lf 115461539381284) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007735) (lf 120955675049996) (lf 1007735) (lf 1007735))) (node (node (lf 10477894764999764770828) (lf 878307492667850806) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613893) (lf 8265123225404600696878) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 15839518828) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 8117450179329202356244) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1098997064119549988) (lf 1105927)) (node (lf 96218610196615) (lf 756683904919994384) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998050958) (lf 860280996443275272) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695761) (lf 1062964968028889170) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 89619861536784) (lf 129754720993336) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 95663149137944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 1004393986301149204) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753864687800) (lf 8117396129536604045320) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 85771907383428) (lf 1008895937198424092) (lf 8117513256112264724548) (lf 85771907383428)) (node (lf 67623924949035) (lf 7084333443002902364200) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 1004400584578973734) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 747678904554389524) (lf 2023615) (lf 2023615))) (node (node (lf 14832345237) (lf 107214866645050) (lf 14832345237) (lf 14832345237)) (node (lf 15503843527) (lf 8265069188806141919290) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 1062954527366152242) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 7969939277134040809492) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3318163) (lf 11140923430) (lf 1122313)) (node (lf 57728185999399) (lf 6862945479326081286160) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222141603906) (lf 1004418174752014344) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 129749620686943) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898509) (lf 107212048072720) (lf 129755660517446) (lf 44531361898509)) (node (lf 7852154917) (lf 981897974504865816) (lf 7852154917) (lf 7852154917)) (node (lf 1777879) (lf 122605479264276) (lf 1777879) (lf 1777879)) (node (lf 2072701) (lf 7305577262904345001996) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301641) (lf 107213658685480) (lf 9003002018643323879512) (lf 31337759301641)) (node (lf 16980123805) (lf 8043645199630836695080) (lf 16980123805) (lf 16980123805)) (node (lf 106390194929471083827036192) (lf 860285396771553322) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105585) (lf 8117315071340380995604) (lf 2105585) (lf 2105585))) (node (node (lf 1319063) (lf 1008913531800387648) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 1621357445551783976) (lf 909834883244310596) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3424565) (lf 91266444738596) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 828760191729549348) (lf 1597573)) (node (lf 6509830169) (lf 119857706909780) (lf 6509830169) (lf 6509830169)) (node (lf 15906611403) (lf 1135024762163740756) (lf 15906611403) (lf 15906611403)) (node (lf 8389533805) (lf 122608834904134) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885804043) (lf 3408241) (lf 115460130095146) (lf 2885804043)) (node (lf 102816082649227) (lf 8855364976076177129488) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 9396019212) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 747672307484622856) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10134659219) (lf 113260637044760) (lf 14496366680) (lf 10134659219)) (node (lf 135802102669491) (lf 7600815248872875294748) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 122607492284452) (lf 1810525) (lf 1810525)) (node (lf 17249050861) (lf 747674510937079820) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537361547) (lf 107214061338670) (lf 10537361547) (lf 10537361547)) (node (lf 12953526433) (lf 9298239969427482083368) (lf 12953526433) (lf 12953526433)) (node (lf 1990887) (lf 655423) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 7305712375291212873748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 972886377069330468) (lf 1409392645)) (node (lf 1368227) (lf 1135024766928781398) (lf 1368227) (lf 1368227)) (node (lf 44535523139599) (lf 122606687084582) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194343) (lf 122609640030288) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946296333) (lf 3441021) (lf 120958225186866) (lf 1946296333)) (node (lf 11142328850567594852390) (lf 85767544340504) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254343) (lf 1004423672578670604) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 97865662087176) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 878297595318222876) (lf 1098976173398753330) (lf 46731190542357)) (node (lf 31339772715033) (lf 963856087936303132) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218715) (lf 122610042732580) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 6789203536828359393292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164980977407000588) (lf 107214598209590) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565910645915652) (lf 8265006136212335362102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 1004403883919212594) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 7748524305053594992660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3178841) (lf 134148204068900) (lf 4764852231)) (node (lf 127005875364007) (lf 963849490866044944) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 1004400582565707784) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 1004423677678944344) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301985295) (lf 756694357259911184) (lf 13153992772) (lf 5301985295)) (node (lf 133603213631667) (lf 1008906378532012056) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 14966489108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255266907) (lf 9002893888271801679880) (lf 8255266907) (lf 8255266907))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 990899677141106756) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 7084369471799921393704) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827035) (lf 1004413778718703654) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 891794094777729044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 1080966176089964602) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 927847081992372288) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 1004410481391730744) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 972858890352525332) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 828753596270444582) (lf 9739988966106397196292)) (node (lf 57727112224777) (lf 7895963147455695224848) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 1004423672310235144) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332403) (lf 1099008066416705644) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035389081661512728588) (lf 981891930814890000) (lf 120959835799626) (lf 10035389081661512728588)) (node (lf 7852204053) (lf 117653516222488) (lf 7852204053) (lf 7852204053)) (node (lf 67626206978131) (lf 1004423673115541524) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658419804) (lf 8117234002149041668108) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092846101) (lf 1008898686447255592) (lf 48932092846101) (lf 48932092846101)) (node (lf 138551351525532) (lf 927833887852838952) (lf 138551351525532) (lf 138551351525532)) (node (lf 1153045214564941984) (lf 1004413778987139114) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952513) (lf 8117333085738890510356) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269911) (lf 1135014321366990912) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 981897974504915022) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960491) (lf 1004421477313478724) (lf 7449960491) (lf 7449960491)) (node (lf 3506487) (lf 891806189405683748) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 972875381952888868) (lf 1597575)) (node (lf 10805813393) (lf 123151745450051) (lf 10805813393) (lf 10805813393)) (node (lf 14832672909) (lf 1080987063388209236) (lf 14832672909) (lf 14832672909)) (node (lf 16175177963) (lf 122609103142986) (lf 16175177963) (lf 16175177963))) (node (node (lf 5033517067) (lf 3506545) (lf 129753781469226) (lf 5033517067)) (node (lf 1053944578863022218) (lf 1008885487811330064) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133264076821) (lf 1004403881369075724) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 882780298319003656) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 13086916632) (lf 129757136912476) (lf 12013723795)) (node (lf 135801968320663) (lf 9297915703657241051164) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605909) (lf 107758515421220) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549853) (lf 97865930522636) (lf 16980549853) (lf 16980549853))) (node (node (lf 14698111123) (lf 1008901984982138926) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 864786791604420654) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 14093639762) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 9002812830075578630164) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 129749620490276) (lf 4630683653)) (node (lf 303109) (lf 1135026963804553306) (lf 303109) (lf 303109)) (node (lf 100948774286038799349235726) (lf 14965932095) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 129757338239056) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940491) (lf 3359103) (lf 107764488110136) (lf 9731940491)) (node (lf 96218744414351) (lf 864783491727163416) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366625961301253300994070) (lf 1062954524816015372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248985305) (lf 9127460872) (lf 17248985305) (lf 17248985305))) (node (node (lf 1946329093) (lf 864780749122306076) (lf 101162049732664) (lf 1946329093)) (node (lf 35737953443865) (lf 1134992876326518812) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 14966128676) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 891789699013197836) (lf 2105567) (lf 2105567))) (node (node (lf 10537361549) (lf 1008913531129298998) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 1008906378532257846) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1004411580500721714) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 7748542319452104507412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 101166210285606) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1134986279256260624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513262256791076880) (lf 891817738707189768) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753663541484) (lf 1062972122102333528) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892722831) (lf 819744752043212816) (lf 13154189380) (lf 13892722831)) (node (lf 1089973376620322978) (lf 927847081589604376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777753) (lf 1004403881905946644) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 9002956938666584981512) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 819747502097350696) (lf 9003074065242245660740) (lf 5838921751)) (node (lf 12550758555) (lf 8264961092519480180776) (lf 12550758555) (lf 12550758555)) (node (lf 53332555800657) (lf 1004423674323501094) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067521) (lf 990873288056274964) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 927848738507571264) (lf 221199) (lf 221199)) (node (lf 14564253833) (lf 963875879145603136) (lf 14564253833) (lf 14564253833)) (node (lf 16577781927) (lf 1004421476508172344) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 1062930883168501780) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061028098951421956) (lf 3162467) (lf 9002893904764476096550) (lf 9740061028098951421956)) (node (lf 101166412513416) (lf 783705505637187600) (lf 101166412513416) (lf 101166412513416)) (node (lf 981902380672499858) (lf 1062972116733624328) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 8707493781512778776584) (lf 16443662547) (lf 16443662547))) (node (node (lf 88520417976457) (lf 1080971122617221136) (lf 14093533264) (lf 88520417976457)) (node (lf 1387172460662915092) (lf 138546787287064) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 67626072694859) (lf 1062930883168428052) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020088513050675347548) (lf 9395535884) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84628054252200188107210772) (lf 1080971124227833896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516155) (lf 963862685006069800) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1099000916034355242) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 107762072190996) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 963883583041880142) (lf 1237135) (lf 1237135)) (node (lf 14698537163) (lf 8043744299713359953998) (lf 14698537163) (lf 14698537163)) (node (lf 15906726091) (lf 122608700686404) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 11945787428) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 655396) (lf 155655)) (node (lf 1318945) (lf 1080977171206242382) (lf 1318945) (lf 1318945)) (node (lf 15772246155) (lf 9298140911126400680014) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 1004413780866187334) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342520453) (lf 3228009) (lf 990883184466690086) (lf 11342520453)) (node (lf 12349415560) (lf 8265006115321614434320) (lf 12349415560) (lf 12349415560)) (node (lf 48933972369477) (lf 105012755988492) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315699) (lf 6789068426640514777096) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170760) (lf 107213658325016) (lf 16375513168) (lf 87970662170760)) (node (lf 65424633159703) (lf 1008926169741606936) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 105014769303588) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 76971182948364) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959660571) (lf 837765199141748782) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 8265105207707556298792) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 13154902084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 118757188632596) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3342663) (lf 101162049536036) (lf 1597587)) (node (lf 15101075617) (lf 138549404860500) (lf 15101075617) (lf 15101075617)) (node (lf 129755929673868) (lf 8855446079352376918102) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 990902975072010314) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3252619) (lf 1062942977796210730) (lf 11476787339)) (node (lf 7315169293) (lf 8265123208911926280208) (lf 7315169293) (lf 7315169293)) (node (lf 51132995510293) (lf 1004413776973873164) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023655) (lf 1098953083654012936) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 123158389325848) (lf 828760193340211250) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 864776895999770652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 111057050353700) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 9395896332) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1008901980485746734) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 852063) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 7453367392674450538516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 990910671452045348) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 1135039058432458864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717199) (lf 105012487553032) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 1004423677276291154) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 3539327) (lf 118759604551736) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 1008898681950502936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415315) (lf 81370236092436) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753999134904) (lf 134149546344456) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 85771907383428) (lf 107212853379100) (lf 9003002001051137835064) (lf 85771907383428)) (node (lf 105565532897448) (lf 9298140883638609985564) (lf 105565532897448) (lf 105565532897448)) (node (lf 1135030266232520860) (lf 1004396186532397094) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 9002956940865608237068) (lf 2056383) (lf 2056383))) (node (node (lf 14832378013) (lf 878307492936286266) (lf 14832378013) (lf 14832378013)) (node (lf 12027736546106338197510) (lf 9298140897932261146678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 945837291111841812) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 115459861659686) (lf 11208417415)) (node (lf 22542605918217) (lf 8264843985735028801552) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834460741651) (lf 1004413776705437704) (lf 47834460741651) (lf 47834460741651)) (node (lf 17181843692) (lf 1062972122370768988) (lf 17181843692) (lf 17181843692))) (node (node (lf 13892968591) (lf 927831143100301328) (lf 118760544075846) (lf 13892968591)) (node (lf 3825623061) (lf 1080969471201902616) (lf 3825623061) (lf 3825623061)) (node (lf 1549291054346977364) (lf 1004411578487455764) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846250171) (lf 81373255860236) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 927833893154439208) (lf 990907373722501202) (lf 14429905047)) (node (lf 12953542813) (lf 8855274917277769089064) (lf 12953542813) (lf 12953542813)) (node (lf 106389051217826615441096736) (lf 1099000915765919782) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050865) (lf 7231871355800711905300) (lf 17249050865) (lf 17249050865))) (node (node (lf 778255) (lf 981890282822516800) (lf 778255) (lf 778255)) (node (lf 118760544960648) (lf 8043744292016778559552) (lf 118760544960648) (lf 118760544960648)) (node (lf 13282160193960349040680) (lf 1099000916973879352) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506479) (lf 801731996492808228) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 852004) (lf 1138821)) (node (lf 6509830173) (lf 117658683621460) (lf 6509830173) (lf 6509830173)) (node (lf 14832722117) (lf 981902372551442516) (lf 14832722117) (lf 14832722117)) (node (lf 7584194667) (lf 1004421477447696454) (lf 7584194667) (lf 7584194667))) (node (node (lf 1812045835) (lf 3260781) (lf 108863060230186) (lf 1812045835)) (node (lf 3959775243) (lf 7896134284241535614992) (lf 3959775243) (lf 3959775243)) (node (lf 64327672045651) (lf 1004393985764278284) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566579) (lf 8117233999950018412552) (lf 8389566579) (lf 8389566579))) (node (node (lf 5570207763) (lf 107214597963800) (lf 129756465823826) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1135030259721961496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 778276) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 1062926485121433612) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107127819) (lf 95663149137955) (lf 6107127819) (lf 6107127819)) (node (lf 1441222253865320504) (lf 9298140890235679752232) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1876163) (lf 14966898758) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 134150351650836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 107759119400996) (lf 1409359877)) (node (lf 319523) (lf 1008923977362178134) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 9298240000213807661152) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1062960569982378058) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3375485) (lf 108863597101106) (lf 1155085)) (node (lf 164933992218636) (lf 756690501989793816) (lf 164933992218636) (lf 164933992218636)) (node (lf 1761367) (lf 972854491702034444) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 747672311913824264) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329107) (lf 756694358065217564) (lf 9002902918560800620594) (lf 1946329107)) (node (lf 3825655833) (lf 8043708243428550230044) (lf 3825655833) (lf 3825655833)) (node (lf 12839492372788973043740) (lf 115455096930340) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007727) (lf 9396092940) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 927841589735833654) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221260487139394) (lf 837769591886659638) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258181) (lf 16376127604) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 882786897804951572) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 120953259130916) (lf 1543577607)) (node (lf 127005338443943) (lf 864770297587499024) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998018190) (lf 9127321608) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186193) (lf 1062972121699680338) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5301723147) (lf 107212047581200) (lf 134152767569976) (lf 5301723147)) (node (lf 1466419) (lf 864791188308672536) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 860280997248581652) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 828737105206640648) (lf 2056315) (lf 2056315))) (node (node (lf 10470203524) (lf 1008913529384468508) (lf 945863680867319876) (lf 10470203524)) (node (lf 11584834533905444192282) (lf 783718699776720936) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 778327) (lf 1004403883113906214) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 9932406804) (lf 1958111) (lf 1958111))) (node (node (lf 14832345229) (lf 963872585778118714) (lf 14832345229) (lf 14832345229)) (node (lf 13893165191) (lf 981886979388637242) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 1098983324385181746) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 8117513229723985657876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 129753513033766) (lf 13745036271623)) (node (lf 57727112241161) (lf 7084306408210998558736) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 972852292678778888) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 129757338239080) (lf 7986896979) (lf 7986896979))) (node (node (lf 44531361898505) (lf 963859940119330832) (lf 134153707094086) (lf 44531361898505)) (node (lf 7852154901) (lf 1008919572671741976) (lf 7852154901) (lf 7852154901)) (node (lf 1843417) (lf 1004418175557320724) (lf 1843417) (lf 1843417)) (node (lf 68727732084829) (lf 666609716033650700) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 48929945346057) (lf 963862690173468712) (lf 1098999263142936668) (lf 48929945346057)) (node (lf 12886425756) (lf 8265006128515753967656) (lf 12886425756) (lf 12886425756)) (node (lf 1153045214564942040) (lf 1004403883382341674) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105569) (lf 9002758786880050085908) (lf 2105569) (lf 2105569))) (node (node (lf 1319055) (lf 1080969474624847936) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 8855446067257749012544) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 945863680263340100) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 1098969576328445988) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 882803388063301668) (lf 1138823)) (node (lf 4362346513) (lf 119859854393428) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 1008926169741606996) (lf 14832722061) (lf 14832722061)) (node (lf 8389501029) (lf 1062958370959122502) (lf 8389501029) (lf 8389501029))) (node (node (lf 5033287691) (lf 3441009) (lf 118758665027626) (lf 5033287691)) (node (lf 837765199679471754) (lf 9298086833846011674640) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158293) (lf 14966423564) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 9127100424) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 113262784528408) (lf 129756868477016) (lf 10403094675)) (node (lf 101717107859607) (lf 756690504942682140) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 105015708942372) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050845) (lf 93467883945996) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550643867) (lf 963865988708352046) (lf 12550643867) (lf 12550643867)) (node (lf 17248559289) (lf 819750795330633774) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 1564752) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 801722102901522452) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 1098987168514752548) (lf 2483134469)) (node (lf 1400995) (lf 1008926174237950042) (lf 1400995) (lf 1400995)) (node (lf 61028331806791) (lf 1826879) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194319) (lf 122610042732624) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946263557) (lf 3473789) (lf 11946229810) (lf 1946263557)) (node (lf 11142328850567594852366) (lf 1008892084880637976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 105012756545548) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896665) (lf 101164197019656) (lf 16577896665) (lf 16577896665))) (node (node (lf 1677893637) (lf 878301993364799516) (lf 7748515317645549535288) (lf 1677893637)) (node (lf 4362543145) (lf 981870486714220572) (lf 4362543145) (lf 4362543145)) (node (lf 123709890977949) (lf 120959097602084) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 801717706465624076) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875768844) (lf 963870386754863158) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953940565910645915652) (lf 8855301946572114755638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 882810542271004722) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 7969885233938512265236) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3211609) (lf 1099008059235991588) (lf 4764917767)) (node (lf 127005338427527) (lf 981863889643962384) (lf 127005338427527) (lf 127005338427527)) (node (lf 62127843434513) (lf 860288693024784392) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 118754235899992) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956875) (lf 878294295977984016) (lf 115461874925636) (lf 9731956875)) (node (lf 133602945163411) (lf 1080963973643681816) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571222) (lf 860285395295158292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 74773770665992) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 9003002007648207601732) (lf 5838675991)) (node (lf 12550824107) (lf 7600878305864728363048) (lf 12550824107) (lf 12550824107)) (node (lf 1827031) (lf 122606687223846) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 81369229459476) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 1080971125435793466) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 8265069192104676802624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1004411580903374904) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 9002983966861419020308) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 828753597881057318) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 8264898028930557345808) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092909203) (lf 74773770788872) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 5460866824533992112136) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512728584) (lf 1008895936393117712) (lf 13556842570) (lf 10035389081661512728584)) (node (lf 7852040213) (lf 119852807913496) (lf 7852040213) (lf 7852040213)) (node (lf 51133398278171) (lf 81370840555540) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020102025499227619436) (lf 666609717644263436) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48932092846089) (lf 1008913530189774888) (lf 48932092846089) (lf 48932092846089)) (node (lf 16912957596) (lf 8265069178910537269288) (lf 16912957596) (lf 16912957596)) (node (lf 1153045214564909216) (lf 990885382885965866) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248821441) (lf 765693307493105684) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269903) (lf 113255335444515) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 1008919572671791182) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 990899676537126980) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 909820588183601188) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 990889780730806308) (lf 1204363)) (node (lf 12953329821) (lf 123158389325908) (lf 12953329821) (lf 12953329821)) (node (lf 15906414733) (lf 1135030259721961556) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 945866978798223434) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 3539313) (lf 134151828045866) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 1080943082922999824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610181) (lf 882782499154460684) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896951) (lf 74772159692808) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 117658683621400) (lf 134155183489116) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 783712102706954268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 122608700391460) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980484317) (lf 101164465455116) (lf 16980484317) (lf 16980484317))) (node (node (lf 12550627467) (lf 1008913530592428078) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 927837186387722286) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 14966997074) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 7305739396888977145876) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 134148203872292) (lf 4630814725)) (node (lf 827429) (lf 1080987066810892384) (lf 827429) (lf 827429)) (node (lf 100949364644900102929465358) (lf 14966128703) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 134155384815696) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 3383707) (lf 108863999754296) (lf 10537246859)) (node (lf 131403384971431) (lf 927833887449874456) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 1062926485121916940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985273) (lf 118756383326216) (lf 17248985273) (lf 17248985273))) (node (node (lf 5704491029) (lf 878307490923020316) (lf 7969939296925250109496) (lf 5704491029)) (node (lf 106115288719529) (lf 8043744272225569259548) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980386013) (lf 129749620613156) (lf 16980386013) (lf 16980386013)) (node (lf 2105535) (lf 909804097522712588) (lf 2105535) (lf 2105535))) (node (node (lf 14832345243) (lf 1080963977066709046) (lf 14832345243) (lf 14832345243)) (node (lf 56630687948871) (lf 1080963973643927606) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 1004413779524010034) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 7969903248337021779988) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 107763280150566) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 6198808649475800924176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513271052884099088) (lf 891787499385962504) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541484) (lf 1099000919121363032) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 878301992559493136) (lf 129755526299716) (lf 11745222795)) (node (lf 1089971177395601554) (lf 105558753935384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332287348821) (lf 882810540257738772) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980598971) (lf 990866691792273416) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 878301994170105896) (lf 1062964968028782672) (lf 12282159251)) (node (lf 16845856939) (lf 8855256902879259574312) (lf 16845856939) (lf 16845856939)) (node (lf 70925010313305) (lf 122606687420454) (lf 70925010313305) (lf 70925010313305)) (node (lf 8657969249) (lf 81370840072212) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 105564055699520) (lf 778267) (lf 778267)) (node (lf 14564237449) (lf 981890277923520576) (lf 14564237449) (lf 14564237449)) (node (lf 15503777959) (lf 1004423675531460664) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 1098959680724336660) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9731907719) (lf 3195235) (lf 891803991053746214) (lf 9731907719)) (node (lf 12349415590) (lf 819734302656217104) (lf 12349415590) (lf 12349415590)) (node (lf 1089988771729391762) (lf 1098983321566609416) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 666607514057605128) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 1134996725959720976) (lf 14496235600) (lf 720655664502898824)) (node (lf 1499191) (lf 981902372551442456) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1098983322371915796) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025498824900700) (lf 801717702841630732) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 84628054252196339615170568) (lf 1134999476013858856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516151) (lf 981877083783987240) (lf 516151) (lf 516151)) (node (lf 843843) (lf 12819251250) (lf 843843) (lf 843843)) (node (lf 3219847) (lf 108861583835156) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 981897979403911246) (lf 1826967) (lf 1826967)) (node (lf 15772278987) (lf 8265105228598277226574) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 1062957271447494724) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 12348489764) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3473729) (lf 14093533220) (lf 155659)) (node (lf 2214830105) (lf 1135020366734786638) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 8855446074954330406990) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 122608834707526) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342585993) (lf 3309929) (lf 97867943788586) (lf 11342585993)) (node (lf 1400875) (lf 8855301925681393827856) (lf 1400875) (lf 1400875)) (node (lf 64327403610195) (lf 76972189581324) (lf 64327403610195) (lf 64327403610195)) (node (lf 16309182643) (lf 7231790284410349322248) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662154376) (lf 95668450738200) (lf 118761349382226) (lf 87970662154376)) (node (lf 93694038668630720082395158) (lf 1080983764853276696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139083) (lf 93464864047140) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599021) (lf 945832893064970252) (lf 16980599021) (lf 16980599021))) (node (node (lf 6107144219) (lf 864786796906020910) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 8855401018067335692328) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 13154115652) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 120956211920916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 945863679390810148) (lf 7158066364012550996100)) (node (lf 1008911880453062800) (lf 138551552344148) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129757137682572) (lf 9298167937122211463254) (lf 129757137682572) (lf 129757137682572)) (node (lf 1135039063399416036) (lf 1004423676739420234) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3449251) (lf 9003001993354556440618) (lf 11476885643)) (node (lf 164929563033612) (lf 9298140877041540218896) (lf 164929563033612) (lf 164929563033612)) (node (lf 64327672045589) (lf 122604942393356) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023639) (lf 91268592222216) (lf 2023639) (lf 2023639))) (node (node (lf 1220629) (lf 131952334995480) (lf 7969822200036403380274) (lf 1220629)) (node (lf 1515577) (lf 8043645193033766928412) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 122609103093796) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 115458116829196) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069837) (lf 837769597188259894) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663171) (lf 1080959575597416494) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 15839256684) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 7748515297854340235284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 118754235842596) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1135039060579942512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978770998051014) (lf 122604673597448) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946257) (lf 115455701016658) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 89619861889040) (lf 120958627840056) (lf 1171471)) (node (lf 1071961176664260750) (lf 1080956277062172696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748119) (lf 122605478903828) (lf 119311441748119) (lf 119311441748119)) (node (lf 135256306548920) (lf 9002812823478508863496) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10470203538) (lf 963877533110681628) (lf 1062957271447371844) (lf 10470203538)) (node (lf 1531963) (lf 8855446047466539712540) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 14966636582) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 9003001976861882023948) (lf 2023663) (lf 2023663))) (node (node (lf 10537312397) (lf 927843788759089210) (lf 10537312397) (lf 10537312397)) (node (lf 12027736550504384708614) (lf 864793388674187322) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 105015306682418) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 990873288056635412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 118758396592166) (lf 13355901063)) (node (lf 57727112241189) (lf 8855139796094808195088) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026216531) (lf 105012487913480) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 1099000919389798492) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 927848735286345744) (lf 120959567364166) (lf 7600842263877932630150)) (node (lf 7852204083) (lf 113255335444504) (lf 7852204083) (lf 7852204083)) (node (lf 15101272279) (lf 909808494965243924) (lf 15101272279) (lf 15101272279)) (node (lf 16846119099) (lf 6567707499954620760076) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 927848736896958504) (lf 9003002015344788996178) (lf 963870385950048390)) (node (lf 16980123835) (lf 7600923341861002149928) (lf 16980123835) (lf 16980123835)) (node (lf 106390194929471084095537184) (lf 12819185706) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 7748380189865518874644) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572614215221262) (lf 981891934036115520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14497136776) (lf 8265105220901695832128) (lf 14497136776) (lf 14497136776)) (node (lf 1621353597059760168) (lf 891820484734795844) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3522863) (lf 828753594659684388) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 15838576676) (lf 1204357)) (node (lf 2214797329) (lf 117660831105108) (lf 2214797329) (lf 2214797329)) (node (lf 15906463941) (lf 1008923970718318676) (lf 15906463941) (lf 15906463941)) (node (lf 8389501035) (lf 990900776048754758) (lf 8389501035) (lf 8389501035))) (node (node (lf 2885787659) (lf 3285391) (lf 111062083518506) (lf 2885787659)) (node (lf 7181131819) (lf 8043708236831480463376) (lf 7181131819) (lf 7181131819)) (node (lf 51132995624981) (lf 860280996711710732) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566565) (lf 666607518621007880) (lf 8389566565) (lf 8389566565))) (node (node (lf 5570256915) (lf 105564055535640) (lf 134154512400466) (lf 5570256915)) (node (lf 101717107957927) (lf 1135039055815114776) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1826852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050869) (lf 1098955282677268492) (lf 17249050869) (lf 17249050869))) (node (node (lf 6107389979) (lf 95668451049518) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 8855446054063609479208) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 13556768842) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 6789203541226405904404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 1062957271447273508) (lf 2483101701)) (node (lf 352291) (lf 1080981569252753494) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 105013293342740) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 1062972121162809418) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957195) (lf 3391869) (lf 11946033202) (lf 1140957195)) (node (lf 1433647) (lf 864776894657298456) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 1004421473555382284) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 93467615510536) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704425491) (lf 878294296783290396) (lf 1098976173398556722) (lf 5704425491)) (node (lf 35737953558569) (lf 8265069172313467502620) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492374438441811996) (lf 122609640030244) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1007711) (lf 129751768203276) (lf 1007711) (lf 1007711))) (node (node (lf 10478164982626875818004) (lf 927848737836482614) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1459212463387459588) (lf 8264979114614571089974) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047258149) (lf 16375513183) (lf 7047258149) (lf 7047258149)) (node (lf 3473689) (lf 8707745989688981749780) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 1098999263142838308) (lf 2617319431)) (node (lf 100616656707719) (lf 927820693310210064) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 9127583752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084153425) (lf 1099000918718709842) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3154239495) (lf 734172510832263184) (lf 108864805060676) (lf 3154239495)) (node (lf 3959873587) (lf 100061195714584) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 765693306889125908) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 9002839845076273135624) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 1080953531236483100) (lf 9002956971651933814852) (lf 1237015)) (node (lf 11585104751532957909034) (lf 8043564134837543878696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778319) (lf 1004410480183771174) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 801722100888141844) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 981886984287633466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503909063) (lf 1008908577555513402) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 1099000916571226162) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 9002956945263654748180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 134151559610406) (lf 13745036271621)) (node (lf 31338833158153) (lf 7600815242275805528080) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020455122562727954) (lf 1004421473286946824) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 134153237332072) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361882121) (lf 963877532305375248) (lf 13556645962) (lf 44531361882121)) (node (lf 3825508373) (lf 1080977167783411736) (lf 3825508373) (lf 3825508373)) (node (lf 1794139) (lf 972858889748545556) (lf 1794139) (lf 1794139)) (node (lf 70926889558109) (lf 7748299120674179547148) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 31337759285257) (lf 963877533915988008) (lf 1099008059235991656) (lf 31337759285257)) (node (lf 16913006778) (lf 8855301938875533361192) (lf 16913006778) (lf 16913006778)) (node (lf 1013431976714764448) (lf 882798991828877354) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105537) (lf 93468420816916) (lf 2105537) (lf 2105537))) (node (node (lf 1564833) (lf 1080971125838446656) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 9298239982621621616704) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 1004418178778546244) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 11408850980) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 891810587452260388) (lf 1204359)) (node (lf 6509830161) (lf 123151745450019) (lf 6509830161) (lf 6509830161)) (node (lf 15906463885) (lf 1080983764853276756) (lf 15906463885) (lf 15906463885)) (node (lf 13429788193594314408036) (lf 1098987173548294214) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885902347) (lf 3457393) (lf 120957688315946) (lf 2885902347)) (node (lf 1053944579064422562) (lf 963849490866536464) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076869) (lf 860285394758287372) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549861) (lf 801715503818375176) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 10939432984) (lf 134154915053656) (lf 12013707411)) (node (lf 135802102669479) (lf 8264898035527627112476) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 122607894986788) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 7231889365801174908940) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 837765193840148526) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892515) (lf 778320) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 7969795161945964691476) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 972888576092618788) (lf 4630618117)) (node (lf 1466531) (lf 1080983768276009050) (lf 1466531) (lf 1466531)) (node (lf 44535523106831) (lf 122608834625599) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 122610311200848) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 129754318340146) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 1080949679992307736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003847) (lf 76972794044428) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896633) (lf 107761266884616) (lf 16577896633) (lf 16577896633))) (node (node (lf 46730922074117) (lf 837759151358033948) (lf 8117450199120411656248) (lf 46730922074117)) (node (lf 4362543129) (lf 1008892084881096732) (lf 4362543129) (lf 4362543129)) (node (lf 16980353243) (lf 120952655151140) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 9002839847275296391180) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 963877534855512118) (lf 86322065875085) (lf 86322065875085)) (node (lf 1876165) (lf 927841584434233398) (lf 1876165) (lf 1876165)) (node (lf 7852564549) (lf 882803389875388466) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 8117459186528457113620) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3227993) (lf 93469628776486) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 1008885487810838544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192721) (lf 1004403881100640264) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323209296) (lf 122610042863704) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956871) (lf 783715955024183312) (lf 118760409858116) (lf 9731956871)) (node (lf 133603213598867) (lf 102260219002904) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 1004400583371014164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 1062924286098538504) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 783718705078321192) (lf 1062957271447568452) (lf 5838659603)) (node (lf 12550824091) (lf 819747496795750440) (lf 12550824091) (lf 12550824091)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 945837291111481364) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 1135009371618508858) (lf 778273) (lf 778273)) (node (lf 14564253893) (lf 8855365002464456196160) (lf 14564253893) (lf 14564253893)) (node (lf 16040911015) (lf 122607895183416) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 8707854076080038838292) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 7748515307749944885286) (lf 9740061028098481635332)) (node (lf 10920724715757726105608) (lf 8855193839290336739344) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 133605361344659) (lf 122604674154504) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896691) (lf 630578717038575624) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512712200) (lf 1008913528579162128) (lf 129755928952906) (lf 10035389081661512712200)) (node (lf 1387172460663029796) (lf 123151745450008) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 67626206978123) (lf 122605479460884) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 9002677717688710758412) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84626873552489231146975240) (lf 1080956280485314600) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16913006748) (lf 8855364989270316662824) (lf 16913006748) (lf 16913006748)) (node (lf 843877) (lf 105014769811498) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 97866467393556) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 113260637093966) (lf 1564827) (lf 1564827)) (node (lf 12175328519691862294538) (lf 1080977167783460942) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040960235) (lf 1004423676336767044) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 93463857414180) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3227975) (lf 97863514603556) (lf 1335435)) (node (lf 15100813469) (lf 131948912214051) (lf 15100813469) (lf 15100813469)) (node (lf 15906611341) (lf 1135039055815114836) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091621) (lf 1004418179181199434) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 3178869) (lf 8707746001783609655338) (lf 10403029131)) (node (lf 2885984269) (lf 1134986279256752144) (lf 2885984269) (lf 2885984269)) (node (lf 48933972254741) (lf 891789698409218060) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 990866690986508296) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 117660831105048) (lf 15838576744) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 819740899725983772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 108858027065380) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 107761535320076) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111115) (lf 1080959579020197934) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 8265069182209072152622) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 14496292952) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 7453313349478921994260) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 972892974139195428) (lf 9463472261)) (node (lf 1368103) (lf 1080987068958376032) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 630578720997998600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 972892974609006674) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940485) (lf 3408255) (lf 111063023042616) (lf 9731940485)) (node (lf 131403384971407) (lf 92364614205464) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 1062972117002059788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443449529) (lf 120955406614536) (lf 16443449529) (lf 16443449529))) (node (node (lf 5704425477) (lf 927831143905607708) (lf 8117513249515194957880) (lf 5704425477)) (node (lf 12953526455) (lf 8265105201110486532124) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 129757338239012) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 76972793921548) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 1080971125167358006) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834057990151) (lf 8265105215404137693238) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 122607492530226) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 8117477200926966628372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 108862791794726) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 7600761199080276983824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271053890756624) (lf 1004411577682149384) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175186156) (lf 120953259155548) (lf 16175186156) (lf 16175186156))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 134153572876356) (lf 13892706443)) (node (lf 1089973376418857106) (lf 963875879145439256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106603545) (lf 882786897200971796) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315739) (lf 9003001974662858768392) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 837761900606865448) (lf 1099008059235991632) (lf 14429642899)) (node (lf 16845856923) (lf 7084387486198430908456) (lf 16845856923) (lf 16845856923)) (node (lf 70925010313297) (lf 1062954526560845862) (lf 70925010313297) (lf 70925010313297)) (node (lf 8657969217) (lf 1062930883167944724) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 107215269298240) (lf 188431) (lf 188431)) (node (lf 14497136836) (lf 1008911876090396736) (lf 14497136836) (lf 14497136836)) (node (lf 1108016365720617126) (lf 105015709335608) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408175) (lf 9003074038853966594068) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11342520455) (lf 3309923) (lf 7748524314949199642662) (lf 11342520455)) (node (lf 11342758024) (lf 837748701165731856) (lf 11342758024) (lf 11342758024)) (node (lf 1089990970752647314) (lf 1099000913752653832) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 6272559592575707807752) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 1135014318145765392) (lf 14764703824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 1008923970718318616) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1099000914557960212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 828739301008506892) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210760) (lf 1135014319756378152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516143) (lf 1008898681950863400) (lf 516143) (lf 516143)) (node (lf 843811) (lf 14966734898) (lf 843811) (lf 843811)) (node (lf 3227907) (lf 111060607123476) (lf 3227907) (lf 3227907))) (node (node (lf 1564815) (lf 981897981551394894) (lf 1564815) (lf 1564815)) (node (lf 13893197963) (lf 8855401038958056620110) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 1098986074036666436) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 13153894436) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463e29d918e858b0e1c16242cb870e0b2a227c557089d0a5611a8294853308d414c4297846a0a5a284c5530a11102e1d3840aa30b08dc8c244498aae1122223c557088d11362ab844c863f0e1418f4323870a0c8a192c385064911e61d4847886c70e0c1b1425d8466097212cc23304b1097e119825e853708d414d517f814a45fa16cc23705b10b7611b82dc88f70ea423d42578466095a26cc55509b1135e2aa84d689ab155426a431d870a0c72190c38506410b8611b82e085b708dc16d42df846e0b7a14ec23505390f561d283d488ff0ea423f44d18aaa1342269c55509a515c62a885708a23154c288450d8aa61432285c5530a15143e2a9850e8adf15442b7456d8aa215b22b9c5510ae549561d29270a48b0ea49225235846a48d22d1c5a324a946e62aa91b8a3af08dc8eb51bf870a46fa943c6370cc54a16082806104b54a0e0bd928190e21eb645387ac858f095c12e85d7058d0f968c583e4a4ff0b0c07080d901111f063e081e6a4fb00ec1d947d3914e1f4a93dc0490285214643b88508fdf229c3f7527980c2080a7b6c81711453d9e7b38f6ca4ef176c36252758c32187c2d252738ea60b04101527180d217741ea526f81c2037401343b387360eca8a4c5950036096a83cc5490ec2159a83bd2630cb53da67b48487094212747d34f699ed212542488fa89ed33f2c254914888fb0ea423e4f659eca41e42548f689ecb128424e8f649ecf49bc7b384a920ed49be24a84911ec949b62919256a4d70e1c06c91aea29712548a55269841a499e43c81af0f7b20343de52578432495a932c18f0daa118c27f456b8a9215aa931c6330c621692930c549041a148c2b3525f80ba0104044525d9f624544244914ea2ab3f648aa849322cd420e39b873f0e3d11f6343847ca0f7155435783cf09ad3db67b69083092641ea92dccff1c9e124c7005259a1be3e34249910e88fb048c23e52578a921d842b391e5230d49562ca801b04b9494e08c847ea4a3004c00d8088a49f490c923524d802e0222925c489092634cc1ee8d1ca493492424584832051492681f8497204d491e02e825ca48b154c2aa8478a487176c2eb8752a4830ea408c847ca3bb1d948ee523f875211f291ec5cb00a2179c91dc0772473221c3c7c86b0f1d468687690f9085e44123eed1a10fb948de06482b6a46b181c054829a85930e1c16452338b5a179a918c2c5245f18fc31d85a4875f0e6c1d745758ee215d21cbc775072d48b62d683b2a4571cfc39a86c8a4531d5c37b5227870619e433e8362a44b00dc1dac5b30769205e43588169dbf20643d3c7ff0f4d3b6676c84a7091e3b6a76cced9092a3b7a911c5910b261ba2910c5890b161ba28c5c5dd2315487e09e81ae84ab1d143a08255059548763ba8572a43718b41bf80c90569224e45788b11125486606c810287231d641bc82190721485e31686130ca948563ad838ea42715243ae84570ad148461cd85b30761483e8fa87630ea548361d285570aaa0f52905c22323e1041e3ba920a8203041c0f68100a41715441128574a413036c07f448182461202185c37d0615481e3c58810a2e30de48b8520580620ec2901c3a500c603941ea5201861e462a8ffc4dd09c22bea16ac02723220b5419051fd900247ee45e87dca3f321bc3dac8b10f6947de8d0882ea3eb1b6436b85a4a3e708848f8c0d9020947be802906304ca3aea8f6c5ff0c85096e119825aa31708cc8c551eb87021dbc19f8396a3d30e041cb444b8aae039422551e78a9208648b8856923cb202443ac87710e9478e1be832f22e147861be82410c5a0adc0ef830ca3bf1b540c783508dcb0e0c37291dd8c621d4a8edc55307061b9c3a951d9844a0e5a8ebc68702460b728eac0d9044203f28e9c6770d4a16928e8c5d300ae0f1a3c5c8ab0f15473e31b8660a39b045c8e5c0452393071c0a146cb8dba1d4a363c6cb0e6e1b1a8e3c84b117a1ea28e2c779101d470e1ad82029117229444551c1838603ec06251bf8d6605941904827904e22a440751bd8b6e00ec25483b4a3771a1437382dea3731acc0b284d4a36f08340f385670f7e22f443651b58a02079c42e88b10f8146ce31a8660a36307b40f582c90e8e0c8a8d7c6370591053636d850c828f05340078146a35b028406251ab8aa215d2332d1a70285197e32f87390cc946a62d286430cf21d4a8d3c1150226080a225c641089546961c382c6a347155c320844ea2f708dc8bd47d18aae112a3c3c7870fa1208e4358822a34322f4448481b9152209a3bcc7791035467e40d88a91101227e40e8828908f220444f919c8f031e0442348838b960f123bec77d110546762f3857b0d2520763be881c8f9b22ac3e642c3870e0b0a3e5c8a90f95466e3ac875d0c2d46662e685e6a32f04640a5519590e61e7e44c879ea327057c0b18026a32305840ae8026a31f1b6c0cb850ca31b032407a518b80d209728c4c55307f6112a0f1c1e303b61b441a986f90fea22f4456518786f20e428c2c11705b9460e78a82a52135460677d900f05463fba8bfc23305760a528bec2a51e6145ee08b867d05b94506251848b228145e685b864b216945de0308065040545d6022814a9cef121424b8fcc9ceb39dc73a802b005e3b8273ace771cfa00d473a4e77805a00cc01c8e76a2e716842cf807f010a009a8b8c219071d) (ReplayFast.packedGroup 6 0x1eb4402838ea6d7181c3e852e58db64b929b4c3cd08914afe10c92bea60f0a6414a8607260d4d9e1e483dea6cb04cc0d6536390ba21ba9b0d18703624d7e3dd8808a6bb032c079535b8c564d66065926484a309441688026832306440c98026a69f054c0bf47c58f3e1f1241ac8910ca91e8e31680c9106a20bc3d187e711224d3a9abc62d019221b443991fb0f3e225c9a7d21b269e03ca9aac6ab0ea54d4e317843c8d031a043a953518c5e0ad29a7c2a30ca94d3640488750ad54d2e064862d24c94d263ad9186a68f032407953458a4a1d642b45343830a1b441a953418ee215ca99fc5fd052d4cf63b8928ea6771d6c99b53398ee6198a99bd1870df24cd64508802a6670a241a952ef8ece4bba998c53f043e22a2997c19725c94ace9598654a50315ac940817ea5331d7494c9212a65b0fac21e532781664c9a985c75f26154cae3b3853d256d4ca616182c90c760a6a3cec7ad0f394b8e29e876725c54c9e064828901e6486c992d1fb0f314c8e8c88322a643034c21f531f8a4a4b1298ec6e70a214c6e04391f2a58b083422b80b324264b1443981db0f3e03ca98cc15b097d4c5e22b92bea57b18ac95e531581924c4e8c392cb01e54c3e370930ea623035c082530f83320b5c1b1530d8c5a4c2e9699309913a1952983c1a10a1d1f063da87c0a60b102c21248b98f7a22e2981c08702013c661528f18a603063c36a8352a5ff0b4418e52fd80ba096a97dc63501b646cc08184170fa14be61509056a5ef4a642b452f583a20d4a979d2cb230d4bc60aa817ea5df087c2a08572a5db14f42b952eb832e143a974c1f501fd4b9e0c3851f0d9e1402972c3fb0a1d4b1610692c4a5c708942b952e18182086c96752df87fe02aa96ec3fb08954abe36888c10c5a0a2444891fb0fea4abc15a52db8182040a0f1c6d10df2078c45691fb05694a3e10f928ea5b30fec96bc1a10dce143a96ac133035d1c961e4844d0e8e135a32cc2872349194e32c87250ca54b4e10592d18ebe461a967c0db02054b3631482b4a5971e8440452c981b24692963c761230d4b1690991f903614b0e31191b2a583036495352bf8ec2461c8f28568a57b032c21e52bb80b2022295cc8970cad2276405889ca56f088c2b952b58f6a1eaa959d2a90ad54ac63d88808a55f076c1a952ad830e1b3c23184fea55715a4954c87511354a9e31b91a4a54b19048d252a38c5e0ada950c0f7253f1e7c3dc529d8f02205294dc8930df121fe450887ea5331be494bc8a110dd4a568ca80f4a52709b4806439787020e5a948c0c1039d4a3e29f8572a51b1e14436528b80e202cc07b5289843a47a2939c05900b6080a3c1c7830f8d49c60f3887ca4cb03cc32a87a31139497631a844ca49f005404452378792135a918c0cb01e948b631a8662a43b3ffc2db9010a42f1d642928566a42b12447bd5205912e19528f3c6370589478e09191dd8d0e0b7a8ecc00b002e052a8e0c0ad020146de1c3927285ab0e1416a51b18a9246da8cec5ab23390b1e11982c6a31b0e1c91848c58466493a423c5ab108d230e7b4925c91831d5c90b48bf86f2479a45ec54b24c922c6018922c915f1b648ee48ab86fe48da454c5512439229e1bc9214876b0e6c1da48a58736481244cc1ef2361220e3b891d890ef0e74441486b8ec2478a42fc03f23810ad61bf82b487f30e7c1fc480d842a46322b4c5490ad10f0e1ce83c2878f0e741e3430d86fa0c32122c22d0489090e1168242848f08b412342b786fe0ada158c37f05610fd61cf83f486130df4184430786fa0c1a1a7c37b069d0ae61bf82b885670dfc159438f86f20e3a1c6c37907190e2e1bc838a87630e6c1d843ad87360eb2236c3a108d90f161ce83c488d70e8423545018a96140221ec54f08791f0e40687c29017203440547e7901a1f9a3d1c80d0f45079e43b81e68f7721dc3dd483390ee20ca3ffc87710bd1e8643b87a08f6321dc3d840098ffe00223cbc7ff0f2d1e463ff87908f0721ac3c1483f90d620fa3cac86b0f29225e44c88969063226441847e391321f8a3edc8990fb5212645388488fd7229c3f5484f914e213a450c8b1115d2176458885c8fef22c43fb47d791621f5a43dc8bd10f51e1645e878490b722f442d484b917a212a417c8bd105d1fd645e87f48fdb22f43f6488f911e2282433c88f10cd2166447885890cb2294432483b914a20ea415c8a510551e4e452879290ab22ac42a4839915620e23e4c8a90f911dde4548776908322a4420473391821cca45dc8c50e6521fe45f873290fb230c399487b91761cca2c2c87d0b091f2643d85848f8f21fc2c241e78f8e079a3e2c7c503cd1f0e3e481e68f7f1f0c0f347858f7e079a004c78500111e0e3c180088eff1dfc004477b8ef600223bbc77700110d361bd834c86a30dec1a8435386f60d4a27fc54b09fd12f62a684bc8983153426044bb8a9a12ea25fc54d097d10ee2a7843a8873153c21c443f8a9e10fa1f9c39f07e50fde1cf83f687e30e7c1f8446f874211ba2b3c5490acd158e2a485628acb15242b24e77893e39da83cc21920f105362a9814c8aeb15442ba4397844a0e5a923c233248d494e1d49252a40317749005213842e484a8b8c76122e10956110921881c3038412a44818d0e12028dec39b237946ee11b91baa3bf0dec8ef51d1873a47428d7c387235d)) (q (ReplayFast.packedGroup 6 0x369c62a8d0b196a16bc6228c8a98fb172c02885e500ea11541e24c4b98fa51cc6258d0b19160a84a3e8d6a98fb182c6859479191531e60288d4098cf172c630c64b0bc9312e62a8c4a98b701d491c85e498ab0eac6858c8b18aa31f46474c4b9896324462acc8b1a2a342c14f8d669897342c6458385070e312c02e825f0b2251dc6858cb50b5e322c6228da6989731546c28c8b1a2a342c65a85af28d20ec4407881b1976316c62582a118f2105c6308c67013617d421783f49977322c68a8d0b196a16bca34827328ea35c462282a11975323e6458d151a16323c1508f6c98fb107420894791ed93156685802f007a322ca3482e305d635dc62a8c7d0d7e0f9a6bbcc8b0e7a1d2c737944b1ba1350621783c4996b322c65a8e6f1bbe342c1718d40996b322ca348cb51aee39a420e83e29aef342c64582a11aed32d665a8d0b19160a7c6bbcd151aed520e4158884a903172c2f25465913e0fd27b6cc8b1a2a36146d38d67083a0a7c6484e178cf648fa6ffc67b0b49371e01883b3240e01d26dac8230f8d3506a3e8dc69a2b0e0c1c28387052e519414a4d11a8821f744554cdd80a201da622d47d188a34646da948105d237fc66e85bd0e32522a622d47d1c2e3444a418d151cde311401894851a8219aca4786eb0e3a34d42518f6ca91f0e0c1c0836ea91b19ec920548387060e0417394491a81385e1c183812906512470b548b870a0e1c34c859304be52260058017029139be13c94449c2f522401e94691c2e39bc2e593d8a9130e141c3826104b251142c38593290e39bc1398c7ca90f1c6434c548587060e04a245483a8fa0bac6be54819a320bac6da547f80a205bc03b547d87060e141c3947b85b60b642c9801704bd51e63a283830e9e0e141c394770b22182412f8015052951de1c1838705420a5c6b354758b964dfa65dc38307020a7c1748cbb1a9233e2a39c383070e51c630380a9053916162c285e6a8df17d41fa48218f022082a36c38507020d12a35c54f01a6079aa34c385070e519e2ee806904bd51962c8801504bd518e2e583c2a8c3026c2fa83f6a8b30e0c1c281230d0e0b826b1c7bb0fc9357e1c1838728b134061c18387267d322e6458d009a93071c1b64cc98cfa0b6a645cd5f1a920bac6b182e919920e0c1c0836d06de071c38c8c8aa8bf205c1d8545d839245d2a2dc67b0e2e1a62a2cc0a10529515e2e58051078d51562e59232a8a7130c92054518cea0444236544f8082513608c8148a8970f743644d5f87060e1416d93b10cfa332417a8d629917357c1528c8aa8931c641b754478cf6494aa22c385070e510e02e8256a88318b432a543f86f61b4443d543d8ebe4c4e10a9312a87708d411982c4a87311d426c46818d0a1a02a1bc6d10df150d63b892b6a86707b43e846618c1619829a9c0d326a550c639b942f8e8e19729d4c5170d9e1d6410693a926894ed610b80cb276a15aaa16c1a10dce1432a15c0d501ae009aa14c76d28454bb63b392eca5974b2c1c748a9844a22a2a13c6b1064950963ac85170ad1508e10f8570a843088c8d5535d842e114c9ae541f8d42056c186541d8442506e1a1940ea8330d9499454178fde1fe2a0ac5251705504e137900ca82316ec1d9540f8ede47a2a06ceb5219209cc7fe540b8a3e147460e54099e5a0a9480654079e3a0a947fe5405a01244541528f28a807184c37e540182ca1362940c21325014ffe36792f6a7fb084c0bf53fb8242047410153f984221d6c19b838ea7ef0e0c0ca8202a7eb065c200850e897707d41dd84430976118428553f38eba184c9f8c6cf0a2e1be29b5c2990c724daa9f7c0c102014fb632080e508994fae2db8f6d87623db434953e9853e342a96fc19301be4b7a9f3c3d904fd4e8e0ad93a2a6030a2498053e587b20a129f1c1c1234d4f861a993dd230d4b1e14486d5031e4b1c9efc35327bb1fdc40153db81424f5a9ecd37f07614f5e2fe8298a7ab47f415a53d384324b1a9e8c1870a3a487a9e7c6d5253120d643d8834a79b032c104845327974d148cad19501e54d6e3ae821726b51fce0ad86a103ce1fcc18547c58f8a03ca9e4c03f01894a8695081aaa51b15242708155251a15aa9dbd3b703360b629e3c04f04894e9632093a4a78b0b0c0fd8324a76f475c9db82daa787181414d53c18d22448a9dfc1d906a54ef60988207035d4eee36786f88f631ec43f953b985d63b129dbc6850a194ed621e8831906221ca9d9c2cf23bd4eae290821327554ec608b82d8a75f059426b53ad859e42ba9d5c4e30ace4ea694b86f683c70a240f152f78eb24bda9d3c3a9074e142a9d2c0e505914a66144921b25320d4a9d1c6a106154e86225923525494e7e201819f0a1d4e5e1fd9396a73b1a4409e8fd8a56b4ad40d5539b8eae082430980b324c91e763ce8176a733056c3509270a72f1cd439c93958a1e07d43e85383867a47a439b873927054e4e45c81b0a5331fdc3ef52058c26115c3ac9213253221cc3969204a72321cc44b88c0a71f01148d6538d91721bda9c5c04501894e261bd87f50f0a0d440a79387859a0c829c2c1f50a1d16163be8584a707092416481fb06454a9607292a4a7031e5c40c537f8bce4df63be8810a6f7138c83c5341843e4d029bcc3c908994dde0209273004d4dd60209373a4e602229b8d2970acd4dbe0fa8104a6db) (q (ReplayFast.packedGroup 6 0x154c2ab8a8d08c62a3a003ce71160e001c451c03d1a75001e73888a3000d13f627e85831c555306a668d788b07533420984151af239b41518cb8812b025402983f50b060022003ccf71ce2537433480070b6e0ecc40a888f0d26530473094e38396051aa60c4f10de238ac73694cd082e35e4a608cb8a9bb39c42aa855329b9001e73885550aa6001ca6ece49075212046e4948f29b9001e73885b707662054447880f108219a4235846f021a001ca7294e30d25539639d8749064e1b12a71c0d10aa2154c60a94e182aa084c2708759021f4a0c2b340079ce216dc1d9880f108219a4237810d19ee043c084800701a211ac0aa8815111e20643cb8c3d0e7615442a387490aa6155c60a8bf3042613843628693064e14940bd814702921ea406187851972032c05b54df80be4832a6ec2ed19ed2c1e2548491160e33daa6dc26f1a7553662288c16a9af0bfc6e454d581de10bc54754d3815a07c40fc8553024e06a40e784f1091e2cd2a68c4a9083237eaa57c5550aae395c67e94aea99f15442a98b3b1832146460e54cd8aa6155ca65c0a90c0e102aa64c117298f19f416f54c1853e34eaa4dc0ef14c15256019810d0742124c76f922495631c6c2a248a385ea34ea258c015018903462588e57292a08040f88553293639240688cb9114638aca638e1307b638e407f8c7701de29542318a5091475254a4d8e492982228c3a6873b0aa2154c2098e390cb62bc42318ab11609531ea4a949b1c925304a62c42f1c7153062a9855715d6118c57340d1a93639242a8855311460344375854508360724a608dfb092633daa4dd2450aaa523c67b867b1ce211f41768dc889632c3ca4d80d1292a52f43678b0f0d1615444518513187a1d3410085550a8e155c25784b11c2649542318af715ce1d6437b88ad10f618bc1648acaa983228c3a6873b083e38e432d8af0a97b15442a98b0509ba2bd2587c4db297d2c1ea478e489563114458340d1a97a228c3a6873b0aae530467b80d10a8638e432d8af1293a37ec20d840d1c562c3c09e8ab0961f08042a881f1085e384c5878b0b08aa295ca61c3d901fd2c3ea4a84dd07ae395a578c5510aae2bdc573845115f10346a5e8e390aa22c342ab8af10e9a1cec228865b161d033606680d10eed5306a4a8553291e3924a608b0908c62beaa60c8a30a86051aa5fc73b0e921b0aa5ec8a30e3a228c71c841f040215440f8855715e22c34229810314b5228e4518e610aa652f428b852115e952f673085510aa62c1428d8af6a9734cd437a54a986aa0dba451ce610aa2154c4518b09161a145457d48a39a7639844518cf7297e0ba46e491dd1c92123ca5e83690cfa0b6ca548341297152fe4518cf705ea39c2a5ec8a319ee39841748dc923ba392424794b78aa2154ca5b51dd8aaa154ca4548a3828e34ec4518dc905d639c40e38cb90e320a9473648a3838e32e41b486eb1cc2045c16f91dd0cce19f47248e71091a34ec2dc80350d26228c40b83b31bf652ee0248148a97308e455f54b1822e0522a54d4b11ce252a46f054b795ea2bdc28c8ab2a9633784a588d3b05de0b8c67b8dc9038e19f408b8cb905be52d61aa829f1af152ce33e8698a96334ec6f082ef028e33daa57c4af1c2552b6a568cf6a6a3034c9a854ad85de34eaa54c2f11a755256a4a94a91c7152ae2dd8d3aa95315442aa855715d22bfc2288b00a94f15545794edf9dbe0502a52c8551021528e2aa855717e2114c54b54a184ca34ea9eac0d30c5e4f52a4fc74d0e761972a4ec4a9092639c4a4dd4911c914ae63af862b042a115495c838ea9334aa432b54978ebe0e32a4ac74d0e76198a95cd2b9100d31f640c879118fa3372a49c6450c4d517ea2f8886a91f15542a9948ea92319ec922548f823211eaa45c3a90901521638e93598396151263ec8110efa20643c8880f0ef2172c63e8d7100a2179403a862b041e4d62650cca124aa3232a3cc7590df951de59d94758a2e2cd299bc75b0d9e4cdaa39c23304f9516e3b586c88d971d943655459a6fa1792a24c26b0bcd50be9fd923ea5d307a497454118eda4ada758c05704853a5e14f8eb09d073a0c17582ed1cf93a0e74182f51d2d50062fe8dd09edb10bc5454e6f86aa48d2734c355061e0b626efc76b285e1b0a6e8c355053515d627685749b9b1b6c2844dcb8532164412d4d858742043c04687769aef0d5416f4d6b812235aa6b8c5cb00a20f126b5c5ef07e931e62e58c789abf0c3c12e4d498b9a4f1a6a0c5cb0bcd1f363e6877a9a6b0c3c16e4d2b8d66500267ec3d500be0fa2666c50324a5325e01e94109903342c3a28ccd192e0ba46404cf98f0a200266ac20b26c133366af8cd5199a357c1748d6a99ab33e467e8cd505ea373267eccf905d60ba467e4cf987060e0469582a106de1c6467c4d2b85420ba41c183812892372a691c1110cea11ba68cc7171a0b16f434c4cc382e201da65dc5bb007a0ec265ac5bd28b5323e9198887102e0eb2645c1c7028d321608c917498970e0c1c08d48979b1e1c40c474598961d1464247a58eee1e923a2d45907060e141c3838105b24ec416d801d0b3219f414e8d0506de34ac68c8cc309261d141c187510e7a0e1c1c0836d039a463c69a871f082e348c2788bcd05122e8a625cc4b19a20bd46d68c5587060e146644c4b87060e149d84c459896) (ReplayFast.packedGroup 6 0x2b4100855103e2154c2ab80d101fe0f647068d33085e00d460083f30a4620b43cb80b6845f13c4100855103e2154c2ab8bf3182a08bc2ad842f08a63834a618a98845f15442a98c150aaa303471a84e12979063605682010aa215540f88e1f1c46389c70d84830ab6303c2578e0507b203fc0888c64826f02b42139491040215442aa81f10a8e155c1ee83d701fe063461c8e1f1c4e386c6328e05026e03bc27a84f3045e2a6c5458a970abe158421a8437096e12e4938422f8aa21554231851515410636056820103e20f7407f83d72922155c0c68e451c6e014e63980531c210636056820103e20f7407f83d7292215442ab813709e238cc6358e0901de10bc5458515152104de056820103e20f7407f85510aa6155c09b8bf3182a2a642298d98826f02b410081f107ba03fc06883dd0b8207f42a887490aa61c6434c86bf0cfa0c8409b8b0517860cb46eb80ef18ad04de2a985570a4230145848bc508a60cb46eb40d18aa2154c55285210e322a9a04cc4f11a45025e3be85e0812b045c16f408d8cfa35da02ac2130f860232029c0ef085e2a345454007800e014c6fd94911c920e8404a8e6100aa33dc0248149028e042408b81c71b9232e4118809718ee00ac04c8e5707ae38e435f8e1301de378402894db00ea1e243bb8091011e282a04cc0951cc2025c63b805519ee03440038147038e32e4a488e49040215440f884830132138471c80ff022303bc54d4099800e524472484830aa2155404c409780a637ec00394911c9215442aa83dd07b2395c7098e39090612bc04b4055800e014c6fd94911c9203442a88555091e015472b817118ee0f6470984af013338e404bc55b181d02560298dfb000e524472480d10aa215542a985570e3615140e5840d19ee38e471580551cae12240b88c7707b2384c049c4af085e2fc202ac0531bf6001c06883dd18ee1afc0b78de080a7001ca488e490aa2154c029949d091633dc730871b26b1014ea5588a3000e52447248053021204340888cf71b9219f416f8149008a32e4a5a8d3a80a704dc1d9880f0aba160c70980070aaa1afc26d8841292239241d085530aae014c5f98a11181a11bc06683bf0ce21ddc02a8093012e02645054093800e524472485530aaa303425b80d102aa155c5f98213187a151c3e18e39011b10d42af88ba80ab03442a98555181a05541098c3d0e7607c42a38e6100aa1f0c43c907923d22f7202ac08d013232e420a8e2a80a704dc1d9880f0aba160c70980072922392402984fd0aba001c35f8de1298a034410988410ef2001ca488e49074230f42a38e2b299a35e411780cd012611b42bd86670cea0f1c6e480950ce201548da40958aaa145c28c8c1316660da416f81172959024e1d0846707d9014e09b83b3101e15742c18e1301a2084c003855509b6204c445881b0ef22064a488e49074230f43a6873b0a8e154c2ab8bf113ea055425b8e3900a61ddc1e2808b031a15e42e780951c5653342058d790bf6023c0498e6d0cb632e40f38bf7082a193473084f310f902560c680d10426001ca488e49074230f42a384fb09e2024404a8e6119721f0c20f88bb233639b2029c007292239242ab855517e212dc23380d102aa27d410983a1187a151c02983c10f9213f43e181e710f221842f984f10bde39842b38e6d0eb21c5c5fc45f38da630f42a38e2b0a0253342af8d790be621f227ec4f509fa3982505d4c11c5519b602b85d30789160e003855501a21afc6f081fd0e92155c92a83db1aba0c8c63b8e3904d205bc0278dc719ee114c8bd94d7176d157600385510aaa034435f8de1292239241d081fd0e92154c2ab8c15181e2fd450b846908ce0fb4709925506460cb45dd43ed8aa6155c1df83bd0eee1f2404583ef0bda102c71541378766203c1d58007292239241d0874d040215442aa85530aae395c09b8c15181e2fd450b8467095e384c92a94af0b8a1f241f68e2b299a35e4165828b174904de72b880f1082001ca488e4901a230f439d85550a8e1d242a9855709c22fc45058c0d0d92157460985171cc213f42c18e2b0cda33dc09b8b071b9219d4236466d8d9e1d64270821310820e84086816908da033433687c310f222ec21894248abb0c9c06884e10aaa154c6068a0b0aae2fc41098841000e524472483a1187a151c583846d019a19d46e4813719ee05a40988b330e360dac7308bdb09ea157467c838e826f001c2aa917b022e04da583c007292239242aa8109021a044467b8dc922f604de0a4830f068201046ae8b7b294231da003c0071bf62c1c20d8e61026e39c43a687430e7615442ab8e39083a39b438f865b0de230745fc8451183d2c1e0038dfb0e761d2458394d187ba1b0a583ccb9000e37ec09b8e710e86080439d81f118ee2c1c7158e3901fe103420780ef1cc239b438f86f1153d2c1e58380071bf638e421794d11c2553962aa855308f6491400b8593241953461eb94be960f001c6fd813718ee32e410081f10aae38e407f80ef151504de1d18e7101a215542a98b0719ee04dc24a84a1094e04ac7248e571cc21204a688dc908360f5c1ee8e6d0462103465c8e391c2631dc715839d00a20244217877f8efe53764158d6a960f39c410081f1291e392424684871cc2395c20d83d707ba32e471c80ff1c2631dc0778a8d085e10347154a8d8aaa)))) (q (q (ReplayFast.packedGroup 6 0x1d24364809309b61cec3a486c30cfa17342e591dd1a760334086809302e200b42be857f0b8a15542ab83ed24aa483462f822f0096005c3c48ca10eee0b7c04783551a890fb63a682011aa20c3c16e82db002e0d548d2825e845f17342e591dd1a7604340498171005a08bc2be857f0b8a15542ab9255241a317c02580170f121e443bb82df10320d544588d4507da026c2088468819b172c2e6805319a6473465040938b96173406680931aba014c6698ca1031a01141758c43078135762e585cd019a372404943c18aaa155c6ae40cd8b9617341e086bf01993616139818c819b172c2e681fd0aaa1d242ab8d231baa024c0668cd3031a0b8c6f09255064630ce8bd8d4a819b172c2e68d2302de172c2e68dd5012609d41e08d8507da00c461985770afa15fc2a885530aae524469d8493021a0ecc57b8ae715ea203c40c8811019a1e9c3c8877d028201dc2f581870a3201343ae91b09b0b172c2e683d71b0a348c6f082ef031937862e585cd00a6334c650818d05c647346dd4dd585e206326c2cd850b9617346e486bf01253746174818c9b930bd40c64d858b96173461bc05319a6322c6504c338aaa155c61b9255186535e613c805d1abd35de4098d699116185a117c5cb0b9a35a40499491045e34ec24283ec9ad3172c2e68487094235a469d422f8b961734a488d3b0912120c029822f083632826b4d48f19a535766dd92551a9534ee2aa85571aae49547044c5fa41a012c03b4c498aaa155c62f92551891348e2aa85571baa49546a64ca18aaa155c6504cf784f2491a679c26704e6312263bccd3239a31da675c5fd19c30d5414b4cd7814237420c6c5550aae0632665c0a1053132e62de948698ef014c64a4c5784e63142621c117239130f666980531916325261dcbf30a42301261cc30f05b52f162a985570146102a583c36b01892ba667e83de951f22042f04a8d85ba0d8a508c33714174db40bd49f59c5e13c472648a38916348a029c0531a1d211e28f87c78a4a30523c9c2a31a111e369be92328da71bc43494671803a052a326c01d001a0522029c053299a0a7c6b445f38c460dda029c05319a6343c2b082a51b55173e08b81428b070f74623457b87ba10922b0c5510aa652122aec42f0cd913f69be83b2812f025c40844fb808249340a444f3839615442a98ab0897317f414d418d8b9a172c068cd0324aa348202ac2190ec20e3c8f2907880a7001c2aa855701a2014c6798ce919fe16ac02a8ce1006e128c1d988110efa52fc0c684b919ca49541ed8ccb188609b491944b999fe33cc25c809119fe33cc67084a30b5600dc1d9880f10360fcc2178cea897315542a984f119da0ea424081118222335a0c6c5550aae17342e58ccb24aa3392088c2eb198d0156003873b0e921b0c02a8ced09e233ac056820103e2154c2ab83d707ba339462180ff29a901561d18091073e15542a9848119ae491423d82310b26042400b83dd241a310c6728ceb005610bc028877b103a35c2029c0d1015a08042a881f10aa6155c0298111291e0154a5f83d707ba03fc0c68e331c1231ac21780ef15162a4428a8a8e831b0344029811100aa52fc0c6848d1c7a02b410081f107ae0f7470c80ff18fe10de21780ef1519063606880530222015427894bf09b602b400382010e7615442aa81f10a8e1d242a98557182a30345f98a110d8a0c9c57a83dd07ae084c0aa80ff02f62a643d68453019621c471e8e07187631a43df856b077e00ac0388d850dde211a039c42f17e501560398e31291e387c2468c39015a080439d85510aaa07c42a387490aa6155c3618e1b07ae0f747028c6501fe03bc5458a5115362a6454b843702aa1b4c27a84b700a901cea47818d291e387c7188669000e16ac24683a108d213ec3e388230f1e386c61c80ad040215442aa81f10a8e154c1ee83d718ca03fc702802b01de2a5c0288d71097212dc21b807315362a6427a84f300a913ee1158d2688d315542ab85cd0b96354c92a8e0488cf20cc21e4435885e34a21f6c5550aae17342e58d4f24aa37a21e3c4f909ee49c21e0c5550aae356492a8e0c812715542ab8d6524aa3862029c0d11cce001ca478e451c4e02b410081f10aae0f046fb8e370126394c1ee83d701fe014a049c48701250f0605683ab084508be2aa85570b9a172c6ad92551c2103460688110826f17f43134111815a108a068d491015a001c2a885550aae109c09b818d01a2394c7228e370126044411783d91c2212bc2178bfc845f38dc05682010aa215540f8855301fe31cc0778aa508c62a82088ce371ca602b4100855503e2138c26e81111c220f6407f8c7301de294a088c5550aae10bc57440939c6e02441cf85550aae044411780931c2108be71b80ad040215540f885530aae49541ec8d5b01fe31cc116804f04da528c01580ef00ea2a643c484690eed044671b80ad040215442aa81f1181e12bc70883d901fe044463940d1a92202b400382010aa207c42ab822f1c8238cc2ad80d117ea10bc70483d901fe044463540d19c66024405682010aaa07c42ab83c1085e382492a83d91aae03fc635804f04da00ac077807501a21e3428e8793016d0f062a885530aae300428d8719181108be05685510aa6155c278822f090638d41e080ef18de0f64706842f1802148422b8c050c46300a1e0ce350122) (ReplayFast.packedGroup 6 0x15540f881f916262ccc0e7812700a6303c2ad8ca69627120c25785510aaa300c28c8c0e88d3144c2bf94910aa207c40fc8cab00a606a409383ed039e11a4719457f890252441e0841b162610443a6873b0aaa155c20e865b0afe38dc7228e271cca192c21784af17fd15fe3a6873b0cb615442ab8c3313ea310470f857f1c6531062aa84af090613c4608864b1c3530ce601874d0e76196c2a885531c9a38cc325855b1851300e2aa8553095e120c6064b138902106c208949100e60f042a985571c46394c72084f1083a527c72d8e350c9610bc6014ab1838e4e3a3d3c0410291120603983c107760f7a21bc67d1a690266a488dee80e702646c4843707821d3439d85510aae1e9c0288c3d07da00b4039860b0b52196c6cc8c670c96221c5fb8c1b0f1e114c03a4073987a1e9c1ee8437292201cc69482ef0d7e375a039c3ed024e0f0410081f103f201cc07f8ab1085e364420681cf081e32fc2408e649563024c2a885571ae22fd4545877901de115c4408c890b5e1792039c5530aae106c208841d1cca38bc4fa80728f4f0f74a4883c10aa6155c63587a700a6310420e841b0822527c63d8c7318ca31a4325842f09e2300a3d3d49107ba31ac1e083ed18d22ac463d949f0c961e9a558c41d0832103c6208c7329a631923d3cc69040215440f8855717ee306c217845318ca2a7420880fe8ea32dcc5bf84511701160ea3b8b36886f026421b827104ea160c68e4099987a0264619418d86aa532204cc43704e2063404c85ad1912014c01983ed021a0ecc40c87a70ea20ce40a047518aa2154c0d28ab1191206a469c44378d7e360a21acb1308a22c5a04cc099031b52446ce4099987a1d446d5803b078216b41f683b3101e210440d810d0132063420f8d38831b105c69384f108de160421a83f08133105c619803b0b5a0fb41d9880f108210dc1388c57083e36446d18d83013206346bf4c33807616b41f683b310221df404985e68ea31afc3a88d8304e2343a587cbf71836114c54e475187821d442d68b0f075a20443be8c671a512c3e2d68093007a4dfc1d9475187da122c66980450ea213cc6ee82e3188637123a8c4f31a7110de21b8d590ea2014c6698c8d1a0601145878d6505d6310c6a54b0f83fa1d2435f8d4d06460b8c6194751886e35643a88d651a060bbc35f8d4c8ea30bd468144818352526a21bc43707820eec26d83de886f10dc64684810836356a240c437191a12046a983c10aa2155c20e8d61293e35542bfc55b0c9610bc60344378902354c1e0805307da15fc21b8d5a8aff15fc20c8d608aff014c1f683c10aaa182c58794911aae527c2578d550c963042240c3c109b60eec240840d07bd12061e083bb09b615fc646848100a515fe20883de89030f0426d83bb07da0f7c0938d5b0aa207c40fc8411191a073c0d48d5508d3156c59b44378aa2155c6aa842f0ab62fd20c6c05d04f20c3c6af859305b60c3c3a88201031908be3a8820105ea0bbc17484371aca37946e7805d04f20c3c6af8593045d10de177843707ba1afc6e9443785d20bbc24084691a9e374c6dc82790cfa10da234c73b0e921b241f683c10e9a1cec2a885550aae52442bf841b083211a432d84af18222fc46078451189235522bfc5c129220f0417483ed0e9a1cec2a8857f0cfa1a6462f84af1c8a38cc38c855b0cb639343258c1a98bf15442aa8c0f1892356c2ad8d549893155413c823916f510de3a6820100ba10da2bfc1270aa215540f881f91b8a3704257857f1b7a10440e78c9903522cfc2ad8dbe8aff15542a9855709e22fec2178dbe89030ba4177874d0402376c6ac8dc304f2017433e8437861e095c16d835523490fb61f6843709025244177857f1bde374c24486bf1be515fea48849f0926348c7204481886e0fb424082f51c01120621b83ed024e15542a984a924b60ea42408c5e886f0fb421b8d1d0952350a21bc4370afb5244697443787da124c68e43ed87da0f742bf8419083610dc2be84a1091211a4a488cc1054a39ca2beccaf054a396a234ccab054a393221bd24b1a6634bc25094911a850fb609383c1040207c42ab83ed0836103473a843729221064a4f80ff189215f46448d271a7e11a46944c49988e0bd463f4437886e311c6208419054a31ea21bc1271cea103410081f10afa32246938d2f01fe10dc694457d8b5e09cc09c923c87db15fc6248cb307da123c6978c6b1c6616bc139802f00a215f403b816f1a471afc6ec457d8f121e443bc88891ae2319c2178e4d081e387a1f6c57f196634e46398e370b5e09cc2be87911112319c1f6457d8d7e15f2659ccb31cce12547224cb3894e123c7274c49874615542a98481292231242538ca19a86317e1748dce989334e473382eb1b8915fe2bf9491186e399c2508e52986f129c24d8e5c8aff15fc549c49b091e39022bfce450912394a2becddd18e600b4a3f446981de10bc3258a9287db08040f88c731c8a399420e840f1966389c71b80ff086d03462aa855701a10f062aa85571b1a49546a3422f85b606361aa82c6819b071c9c540938b8a17342e580931892537c61b85cd0b96024c62485c51aa2063417482ef078235e469140939b0a172c2e680cd078237442e285cd0b96024c6a8920d002e014c66991cb1941024e04984db00d615542ab925507cd033604984db0e76)) (q (ReplayFast.packedGroup 6 0x84c1969224941704c450554fb87520e9426854f9883e04029c1c23707521a1c2d24899867a4e0c1248898a0370bb480d528389c6084c099928324c153de11a823320f953d68c984d6a9e713b408354f1832e11faa77c0e7040553b629b850e88d311a42b254a389ae528c26854eb814a0a62a74c51103e61362a73c6cf030e22e637b88b9035d3f7e3488fde90ff21fc9dd54df8da20d3aa6dc1311629535e3ac9280a50b4bf494254d582660602a69c1970a72143a29dc53b25d552b63d087fca8f3007400b80e6a6e34a0c2b252698c42197a829c165064940f69b89478a03f056c25e5019826204e459c4ef78e721d1ca564ee79dc23bdc1758ee6a02f49a42b44b5982a605545ac4ea5867e1b12681cd03202e407c8294d399a7240f480c8f5488d347e423441b383663a9295ac155256953160c292b4a987017c224501f85da0bd480f54c18e721d1c1a186c4a97b086c96d54b58eb214842b354af8a6215b28e3d1c702fd52b627686c2a9574a3c1bb54a382be11faa50c01d032634ea3c5c15325011dee03a878b0ef5527e2878509033648faa4ec153256b04c495a549ba56232caa42c75d0ad5405e6818f5c9a47348c80b52b5840e4ad40bd547f89d64952a3bd24b040551ae2708c10a8b301448cd9480a8730844098936d02f950be08f8202a82722043e58eb0a81705941915403834a0dda758c5d31d614ffe0f584d6a51b047c94653f58416229a9ecc85d10053b1e0c3939327753a0e098817683673a0c74882e91d8d06060d981d1036905f60c081d302f94ed60ec81aea75f495490182c2a75714442a2539d839a0dda5a9c32d16a529be53b8a6f271f114453a537f89d60f529bdc06504b940d65638b6f06622d7280bd0351ea60bb480b517b813e45ea9b0c1cd08414d6e620836523594d668f18324a69b2b1c5c084e3171d4d1629b871ea65f149402a531783420d8a98ac06904b54c36903807aa4b7019492d52e5809e44b2752ce831d492f5e5eb845317d92f060aa81531781492e0fa924b05854ab60d0819706e94a361ab82dea5171e2403a527d80ba016c19244b1801612c280cc2ed20313f961768fe4a2f706ec0624823808a45ea3e7c7cf1046474292dc31504b946c610c91b09d3700b474d524b86b6029c994523d86b60a6a912c131241b4a0c2b551c982f607640d551b583f603f28d8c761269a45c28cdd23900e9465611091e8a31f1734733517b838e050c899c01d018944be0608376a25b00c403a9207114941f606c82c29fbb0af43214fc9843604127ccc11b05b93e4ea2c83b09d7b17342f24e71857a0a5a736c41107c5399e2d693d89ccb5244a1747f38a9a1fca730c2132519094611b82509cb7082494542d58b3e0b526b8c6ab1ae12c4e28a8b128da716c43694c618b52318272bc0370761394e28b93fe9c9b114c9da4d118c5a3442724d409223d39163ab94029c7311549ad4e378eb24eaa715c75f2619389e10a93149c47149c9ce48c5a88a231248fc20d123d319610b8c6497ff14645ff4e138b5a49f2365c3830d95319e2d48c669c230dfca354e0d8a32502a703c215268d381610b93169bf714749564df78ee647a2127c161049d35261368d489bd31aaca1c4de18a724fd26eec20b2691376e10693449baf14dc9724dd58a724cba1cdc39b244922c61cd88b091070e044414dd181b649726e4c553231d37160f481f5020536fe2e585cd20f936e611b82351b3b0dbc6c8c3771b1b06541b14d858b5a22926c1c49f076535fe99482949af3072c0a54d718b42167c8c9802707a2135a6b2c51526f535861ff80df0891357e35993ae9abb028404e91a4906315a4418843e9ab710740804d59832e14326abc7470e821a249314d538dbe354a6aac1f303d6073a6a9c19708e214e42864d518bfe102a6a7c53908fd35363a787470aaa058c26b806380c6080a127c24f0645352e13a94129a8f032c229843a9a8b43f475e80ef1e5134ee0a481ce848717341214d399a720ba417a912e9a733f241758f949a47348c17582e91f71348e7c982f52259340e681913305ea3e62681c2eb05d23f72660c68105bd32fe2ab80db040532ce108817a923f14642b3491d923a247c2d24caf841608541088a48908b21944224c9989c6148c7e84c8d991a04f40988adc991b2abc09c8b2485f30b3c17c4c7b8c721692639c53107f64e5c2b981e903da143c3a087d098cb032422b91952425317e106876126c122fe3b088be98af184c3ab86549893032c22a862b087d310e11287750ae13106050829a98671ce43a0871e98071d8c36140998912128424f80991c012ffe0c384689627137445e93630ac915fe10681ae8903085c229942488d308340d843ed9c6253346bd422f85ea0bb46894073878207c40fc8073090252442bf822f195e3904029812707da11a40e780531ca606a43a6873b0aa2155ca698b371656388c2078e350cb6114459c44698e9a1cec2ab840d0832388c72d865b162638d2117c57f090252441e0874d0e76155c234822f19563914029840d08320fb470f8e4d0cb638cc589c42f0c962fda117c22f024e30f2117c3c1090212bc2a885550aae334c1f6822f08322fc4607949f182211446cc422f99a60fb4240846907562c4c1178d3896271554639817115e511a61e0857f08d2120c25785130aa2) (q (ReplayFast.packedGroup 6 0xe9c1d1859b0b1a189c21055978cf611e2979c53f28513c5e78b95992b2d03de97980f6a14b429486c911d09523e1aae4c4a521a9571e36881d4ab8b161c2c88626ab871154a1e503ba19240ec7fe55c1a216436c2498f88ab7f436488484931f0d56f610480b31d8d56ee2fc8626a7c30a2411c8feea6b305946af91b923064d620eac2890ebe18b4add82b503aa076c9f055bb8fbe47ec3fb880106a6074496855b9a6a24d4c41987e480e701cc00353098eda46aa1c6c75f26120e32adbc76b0cc53fc61d28ff0ab6b0cec1978ad2a8430af4ad04bef8eba1d645f74b278a4614545934b438a4614545a152c79e5a0a7c84c4d83805a360a828c219258d3f763008fdc990b16ec82841c983923212990c62f264139c63008e70a8171db4a10453b8db614ea98ac6b32815460e2ee93149bd3057c6f44de18dc637821e3c54b078d46068358263201940ee133905a9fe317542d24f41a30248748c1829f1e5d3c66133906c9d573c647558f41053e40ea78bd597093a127c7c64f019e020a941518ff09e033c5c1508f00ab673e2c85b82ed224528e65188a3908c6288aa98d531237156c61e48d5eab5f230c7b4849f090a3f3aa35d46b183556b6804911304ce419aad5cbdf164a14645ee55a989c6249aad3d009222e0bd47c255a582fe568e958838aab43017476955938a5221964328812a4b348647695215ab26485492c556f9e5a099c78850a5a14a3e342518f7aa14b129c25290dea10b4014880826720c53aae78c90a49d433aac750827304ca4212a37c5d704b1227644e957697d313845f4546ba8d62be4580c4dd160151ae271946aa6e3054c0aa8bbea5571d7495586549fd33fa4abb4ff789be2e127eec5d71fb93c667fb82a11e313fde78282a31fed48768c082a12305459e88f90759d8609cc807502584264dc244ec89d2add3fae9688fe9913a55d27f3c09b28dd3f36244849b22cd3b362508499090e3f32755ceab1d3e099c76e4ead9df63d34754c1a920151e0e02b87829d4341341368fe892db240c4b684e112e53a4e20d871e84d309a47548ea11d2609ac74c4ea99d5209c41318eac9d533aa476642699fce09d4134826f1fd53f9e83a8fe704da409283ac27304ca41d2828c5b30b5a414276dc5af0b6a16ec8ab4ed38bae096a768d12309523e2a754c2671d5116e690e85b90b76437a748c4cf0a213a1e7688e871d1612447484ed19da212a42498eda9da33b4c24a8ed0ab3f192c761559d85423dbaacdd09505424452accd11709523e12acbd0df21ae12847bd5591a5263b04ac88e94a527565c9498fe2ab2f09cc132906aab2b3b041388e94ab27496424a84a921a9564613982671d4d563e41383f4aad73b0c74a82a11d5d41ce88182a121213a8e89d907304da3b2274bc20b2ad539ee73d8e971d45563615e953cab1711048f6530d914a00c4986555d846e55723e6c10d0f99562601c8e86ab0f40141528f24ab0b440c84882a12009560e80690990542447aac0d08b05423ffa55ad00105424232557cab5155d11a61068468965347ec9a84aaf955e2ca2abfc28926a155f610c957b8422248a7d5cfcd09223eaa2bfc1870a3215faabccf2920120a7c84a55778ebe0e3aabac75f0ca9485690a8f82aae71d749594c9982663262ab8c2190ec215ac8f293d2aadf1d7c328556d87f61122ab5c75f0ca222749685569874a0e8c1f04ab5955e08441058ab4aacf0464344446788ce2022122c05704894b5629392d4a0f741ec2d255658a6a4baaab1c7e30fe106d609881b4aac30a1418a827eaabf08642b5555daaaa009a93cc74f0e9a552c93c825ea7ff4ffc8d548318eb220c2aadc1e90ae5472610381312391556610f91aaaaaf47a40f58322a9d31d043a394e888d306142344ef19eb200d477855558e9e1d3408d942ea59f088c96755538b2e167432155518baa0f52aa7c67d05b9553606d8448aa970194a9b4aaf843208341098aaeaa93180414e53b58eba4ed2aa3c2230ae146d60f591b4aa37093c16a54f5a9f653d2a88c1eb2a212ca65718207165106d6a8d935f036945d608b9174aa8b16cc89655438416546c9af81aaaa6f1d3c3a0874d0e7254da04fc09f013a080aaa0c047018951de3a7874d057a0afca3b51c38e9e1d34a9494eb238554fe08f835705b154f63008298aa770b3c9d15539814e080aa9bd24304bd54d609e8ab4a6df07a49b75533804a008c9879262aa6305949c18324aa5f07d41b15435846a08dc4f29317138515062a09434aa1f07aca874e378da238daa96c14f064954ae20a8100aa53180414b5527826204e458f552587ba10829e2c235046608dc9e255238c7618fc3a383a9270648bc1198324aa434ac49fc47b18f62507aa8fc241283d1ec63d893fc8aeb08942ba551d8176040aa8dc20b071d546610b84530ad5545e2908054aa2b164c2cc8642a4c31d8419b926082c30c8418f816104b5544e3ac950aaa2307ec082550f83f6040a45cc527117154368f68420a43f061490f542189da5082a85c21309c604e4290810eaa130f2426855078bee189aa82c0870505540e1198237063d54063008ccaa76b081c2b3887110de1eb43da93b502f5499e0438284a4c3084c09892830a4649840ec926698f718f463d4a0b866e282aa7fc225283553f6043920a94170844505522582a6) (ReplayFast.packedGroup 6 0x1bac29448278b56128c25484911c4a33c47218bfb28c6383ca29859907b6215c6388d75114a209c1fc4bfb8a9e152cb1a4003987e214c6d785ab0a9e152c627842318b22fec6418c6328c6207c3bc882b101e0ec4001803707e6328a641cdaf0b56124464984db0a9e15241dd84c31906191422c883910220ec445280372c95320e6d785ab0922324c25485a7193e593c6418e3f0232166423d85370c4d327e6d784a90b4e59346738627023214dc23d4c939952593c70e4c5990a6313c61f8c9317f732746f5962b1052207441c8bfb18b20f6c6964c93989e30fc6d785ab075a203c3bc946318c6324c1d688111072203c40d83db2ca1318e64f964f1c05313e61f88531b5e16ac6318cad075a203c3bc94631b1636bc64985ab2c6203bc1ed8c4e995b214c6c34c638826361c2d584a3196200dc1d8880f10221de441c94632cb60f6c7074c3f9b3e214c6d785ab294a361a429c8531b5210742078c3f195a3884b158829103a20e45fd8c6d07b258da61fd659106e1de440d8c632c5630fa631c3dd0a9a332c631565987ba5964414881d187e2fec1eb946318b930fe1ee854d187e515c1eb8c9eacb30f74b2c565b99622fec6385659992659465fd962b18c5332ea2b83d71c052fee2a785492ca1215e2a7854b0a9a15246208ccb25ae112c5fd84e71801214e6d4841d0832103c6d7854f0a92214c24c8cb11c4a58ac414881d1072518c22d8e0f01de0f6463848538a9e1524b13885310ae1de440d883b28c6116c649962b01de380c1ec8c62acaf1db42b64e5199e212847284cef8932129c67756558bf61692b29c83b103d5946077845a997b0fac65e564f806e58ac41383b0ac9b127425484912c8d592e64f8c3f07b632b2b24cca31c4a38740e48ce6ac8f16642fd8e1d1c063884a298ce687f3153c2a5809b0bea0fe2b22c54f0a9615342a48c2107923002b21c2730c96153c2a48459107e221c2f5562d8a9e1524b1684592c8320e4414563f8a9e15342a48bfd2c7b18d4b1dc76b0cb558e63b586a70d8558dea318e0aac4f15342a484e4ac1b172ca318a8f8ef22a3a2d3c3b70b4d366e20a8dea9b1f0a9468d45a78b4e361a696d4631bcd170e2a785490c96211422c8ded106e20f43bc886728c658bc6f384a70932337ca298df08b4f36bc6d285c30b4d34362a7854d08420fec5f847818a9e1524b1345a78b4e153c2a58c87101e1de440d94630f020fac1f980030116026c6868d8b0b4e4a74a528d9b1b3e162c2c49453098611e496b829b05ea333a643ccbb075a128c69b47819b16169ca528d8f1b3e321cb1b960d0f0234b2b1bc03d253a366a643c4c30b16161c23c923f002e0fec1ea45c39b4a36bc2c585a70b86321c01b94a5253a0ec440787791036518cb158d2d1a3e34946988503199b130c23c4c879b5e169c64384910f0311ac3c088150759321e2e18c87083e3332b1ac81f0ef220ac40783f300060ec2666cdaf1b4a170c64385130b16169c2a7854d0a9258d4a3194a5199a12a48de8811107211643258e4b1cb2385426184792c6714c460754a58a9a152424e83ad294a1392666c58b0b4e153c2a48ccd075a204441c9632ac6b169c2a7854b0a92207c3bc883b1056203c22c83b10c96000c1f98cbc999b162c2a78549199a58ce22c864b1c9633ec72c94531c2933362c585a70a9e152c41b8839103620441d8800307e658cc66684151c3a514c70145c38b8658d420f8c92ac6b169c01e83b1101e206cb1584131b1d58ae2a7854b2c5558ce20a8ce69c7f32a46418c9f28a632b265bc54f0a96140c71488a5101e206cb1683f31cd6024420f8cb6999b12742518e511c7e3334710562f8a961524b17529d89220ecc94e846a997b398c65e84151c5911ae2a5854d0cd211aab18c54f0a92116c40983ac908b152c2a68669091a58c4422846aac63152c2a486f1091a14a2051c0a3004d58be3788528ac5b153c2a585ef07e1518e2a7854d28c558ae04883f2ac5306a429556278c961162b12c119004d41ee1d183b720f5588e3b8856cac4317bc1fb561f805601d2b0ec75d0ad151c6a9494710fa1586e34a869718f558661c286a90ea545de31b95b6a02b45dc12f4f91a02a0bd41758f90ac2f1a0461c56158d5e135a9e1c35d278540567a882ed2029037631b91af01ba0b12b09c68105b558467a682ed1ff5583e03881b28cff1a0c33f8752a04f1234813560d8946582e2489040ac131dcc94340dd81ba0a6a409c83b102519de33c86770ea5581e10480b30361581636e8362ac071dac8e756018ec61b22951c0d3254557fe3178241115557f635286a30b4957ee39686f4abe30cecaf852758ed649d435186950d8957e631584550ca94b2e10a92caabef1a9cafac3c9246e07ec22655f3842a01c4965d2cb01e957c603895efa7fa4ac48b855ed8ede4652af5c6db0dae1cfc2758c030d2e528c1e791f4abcb1d74af255e98ec61c7aaf3c3c927d9579610b84570ad5578e77082ed1df9578634a8c0280f71a9c26b407980f6000403c5439866e50e2aefc76d2bbb13b42b65181a22e447424b90dea07740ec135d18104e209ac7f155db8bf6102aaecc5d90ea5575e6e486db291a1c7a8b4c48b094645a2aead43b004e49bc02e82c8aba7102c21355d184660b2aae7c2151fd557361d383a30851572e10a9186ab33))))) (q (q (q (ReplayFast.packedGroup 6 0x308e1fd83c917f52f9641c854d0a92170c6074afd8cf219ec6ac4855a72648a2421c1ff0899170e41c83d30a9a152457f83d31072152c2a4854d1842000c2e18b3f027221546138dc9291a30bc4214a2b8dce375242ac6eb0a9a20e42a483d3000604e42e18b3f0a96308442a86990cf2375242ac0030a9a15242e085bd2c7e30944298dfd19f652340e58e4b0916398a429c64b1b49170e2a685490b862f9c1c08133034a1a2c39781dd03ae1c9c0a3884309ca309a421c54d0a9228ac516854b1842151c36d961b2c321d4c5df86b7065a33622e1c133034a15342a48a2b145a152c610872f0a8e07740eb87270b86309c36d961b028e0cdc6178cd90d6e1d4a41cc3d30a961534276856d18e62bf429e8c22836b0cdc0da45c38d1613921e9c3d303f6169e35384eb246d133639f84cd10a51396293938d25a90f4e275800307a64de4272867b07922cf2272c7470792528a235c3a7107110261d385bd2ca90f4e8c4874107a607cc1fd8e9108910f4e3a3923682c71ce439b95f4823b164c2cb83d31785000e001876d0b86000ca57811c8007170c0018daf08d6058c204854d0a9213942d384090b8615342a488428b4f102408e85c30b4e15342a483a910aa10242a6854909c911ae204811d0b86169c2a6854917ca11ac27283a30a9a152442acc0f08e228645e1446b8b86000c5f2846b1b5d210e59e8c0e89cb0f24607446b8a9a152472a8e4708d6210c42a84e497cb2f946d785a70b8604742048c590006317472a84a119e931761fd83a30a9a1524024811918ba2fec1e483cd1456009c371939e98bb0464024853902952f966d7800317ca170c0018e5498b3102408e83cb0c7a0fec22344098a9e152400185c3023a31642048bf51b5e395471484991cbe106429b8e6b1812184cb164be5890e391a204c54f0a9210245fa419b8336009a204cc5917ca153c2a48a03140215345fe811d0b86000c2d38daf1caa0f9c24383d1079e391c23984710a0616942048027009233bc7284c598b862f941f44c4f8d4e13525f2cdaf0006170c08e8be50a9e15245fa816382c639525f2c54f0a92010c72a8bf5093212842438e5f19ea391c29c9196978731ec223844d080e07ecb0a85a490a707d42218510823b170c2a7854b0a9a152408e885318423004b228b3d89a613440fd87470899214e2e1854b0a9a214c5e18b3d18452f0e35385c3023a13540f5930890a7170c5d5411d8b86152c2a6811d10a62f0c5d58c229787170c08e8853167b1db457ec1070a9a152c5f29559167a2bf43da88031bb92bf62a5854d15fa07740eb92d51819214e2e1811d1b5e153c2a5885307922fcc5e1869118092f0e2e1811d17571d9c29e856c90a74c240f5807a82c712746fc411d8a92152c60a85c30b4e36bc2a4854b0a9e3004b2293ed175615346108d5f178628d41d48d6110a607ec08e919302c6113423f83b92a6e0f848b98041171209047b24853ac2a48dc3a386ab088e20e61fe85a48b87152c2a6854909da170c2758c208ce3111c224874703f613622e1c671000636bc42988390b86111c224874103ea144241cc67110a620e45fd8537189d20e641c80031b5e0f5c1ed8df918ea16dc2518cb71cbd313e41c84ed1b5e15342a484eb0d22309a61fc6db0a212fee22384490e824e1242cc0c10845215e0d0931c90a713b4422c54d0a92153c2758bfc907b14dc284483989da19c42d388390a9e152c2a48bf51432305450e83c9098653a42388c7a907313b42a68549181d130e22387d109860f4c0fa86e30a2120dea7484468dc71b7c37185a48ce3153c2a685490ce20fec27584ed17f9209e3b291b28f03036c226467189d6152c2a4854d09da30822e1c3d707b631d46fc8e47006216dc94e45298022008c0a243f9801a19c2001c5290b8636bc00183f90f0232746cd864b2c591e062948daf00060fe46c745298f020f5c29445c38f0214a41eb8daf00060fe46fa8daf00060fe44228ded0b861a1c6db82eb1a351e066d7800307f2192c2a78549104e1e046f348278006192c2948daf0b56153c2a483dd08b220dc3bc946318ba590c68f45299b5e000c1fc864b0a9e1524294962d1072209c41e8781a8c61e0440f483d9bce103470148398c96153c2a48459106e20f43bc886728c658bc24c8e0a904f16acb068e0e8f0320ec22c45299b5e000c1fc864b0b56153c2a4852908b220f442c962709321e041ec882718e2590c69b48279b5e000c32585290a9e152422c83f92c5a20f442c87810836103469282a519451e06b1384a1093237d4a718cde8a5336bc00183f91be216ac1ec8c6d2c8634c21fcc64b0b561e04b1694a5106e20e43bc881128c646f41d69211114a128c24880372c96592420a8c86800736bc2d58853000637f4a528e5907f2128c25484911cc633ec725852909863854a31877917f6203c71683b1006e32f2294c11908f6140c0e4842487f316ac6fe94a51cb215342a483ad101e1de4420946308d6385472584c307f258cc68643f98a961534606400390a6000c61f8d87082e107c26d8daf0b56169c2a7854b0a92209c1d6880f102a20443bc884110ce20e4a31846b08b219141fc8e250a521bac313964705ea34921fcc54f0a9236bc2d58827075a204441c84590c8a2054433880f1036169c2a583f107f217b442b86271aea) (ReplayFast.packedGroup 6 0xd9c1938ad7030a0b3c1a687f90fde0ae4184823f24d62b2c12082b085731f6457d8769051e2be48ca8327159e0d9c56b82cf051a2acc0c2834d0ff21fbc9d18af30aaa1fec3f183810d36507455f82b9159618dc8e787070ea50a3e3ec8afb0ed22b3c1c0941d157e0cac11c8895051e1a6c3508af30aaa245c48d84eb2bd61d4c36195e12c361a2c34b8ae705ee48bc3f48b291595225616782b2851f1f6457d828d15660a3c0c282b386ce2b5a147c7d915f6507455f8acf04420cac1c082b3159603641b38ad7069a1fe43f7830b06120a3c11f924a856718b41208a9105651dd61468ab30a4a2f0c3ba8af68fb32b3c44a8af9283a2afc309828d15661d5c195823905521f643ea87db0fde47ec3fa88b526862b5c3b78bc30df21cac8f08acb051a2acc3ab86130ede2f0c9dd8af50aa608848f48147157e08e43758381167e4ab460283552c212f0e2898525256e2bda59fc28d1566404472286bf0a2614946218af6912b507444a49198b5a371a44acabf04722afc3b98acf2c122b2c1208fe30e6351bc33142b984820c1c18481df0e620ae2158d41d157d0a3e0a7815b294e080a146c36b15f60874a0d8abf0ede47a419391eb159e0d9456b82cf05622b2c368823907022f0c143828d051e4a945738be506a24ecc0ed81d903a2060c0c48af50aa63014528889515f218dc16296171ff522562a782cf12321d5c309862b167e57e493288951136224405887eb0fde20cca1f82f7060e312434e869f0d1e170a602c0d920fa4694101863f26f52f961b58afb043a506c55f876f23d20c9c8f58acf06ca2b5c16782b115962f0c14392a515ce08e43fd87db112e2f9457c87570c2657e41568a51015a48625f2c76f06ca2b5c10e91eb159e0b3c8f4832706d62beca0d8abf056258245654bc386d62bec10e941b157e1dbc8f4832723d62b3c1b28ad7059e0ac456586d104720d3c3fd87db0552182c309960315f10ac6368824105120ac41a787310ff61f8c1594b9f8b0e164c34c4b3f88ae4a3c57b42b18da20a2415881db03be0d4ca0b830c95ff0a54052953885630a2436882b10fc21f7c3f787f7277e0c32548d563061122f619f86a90d911e7619c8071041e04c43ce8e5a915f1d74af28457293121963ae95e508ae4d5a42ec209264d1416282847890ab08449b648538e8e5684191484da70202da422c4232bb610aa41ccf9122560ba47d845b78b6616b42db916e899b10bc2664837846a57423fed1b923151e0e6af918326291cbe1c2815d285e1c9e35483208e473c0484f902f053e3ce2386d1a70f4d19c6108821514ad170e116878289cb00f473344cdab1e32ea1c6c75b0c2657ec1c644bd8eb240f21e9c66908dd0f0eaf291e52aed079628a8d6526c622f20eec1eb23d1075e35384d0833f1c8c3908463097a13fc42e884c823b0e1c31f875281c3498c3314003800613b4070400381c20474001868b0e5e153c2a581dd03ae1c9c0cf81e5078630145f9853f165a139457543c38a7a03820f2d65701c1067e070876d295d03862a685490a9e04745fe84eb0d4e038459780030d161cbc0ee81d70e4e2fd40cf95e118121394576419f8a9e152408e8bf50a9a2ff435381e5079e038459783d314062804001868b0e5e151c0ee81d70e4e16945768133028e30bc67a84e51812483c45785f7180e192c67d419b833e066a051c03f0145079608e80e103ca21142a4854f0a9a2ff45768b2f1402152c60086a700f6057c5fa813324f6338c1f38cf50086518ca7a881f0116100c41583f319cd07962a4811d0a9e15345fe84eb07bd038608e854f0a9615246008539000604742a7854b0a9230042a68bfd07a603845008a0307862bf46f085a50d5e0ee41e784eb29ea100c0f284268787378457e8047017a464c275907a81c30384001811d0a9e152c2a48c0107a610ac0f2cafd290d0386001811d0a9e152c2a481a507a61cbc0ee81d703ca02b40608a9101c2182c21083c30b6a0a842668bcb246a0d4c6ba8d6f0ffa071c3d08ccf01e2129445288650a5513362a4854f0a96300457e83690d310f0e2a481a50a9634dc68d81c7198a129401d852b10ca0ed2070c5490a9e047450080030a96300457e83d3140637842d283c30a9e152406180bd0a9630046f08197140628042a68bfd1a7a105c975850b25ae11cc5e5829b004e341c0708289173d0f0e001811d0a9e152c2a48c0115fa0f4c5018a011bc216941e184170a761a621e1c11d1bfa17142a685490a9e2ff465d83cf101e38543bc83c287a7000c2de8da910a6047400185bd0a9e152432f8c06823b170c08e8163099a0f4c08e873500061a2c39781dd03ae1c9c2a68549272e37543868b3f184e303c2728afe8b87047435d8002899b31cc1e9c11d07a6152c2a685490eda3082261c2230add04760018be5023a19ec26183c90ce1130e41c85c30a9615241fd8c14823b2f9441c85c30a923174266811d143220dc63d83fb098520de2a488390b86000c62c8c5d0b7a46cc60d83fb000616f42e085130d161cbc0ee81d70a9214e429b8425166e30740568854823b2f94001811d0b824d9a08ecbe518ba133441c85c30a8e152450c811c899b0ea41d383a5106d047663d811d17861b8c2d284070fa207fc266875298bb20e42e1854b0a92305262cc54b0b86152441c8c1517ca)) (q (ReplayFast.packedGroup 6 0x279c3668510905f58ec03744ab91c61dc425591cf0a7a27cc29889e70d9e4cf449e818713be144c01283a30026182c20f80b32c0e1ecc3dd885b116e13fc37d8145092a124477444aba67a119601083a300260e9c0628422877b04f434888b882574b54488406fa05e27bc22789db11c639ac81e89eb0eba085c035862b08aa23241cc83a3074e55a426d84eb0ad64acc72689e31222277c438886d10e6182c036806f109220bc3cf889718924d7432b83bd015a02442d485e7190610a444085130eee04ac23284aaa07b01ac27695689cd727bc735875d0eae27ac4f98f6589da2eaa735c44f13b627bc47183a3074a39ac4f98f6513d640b627683de9cd7238c4f7844f13b618ac22a80cb07460e9c81689eb207a14f407a87a1113639ac32a502d907a279c22a80cb2059427e35384e929f540be1d183a5205e0f8a829c83d13cd40f61078910a05f0984928502d842e03d43cf887324263e5e28a89de907b0e9c1d486db1079113e320844e9f232714367885713cd3d960658455042e03d43cf8873242612046ed85131e73279c76d893c889f0e941d380e5089d3b1e1448ec69e0318d42234edb832e4e9a763d35d264a4d4272dc3a5074e03240658e5a9d234cf4acc4e5f874a0ea40a981551cbd39ae30584209cc70e8c1d384229cbf26cc6958a0e9cb727e48d189929cb34f748ef4e55a98e478c08f814c9ca30cfc354832103d647aa725c5870b2641da723c68308f1390e27596389c7f462c9d24e399a9e073a388c6db08fd1c1638887050ea538b620987d09c5308848f54e2590261172710c67f08fd3876956835f244538561068519202d383e292820d25ed0a76302835d053920e67c888389c17088c9844e038e32300a5a9c33716a537fe1d283cf1bfe313a6fec6990d8537e62de86269beb17dc2fc87529be3027ca774ded879e1acca984da58d22138c6d24deb8b7a2f0a6f3cfd51eb20bac7cb4db788ae298a6d7c545108936a691785a50bfa46926d2c52109792ade80c813d156d02e60c8821b0406040c05c91909b3f300c1bb4d9b8a0615126c7c5f70bfa4b226c5c44b0ff9361e9e183950ea52fb69d087fc97d32b945f48bec9aeb2ddc2298b8e9adf1a840aa91c7263135966498123237134f6602840a9a6f40a481f84931eb134c62718c249a5b057c6274d258d921d8c34c4d1f8cf611fa68dc7470e721b22642cedb190a40bc2d4902c9a1b1a5434b85a4917b1dbc45e4ad595aa0cb41948ae4976b15142154ad595aa0cdc5da45d98bb21a9c1ea4d078b5a0eb267dc2212a3933d61ea8591081533c6354832499df1dac0704ce790ae1512665c5fd199511d61d283cf02be135423a85a499c716b42e68f9299bf1d943314cd98cf6102256ec27715b9333e39b87470cc5332e25c8297014a0b22662cd5d2ba92bbe2298aee997b478c8df4cb7a8160222658c6352aa132b688290fd093a434a654c0d90591328e270856a993f083428c8568993b17f46204c938d66414a643d0b905d23e32641c78d1b0920e641c903098eb448c79882a3213931c616793b3282e4e8a636c5cd28911ff63fe925498c748e42f34c5d8b821a6262cc67b0a0611fa07bc215016603da617c51f1d8d30860628eaa980f0a5406f9470980b16242cc869897cb1bac1b74bc38cf61a6259fc503288d2a46404883308aa18ac065932d0196115440488070f42225c07995f9015a182c21348b58aaa4d52459c0d9297922560a390a48ff311547f547f18c264aaa3f4c7650cb91f668d3814885c30d5c17043e181b61c941e491b507c21044aa647c3808258923bac37d02a61f0a280c49b09323e321a6c75b030e147c66a42f78196570a159c56926c61402146d2d3030a4f7a13bc2f704ee29441468ab3016653cc57b82b315f21dbc57d93cd245a2b9a17bc2f7157e08e41a690048e6308e474a42f785662be4adb827714a2246c48b82b315f20a3455980b329e62bdc31a94c115ce4f3457d86970d2a498a159c27714a20a3455982f7159653cc57b931f08ae0acc57d42f784ee29441468ab30ede0bdc57d931f15ee089427691aa85ef0bdc3b7828d15660e0448b891b0e62144c28c8af50aa61b6c3ba871f0d2e1a5491787530d4e57f43e9c401293d1dd61468ab30e62146457a86db0aa609dc52880b30ede0e0448b891b0c1618743128e392bfa2b9c32087528e6309dc528828d258a2aca159c85d05650d3613b8a51069a2be422b82f6869b1da41a692c315cd0d3613b8a5108a60bde9718af6851f0bb48084277a83a2afc147828704420e0413b8afb04720bdc06c907d23d60b1c5678367002e225416c8ffa85ef09dc57d828f06ce2b2c1448ad684ef507455f876f051e0a1c110823905ee2be48ca92c123d60c9c5658acf04820c2457392a30fc21f4c13b873125250c2611092fa85ef507455f8239051e0a1c11083810c2657b4193833f159e0c2445a87db055a02b417b8acb01b241f48ea805d058d0bde12082f686132b3c1938abf0c261d5c3ba828f050e08841c094370df24eec56b872b0d9a2bd42a981a106c60b348eb8c0510ae2b2c12083090fe21f8c95183fb15cd0bde30988b3115a22d43e991fb0fb609dc95182ad00d62b9c0569208851f08848f5828e8573331c1178d4285630f24aa6428f851a2acc56787d915f61da41478af9232a) (q (ReplayFast.packedGroup 6 0x22de45b88b8938b0da44e248b98ffe27bc09589f3109257344f3860b1f2e3ce245bc8e310b2085c3ff89ef0eba01bc4c4851326ae484a3ffc12b13e60e8c1d38623084a04ac4f9801300421ffc456c54301891ffe09589f30c463c02398c3a7075230fa27fc4db2b5d04ae27f87ff1d2227ac095893d0a26145c45c44ff89fe182c74889eb07460e9c42c873111c5216622b845313de11944ed47ff9d2227ac3ac806f13121ffc47180c9042e15a4439879f10b202b4079485989fe182c81747ff89fe182c1d183a70e63109409586f3818224f227fc9df1d2227ac095893d116e3b6c4f3851710b21cc43ac8549141e01bc4c4837f1f2221f443d88750ffe22b42b485630de6074424384fe9f233a444f5812b127a22dc76d89e70a2e21643ac8a0f0d363e442b1886f114240f245bce9113d61d64507851313be22dc81ec6910de522de4ef851310b21cc474889eb0eb21524507806f13120dfc45b88ad10ea21ec2b1869b1f23136c26e94fb13c5216642c89ef1d2227ac3ac812b127a283c1d183a5074e11944ed845311c60304211851313be1be445b887507be244426d8213296921662c6859b0c8a1bac1d183a7025624f474889eb10b2144c79c80c12165216674889eb025624f476d89e70a2e3ce4095893d07460e9c42c4f3980de262431688e3042e115c9554e91825624f4375853f1d213c061d183a708413b3e0aa891093570e941d48d2b1356054c4884a0f874e0ea43688f908e6301bc4c483a5074e18a4317844713b504ae09589eb041a1d641d383a913be1cc442b89c5030a1b441de473193be04ac4f589e70e6220bc4f147318a4a08343ac84dd1bf64d8c2b3412ba13e278c4ef873113ce04aca0588e28e631db4298955b274d04ae0c38209025637ea232c3a5074e3c02037c06f08ca1cc41bb931b0036036450782c90b2a38a412e4a0f8442283ca3b87470442009400d91eb02ce13aca7d4a0f81b20e1c00d82c3141e38a41634a0f84421ce48ca80d9141d1cc6232806f0e6220f41b380210b360a6c964874d01b24ca43b4919504420e1c01285950346080c92d8a0f84f20412398d05308ca24f450789eb0a320834398844f13b63a16305862313de18ac22892aa9cf7021c1f14a0fa65601ba398c06f2656277c81780ad13d6119449e8523041a113c4ed83a3074e108429b89e717fe1ed4437917713de1144b0e4465916601ba06ec3a3074e03042a1842880df01bc2328f390e6245dc5078e7b0a86163429f821d01ba167c2cd86271d9e1a647424ecfa83625ea742c51307460ea47428a2703964852742c613240a4f0450e4e7b8a7e03742cf854305fa009416e85130b3e163434c801304c200949288e7b0292583a507c2fd00361654742825d141e24ba742c34322ee2544010859b00260e5c4a6875d1d0a25541b3871d05363a660628f409d0b0e5c4a6890102a60cb4a858944941f4944ac847319e7201bc232858d0042166c3988a0f120207341b2829b1e8258243134e7b925624a49028924941f1cc4449c36b12011cc606e87311126494473d833f141d39ee009802506d6050c497807106723a1474c82f50e363b3a507c36b12691cc606e889324a21cc44e0897f047201c419c833f1d31224e44c8ee912691cc606e8513089e4944398807112ce24bc4ae833f043a37dc1b2897b12c211543ab862b1126283a398c58d0042166c398892f12ba087419f8df7039a0d94313897b0536184c73d4f3980de3ce481e47c182a60df43e093bca2df0554895c4e1250142ce3138424a07b58240d28021002603142c6859b0c4e40be1d183a708493ce60378465034a008400980c51e71407694f8bfe9e7300842cd8f389fbf1f049b24e6b874a0ea40a98155137634ac51648939126315a06ec0dd11ee5824735853f11a139ae010859b002606940628e6b11fe3ce61b3871d05363d02735c013034a23ec2cf80250b1a166c37586130c4e23ac0a58699027a3f7a06ec0dd0042166c00980c51cd60a6c7a0871d06e939ae06e83a9074e215c2ac83670a89283e30994368b47237469588ee81bb283c10e859b2836168c735836501b939ae2a1858d0042166c1b28627053607347a04a0f843a47aa430c5230a2a234476d88f288cb01bc2328ee91db608742cf801b0042166c2ca836b141e18dc3b9836523d20a6c37480dd24b6469412e81f504022182507c58d0b360dac3138a0f1db6167c1d183a70d3239ac0e38428941f3ce4193868b1dd23b6c01280210b360e8c00983a507520cfc1b281490b460a6ca0c82c503f61d1c26c90a5139628544d98c71141d3ce610e940e9dd30874a0d4e6b87460e9c1d490a521f2447488784f11429251e49a8d2b128d3936827901d05ce408a6e6d0b3223a0bac80548c99e623c6c1758efa90c30c5c8db4849874e0ea46e647bd8c5655ca255c4ab0a4e149450e44ab928a14844a6406f895618dc03740778eee1e2403b412b90c21ef4095482f89d61a9ca7d44ab80de238c22789db07460e9c25589eb08a620bc21082170c16188c4f98759119221bc4508849127a3b6c9f889e69093149442448c99bb6509479c48b99db6279a417c44f13b6238c03784ab13d6114c10b8513105e182c31189f30eb215a443788a1109224f429c93bb13cd212610b87590ad221bc3da83a70752581cade8e0f0306) (ReplayFast.packedGroup 6 0x277c01281491222246c72f95ef143924461d183a9242906ce17f83412ad21afc4889591061e009400981490365244601283a300260ea40a48e8712d5152e01089df02fe05ec09c896b00e223aa232c02113be13b45118a3f0272526c8b842ff874a0ea46958911146224a40aa846512f60bfc2a5802113be13b45118a3f0ec257c494188fb12a2086c96d81fb01b24524479491188ca0bfc2a5917709da452447981f322921dac01089df074e0ea4331903b0e8225ac4ba851100aa14544b8446585fe152c4888cd508ca24e427688f6927300844ef80550a2624ce43088ea88cb1aa422782150042277c03588ff01ee249473595a481ef119410a802113be1d8407b81e500aa14844fc491185fe1aa41d283a91a5600844ef8929146208440aa844f00d605fc3d688ff100a45c451f42ff82561dbc354859f004a1b1417f859f0b1a271434c454b93be008411e91270b3e009416f854b074a0ea469589df004244f41d388571471152e354945a88c7148c90f4021804233542a5402187460e9401083e2828b118c7c14021828a239c492806b028a23344888929042e277c232891503ca05144668465122a114c010859b00261d843ac806f025624ac14c836b125f188c6104911842e277c1d283a70eba579422b887303ca1e7c48a891101e9239e1d183a52059152e2a588d587460e9492883e28a97152c0a283351209152e19395ed0255113e1d183a507c505160a283272bda0cdc09542ff85be39420f2c0cb08a64a54a8c4145828a0cdc037414583ca152c1938021066e04ac3b791e9072e07b410e885f0042166c14d802500260e941d381450892113c17f899311d6272c468c0b305123c52227c933127223444a082892122114c4a642ff874a0e9c0998f7d1efe3b947c0842f0166239a0f2c3272ad20a1427684eb128a152c010859b0536277c1d4896111aa25bc4b5897505fe113c037896724da07944d7892f12e237244bf42ff92c2167c012914912b20a2482b82ff05be421a4a2c2610676494403791492b21152e19b854a926b1aa447fc76d09da1b22479c6a90645152e0958365126a25141d483a710ae0e94037812b064e27141b28935138234ac2a58013004200940a18207026257b406288f3030e251c42c89a511fe0dfc06480b313c71e143d981aa91e723cc0598ee4928f081c0c3851f277a1ecc72f894711d6278c3c24d798eb2159a4e0c32d136524d619389c502561dbc2cf858d0d3224d435486c4926b0cb42cf802505ba27142c68699002605144e089350d2204cc7cd82e31ec127161b3812a928f0de41bf89c48eeb15241d283a91cc21dd44a34d3788c6407a66ac3a3074a39ea4cbc62b0c5a265c227898298cb467c6a04c3f88ae1952519c75920f24a5c9dd4a2987460e947dc84911f45289e1d283a707523eec7e2842f1f6515fe098857e942b1da48ca4a0f919a22dc48a49f38c5a18ac484844f122927be8448ffd0542432a432c21710c927ae0aa8cb293cf42247fe829f1e3926be3ac95cb23ca54622a5c54d0a9628a24cbc3a5075226bc69589fa8b470e941d485a290b30e941d4815502a621624c1c3a50752260c69589968ff318ac3fc49e3818e396a4efc4db135524f69de935f27f12446063844891c7061c9de48ad8416061c0d745718d9e1d6c37b44fd81663352255d59b20110e660fc8752847b0e8c1d28399047608e411e82e905d612ac2b889110e363ea47da88ad1fa613f4a2a4571804a004c6bc8fd489570e6417484ab07460e9c1d48fa91f7a3f2c2b88fd08957004c012814887330ea481f86750462009400984ab0732412c1768d791eb10e6649e83a520660e9c81b83a3205216342cd839912221c6c7ac90470b5a172c709880f10221f243be85ef0bc2524c82444ab927a411447184aa85ff0c9c166823f05fe25744edc6a9063d271603789928ae313c424584ab874e0ea450a8849274e3b6c2848a2703d21cd42b884aa915b167c2c68699115926ae1d18989874a0f7a4aac1070a8924f601283a300260ea49248d370296072c8224911804a004c6bc48e3874e0ea481b84f1207d22e628b94e0848b174c12248ad87460ea47b491510fff3f54249916281ef085c3b087ff0ad621cc3cf80f690b327046958a3281ef1ffc3b08217074a0e8c1f1806b08ca0e9c07b88590c46150c2104859a462282207bc0210746004c1d380c5084a188c07b89548fff00841d18013074e114c2328a090c46108445684248de702b40cfc60b243904ae42c89eb0a921ffc09589f300de26241bf83a3074e22dc4ed80d311721bcc471893d041a3a140cf842513c602b44d589df1fbe2442471c83d00420e8c2a180c11089067e37988e310da067a379c12b13e600843ff88b7107a279c42c89eb0746144c28c86f31089067e42c89eb122213840aa88b9025627cc41e89e70ace067c4ef48e38ffe22dc45c806f1312276c069885913d615241bf8ecf0f0922e609589f3107a279c0c3818f138a24f245bc3a5074e553242cc7ff02564cac4f947ff8042004c45b80c50ffe27ac09592ef13e51ffe09589f3117221244f388b7015a01bc3ff89ef1312238c064821710b2319407985190f3224f48fd921b0512271245cc8b7015a1ffc4f788e300de262428988b918ca27aa45bc12b13e622dc4f5853d1cc522e6095853d13e5)))) (q (q (ReplayFast.packedGroup 6 0x4400f87fb018a4cac4cd8931015a0c7c41747fb90921fec413d2ef13351fee18f89870182235c41e88490fc20e2c40087f510121e8411b8369130a06ec3fd80ad04664d744c58dd713324ecc4c08c93132a209c4cf84571626263a424c31f130e030446b81c70ff602b441e89a30fda1d6cae588090f4221244cd935d1316375439a87410cb608dc4cf861310b33e2c80782e9216d212641e831f130e4cf4639899f1316184c3fc483d863e261c10889068fdb268c4cc883d0c26267c42487ed126121264cc831f130e1d6c2d08023038e0734060933d11ae266cae585171006495c4508571131e11fc766483d863e261c99b88398a36263a3fdc0ad063e261c30587fb13461d6c41c893106e6082c07b8c2f133120e618f89870ff6163c2ce86270c16030499e88d7133608544d1831f130e0dbc6dc80f70d9a266428b933a8ff708dc38c8623133e20e449881c70ff634e241cc31f130e188c4cf8713083e02b400f8011034a4b4c0628809256e1eec4cd882f97fe266407b836c8fff0ba40d547fb81824bbc46b845713351fb618f8987030e147c49e89068fc30c7c4c38337120d1f6e2d0858f0d311dd6271898e8e63324c4c0431f863e255c37dc23305fd0c7e0ee89810df62614398877483bb0cfc11b8233063e0c7439b81dc8f631d5c30986f48eeb0b3c11b832b0472404a398c2390df6261411b833f13021bf61678ffa8df70d9c4d1823706ca24c42d080230b1e00444c78699029604f43488c871ec103de0d080f68df3244436386a90689168e37e87210df5167e0c786d506a60aac3ed87fa8b3713844f545958d6a1aec3a9458d8bca0eb42b1c5791aed152e2d6805728be17942288877238a0ec227fd0090912401a232c5cd0b5e099c2f3444f8b7616b480641e1807607821d4cf850a023e1a1d3c7470e721b0a1d2d10507473e0417a9004861b1a942ef423d807604340f0cedf076506ce7b488c309fe1ffa095c51d0a4e148c615410f841a082c1048a8481ef08dc11a86e706c50376105820911c101be31a95b6804b149437c402196fe2c545b4932f1705006e657838a8027004c00d89df11ce0094492875d01ba083448080210ac6144c76d89210a2a246a010c8e7004a249406e820d13be008400991b10256006c037890910e6225c460889312550376012801b11ce24944ef8021002646c4037890910ca23343ae89f3290a4acc436886f0c16184c8fd87b5125622dc06e883d122a2404490935105462ffa012c9ab11ce004c00d802113be03dc037812b021e084ca42887110da21bc43988790f5a47ec3da88970eba00940ef81d903c2054c0aa89971306219446082b52566168c42c82a30c16472406e8774804b277c00d801304265214010920d02720094a0e8013003623ac9ab8992804b084c4ef80210026483409c81272502006ca4288710f5a152c8a480e900d61dbc2cf802507460e94714919505ba1afc69188391a0656440288918821f239c18689aa81ef004c00d802113be1d7c8d882111cd6284409c8a1c80270e8c4c484ed061a004c00d8457105e23ac227810e8027006c27680f708a2004c49240f789da0e941d3954d140620bc08789f90a2614540d989fe8027006c010802500260e942288149143a04e407b8a27085e3e7435f8a28821f006c1d283a708a2115c507823d021e23acaa689f8847b27ec45b88ee821f006c3ae802113be084c0aa8139021d06ce1d483a70a121cd49d381e90ae6212476d83a517f6215c00d859f004a1634009814b0d3206cc11e845113f225047118a08847b167c2c68699002600940a58a1d1486388c4a641b38b3e163434c8013004a052c16f8d3882ff115c9a540f780420e8c1d383a91f763e947cf84910d7e3f0a00dc1b313be167c012801b047a0b74858401b89da20bc0bf81b30042167c012801305ba052400d89bf1462288c51f892902b604e423295130256291c1a189c51f1e0b3c4ea401b82fe06cc00d859522ee097c276830d01ee0bfc09540f799aa00844ef83a3074a015428983e300d603dc499430d802600940a4802107460ea44928a1d242a04e435f8f7885ff0d0c13e417f90d61cc417f801b0366165412e802113be0c34417817f00de04ac2cd87e111ba23bc46c88cd02b609043d847e18ed6006c2ca825d0b3e00941d18013074a0e9c1d48dd1232a0f7c16e86bf210a052490a89b3132627e46918241085e41822cdc8e711ee26ec3b580250746004c1d283a9232a502c1ef899d0d7e090450e81491ecd05fe417801b0b2a09741d288d51ba249aca05859b13762674120817e8b3700844ef821922e220143d687ef0b3626dc978890c8b3700842cf858d0b3616543f0891d2a3e24223f0c02113be4d3a0bfc02113be0e941d48a0325461f843d687ef283e28b435384d9124a053c108817e861b21ac47d81b3137e1cc417f802113be20bca058a31125228fc350815b27fa1ea43d687ed100a2184186486b81d22352430c241134221ac0374731803606cc2ca825d05fe25ec4ae88d506fa00844ef83a51ba249ac4b389590a9e034c417940b12de24144ba81550d424ff4109896b0f521eb4425878510e234dc0c194b512e21cc44bf444f8a2621820d9c1b305ff01ac22741b385fe06cc35f89aa92231dac36141b385fe0d0400981b324a2502c19f812b0042) (ReplayFast.packedGroup 6 0x324c2708a0c92d708dc133896785d242d24b0c2370466257682c8fe305d23d8a4accf4d04ce3e224abc237046625447f682e920e1254611b823305ea3f92487c6910a421bda485c9b911b6114c4d648fb865e237648589b509c226e2413c2112b491be647d842483c703041a493ef003209840088cb70ed6086c0ad85a10046163c11a8dc50df20d9499c88dd033e1d1c31481490d32209c0e78e3907ba144c90a8a2513921d640f148458a1a211237ccdc50022086c0118d3b0a260064130801127de32dc1e3834912a20c9c3b585a10b1e255c41b86990d9a1d0437c865b09b6182c4ac895d13e2243c6d289e892bb015499d8a4092b3286492b89dc92af0d241b74951846640ea1ccc7410cc507de0fb8398929b08dc1198cf088c70834231494781b638b24a2c037075d0c263b98308878708641e1494389d657da48cd477123124562d0891485ab168416a46838ec2557a282c6830a090b8608f82e092831b6ca764671843219c249cc6a32bc124ce3b08bee926302849e1492b8006365a494c013055e056c9374925841a405a490c51f29cd2476196949c9237081c96a41b5842206d248cc60123852456356951a8fe719ec732437d86fa1fca16ac6ad05a924362508fcc9213175c93c4907a54a4eba47dc42b0a72102a46ec15b046a0d949f089d08a8308d4ac2434982b60d24144890725c2150411b836906d6056c11989c313a2271c31780d311ba09044d38c9325c21684011801f0b3a150c31180c111f6109a483c15b06d60da41a482330512270c46f8215066a03241c588090f422414056929301e1241611a89018c463d0247bc5b30c2d0d261308019046608d400883491fde415c13280891d5d0d261b583690a824b841a4815b046608d411c8fe1048223da1a4c15b13a227a4500833526a21f7c8fd87f710020d241c5872125e923de970821b0eca0dac0ad85a1046e008c00c801f0b3a08cc2cb823511ee26a44ec8c9326a20f543ef8ff30fae0aa4153860b015a3aac2178ff511f7102c91f8dc891ef08dc1b4815b0b42008c11993d31002200c8fd87d726a20aa415389c7135a182c05690510a86324c4fe8dc9032e575c71c48ef831e4f3a476c0db0fa123ae1208ea691cf28f4ad48a2091bb4f4c8fe82b6869715240ad837f046e08cc3b093d3101220040f3834b10f51f76316875d24361f7461f48d993d2238422989d891af236429288d691b3252428b894a91af147c51a48c3900247ec404837f01920854455830503cd21ae3ad95cb1bba233a3f0c23704660d044ed477590563f9a1e3d57d13d2084c487434b8d3654b21a4d18727a655ea18fc73903da47a2181c4b311d9056e18f830302b653dc435877508a6235c47c415b8606230c18f815b046608d4a7b943b23ce0b0c469862911f207b4a0d823511c20864848900505423faa180c52111d1056e461831f046e08cc11a943b05861d1c3a081f5278a0d8c0ad895f275a256a0adc31f02b650ec3a393c5046a08cc16181ed0602506c4d44301863e056c11b943b0e8208d411982c303ea0d8c18093ad13850c0611a8233058607b4a0d415b8606085c0748549063e1f8411982350ec20d2c0ad883d27a60d24a1d82c30e8e18a406393c5060226b20adc77511ae032c10b8233046a50ec16187470c521d040fa81fb278a26f40ad8331124d056e3b0837922e222fc8d888090a26136c419843f087a0eec1f584d70a1e28bc51b86a102b60f1a1a5c31f06060d2c11b8233046a50ec8f382c30e8254bc4e947758fc208cc11a91e714090d2e3b082170fc24afc9e98349138e03dc4fe85190a2e24fc1b48a068693144c54843038eea0c7c3f08a01118625cc46b8a3d0c56153c11b8233046a53dca1d82c311ea21ac3a38741018e07d40f693c506c626e44e88301283627a2180c37d046e08cc11a875f042a42bc848906306920d2c180830324e1235e119823523cd230e18f8233046a479c46147fba86e4cdc3fd48d5ac0a0db2466c75b2b95230e18f87e129ee2334461886b11f2114c50248c3863e08d411982610022230a466c31f29ee09843ba8233046a004451e886b118749fc8f748b793d2243c27089e09127032c965486b8eea0c7c3f0886b107320e447a486b8eea0c7c3f0884988ae1154500483d9c0a4afc41cc45111c920de11b82351b1920be4178a351296147450c482f905e252428a8942905f14642918a12904f16842c78dfc8ff308543fc47fb91e203dc46f47ed867657ca3f0c0e50c8220da3bac31f28761ce4947831f29ee08cc11a91e7058607b400f801125da0314398c58f0b3a189c3fd431f8e6224c418f89870eea1f844cd926d131d1f867b288388eeb20e426d87751756266a3bac775120d1cc64838839104e1cc44cf88390fc20c7c4c3883d0716201c44b88010fea0da44c287ed105e182c383884913163754970899911ae1b540c7845706a62186792829f2009212631584512ae91cc63f0831f130e20f41c588050f5a08dc119933d13361d844c784e30272166c508899502a61cc241cc31f1072266407b836e9073268c41c89a3063e261c41e93370c16184c4cf88491b721d0432d4849863e1cd46dc482f8fda1fee11a8f408fdb20f418f87fb105e1fb407b8372905f004400f87fb018a20f418f89872656266c3b0882f0f6a200c3f0838e905f)) (q (ReplayFast.packedGroup 6 0x1b3436a88e10caa23c41c082250c1614cc284875318861c7c26287f285670acc09d81a506e90ace096813b0412056c06480b301e61e648fd921b02b60a247b289d0848b3e347bb82eb1e9907460a981550bd104ee096813b036208240ad80f701664d1c3cd87b503a228ec9e88a2483a3007c0d28011018a08dc11a87fe836306940ad801f046a004447e8367018a23840cf8e2a827704b407b815b0c5a04ec064939a82771d5c0ad88f10d9e147c309929b118104b6096824503a21b7c294801f046a004415981b1027624ec49b92bf01ee235c49789528277085c0ad813b01664d1c3cf8873100e376c9e989f113861b74a1a41b182b627444a580b301ee08249a38a350f36061c3da882f03610ace096824503a214a40ad82b313a2252c05980f706ce08249a38a3514821e6c0c388d7068f1ed4b0342b3803e074400880c5025a091411a8217056624dc07b83671292254c0cf8e528567085c0ad813b01664d1c3cd879f0f6a21cc6ed82b3068e148c4e44347830204f44e442b381ee0d9c51d413b842e056c059901d268d04b612281d10a52056c1bf88cf11ca231c47a88df041a153c069862f01ee23c40c38519068e0d9c47e8ddb0eb2394c3678831275221b41598e150c2a183c43d868d12a20fbc09d812d0ba2170a1a3d2bf11c109160e882450dbd0c0e0ad823511a224fa122c34706ea007c00880c5120907960988f8083a3056c11a81e506ca0dac0e8830313ad07460f283650a52056c0e882451402274414493510fbe1fdca6f82cf03ba26e2122c36502b608dc119834b048a273464989a705fe257c12082391fc509161b2834b138e120412286cd0d9e273c25685a1004614e491f8d5889031a840ee89a6848b056c3178759042e15241bf887b117621f443687990fce20cc240951926ba48c401582448697056c11a8303851242420e8c15b06fe08dc11988e511ea237c2a7862f0eb21b4414493510fca1f7c3f1887510661fdc399932129be4ccc16781d111b615ac649830283cb1b7c294815b03ca239447a88e127a64afc404883326a60fac114830111f908a60ad83690a76237c82888f083cb056c0f2878704522904500836913a20a24adc935107d61f7c29d87f7260228d2114c15b046a1d8471380ad04522404503422982b61d8471393d310121e84406802b100247ec41992bf2ae218bc9a9932126a24a8c048822909ee091640e8244845301441cf93d310161d8410b854902b603241bf8229117612cc8e88825103e00244159461031614541a588c313611e1e0ad89d913e20da44e182892b724d441f587df0a761fdc98089e483cb274c4f982170eb21e1c4ec89a90fc2258c501882d03c9280e1198237192622da416c23325251e1e0ad93d3257e202440085210a2e1e8441991fb101a27dc122c06b02b608cc9a9932126a24a8ca30882d0f0e47bc12249f382b608cc4f4875b2b9620243d0880d00d647bc4dc87e112e5274e0ad89d313d228043ad95cb101220043d091fb101a57fc0358973046609fa4e9c15b0eb2274cab893d3257e389c40488010a42145c3d0883323f6203401589f7103b4d4c9909351254657fca30882d10521e4440e8cdd09c247424e9c21702b627644e989c301ee2794a128e5310da21cc8fd879f26a20a8c9ae49d3868e2f9236fc5290dbe253c0ad8a05147a27cc5228759140627b41b289d30da20a249a887df1142243c5104a03947a28144f98a45257e148451049f382b60dac1b489ed13a64f4c14493d48dbf23e42948a3d140a1b7c52289f313da4afc2918a2093e7056c1b389d301663b1a36fc0b3279914a636f82370a5242bc80282e91f011ffeb0281831df61ffc78d486190c24242424c7711dee198a3edc7db046e008c00881491a711b7e99e88f9140a4cc44f68849015a1b7a424d33d043e163c2ce82351e824bb43134839909220e236fc15b01924c4c703875b0f3229148fd836926a20a244e94477a55e237a0cbc6df08ee3562033c539032e27ca031c06700c527fe0599312931f263c0e749fb8322073a4fcc0a90c0e0a624f9c21b252127ae07180268567061c10682b293c311549c749df89a2357c35582dc93bb36d41e249d5821a11ba4e5d42d082a215a4e2c7470e721b124e0c139066e137c0aa949b07151f3e05d80fe8bd70124a2645e98f9e09122bbc5eb0aee17a24dfc02d198526ee2ea95d88027004c67749b7802636a205cc013017126ce0098d0c935b004c72547c380261f0a051c01301451b8e00986e29357004c83b419b8026066a070c01301c106460098190934b004caf549a3802649d24d0c0132bf9267e0099322933b004cb0d499b802655724ccc01318f5265e0098d56932b004ca154993802648ba128c01304a1263e00993769317004c9314989802646324c3c013241d261600991d29307004c8fa4981802646a24bfc013232125ee0099192804f004c01345a5802616924bad3f5266a168a4b8cdc5015525beaf18f0e92d7004c0418cc5020525660aa87612255255e011801112ae25644b0c1491e99256648b823712b2099c85a82eb2241256648b8233046e4164175906e92af049c48b823712ae340c133828f851e3fea48bc2332076098400880190466564404487db0e36056c11b80230d7e502cad6814912c209044ac896b2016126c4d88a19122e) (q (ReplayFast.packedGroup 6 0x32821ccc04f00a20f021a7c5ab0b5e350a012c7570c2600921a5c61b0c4216921a4c61d0c4a2682182c00d249d0c0e229845518350c0601f937285ff460c6af42b7838646b2159c10d092611b2114c9df02be134a0d8c3ad102a2044447877d2339069e15a872d266505fe375837682ef02cc9e5414b9dfe3cdc1758f3282771b6c9a24019a15e4414175900480230064008412d8eda4a3a079c76d251e3d941bb4011846e008c11a801101e640447fd82ed12c103ce0798149190d03ce17582f5210e3ddc0a181c7053e3c6a06ec69102723e3200fd0cd1ffa0bac85440198b42163c34c80190e32150200cc0190b42163c7b2869880330064037801f01ba08cc3f0947304fe26f44938327068601ac0a989ed11ce209a06ec01f046651cc13f832700d61f841a183c701ba115c49189b913d2054c3af95cb100a1eb40bb81391431037647a88cb11b623840a9882709c623a200fc01f122e25dc469845712e5007e037801981e604b406e801f029605fc46c80190df6245c0d8401981e6037400f812d029605fc46c823305fe03cc06e813b08a6006400f812d029605fc4918237002206c404480711d2a4ee4759413b82760374079812d003e052c2d08cb90cbd04ee489801f01e60374096814b02fe23640118011029227dc09c8f8d0d22281c1b3836b034e04ea0bfc7712bba16842c7853d0d3221220a5ca0513da114ca798a3c803f037409680f3042a007c5028453147a05fc4a78a21027a052c29e8531148a28dc3ad86911241052e5108011004605fc0a5894f0b42163c49389c1145e139c5d58a450d32388a0bfc21f0a7e15bc510892709ce2704517401f81ba0e24079801f267a05fc0d883491b72077639a839882ff007c99e80dd02b6032407981dd06d205fc50089c727a60a2440091fb259a337a0bfc01f01e603740ee8369267a056c10a845313a20a240bf93510e421f7c3fb87e1069e0b3c48541dda67a0e241b78db901ee1b3439a874103ba280450389f70ec24f4c99a890e83bb08542298a41146a286428d8661266d06c64b9845312c9007e1c480dd01e608dc00f823500220ddc1b680c52c0a07a40d8893f08a64bb44a541b1846a08dc1c4837706da58140f48183003e167407b840b004600449768623084e144c38d814b03622864059813d1dcd06c63b084fc82770c0c4e340dd81ba08cc17f80dd02b6239407982370032007c2ce82330b2e234c09d88df01ee102c11c90031fc610bc120900111b6324c1ea413b8276077446d413b91a6056c11b823304820b3c82c40dd81ba238409d88fd11ca04b447c81b104324cf447a41b191c21d6c0bf88df01ee20dc47887350e8206c42898517268223d20d8c8e10eb6461c40188a10cc21fea06ec8cf01ba04ec47e88e10eb60dc407b88f10d9e061c1de88e8827704ec47441a7803e0044583413b91ca056c7b288f502760d9c1b588df119e0a242318d6326a104ee07988e51eca23d409688f90c4623640d3813b11bd069e10c876102ff056c14493d5230d04ee00f823500220da474c412d81e620e4096813b1eca23f209dd4f311c223a43b684ed25e615b446588cf10d6144c2988133101223c43dd88ac825b11547b28a070eae04b4a7989d8825b572c40487bb12261db4276928f0ada27dc49f85130a6204cc45689fc81e7056c096862d027606c406480f501e6573ca1e93d3100247ec151921a81eb085c3ae87a281e704b40bf81b101ea4af462480f309de04ec0d88217025a1d742a4815b0b42008c11a886526ae15a427b84f909e2069c11482a5054611fc7fc422989b60eec0ad862d06fe08dc1198d110caa20d444d869b096638440a78305064a135c4da41a7842e056c064875d0a9218b41bf935d0f8a1e6425a91fb10f6255c15b83050bd103ce0d8812d02fe03d495e813b02b603243ae862d01e61f9444d921b056e510432b85cd0b525184414877d12ae179a07ac15b140e27641b58367127e21744e340f3842e056c06487a101e603d450389d906d602cc49f40f5842e03243d080f301ea1d7443a85692bca15241bf92bd1892024411484b509ba079c0d3852d10c6206cb1094610fb908a6064862d045222448fd921b056e518444f91d0845318b4a2086572c42227ca2b41b182fe04ec0ad88e511fa06c4470836b06ce233c46f828926a21f943dd846311d106c60bf88fd11ca04ec0ad812d27a62024400883323f64d4c9a883eb0452233c0d8828911bd05fe096813b02fe0acc180883c8567056c470834b119e4e446ed417f8276085c096875d02b6184c0bf80ad0dd61914398413b8fb6056c159812d02760abc32295530b42008c23b838106d60d9c3b4894b127e24dc2a888ef05122524adc86db0a660fac3a98c430a12131491f447782b60acc064812d0c5a08d4294847709022762294c15b019218b411a89e90903573c379943c88ef056c15980c9025a04ec31692ef12761d7cae7943d2b96182c056880910664af41f5853d084d0ace09d812d02b6233c47288f5056623f41b583690f0e237c14481d52b721b3436a83eb2aca23c2159c2b30697056c1b284768567056c31688e10c263fac10888ca8277056c157812d0c8a554c00f801901ce04ec15988e511ea237c0c2855102b618b4957828911fa56e49a8876707d61f7c8fd87f7100222441a992d30e42) (ReplayFast.packedGroup 6 0x74a0a0ce31091a05020e9c5510aa6155c5968523180105662178159091a120c2458e191cba0f5c70041419c3e523c0a0415982b212642518141291e390470483d71bdd056672794e51c31055e2a885530aae2cbc28a8b2c825f04bc719948f1c7a05062538cd2825f123471e40538c1601342a885530aae030ca67862300a604bc59b8b2b166a2ce427b84f908a218ac1de95ab06ce2c841bd8557165618ac2a88b3708a21d742aa8b3303fa151c3a48655106a224435087f5163e0d4419f9386825f013406194cf0c46182c2a9812f0a3208342628c170eba154c2aa8c0d0282226c43a856b09c22bd20a0c5530aae2fcc315875d0ca904be02680c3299e188c30585510aa6155c5fa8c15183613dc27c862b025e10bc0a0930b17bd05062a88141153650745bf82391a5105062a8804d0186533c1b38bcf0c46306c2a98c150c161d3410080b32532167c32c8ba4825f182c02680c3299e15443118c1b0aa630542ab8bf50c5613c40978e972b560504a0e8a9b060631248fb8652828315445bf8239057234ba097c60b009a030ca6785510c46306c2a98c1509ee13e42788159186a05045ef820b025d050632783c1047e155c2a88bf50c561554607854702ae050443e81d310a213020acc5570aa22fd402680c3299e188c60d862b0c16154c98595ab0aa21cec3a486c506862dfc11c8d0e82af15542a88c0f0e761d243508ea5177505062ab855117ea18ac2aa8c0f03fa151c3a485530866193c9cc8bbb064a522c1178c76825f155c2a88bf50c561554607854706f24b4c7f588090866079c0aa8af680a701340618053299d030e02685510aa6030ca3a8b36818715442a9884680a70134718812f0aa2030c0298b36825f349c17a82eb19d245d46de4053994a06a402940c38c46030c28c84c51c35030e311804d0aae2ce459584511c3501de31584510eba4af48fb8c3e809b013403b80c31c6217a417a8d26818701dc02685e90a2607e40f883c7039e105c061851303f207c41e381cf00ee1cec3a184170e3e04bc0608d3f1a52350c37885290281030e17a83ed054239ca03bc04d0bd2144c0fc81f1078e073ca488077091e129470f84111bdd01de28981f903e20f1c0e7804d00ee105c38c8d051a4e19f424040778a2607e40f883c7039e524402685e90182030c056855700ee05042e8815702b208c44fa8bc5180a38ec1b58a8308a62f4a118c0ad0ba2155c1508231180a2f8c5e2935b1ae508c61b4836b178e2a0c5e986d5031e0d4ca56935c82af144c0fc81f1078e073c03b8141009a17a46938d3f082234a468e855b007616cc69983b30d7e204400380731a2e1df40499448828301342f4851303f207c41e381cf018202b40d285510aa6155c54d8bf5182a3074297836906d6219c5e78bdf111a1b540c782f702ae349c69f8bc5082217b447b8d1c80ef144c0fc81f1078e073c02686eb180a2f146938e2f054235cc66b8480809b013415c8077009a05041f5851303f207c41e381cf0182154c2ab847717e62a642298d2880ef01340a085e90aa2154c60a84f100ee0ae411741418bd2123c2be812f8bd208c461b4077809a0faca488476809b17a42a8855302820134290851b02722c12026c5e90282144c0fc81f1078e073c06080ad0aa20df4026807702722c3203bc55106d604e4571404d8aa2154c2ab8597042a01346008c0906d20bbc1748bcb1cb20e2a026c74d0aa2154c17b804d1856337c614404d81960e7c2a384f907de08541bc803904560bbc11c812f02720e2c40487a103ce03c402680768b2f154409c8a5686fb17a40a0851303f207c41e381cf0182154c28a837d027229521bec5150bd2154c2ab837d02722baa1bec51303f207c41e381cf015a032c22985c30a2a17a42a9813915c2154c1b58b088283144c0fc81f1078e073c06080ad0aa2154c0a0837d0ba230521bec1410bd2144c0fc81f1078e073c06080ad0aa2155c27884f709f2055c0ac837d06d608e4a0d8b8286fb15542ab8bdb17a62a0c17a82ef05d208e410b80cb06fa2da45d883411bca52446ec415985de0ba48b8880910021e843fa91df02b24d7454f836914fd05665fc83691791055e54d8c1d05de0ba41b4836b179e2f7c1a8821527ba0e2a0a0c5e9007208ac1cf851303f207c41e381cf0182030c05e81a50aa215542a385530aae183c54d8bf5182a303c177823909e20fbc27c8b7f0c2a2f7c2cb815502b2055c3d281408c2b15542a88c0f0aa630541b28bcf18e22eec19e8915248a3762307c6eb0a2607e40f883c7039e030405685530aae145c3ac852917e62a6411c80cb16fa4c4ca0d8bdc8bd30f1c66945d18aa6155c5f98a991832032c229836b17ba170e3b093128463144c0fc81f1078e073c2aa855319a6129c24784a51c9e38048ee847929ca104420e83dd1b9e199c70c8e311c7a39cc63f8231073a014400385ef085e16a404989dc878f071c28983c68b2f0de406588cd042a33e22a0c719085514ce2518dee8a53155c29485150a2e2fe42298a9e8a53154c2ab84fd08a630ea27eca990a422a9a262c5530aae53645f944b588aa2fd2259c7931a7d12066de81c705d233a223bcd2709e234ba15cc5550aa6523c8ee959705710f1e0f881f9039e32540938052845f393c17a8d2e822308bc0888cfe877b08647f5422f845e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44841398ec4832307f40c8824280c71a9c27586c8800f001c0314561800e4dca180c0070601155e00389ba8aab001c4c74553800e16522a8c0072c25152e0038df08a8f001c6fa4533800e3882297c0070e0914a60038d868173001c05c44f7800e1f62279c00715fd0476003811c89e3001c38644c5800e1cba260c0071981027e003809e896f001c33f44b3800e19da240c007202911de003961888db001c3654433800e1a021fac00727c50fbe00393f687db001c9fd43c1800e4dd21ccc00724e50df600391b686a7001c9214351800e23121a7c007130d0c0e00386e48523001c4c04243800e1992101c007234d0806003875283fb001c10141f19a9656520accae309ba2b7a0abc15702b22dfc2708b7a82b3138c7fb4157957e2b0426e8ac48223112c9b540ff800e08cc37f870b0c3a490c2d240d18ab6564c1d640c393f24b5a04cc57907e9024e22b8b7480e7467c2ae40538aba10bca6e881e809b061c70a4007809a368ca71809900e6044406180d11a86331c003834f092a01346d1820103e2155c0298d1d08360f742068c89188e34a407f83031a4d014e049810d092a30c40298e13101e20544088841111e1df44ea846d0d26178425b8d290eae1b3c02685470c92192c43f40d181a20bd466940d180e636c2061c0730186334c17a8db0818701cc08883a10132350c0298d2101a2331c1ed8495021a001c623834f04da0e6401680c3101e22c41eb8d1c818708b43bb808b012608b43e587c90eee090c0618291055e34fc9eb8d08813352fc039d491078202640ac800700e6024c6978d1d092600ec2d683b310221df40ab4159813201346d1871b06a6170434c867d1a2502660ac809900e6001c13385af009a368c38d84f303fa1afc1a985c10d3219f46e1837d18a505660fe86bf0782001c039809904ce0d4204cc0991b1207f40268da30d7e001c03982670b5e024c38d84f329220d4c2e083d90d32179c33e88811b82370c0ac8779028102660fe86bf1b420eac03980070b5e0f0401c809907660f1e408877d08c904d62de8134878301346d184f319a50df600383990126334c63189be84d3045ca5d41fd84d20f046f1837d1ada07f41518c9a83fb09a468b83531b6607f46f282f519b6045c026945d1b450f06134804d1b4607f46f28d1705ea158466d437d84d207f46f28d1705ea336c1a98db306aa01346d181cb0e7607c48f4836c83fb09a41a98db3009a368c0fe87490cfa01cc11f832305b6345c38d83551ada52cc2de82a11bc50dee244822e86a730f41748d0e86a3001c6288d891b42013c2d68d83240e26fa181c0ef1ed909a60268da304d2538c181426980e609a4193874903fa08fc191804d1b460c0c38d85510aa6151466981cd05de0b946448d130cfa341416d8d3f06aa1e4a181c3031a860bcc663430385de0bc467f4269864e1d240fe823f064601346d1830304d20d441788dcf276215841aa8e73054235ea1a8c30304d201346d18d13022e4ec4a2e83550ac212cc6444303809a13cc6d142b9802a4f5a134c2e705c6350a117c4af02822084a2841d3865a2eca0a1c0410285056667282e91b75055e0ac85e6828312bc8e841358bfa04be38c86268223154c2aa8111291608bc67640538cd219ac0298d2e818717bc2f88d27299a3422029d1dd1a25013609a80530d7e030c0298073047e1d240fe8323009a0d440a3832d2a4e334a061c05300e608fc3a481fd064604d426d80070126030c097804d0aa2155c6e985ad06a2051c1d68cd31022549c098877d166e2cac2f385e10eba1144136878a826b014c03980070126030c097804d0e7615442aa87490aa61b24193814100d6074c0ab8343068256ac1a88147155e334ca93813502622cdc59984e11ade25642a58df283a7014c039800702b3099c687414180a601cc00381d3025e001c04980c3009a15442aa8351028e334c0988b37166613846f98c8318dd030e0ac8cd302820d4409780c3009a1d3466f8269060638d2134c26906a205c415c8c6886a304bc02694b6860715442ab813120322cdc2288b2a857304bc02685510ab62bc4140c131166d09a60a08053025e030c2a88553009a20bc3a685550e920f64003807319be08fc2ef89b30c3a36846d58d990463192ca354157825e01342a8855302ad07e61818bf483a708fc679826d188d0566026814682af2c545bf851916f9050602983dd00e608fc097804d0d7e051c669828104d2536c55f412f825e123c026814719a504be0299491009a04bc6f784a5028104be0299491009a04bc0a0c14719d904be029804d02ae524454983dd18d638cc0978cab0822387c21783d71c1104be100855103e2154c05681a901de03fc532851514c5014e06185130e861cec2aa85530aae1c7c02995db081e007423d812f0282393c2458e0082831234299412f8e761d0c28980c30e3e014c2ab841707d6182c31182010aa207c42a9812f182a2fcc60b807702062a62097c04d0e761d0c28980c30e3e188c02983eb0aae105c09782010aa207c428c8bf502b20c0c0a04159840215440f88ca7016605060818a9a825f182c100855103e2155c59b8b2b167201dc0818a608187013409780c3299d04be2a88553025604bc28a851b169104be2a9855102562d142908b4080a70134029812f028205640abc1570a3a) (ReplayFast.packedGroup 6 0x19624f9c44f10c20e9c1ed845b13e600ec1d888110efa15dc80689fd85ea44820cbc413032e576a22dc86113fa116c7f7900108ba400a4a8cecb228609cc81143ad92a20eb2413c82714510eb632f8623075922e65ed8bdf15ba2f8c45c8bdc945f030497488f692a325443b592870cbe186c31194eb11b1254632f8623010618843b5837706de077433194bd1b722542516c76b199e1b22514cad314262efa513caf515ee145c57d482782a6209a512c76b199e004c2de86c493b32b145b6833116b51cce5b4833116ad116e133845b053e276479d445ba146116c85042e185c21cca511c5230a422c6a0f8c1f12819248e0608922875b44bc08040978b5a025c1d64a1d92f653d4b0a86ab0695286691f851094270554413499b8c6e56824cbc99b004e0fb44cb4a0fa6720dda506cf3120220a7c84e4a0988ea2652503d05b21923ff44ef90ba940b55bc77d4a03a00a3e0417790c094033ffc86f82eb215527f6830905f08ba415a4fbc38303f927d678f8fff053e422a4f9cf7f1efa11747b749f1800e23824f6c515168927a697c8fe293bf00f42e689de93b3276479f49e58b96025a4efc2670fb9275e2d7802f13ad1f1613687c493b33c4c22d8f3c93af09cca2c49d59c4a4842132c5bb04ca4b9222ec42f08ba59047f3445b8aba10bc22d49d384424a124e8c5f5013610bca32855c939f10bc6b5964108b9273655f89c995762b149368aac938f32446d382a51a152566ac090dc8be734044e340818102197ca0e8958810304042f9865f283a02040ee95b70c6617dc934862306de0ddc6dc89a7297917ce32f941d2a1e56dc48c821b0be513362fa84cc938f359c9f48c909387422486582a31e3926f601d8f4c9377083c53246b18d620c82180c03f249e0c0242fc0a724790c0642f8300937314c498249b586aa0b6c2cc8c4093631ac419249a9843a37da4d3c5a5261e26524c7cd7108ea37a24c3c07d262126065b186d1172125860d9827692b303042f9427b857a09ea370c38304020c0e18186e0905f20bc27940cd819a32024a9c9a10d852546a998994929f1c642de85470c4d24ee302893a92971b9c98b4301807e45ec18049498ede018a2cec59d0b1e189a49fd3d710c120c6534832d1495059e41893d719c253ac49d8015003a07f41008167098e265a41bc015106d24ee1ae8296926f12dc91f492f8682519a493c3ff0fa1248e1ba822124d202ec05f936f03ba4ce408283632a66035c11b80269243406455b8af8922732f48dc490fa8ce09fa2bec76f0af9242e19e8284920b0d0c142490182622c7247ec64904ad23e613f946707c523de10d81ce8e2b0d4c24047098e121c52478cd1503da23c247ad49f08f123c6a7585910901187e0f691ea870f18dc157815b070e18643b2861f0e0e1ac410048e986de0b4c6c848e780c209722cbc3930b2d238647083e291cb0d1468d48e187d213acaa848df8ec611da46dc0d911b352f41bb48d38c6e0abc0ad83870ed6268410048d186a60972114d1d70451233e25285c2919b170c254915483a7074c57146e18dc2169245ac8b50d5e1692465c517146519966f386652036412a463c599053505660ac8add17b613845ef415982b2138c26f8be6918b084c6d248c386ba0dba456d3a124a913f627e85150a2e2a7a44fc2131499226e33e8d9c912326cc4e2488da61e0d8c373847890ff2a2c2288a9a90fb140ca65487387da48fa38ac715040121b66cd842490d72f8457c833117791ac635886ad0b49219637188638336143a42ec763055e056c35b811d136521469e188289093180c10048478dba20a241ec6b70d7a080241cc5fd0b4920de00e81668fef0fd40e081b90fed20c61ad80a7097120be1ad81fc905b1c1c389820090531ae436082008e671ccc0fe4825814a039a410cd69110920764d086c489930f8c26483e890271fcc313480d8ec206d23ffc5b31c4a22920f0c73f0e6a1b12002c49f02e2360c0f08819000a1e444df46078142181c91a89cb08151fee3548c0288b7594c22e43af8ab6125c22d8813075d1fde0b381fc8fe726841a747e38b961f723f0c4b30b491f7e13c92fc8fbb16b47c947db8442040a3ecc30f28cd1f1602785cd18b51e961a9825e8f470fe49c5479ba8b61b1c2de89a08f33045c01347318c42004a147c731051d1e4e02c94c28f1717045e147878f0e04e409e8a488f0f29440988a608ed30bbc17990108eaf1b8c3404753a02245f4891474dab0e440a3a4c19b0a191d0e0f781ff02051cee37185088e67046c0b3473185ea321a397cab521d51c3680590970542446a382d40721951bee445881e8d973d0436592348b0316042f6846f09de102a379c97b09a51b9605d8026880b101401346df873a0e8487146d5a00a0a7c84846cba85a532a34dc43305b91a06301840a8cff1b8c28741a38db6068a33bd0091f0a0ba485846659bce0bd417491308cc3198417782e31f2919867d082e9224919660818dc5024a265232bc15d02490fbe10d83ee8cab138c930465386aa478a324c06500c207f230ac45114ad183e09186871a6917a62d59198836f06dc0fe45d18082090a2e1c5c30ba23f3c2518fa68ba3122c2468fb08b873eac7ec459f8c6a1f4422594ea8b2f0e0418b83150a52165605381fc8afb1aa4752420b84160cdc7414579a022)) (q (ReplayFast.packedGroup 6 0x46e412286871a9e0dda4fec9fd1f1130c61c286a90a8d09161478244985f2f1c88f4c2b8b22363c97e4b098ec6254a4f2ce3f27d9195e01e8b08880b016c02e88f3207640d218ec31d0cae10122d9d0cb1e3a42ec86090c9217a00dc90885b30c962792197c32f06652b4686590c10c964322197c15902ae56d419d832f09ba2b42610c64b04e240d25f9c3fd15d12c065f98b0116152fce26f8d3097df0bac8574bdb8d4e01eca7a950f06092f2e39f87350d852f263258bc79e32403a5e2c305011201646bf4b678e8e1d04344899896ab4714336496393f23d0243ec42510fa10aa399cabd16aa0cc45b343338e66258c5d8833315b92f0e13888fa89273d8c82e849320c92efe85d8f790926430a47dcfff200e124c7a648b7916e253447d896c976746045d990d7094644424bec76312f92ece24e849921b12ccead6809321f913fe27f8f4c95673d8c24490648a032cdc59984e11565128628083a9094244725bacb0f168e12d622b84b4968f2a0c02a8a9a968b00d47724b358b16189a553caa721b52cc602183dd081e022454689d114a2016c03d8b2d82ae55bc133829f20ad29be0fa867e94cf102421149e19662299c2298b46812729bc6ba8a6f13c2024a593c99908992c7e4c982c896273c7c0198f7a961300dc77d4ab784823f8a553d05d04ce3ffa53fc47d2429290ea22805d2886036416349d1a1d241ac880909913a243d250ec00f2499259e8c185dd120d11c67c4896720190f0677880331e110ace53f81b90781004e04083050cbe188430d81dd143a197c159840f0826333c0ee861b0c461884040830500221dac00986630c6a576c23883df09d6213452189c515fa0dd2521c0810cbe0acc209840f00221884009876b0cc6290c182861b03ba333c31a95db08e20f7c275884d0d7e13ec9db828f156911c631a876b0102004402f83db19621b0c2388ae103e62112521c08100221dac32f862100262a9c66781dd0c4626dc47442b383ba197c30d862101020c141598a1d91a64f5a159caa70cbe0204182801105660f6402183dd08322a345288a1d2c4617d611c815685672a9c32f862101020044009866705660f7c52885f5007a113c1d8880f103613ec2568f811efe3dbc7b189d11ef912b617782f5099a1afc55b42b3999e1dac33186350102004432f86210026199c2c9862300be0f6c67e80890d8612b401480411bd627d455a844f0762203c42082b3200e3c9c14f9092936f0cfcaab45f58456436c86790d120ba422c86985af073a172c21780570bea27724b8cffd1ef20d5452140ff8c4a03fa11ec49304791c4606a89708daf1b5c388498995e226da478c2bb11e103d622b80f48f9f03543e7496995e22622131c2631b011a163428968960f083490b4aff82ba4bfa1a5caff06952c1622a92bc95ff02040084af1a9ee0042575c08500fe021c008802686a708fc1a94ae19bfe01ea294c3810a5128461088a1095bf37b46af46b38d664d62569cf791ffa0bd48664ac18896460a55acab51e992ade87c91a11fce427255acf6f053e3b92553c99b2b6d2a4e1b28ce68eaf104c3ab88449523262c2ef4a8da1ca425487e90f113a2419a53fc143022a0f024afc2f512be3e22266cffd1e3a42ec85e90c1211242fc04784cc94d3039c0fe4a639ffe43741528f1e94ab3d347c582a51dc9033601f8089002a02b4066830094a340048018fe3200a27447f74a479ef63ffc17490aa948b3ff47bc8a4385d242a2520d0df1ffe0bd47bd4a3f830a4ef251ec97f15c60ce45b6497f866e0cd456246b18642540c4bf431d8d6208cc18e4a3b804e26544b848cf891e233c8a74a3987b61ff251bc98b08ed267ea81899e83a7074c19b832915a528d61988bba9467047c0fe47338e662afa131cc4504c6342a4b1c33b065e2b3a4adc95b0652258a0cec01d033a2a32518c76b0d8928669af8180941325ec26a49ad8eca26b432e863113660e9a23ac02308e923368aa88cd2296170a4f9c6a72c01274e3b286631383197c38c89c4916b22d4100428f824e0a3a4d3d55505b1265e31b946e92fb26844a986ff040125a61ac82da92cb192412d495f84ce3d8a491c35909810fbe1bb83ef06dd235e48b89b291ab52e48c3486591aa0dda426d42d08fa252a3e0c23f04b20d4e622835285ff0bfc64947318422270237ac75b0dea4cd49fc42d385a60d12373c3cf07a2219222dcb272b550eb6a0a8b1483c700dc426894482cf1b9c50c40f7870a25fc01381fd023e0c92040c65f0ed60eb411091eb02ce08d411b862325f6077449581e306ea03dc1b181831b8a107420f815b0102502c22d891712e6240c4be895b12ca24b410988d701a61f0222dc8950613255c4b441e382b608dc11a808106ca078c4ad895f059e0a2484341678cbe188c3b583ad0442197c30d928702ce041408094eb1245059e1d683090ed60dd432f8731199e4ce494386210c36088403e8083028e116c0b383df0d8610746f5867d2a1e19620b3c65f0e62164c310861b044247ac3b5919507021afc0b389a70fb602ec4cb445b810601f41ed8cb1141233ec4c7430981020eb432f87310b261dac94389d32672186c18482210c8a52f499e80d500b253ac06080e90106009c0cb89f307b20f746f4845b1453055cabc49f38106543c07489f50846538c4f98cb50cfa) (q (ReplayFast.packedGroup 6 0x402c8038a27075e13d40b480eb0f090a4650295ad082617ec00883df0d520e14aed84ef127e16f435e8adf052255442c9897d1a0924fe85289d112be3d34805855b2c511e4e2fd8011070a4e9449f85bd0f262b7c57485931a0924fe9d2841317960e9c12282c9058a07d432988448af700442ee92010af61104122876988121af4259457b8bba00443fe8cd904890f0e11c8f4c851f04e4a6d426b851e0f0c135893f06b7401417784fb1f0109ae1e1828f064e57b4135431f8ed23d341788f8c84d70f0c147832706b60f6c18f83dd072e004c50e8093084a108c27d826b0e3a15743b783810afa15ea18fc449063e111a147c3c3051e4304549893f84aa1f6c06a893f0e992a4e1ad84f38d7e13ec1d244cda4be0c3c7c084ad85d242ba147c35b07ba109414783c306b60f741ed84ad0fb6035412a84f2895b0a3c1e187db01aa09541ad83db07ba38a435f944327ae26dc5288a411976203c3bc881b095a30fa147c35b07ba10941ad83db07ba004c14790c91ffa3c7485f90bd099a42ec2d78e57085e203c3bc866d20b6497c09a8ad2851f28741ad83dd08461afc3d383c3067e13b43b783db1482195c38e85b914820ec44078779070215ec61f828f23ae2a4c16c457b86a21d0434d824487870f0c2bd835a93fb485423e824487870d6c1ee83c293b3086c35c8345064a496441649d193fa40321e1c3c30e3a108a1e1c3c3136f538c21143c380260f0c2aec5bd186d0f0e1e1835b07b6553427684eb0aba0c9ca878013074a1fec90a847d0e4e28ec13595c5248d1fee62087508abb0f0c07487fb068a15741ad80412a1e253435c8743002601f43d38147022e02e419280d90e2f571497e455d87860d6c07487fb068a020ca87894d0d7e37141f7855d024a0b441b7455d824609121f7c99507dd0f0e1ad801309da0f6c27d83c30ec615744db8717084526de19383a5138a0784362844708ee1a94049924704d5157638c835b09f60e941ed84ed09d6287426d801308461894289853708f6485461e8b7487870d6c27d84ed07860c9c2ae8deb1a0a19f423889b70cc240124dbc32709f60d6c1ed8013128e024c224844727da07ec4298ad513b2115c4184947978631022aec01306b613b41ed84fb07860c9c2758a1d138a0e9422380931882485491f83f38b322cd21e1c35b09f60f6c27684eb143a0f0c85d90c121923c7485f90bd099a1fec32b844f076202442e5842f101e20443bc881b0efa15741f985e120b613bc22b942108f6111c5df8bf487870d6c27d83db09da13ac26d80130d721afc1a284230a26251c1d280930892111c9f681fb2b420c9423e9215168e2da45bf83c31701251e0098a1d06b613ac27684fb0d7e1b041a28c310846144c1ed830509b60e94313858b247e48545ba844727da4f5cad08c528ff742ec7fe8f1d217e195c0488cbb10321e5ca0180b689e74f5c266435b89e6382c1ad45f991be0d12297c147193113ce1ad852f04aa1d0c11087db01aa57b42fc950f1e820a64279860506aa109ca71828f14a919663818bca8a5f14bc1ec865912721d8c2fc835b2a1e01ec3a18427128e25b446e815720761c6c3fd834492db08cc02e83b706a61c4497e863b0b49251e3808bca8e2311dc46846598bf20d6ca87852f07b201ec0218427128e23743888f4107de0ddc1b781cb03da0364a75806706aa166423c8658928f0d6c2fc805d128e035406c8dcb1e81251ea8783ee8bf30d6ca87852f07b201ec2fc8255117a510c46e82550fb603549eb8a51165a274246ed0fd21e2419c889900921ca15748cf84648e23056c4a688b712da2374120834520b517e629785bf06b6543c00987110bf20e9c38c95068e2325342ce8719068a1b1a2fcc52f07b2004c1ad87430b7e251c4db830d1b8a204c2fc85fd0e22187420c8377149f086c47b8555022e36724dbc233185656844be8626928f14bc2df801306b6363c3a18af10c4e1e4e49c899312f918560a38f168a5f0f7c212842306b63714297894725c21d041d38717196a4eaa297c35b00be185400980830f2626dc67e85910e86108caa8852f0b0e189a51dcad50e6611444ec49b78846543c6278cb50d8e0e9c3618ca90ede0d144a683251aca1acc1aa8a3a8f271d1c47685d88c2b0f7c1ad82330e860174041918b2306036405c950f0896177457486a909aa38a42128423196a367a2faca590c2a293a2b0c76f0d5226da1adc0110bea010c044835b020e4c243b681ef188e17045d58c050d32268433e84b324fa23921adc5f5008602243c9805d07b200440098b3316622f6c21381572076010c044805d1e82271c5e2835b0ac20e4c0e2822696632cc42fa4c5393a2257c5284b318b7e00440098b310c4e26847014b318086022402e83d90bfa2cc24afc26712be41ba2fac5f50849314661d80970c96403a302c6050c0220f231cd5510c723fc22fac5f5020e4bcc5d58376988f3bdc3b686c7179611dc1a245f58bea0f7a621cf8105ea4412620c33506722b7261fcf7d1efe15747b14c3d888e1c74a834c3b84ce3d8c17490588beb108c00985f50b7a1c5c61bcc050c4d30d604987fd207517d602f8089008200a42118305186a10b422583c927ae569c2dc89f50762203c40d85f520063f9c7f74c358d8e017c0448041143a004c2ec86c318061dbcae2834515d2) (ReplayFast.packedGroup 6 0x11be59c8a6108ae2cda1f7c003067e042c4f2826b048e13ec001833f02162874008876f070209ac1ef844107961a6c1fe83fb048a180c41e84b311ae1ba420483651769042e50e830500060cfc3b7838104d6004c08586bf07ba1a4c3d3840b07de2c3c0498011048a274434d82d905ba475c8dd864b2a2a18fc0d0858b06a21d5c5e3410b84d6000c3b7833f0026024c27d8a1d060a004408583d90086103c20683b701122f6c02e8b3308de10044a98e172a9e392461d8bc909fe51aa237c47b0d95042e04984f507be017c2ec918b0d862ccc553954f089e0ec42388c3b101e3d347fd8fe31082127c08585cd18a232e438c95db1bd6199c277846f200d0ace0dc85548367036c3ed404b943a0e040a1821d0565000e00183450d520c9c135806b0096543c03e8083129a06cc97083ff0b4e009c23984db0d7e0f741ed878127da051cad08325024648545b48abf14262dea239c04b2a1e06cc2d3826b068a000c4a6940b070a11cc35e86030af511ce025950f0366169c193834500064b84a0586a9074e300c3c083d902ae185401041b38096502c1a2800304d6004c0d986bf07ba13ac3a88473003a100c3d3847b242911ce1ee86bf0d82543c4a6807d021a0fbc0a387c30a723724a16836e87df21b485241b38096502c00183452a1e09ac0d986bd07de007420180a92af2055c68f8c4e87df543c4a6940b010601f41358027021a0ebc2bd950f129a020c03e802704d604341d7838500260f643c9893f08550ebe2398c4e83670d14025950f129a020c3548c0307de0d14025950f2816000c1358013075e15ec1ec925519fa509c091811703661d421d7c07b189e0f6408c8f170ea1012e1a2800304d6004c1828a1d075e0fec02586bf07ba13b427584fb08f648541e9404b868a000c1358013060a0ebc1fd83fd143a1aa41c285072612311c3b6856d175607ac20685a707be11041e5883d0966012a283c26b068a000c0098305075e00441c285070d7a180c6af857b87be103c2bd460388820f2c1e484b3081215ee0ab94048a0f0e9c28383df089a010c95d45078026017c1ec808900823c5c1e9cb7f1702115c53843af812613b43b6856d0a6204363408d5108ed000e135800309da1db42b6840d000613b41a28c470eda15b41358e0b143a31648dc930903d60c14354838507be017c3c98441079620f425986030e02141c025c6e912460c948c1835d120d000e1a286a9070a09ac00180430096255c27d950f00fa04342e086bd028e1e9c05c92e1003a045c06c832525fa16442c9835308161b6c34c410d84d613ec6e285eb07ba0d141ec86a9070a2f2c1d38c030f0210340a387a70a1a0074a658a4e8097000c1ee834507b2357c193826b0096543c4a6810d0b821af4207840d07a611f433e83af0d950f4e135950f07b21aa41c2832507a64fb4ad0878087a7103420783d312721c0c4b643d38f161b2a1d7c9990f0104361a2800307ba0f646af826b0026103c20683af061e56b40868c2e875f56cc332810d894251ac32589d080970f646af80430d520bf4135801300220224025805d00b249f4502810d0b8219f458f8247881e258a086d5ad0d86103c3aa89d1178e2f244af85a917d240047f183af0ce20e3c2e5888110021de43e591fb10ee091c1519350800709ac1a2838500061a4c086950f1b8a0f4c2bd81470f4e086c00e8cbf0df115ee35f85b909ea15ea349c5ff0c0620a21e9c0030d7e0d14086950f129a020c03e84eb0d520e14135801307a6051c3d380b9022e036419289d90e2d0f4e2dc8dc501d2104c47b90a5048a0c3c23e8a05154e251440788151082223c51c8027021227444af90111e9a402c80381a90cd20f4c59b85170d2528e604580a903c62ad411c8ea890db140c90a410d800613ac1ed86bf068a09ac18284fb09ea16e408684130af70914520830f0af51606281847a821b16e48528245061e11f452089d10dbe0ec44af880f200240447a68fe3200e1de442085cb0cda08b40868669085a16043e444f596260a4601d80371dc9000e00180832a1e0f7c02f83450d5209ac00982910f4e045c08c8147064a4b8451c4291868a543c4a68dc507be1aa427a86bd127e10ac4368325052219f435e83df070a009c1688d650f260fec22083cb07fa20f446b92210b4921b6215950f129a37141c292012306036405c886d003a0ffc62c87fc90db253401381250a06565c1e4886d0d02354446f493f929a1aa41c285fb0b7a2b843b483250cfa10247f8855712fa56ea3b4c5dd24aa102422084b289eb0d142dc8f170ed209141878a05154e13d44a24769868a1aa4601841311ee0dda148c0a91e81000e1ef805f068a09ac0098305143a022401480410006321421582912b5a2a9c1d888110efa1da462c91b91c922f242f0946b0b9a2aca3c9c3df19ea2ba428385568ed33214553857b876213d6408877d075f27445e4895f0bc217347f1429187be0d1435483850bba48048c1829107f6110495283fd048a1af441e88d709660d74374429188561ff462c887d1796300c6ce400380220f7c1a286a9070a0c9c209857b2b5a2814553844f076220544338793052210b41fd844112860f2c23d81591cee0de4338946b2aee20043b4800282d312cc2044003954e56b473b844f0762205443380031806274449f895f1e9a)))) (q (q (ReplayFast.packedGroup 6 0xb6a081c06302ad034628081311efa3d8c7c1822f1eed017e7bc90cd05da42a202dc3551e81010e6ac8370806f0ce419a832b1599004e3148fe88007000c79280130086440a009c013081e09aa009c037000609ac792801304aa27e436a40138006004c1ad90c08027000c009874c80870a948024013800613cc001900500260f7c02f808900823e0417a804310c1012e3b186c4806f00dc00190051e4a012c00190051e4a0a7c848801305e2010e09a9104806f000c80290c1068a3c948698043006e012a021c00300b500de0019101200a00dca878345129a3654869826b197620443be846520c60c3c85780430d7a16f42fd83df15c21da202dc6bf220a440480283db1976438440885cb0efa48cc842830f17dd010e1759104806f00dc001804280970a948814043a00a434c65d88110efa440423282ef20c6497c7c04037800643041a280032202000c8698f25006e16b41d888110efa401423284cd20c5000e02583d90006010ca05805b0f021d1c39c944a80b7016c021950f0e86012c001826b01a2095412340d1802608c402e83dd076e346c363922b0e221d8c34c85930cfa1c9c923405b8096000c135840f0e0901663c5850c8087012c02183d9000609ac009808907ba017402c903b081e1c1402d83970126346c226405b8096000c1ec80430112017481d805900b60f7400984051a3623cc226873308aa20c2041c5312821012e001808301a2012c0d983db02064fb413583fb12c628741828011072e004c209810b0ede018c23d81e307a60c7c47d8cb905de0b8c33e8f7682170e040a1821d0565040e9f6842d21763c7486490bd006e16b41d8880f0ef219b482d94432b42187c22640d18006020c06895ed00060e5c1358013143a024c3d3876f00c6040c215858104c5040e131831f01ff1c646f540d18106000c13580d104aa27e44f340d18006020c1cb80d0810704bc041804b000603fc3a1950f1b8a32fc10d92cf04d6004c1ed93ed0f02051c2ff863d2b422714429903b12b60fec28181ef085503fe09780830096000c1ed842d27da1e04ad0857a8107012c097847301fe543c001801309da08c421594e30466004c27680832a1e1d0c001826b063e1aec35a830d0216036418e81031476086c12983211366140c201825106e103fea878dc50e86000c135801309da13ac209823101fe1e9c0a3801d0232065c4228cb903c103fe119801308261fec041807d214a16f407f82c7003a0c7451d825305aa102218ec339066a2b6c572845115c50b1e57880d9004e100c054847b259241f44c982c70cfa0c72239c12f0096000c13590bb089e195c1d8880f1082279c23983db0b6511cea6584ef015208d485d816908260104863807d004e1f0c08b90c3114642a20b4c971246904be0258a1d00060f6c097801327da1e9c27584ed04d605a42d983fb08f6098c1e988fb05de2952186d2fd0b0e164c1a987010d31098e620894711f60bbc7c44169943a0f6c21687a70022004c2fd8169063e03fc0f7863d061907be283831e81ff511407f92fc83c7098c81d8c4125fa429407fc59301fe34120b4c57b25fa164c65c8ad2825f012c1ed8a1d060a000c135801309da13ac3d3809309f616ccaed841321763c747bc8a45218e11f48dd84a50352356423740d19ffa004c11c80928097012c068826b025e22f44f28962825f0344135804b07be110c3ed8011079611041c080030ede05a4363404b81a2000caf680d1020e004c0498a1d000609ac1ef903b0096497c23940d1825e078c06880db2a1e1c943a18dc5197e086c96780e9000609ac36383fd07f610ac21683df03de0f2c2818235116e55e2281c9b30a8907be85d8f1d2196432401b864b13a904be13585fb0006004c36385bd025d03460f1950f000609ac009807d28160344382842b07be1b1c2ec960103de1ff411841ef98b2140c00e8d3c81a3078ca05807d2a1e000c135801301a20f7c36385d92c0207bc92a8231a07623cc51d41ef9bd6313a068d0c521763ff42dd8cbb102a219c4f394cb082613bc863855b092e034429586eb2805078e2aa801303c62874001826b07be017c22083c901120104118922b0d8e4c243b695df03de11dc62c869b148a2b54199917905c613fa118c42b0b0208c430a900905de3e1230ac157066a0562118d0c52192432c5df82308c07431485d849f1ef115ee85d8ffd217a416c5aa8cba8aab09ac00181e300260f7c1e585fb00221b1c283c5bd1366189a27dc339066a2934572845515b5078e50e8305000609ac00983df00be022402081e308e610ac5d589b9180a311a239cc35085631641f7c31f15a5078e2099657009700440498c352076177466c86c68007012c00187db01aa0e04a878dc5044232fc135876f29e6095419f944313f2004c1f78693081613ac1ee86bf01d23d042dc8413109a4edc12287a7028e04640d281e31192280401b8e5710321e5c05b808f2126425c246909c83c71d445028aa703c608e40478fee87df035403e826b00260fbc2078f4087df543c6e28cbf07be1764361810b08160fbc65c842b0f26140c62743efaa2a12ca085c5ff1091012e00194f3143a000c19f826b0026042c21689e528860fbc35f83dd07b613ac02583fb08f6485413b84f50b72091452082d907620d94407877908de04c47be866d1ec5) (ReplayFast.packedGroup 6 0x20ba15cc117098107a60f489db0ed61aa4362867d01020044141ca250cbd07a6141864503d200dc50341e98cbe0204008838103d227044d186a5105907a632f876b23d208740f691af03d20dd43b580810022333c3318a250d8a18d491382b911c119b600b80e7058d199638185528c3f1d6c46a46159512114c5ec46079d2a3abc14f8e788c07085c6bc45e59dca03bc7c045db9f163dbc1518ee48bb31b741b6456397062da45bf8a71135e2dca1d8c3b10ac61f722e8cb6900aa2dfa2e1c20914ad16ce10b820d149112de91d85e48367276c01b40f3896e11e201bc0370365016602c839701e5163e3b3871d0ad916061a989648af71df42aac64b0aed14be32080e5059514ae8ff8b028a233b0c74a82a51cf1141e30e85a489f7460c1f3415d82ba0f9a279c8ad23051336560925488f70844abb400584720012235d13b1d9209cc8104251827a2afa0f1c5cd1905016668d81e300b21b1c9158d1b03e211ac12888df03660e241b5847b028e133455f8aad0a4604f438d8fd0899b1c6c266425188d6016436381f104a2141c2798ac715762b2430992571196144c2928ac309f62bf455644f3866e13cc5b7450792fe2db2128c6c704a2346c3b784b309f731741f4447b958a0cb423d446ba18a01665168058871b0d2cb1d41e3ac76516c081c6a508d501660f886c702061a2c02c81e3071a2b145638abb15920e4440188071142225c722855b09890e3619b8b6d09c62da2081c76302050166363868b03e213ec02c838d1589016627d86c7245607c402c934d09c607c428390cb0a1b184c5c145078aba1b1a02cc68b171e2db45c88613042255dc37a880313021b3c4508b891c8a0684289805907d113ee0f881e38ede040a0d9c1b303c513ce5b88613118a2da21c6cac715760e3456444d5933223b21c6d171100622841c6855b1c89133e8dc918b09a2134c2ed937a898b131462b44cd865a237c0d98b5706d614bc588447b88f62db2262c72d0f6111ee45e8b5a88e702cc5ff446b8d460d2a202c2e71ff5100e06c94ea87db0b1c16f435b9332111a1abc12b0a4227b2182c6bd09660c12021d42d00850d4651384e103310c7618e835115521154604435188a2115c54a4339984e137c586432f89d6357a195c61327750c36275807a861311443de43058dd220f2180c31106ae07f2170cc1d23fe304a131c4e118190956320955083370f2c23541999826145c60640fb8896495207bc263219103460cd8510817317d422b8aee81133dbc7a682a11f1501f64f4906c800709541ee83d9017203dc00180fb00fa0e04182940b01f20204044803f083a02ec06084110836237406882e10672066448b911f061a009a170c07b03ae057c6b881f30f161b5c287847e81a3104446e841b0ede15841c086c309421a8c353827710e60b840684255817203dcaf6800301f601f41c0830501f200fc12a84eb0d7e0e0418080bb004e0b1c1224255800602e403e80fb01ee0e04182940b01f2022401f80bb01820954013858f0b420c2478b89170d32240c4b9892d0e36326212ad5ed0ede0e0404082c707da34b412286b7129e0caa07bc0b92816000c044825507b20f7407b903b065e0ce6208815711b90cbe36386a703ae58043c5430d858e0fb469686df0332050c308860d201a41ac874910b216a08ac0a085d30cea36d212ac0b9000602b407b8255060a1d146be8d8105c6342a182c0f901f60c3212ac0f70172502c00180f901f601f4044803f015a320481d8255060a136c27580bb065e009c11a82370b42240c18089db197206cc4f7432f898a0b1c52281b313990c1604480f7207602e4a05808107be280c18281571f0a402417790c481ef02e400180f901f601f4044803f068a1aa406080bb01ee08d411b894d06da0ddc0f99604865711c40cc8676860b4c541e487511476180a180c5a1061221cc90a425584aa02e2159c64b1f1506660ab82b3028503360e181bb03f902e619580b907ba0334001419196d20f4c8d88b7e8173000c05c8251060102e618283448113000c01f805d011203ec05c876f23d60d444988a4282bb362c8c140b9800600fc02e8089281603e407d8081288a02e41ee84eb07b60574a218a43248e4fb405094210b0e16442c985db053621cc4e586070182064421087090a890646416813682bb0574001803f00ba06620aec003007e017404480f901f6511435f8345061e064412240b9800600fc02e8089281603e407d8081288a05741ef80b90d8e346c91585c10e221d8c19c9443148625ac09b83ed1a5a0cbc86290fd222640246109114865f0cbc56881428673017405c8003007e066604480f901f608cc26286e48173000c01f805d011203e407d9445068a08cc05c8315013e07f4013819906d9057607c80fb00ba511401f918b23060ce418a815d1a3625aa19cd1830466027c0fe8027033204845f6432b87020c04001432185be5454260431d955630b42298c0a861b071c2e8430580060e1418042d592f613541ed84d8858f046c51942b397924212135c4cf098e0f7a131c64b219509560608002832308cc18a819084a31d2c39e86c8848f23342e184a7119d08c635486c283df13845d041e395720ca455d41b386722d4a0cbc5bd0a8e1bfc3134143960251aa097c7030d31047e7bd848b1f05042e08f811b13ee)) (q (ReplayFast.packedGroup 6 0x3732283c957117227421c1c38303c60c74a8b85068a9f401400c918518850e0e0fc91011b7e233204bc0e501f601fc2a783df0d7e333c0ee8645068209e400883830f4e0914520895713a2475c2e69215012d110e22186f48a9f1dac4b94507904e17d21ffc9571d7a27421c1c6210696262c2ef40fb81ca03ec12ac3e909d60f8c1a0827f0f8651a4283806904aa211a07dc0e506860dbc1c183e909d60f8c1a0827f0f8603ec2a7925507fe0af4428458f8b1e041c97983768ba33a044818ec48ac7210c416450787c622b447c4443997620443be84430e4a122c232945520fd110e384846528aa4202220c3c906b5078e3a58bd708ae1d1207dc8f901f609fa0dec217113d039607286bf00060fa20c8c93918061a94312850681cb000c072946d07d20f8c26d84eb09da1ae40de819128da051c38e882d0382208c0dc84410e9d064619381e313fa188c0c841e38ec6078a0dec33f07d213ac26d80e5064e25b41b583670e3a225413b8a71162a2d845ac80b329890396001946d064e0fa41f184db09d613b436081bd088603943058853028e07040e588230372001c4d3897307e60644920882f09e7128c245910e81cb110c0a381bd068a0fa427583e328da564492a84f323060c540728195038207f2221c3e909da13ac0de83e309b61b0422183270ba242942b18191079a25ca2e8c4db0a2627f42e84443a8da078eac8925512ce13cc03491830c820d7438841bd87d213b427583e3067e462c0de81472b2208748c5946d0372001c3fb89af1092110c4db41bd867e0fa427684eb07c625b40de918b139a42941e981e2939b4ce431a90a514e22dfc5b98453074906f619f918b0726107c0de81e3048a29fc1e948499092078a0ded3390c6a32c43a78015255a06f46d7496d87c60cfc4b646698cd24faa4dbc823136d272e75b80ef1e3d25ce65886628a0f004428348cb828e0912005c00b002e232a462c49f1f0120969c183628a9f25cc41283e28a9b15242a6854f17f9214e4628a748d37214c34d8b90918b29e452588c514e1271e4d989a10239097e1a9825e93830f5c22448cda1a6233488049b99a8a13f488849af99624ce24d3c8dd21fd209648388f885ab1934a2682d488d74424248911c85770aec4124275934228c2137c46b04de3b541388e9c84df09d413790388dab1b5476e82711d3d1cf639e81f893470f8c8c181e88b0711f42c148f181c64da2357c0bd25bd134635784d0875f057c1d745f38be6271a300c1f511e10afe30082be8f3308dc3cc4839846a20e24c7c011010228824bbc011010225da3a7c74f13e116362d6858c9313162c4c7488d873a2772380c4eb15c1059e0d081668b07048444643578b060d5c380498194e2297453a8c99149521fe9d289f883f32c3c0fc887e92ff4b5c36d939f0971177e1ed85de92e70f8c2ee827e91970f34465497188460f5c223496da31656421f6c1f303f60fb239ec6e50a4e0c72372c9e10dca115c4f0873d0dc914565a185230a2a36da24acef31e8e12547a141f988ae07e24b5d5c507e626222efc2790bbd2596575828492bf0f6c142495ba28244e20d8c5ab093a06c24abc8fb20dd16ce10985b2857f0afca7546ad8b261ab40b04947925225164c991a48dbf1cdc36f493f800607c2497c3dd05090b1e16382d889a30f3c268492da4064954165492783fe1d3c3e8463d879618f42234193832602aa491ce8112070bd474a46878d0e048c48b44a192063ca21d4c4a10752445c25391108e2b1a14a9f87148f7b112c8c187bc922f1d0c487c9990fa1240e0b88e7891f73d8c17a8fe291ef23dc01980391e0923de7aa80351dd923ce7578f1501de424246ecebf01de3caa46bd1091f0e125488e48d59fa245ac24a9160908b0e9c22344fd89fa2112467c2792b4122e62e688cc833322e45138199104d23362d68c8e8f4f01043d3944d022e1a22465c743089922de0138743124d22d664b89bd07651d2e3a58a86914707b48d54087810e000a43bca41230a2802220c44108451d2e3a58a8490db2ecca718f1690cf51ec2a882c1134d214e51183ac9093024c92a9590908b2a6c554851b1549210619e890e905f435486f848d21b103ee07d83e28ff756fc24795c88fb700c401d8e7c8f8724bc13f47bd8892111c0718ed28f2f192418a8a6883c7434c8808ebb03c6418a3c9cbcd1a911e0612f834104b51da6ac88156890309fc1a084808eaf120c86a4755858a25a416187470e8224a408b956686c3401488082731d750c4e49491a48623402c88c82731d7d07de188831306c207dc0fe474b88a2115c540474588aa2f522fac5f515da115458547338e6608023a1c0df13d51cf62288a5e8e670d4c32143ed815625ea1b0c1fd06c20fb238bc6db1c8d1bd638b86f50e651c968b487248e67409c8184725a29a12348ac4717a09e582c8154709a2da454c2489164875b0eb45bf4199917206648b892b10b351c065a4851b16811bd6251848b20851ba616d95150aa11b964f08a6508aa2cba36fc73f0e8e1d2c45a410b82160b7226ec45709ba138c52946d7a3160f7a0d1c25906a61b7411f8c4504b2095c47e8353002a005c0d146d584de09d482646c9966e02cc54d44b7809e173425b469b8a4e2c5a0bbc21702ed1a4e6f08d530b49165605285948d03003c89944c1a9d6) (q (ReplayFast.packedGroup 6 0xf9a503d06d2236443485b90eb090608ba222c445084d28163a1844894033cbc07791028dbf1b7c50449f7809e27dc4df49fd809e587c4fbd2390bd1133e267896693d3020456345e984da17a24edd10501de3cc2486c26d19c51d3e4ed890d094e123c8b146e980a21d3a1ffc08105b254fc374811b197d08c61ff836d16462b64110833f283a2ebc5b1823902623d3411891d901b2095c55b8b98931304c417d409980a202624a2d083180522e62f786c0908716644c4477390864a120ffc1ff0ee5220e11a88b88f9f08444414797810e0fa21f0c08707c10a7614e93068a4314844f442298682000a0dec2290ab206f2103c20d040d0aee03082ba8bfb021c3e741bf810217f20dbc25d0b2608cc2c3894504ad031602280c5037e312c0db448189020a121c2c3850f2d0ec62d483b086a315641a8484190820a123e1c7c3050926262d0898892ff14dc4bf494795e2251a433d47d10cd1a1e11b868693e318d4040876b060a12cc40e49ed87f623b24f5c9b32bd127a610984e31af127860249196892b12544f08f8d091e3d124f0c48d094e3bba4efc48d1d15277612a8344924f021c90545fd908e04d42fe8c9d028e0d5412246e3883e211a2fec8b327b6211a260c5fd1a0213022fbc5f70c851b86130800284170844ad1820a860b18d43b5963d012e188430d840f083a10644d089710c7a249c37189110dc20c1228dc1f9063a148428d84fd1802115461449db921a235204cc091005603bc04c928a93b30b8c85c495b83ea07b40e74757a86627ea04cc81b0ef2014421780990789131e33d84c686971884548834a89a71d046ac8d50800f009c003897b1a9a134a248c49112b64512248c757227e124489b4757a282123489a448b89161d5c86b448b8916125c88349d58e7e1d1c2a949d38a1e494a4e6c41d012d27068058f2b054a446a4dbc19908f9269e1748f1a907320e4252849f222120e67c284971f0d1b0e3b586c30d4a1a8ca18862110711dce0528772847b08f4867496d95364afc54145718a2615c45c54951888e0afc224493f8832197a212d3610849240e5cf9276886716fc1f4410b8866042a47cc62b08a20ef2466d04109123d6a41bc8370b290c5e39f873706a60c5a463c04f01d25512462c5bd2b76541c41e48278182209a45cc9932a9119c6338838e81e30854078482f8d2a26aa235c82f09e611aa411c27d00051dce9e182bf040114ce130893e89af1dcc8e744d389ae134c39b873f0a1e14ca1c0c20901664a82118c3811046090a0fbc2310689042e0fb810a916f0a1402c48b5a3ae50b49db4849a78657a20b1c84902c508f67be823d21c522b631b950691471a2c363484381b2210a44fc34313a5220e19d838e8cb7000c02c41038d8a040c32d48778a26577a436c4e9020d1e0e19f878282c7139c1e4816311461132429c32711052146632945690930f2439c874709ce4ffa371c3fb08464e5431e83b70dc5211e98188269087000c082482780060402411c0450082040234dc2d905b6007446343ad8d360eb2410c279000514d629a94228fc342d475982731ff504960fa81248f9b3d347c482731d010c5e18b82588f4f3bec73c82731e591e3e8c588fd03e601ea3bdced121b91d3e03a92391a811d2e060814684ab4c0c060814704a91d1618788648743036c9d2874484ab0954080439587421f3203cc577110e1e3c41f807909c6117a12ac0c1072a50741b686dd0ec6095420e8e928e8b02849b54395848a0ddc13f830f044247cc1ca45d58baa4b5a38ac4e707a917562ea958a872b0e5438a467f9282571433f44c7898e21ca1cec39d00a21dea2d8c5b10b5244822f3d19b0bcd1c96053860505351c2620d83a88de7349436346d58b821af430287e08d8316a4325882118cd170e2e18bde8bbf08cc03480268bb310444e045c397a611445f045b78bb21c7a2b1c6d512a1153e36d949e89b31b7c26c45098b6e14248ac85b122ad14262d485ab22b5141e28c8c5e8927142438392ac832f1cfc39a819687ff0db450a837485ab16bc2d585a920a906f633881bc845319c4114820f150904960fd81250e85081e10385c2845319c40de8ae281f7077c07840e592323d0204bc011012e0b541ff80e507be0f3c2ae861d136503961ff82d5012e039407d808504f2004443682290792163c0fc82612202418c2e688cc87ff13ac04b42d5812e039407d808504f209840088645199e0b5427583ff0b7a141c3b580e10cf619f4ae084ff0926277c523450781ca098407d8279012e0044667808505aa13ac1ff85bd0c8a1dac070867d08e215dc44388171a0e291a1ffc4430c8a3c5c52083ff110e205c45a444fa1a6231487e4443889e3ffc2d790da87074b1c806422983320914326944d0de506666af8228812f039407d808500fe09e413083410686025c0cc83df00220e0c38c819087070fccae28d0510ee0f541d38bcb274a22dc00e93d71b3a461478b85068333025c07280fb010a09e413083db0d7213b435f81990706153c4fe8147296251342a184431401153e312801103f21c1c2b189990f4e141c5204383a00a0064a588c428333039407d8279010a0d041a1809709da1afc1ed84db00d6098419383f310ee0dbc2a7838327da358457593d70b06066490a94e30885066626d8507024e538ca5892d90332) (ReplayFast.packedGroup 6 0x1afc3cb427ba4ce09ec12685c1055a13944c986d4855b1704933827b049a0ab436a92c8855b19f433c859904f60e2404087390c823f744e38d9c84f7021c13f424b908e056c1e18083010e22cc0a394fd04aa22cc13d82490586092c0568389155e0364040833107a20cac1c590cd1ef23ad405f80bb100600b401387d706da09841aa82d7234a0ddc4c986eb05ea0edc15690c92176192c1d843d1a54a0d549d0433184aa09ec124832900bd0b0e16190c086570e24195886b08a22b9c1988bb684f7095413d4329866e0ca456742c386561b1c26d957084f70364654827b05850cae51a8af681070f0c0408ba70ebe2b2c108838f25a22e9440188a12822020c995851317460cac5d4438f95960f0c19b8087078602045d3875f159608441c788050f5a0f445d0815509c2166c02a81270a2628bc5058b1c87a30f0c0408ba70ebe2b2c108838f100e225c404883310ea021c0ad84eb14121e5c1f083bb07a20ee45ce862b08a210fc62b88bf0872031c5d4851307d652f44d28863163a327c5d143c3904a170ca0e8b4d0ede08841e1823923d60d945ca83ff0dfa2e5a1e1c5c3283a209456e8b1d0262051c1e18b4c906f179c33940fd89ee010402280fc904b170c110808723e1170e0ad8b9b01b202045f08add11662c94646837706da1b749958bdf104a170c32095e711be05648c48bb12b560cb49da482581022f845ef875d0dba1d8c56e804d17ba209410088df0d4e2ec40ac9224904b068436e87630c7e18ec4d98537027650b40df862510491fce7a082950d95123e466848309363d5a246c8d7091e3e0c2468f8c8e9f1fcc3a78ecd1f1920b67c58829a01e0bd489148138262061c05995428fef3b647c689df1d191fce3a788d51f1a12347e547e78b2a4f0a247c8d7091e129c887416b82d605bc4f147d590c250043a642679dc63b841338ef48be717cc4f847c98be6284a1ffc5f307fd131e2f984c68f8f17cc4ea40078be6001a27bc5f309ed1f162f988368b2b17cc2ca47b98be6231212ac5f304a9042e2f9810a860317cc180478f8be61e3a36ac5f30da91c962f98724858f17cc16344f18be613c2399c5f30e650ae62f982b88ccb17cc33240f38be603ca2c0c5f30b011ede2f98936832f17cc0cb46058be618123d2c5f310e503362f980cc8e2317cc38847898be6253a3b9c5f310591ac62f9897c8ceb17cc3fb46738be62342337c5f3107919b62f988288c9f17cc47e46498be61fca2f8c5f31025179e2f986488aaf17cc2ab45538be6154a2a8c5f30aa1152e2f9854a8a8f17cc2a3409f8be6027a259c5f30965174e2f98cbe87eb17cc1fa43998be60e621a7c5f3069d090e2f98242840717cc10142018be608020fec5f303f9141e22b957086af061c283434d982e307c5f0834d167104ae1ab8e0d02561f1c60c43218be60c8400e866c8b6b17cc16d954f0dba005c10089930f4915562df8097050913964c992c889033b0c0b78f8a81cf17cca4480e709ed0c0e39f830284f7021c13d445f8be6021c4ee445d8262282ca1c81d900d64704aa1443182aa1d842708a0a85a3003c16886b08807066c487439f84c2000cac8439da8ce46e492a4295a7da27e44a8422b84ce174c2724109810e0f6404b40fb8092173a00dc1a5066e04c450c801a81f308240c087b70f721eb43cf80fb02f1035e0248045085503560598b1880eb44042e590e080af015c446405180a203e40568075200a403c806864b01aa036406b839d050e036c0408109054e09fc3ea8b5116522dda03ac09b0456035406c80f901ae01441ce84030bda27e414a82871256036c04080e900ea31347618ec11d763ae4325839f06aa0424759827f1d4e2d445bb85cd1d7a4d442188881110e22143f387c9107e222c339866f08be185c3ac88ba813716d42d7911e80eb014407c809b08ba01d4027810920d901d6028809b08ba01d4881445d81b2035414a80f908ba0d5485782e919163e0222ec02f01d2192c3e289d701aa036406b839d0806164406d8081021209fc82f83d5281613ac9a69066821317cc201859101b207b40fa81088137035406c8051052a0d5404d439d84c2372cac8409b991611c203ac5f3005e0144201859101b203e40f681f501d209cc03a87911112026c232906d021312043b9409b84e61552028c0f901b203a405695852ad6026cac1810923061cbc028839d005e09cc2d789d700ea193c325878918fa1de463c90f7197610444ac439d81f2026c06c810923061cbcac2958301d2403c7f7864b08ba39b4801410981f255acac2958301360204074959100fa08b42e6804f0212403c7f795450c9616a463085f112b225e44bb87c51102011c3e48995005a3d348e681191ff619d48034109809e1734074802f0b5e179a04dc26101f255acac280d903ea03a405f80c12b0609fc1198995021221043978051144a25642088a27045600bc2d7839d28b2192c84d809b21ed2106142884104fd289eac280d903ea403c7f7900301d2560c13f82850c961174397884190821f644324a25aa8a44b42dd900e944308741a2427784ee287609e8aac90ab2154659477f873e02443bf45f38be6334450e8c551b5a0bd46854a1d9afa0ba468545f3989617ca50ac04f006216b42e685e6932f08cc4c586370d5a265a509c5bd0f36262c2a94a0989d6))))) (q (q (q (ReplayFast.packedGroup 6 0x56c0048b9b0ede015c5d2806d08ae114c5d38b9d03ee18d430d86210c4617cc182838d173e040a036c057174a00245cd800b14f62b2c107806d09b613ac5d0815500f6159481288710f5a4bc40388b4d1dd2240203dc4db00f62c745658ba102aa002c53d836b1752535c0388ee9169901ee2898acb174205540058a7b0a4a14645d48ba30db64e7c14e80b3109a53145cb406d80da2c74565814703c901b6036851300122e6c10e8057174a0d941b58b971752145c5d18009173647ac5ca88b5275901b602b8ba500da00245cd800b14f62b2c107856910de22841b2836b172e2ea490286d1286e2e9c37b860b0d16377a036c15b0eba1d645d38ba90c4626b202bc00929e62e6a004c009001629ec565820f0716202443b8acb025a2c7427687bb2cae14c44718ba280132b2c0058a7b174a1d84107838b100e225c40487a102b600243058057174213ac03d92bf0a2601b45ce80cb26ba48c447c89ff015a01ac5d38b1d0866390c30d87010992057ca5d8d5480db01ec353800b14f6056c2d383c903f649745d3806d2b9e2ea43148763134a080203dc00b14f6115c2298ba7173a18d44a140579596002c53d8761041e0e2c404887509c2141ca8c8ba700de2e72004cacb001629ec107838b101221d40fb868303de002c53d8acb041e0e2c404887503ee1a0c1188513100e225c41987a11002056c353800900ae58f45d3806d17521d8c36e871f133a0802036cc570c52250a02bc4eb03ee144c3b0854906f2002c53d8acb041e2e74065935d246227fc056816d163a1e1402b811d00f62e8c1dd84f91a8d015e0058a7b03ee1d845ce80cb13fe2c740f581fb1aaa035c27b4009801629ec565820f0716202443a81f70d0608c42a488330f421eec40287eb10020de41c4898d13222e5c07981a500ae2e74065935d246202bc058806d02da1e140c4818f001221a45f2852c80af13ac353800b14f62b2c107838b100a1fbc4c6842d2b6258f491b83c9172a2e9c0a78199059e42dc1858307215a1844306869f0d3a015a0fbc00b14f6115c0fb4231801629ec45f8e0503ef114c5d3963d173904766f0800b14f6056c2758d5300f6169c83d83bb173a10a41f58d4681e72e5c1c48acb001629ec0ad8b1d086204c42bf8a3f17422e8c28986a706e21b6c3b195e904021a2c34a8697133a0be44c58b9d172a2e9c62483bb065d03668c1839e8107106404b401385022bda005c0830786056c0058b4d002602045c08abf16fe0844968880910ea021c0798b830ebe0364a5e8b15023a2dcc3a888f90ad6327c30584db02ae2df43b189a50276016449c8697132619ba08ec0d9297a2c545bf95e725ba055c48f8b7c81e72dfc55f821101022e043af86eb2692184c47c80f316e5004e041800b124e2d32005c3c30712502c005801311b62e92079c8031142579c0fb82e127e64b741318af480270f0c00981a500160e241bb401380160f0c156811d0462036400980f284632ea45ce861311f1047600582ad010e0f0c06d811d1f922c7208ec231281609ec3af95e7023a07da118c75f0f9e0e4457d41f7901221d42b380d9297a4b74095411d86561402079c0d901e604740fb95e7257e55c44f6835083ef23e41958b2a823b0364314864100260ef4079c613297a2cea009c451297a2caa005c32b0ec60f0c04182ad28161d7c043801300162bdc59b8c0f067611ec0aa88050fd62bdc19d838904722624505868b09b607dc02c400b8026002c19587630786056c156838908a20e3c07993ed089619041e583fd1366192431283b70b6e1e5c28984db24ad03ce5f88b2b08622b9a009c15b0106502c04384eb0d4e300c125833080171d8c1e1815b01060ab4a05827b010e0e2419a800b09d61a9c4d2801300b20d14100860b02ca46e41e883e912722e941db9522801703cc00582ad281608c45fa862b023908c630583c302b6020c19a8087071e46c445f84db0a26092c4a2411d87c2056c1e182ad281603cc2a6827b066a55dc400832b0ec61d7c0438379174a2cdc60780d904de1a9408e86cd0dba21ec11886a1051a2eec1438253059509be1ff83b704de47bc4c192550cda0f9a1ffcae907c649541ea892d1d4600549e1866c87c30ab4005860b0786056ca05833506561d8c3af87470e820f445d28af7166e303c08e863b02aa26cc50584db074d0f463a087470ec60f0c0ad838f117e047431d851313d503ce15683c302b6502c19a832b0ebe03cc3208331871e2e92079c0db010e23b422683fd079619241db83e909b646c457b8b37181e0554505400b8786020c156815b281609ec19a87630dd6021c1c48fe9066218a406d88ed089a0f2c00580f307fa26cc3248625076e3b5c8ae915f228e00c4334400b81b611341e5800b11da1d8c04386db080e11dc38889b308be3a8a198c27b0ebe55dc7f488090c5621d45f88bf519462b9a009c76309d61a9c4d2805904020c9c009432b810e4fba16bc05102090ab6a0583c30102056c0418ba7055a03641c488d8855b020460d80d9010e0e241568bbd297a0b5c26d834500b10b5e0408af902a60cec3b0901910a90ab635482ac85870eec1f342ad810e0ab426d824b18050ab60408af90676306c3b080d9297a117459c427b8432084457b424b8d2a1a5c4c980590cb219ba041c3c302b6020c125926704f6) (ReplayFast.packedGroup 6 0x33241b386bf0e1e19f411b80370d2e1ad42da950483cf19f4664836706aa1c3c38c8703046e027435f81e7006e1a5c272819883cf1afc4f7410d813a1c6c33e823703aa0b7c16d8e55003a043421341e587fa0d6a0eac3551e82027633e804b0d020b743878703046e027434b8a36813b027433e804b0d020b74258871b0e1e1c0c11b8477133a108405188e0813b012c0ea86810cfa0b74258836706aa4a3438d870f0e0608dc2e084112a823d94023809d128e245c23b82270a960c040b283192aa2294483989ef0e1a1b940f181f9066e148c2fa41d5809619f434082de821b1c3c3818477133a04320e9c67d046e10ac6a885c11331070e0408011131506ee157815b1325023e00694a08097023c195836b0006070c02c804b037600444d686950d2e1adc1a292ef06d202944ce89932a521accac2809307ce259c1cf41c38376023c025832b25de0da435f865f000607c40e141c5a742301a0e1c0110d2e1a54332899d1326024ca94958483771c64025419984fa0a1402e825e811f012c38c808e82d724ac0b54191925620d20c7c92b271105d649587be823724ac0f340f392561e12071c92b10f5029638787030401023e04787e9014a150c047804b06d64bbc079811b01421c3c38182010d6e154c23b806301c5046e05e8f4081e7023c025832b002203cc7a0870f0e06080408d86971309046e10085910c12154c35b806308222fca079c369014a023c025832b00220dac977829b246a16442c485990db2181429d834f0ec6154c23b86a70aa211e45228ad50cee074c0ac832909fe137433040e3a80a27043828a5509360ca40ac40a5811e038c05240e5838e3d02071c04b018f1c0c33740a58c9a012c04783690e06071c0e08f41013e09f48bf820315d5027e3378284811f023c1958011133a012a047c32b013e023c14287390e8209f41a987470096004434b869501e658044c991ed039a549204fc08f04fa0da47388f40811f150c1b4808f084e48d47a0408f8a861d04025808f0c762172047c1c303760cac04f827f011e242204fc65f2a2a0da40e1873906560c84a8081bb009609e41cc854b0d7e07ec19581bb03860e6401f801125de02f44bd95510f4a134c5468a510286281cac1864b20e5023e13f9561013e0e1202bc057137a3ffa02bc03d00723dea025c057138a150c02b804b0ee60cac008834880af029412280a50a86015c1a091d7091a0394063862301c61ae419592ef06d21dcc04783dd04fe51ec32081f881cb02941d240e3818e0cac0c840c781c61ae43b1836900ae0d0407282d90aa21a1408d8c33038a031a072c0a50489038e6018543210502960528543038e10aca5d801d10923d02052c08f014a01240e084f6814b023c2df804900ae0cac00886230c3a103c1b480a501ca1abc071863d0e861e6408c8b670be1039605285bf009207b4008864d01ce1d54160824d0be1023e195809680af0394047836b02ea063c1b481c7038206e438987070ee60ae402b800303fa016426581990972332c18d87c48333279c8d285810365015e1b4818f011e039438982b9038e05d41b581fb014a015c4f340a5814a12e20c7c9c502eb023c1b581750e8e1ce43a08369038e07040e581b9031e07ec0cc82bf03f61d1c1a28325022e02548f18667141a1baca5d89f508d6195c9f5419986fa16020c7c08f0382039419582032976025a0bac0e506d607541a240e5811e0dac0e380e50382072c6198f41068a237c3b187e7062a05d2072c08f0396012e841804a818f1c7c10081cd01c9023e3b1818f06d20cac9778199011e031c99f838703aa190404983a483ab1c1c46f40c78a86023c0c78c330e3e042c0ba408f8332031c0c7838300062ad450682fd06d239d4122810b05ea23ec8f18efb1fde3a5411685cd200e023c0278395278d06660c7810b073d031e0c7836906560dac97781c3039a031c085c245061e0fba063c0ad073e0664619871f0cba1b3436d8931058a09141f7831f059a042c06381d514da2d7c5b78b6b11de2d2a0eac1d517162e3c5b2905116a10756a4b88010fea07545b18a6b08ae50f20eac1d523be2d3a0ccc9cd07dd063e1b5834507dd06267c3900b05ea44720bac73f127607fc164411f8ff6047cadf416da28a408c175912882bf1cd43b28d9c81e7035c3b586970102004441740d78102004406b80f302be1a5430c86ff0f91057e0798a2d01e60204008828301ae16f43b586b50a8e10740798679096619f4469950102be265c00181e882bf1dac259867d0cf20a1413e805d2a6e3944474411d8ed61adc2a386bf0b7a0204008869513161ac2079c0811399035e20e80812b6e025c4e240b184e248ca057c5bd0e1618742ab85a480f7065ca83855280db16b41d940578e4e00da004c009159601b4004807b00ae227c0584057974e2b2c004832d172a1aa4193807b06d62c740988057001629ec10780b306ce2e5c0c28381035605d43da886f11fe57945d2407b8ede00241938ba900f64a2405780b198822d32057cb1d17522e9c05794ff174902be005931f14f501ee0048057001629ec4298ba5015e2c7403d8b9d019605da057c327135101ee31a933880af0c9c565805700db0cdc5cd4057801629ec0ad94f3174a115c22981f7174e2e7430d86210c4618d42f98275173e0e32004c00b14f6)) (q (ReplayFast.packedGroup 6 0x19bc2e086990cf21684602878b009252eca4481470c9a0fd43a481c7088a574a03ac15f00ea56143a68797156101d6a7190ff21a60724802815f192e20443be8815111e00f416491011b26182c03a910502ba171c2e4919d0aee1bbc376819080eb538c03a80e78e32029a058c46520c501d62de81c9200a434c0af82c9192e20443be803d220216bc86088b701ce02c417180ff0082418c2bb85c500ea42bc1198645022e19f409a840905890b26130800306c10726802815f21fa07248698cad092e121487f90fb0592057c0e48cad21fa434c24290fb092e32d487f41c982be43f416e91050932121c87f90fb083207243a642dd85ba43ec165878a85bb057c87e848321fe106416dc41b0e990b2e02589e081ff0bc407f910485932cfc87791030bde511c2778cbb101e206c1fb809103923c920afc15f200a310c0af801980320b068e687d5001a52c2113d4b1215d057e35f8a032182401417182f1215e441408b867d239632e43a6415d8d16434c656878d00d9048e3c988b082334294929846a8213175c2fb40e798da4df403640a7857e025c2df81092b76541c33682bf0022025c02480a7021216fc0a3840f0c9a0fcc1ad81370382039c4b4882107cd042615f8097009216fc05381092962333c00888210696164c00181dd289a193434491770d7a0d0c9eb81228213012413483e7199e0774008866d13161afca268688814f0afc04b83d70b1e042416085bf081e029c09b83f32b8a56ec08c9241293e241c3e184cf0ed226e208cc2bf012e0f5c20780110b7e029c09b804905820fb41f986e724a6313a053c2bf012e0f5c02485bf0c36333c0539489135e11d40a440a78c360afc04b83d7021201242df840f014e09fc034811924aa25cc225859f0fb2057a08cc01104fe17742d28ccf0c9a210a053c2bf012e0f5c2c78109009216fc2078011059217748c1815d00d2496c4568119004e24a418980a703fa070411342c9857e025c0ee861b07ae163c08482c10b7e103cac8837725d626e40ab8adf11ca56da162c917128e0e72160c9cd057f1d2c42342ad8eba159c9548650851b261c38a4289828e32347bc428385c642da140d00f04f70bac85b4271864e093472641b7836e207a05cc0b90be909be248824d0de9098e01e87da84b300ec01c8e9a818714e4061894a84a70a948014251824253c2127c26123063a82126c2f113b1092e22a8bf8846f025c20c81f591520dda0dccf731eb60a847eb41b78bde20ec415888b08b20fc428b8616834731e42178775103d06863488f8c80cb01941cf40cdaa7a14a2032c261000607c4130876f072601941b281a1034607d40db80cd0489068e130876f07260684032836706ca179c12e8b9f11950686342953f106d0336130876f072601941b38237019a179c12540cd8d7e1adc1b38365072608cc13080030ede0d7c0d0820106a618ec06681070a050336188856f025501961c982610ede219c0d1804b0372091411b826100960e4c0328b9f11cd0196025824d00ca179c39292a70f720332126c04b04972e7c12e41b984c21dbc1c981a3009606e42f3825d173e09841c9876f034606e42f3825d106e000c43387e1038e1e9c2bc8bcb05d6092c2758674849740342c3874100960984001917f1fde0a8c83a86632b75068e433823306ea068c465823d8d6e029434a8697132506de8ec83f90ce64f0c0db423784b2193c70e87c0828b12a486d406f846e098419389a901020044322804b034a1dac32f860b01ae092c12685930b32162c351879b103a136c345867d0cf219ec037933d037a09441278727237e0f546aa85130a72106427a8a0304a605142218471148e0cdc3ee85cb047905165ef8be715c62fac09c814484a712f492b861484a345dc3b58327033109360408011064e0a0a125c327046e45dc040828500821dac00881dd0506193448a8198846f197c193876b135200dc3548c31146216f43548a31010200440ee828311a619f435640cd819a3d020d3c1850512069a118c8ab047e15820adc63b0c7e0abc0ad89c5112216f4456422d822e39a20fbd0a71e8e0a7c82741ef84da27da0f4cf8d21720b9402f40fd828e086c07e41e783ae19eca5141d5851e094455641d390723dec24d90d6833b448c150909c829b00bcac44123810200441b783031b390436a4a900705ca194c7fd409d88021cea046c0a12791005e00b81e70e1e1c64381808d08ee33241f4808703a902360f3801707d219f4946871b03ce1c643878697046e1c0c00b89ab1326048c0a68d1b011a021c114809d199206740e9401783ce19f438d870f0e321c0c2e0810d03d23e6416e91d7189e005c04385c10cfa08dc45b866f0c720f9a0f4c0872a8e020433e823708ee264c0468123237207a402c830f2b22055c25541e98d520d0437941238246478c4db85d508fd023633e8355011a007444141d383a610a20f3c7030e1e079c23b870f0e3607a437587030e32079c19581ef03ee1a5c33e82371332264c35f80872a221d1c040832306a654320fbc147010219f411b85c1008e0f7420886bf0f8e154c95b892f09aa0f5c0f880bb232a267c4c9958d0e6617b44f78a3d0e1a560c39795850ea21b042918481155907be0f481ef07ba04020f7c71b0a8107a638c810c83cf1c640868cc90d7e079c38c83551386) (q (ReplayFast.packedGroup 6 0x83c1b38b6501aa0614181846308d203e448e87210f6603b45ae833f0d52063a111c5170c0505de2928176827b4b8c4548b931702149c0d2805514ee035409e81810f66216c2988b8b1bf621b45c3405580aa2dbc110800300420b1202acb8100aa088c5c7405593d20cdc02a8523104e2c6202ac9e909c60152111cb8104461db44f48573251e4bb42988b1917262e2c0c382d484670c046ee41bfab3e3b0208cc5890b3217ec1ad40ff85b2089c1634035812e1af435b85470e3205046fc95b7006a11c204bc021012d036607f8bfc8043093c06c80870102099402c802100f716f403d4021810e356c37180d92bda021c080824f05720994195808701b2016427581bf06e62134095808107e60f8c26d8417017e02ec08c84cd0466158c199802084cb0364933424f81b20afa123c3b905be41ea0afc4eb0d8d0366123822102be0364043830b04aa020499591f3108e107c20e83e3230622549b780192a220e7c18a424782be03643838713010e0c2c12a81bf068a0db42fc8c310c4a54449b78101129a581420e82d31fe20f8a0afc04b01b3021c1858255104e021c1858847083a0fa41f182550dc6057c06c80e9049e091c157918321b2402c75f826520d1093e04095bb2a0e19b2123c081014e0fcc18580870b7e10cc1f18ccd048d057e04394f90102021c185859d06260fa41f180d904aa029c1468377044247cc127951126de42940af83158ba61d42189c0810b7e1074207841906290366040859d010e144c18980d907c616fc20e840f062b4ba433f40d98626021c1858255051a0eb41bb91f301b10a3604095c50b1e088c639828c8627020428995c5010e04ac2c78223256e211c39c8417083a23b414683e2851f0a3c50e430b8e3202043dc42bf8e320afc1f743078c5a3faa182ca9b14c2146454c43038426159c8fc8a3e85b7100c59341e981be025c1ef83e300ba0fba02fc05f03d20bc416d40df802216fc20788f10892111c14a835b01be1d1c39c95070772107401386c5261e012c0a3836d0afa0db41a18065156a09de147827686034f6497342b187f60ac20a2d121028a3e2217cc04b173d08d606b865e80532714014403d98362fd495c8bde806300c401e8e94839308d40e442f384da2852173c03112190b7e3558842829b00f40a642d1803a0b42113c081044d0b76249850a84170cdc10541b3864e06ca126c2350da907860fd84c680bb051c326800300820b7413e805d05be004401381130f32012c126855d1dd2078439386011b39093630d862103ba089c12642df8022009c10181c1028d0b761ee8096848f091c00542db85ce0bcc7a7427587e65714533424d810200442a9827482971f443a092ea827f052c126813f1e1d05de0bb8ddb03b60d1c43742d78d2238da16acddd26be246a164c20d0a4a184c3f8872d1c1d0b1616b8100857313b42c74291850e252a138cf231cf23cb47908f310f4e16aca40919f18f1099e3de839e845f0284aa041e586de012c1b641a189164424888848521b1050620c80a6803f007c1268405202104fe1738efc8277538c21541038ede394423b8359057100e6aa68011140900ce0a3804b180900a63b5810280030a445898e7511ee00cc20785bf00720004014808707b2163c008813f083204ea09fc15d108904ee0fc823b091e0f0201cc29116260f7473a40238b6e0dda000ce7500020a441ee8b12800339d41488b1307b20a445898e75007205045e580230d4e0002011c291162639d401c81411796008c000c2010eda04ec73a8291162600e40a0822923ae00cc00088f7010e04fc2168447081e348c68195b30b960f1416a864b151d04fe0fc831d027e0682011ce75010e39d41488b13007204ec39b87b711ee008c3518479028200cc5e583b712a610040f28de1293e14c40fc86e5063a04f40d0413b9cea0a4458980390282300c35389390ec61edc23c80230ec60d2409d41418cde1adc3c583d90db6079c38b403980660a445898e75074e17043c5867b010e3d9447b8011133207e4019804b0dca04f438d8b451d5900ce1488b131cea020400882712b6e18c401983dd074e26cc3c54033ab6e1d1c3b58291162639d401994d1006b170433e81c2806739d41488b1307b208a41388cf70c8a00cc01c80351dc6099c7778ef51dd617342d785e311021de41488b131cea0f740a08ef0806739d41488b1307b20b1416d8291162639d4164822904e233dc32285cb00663d3c7a583dd078208bc0a0848f0ef2106444082dd0b521782019ce75045209c467b80331dfa3be41bd8f090d7e25ba16ecf0d00663d7a16dcf5700663c1a164cf5d00663c2a162cf0300663d4a138c6332b6d069e8fd87f5034d05b6138816c85834294282921484671aa44cf42278c6e18d4a3c41c98c0a26ca085c10b12ad06468c1946f089905761ad84490cf619f409240ff88aa3092058c6e5026602e203ac76d175612cc62e4019a00a01d488280b10b8200647c084ad01cf19f400b8698816300647c09005095a0064501900521a6057c2278f810076440403688110efa039c0588279061e1b5a073c15f07d101d61d1801980320b048574019a00a0bac882900500ea006420c82e301ce430200cc01900ea03fc16d90fe81ff01d4024822701fe04d6025814681ff01d42e086990cf2144c80282e32182) (ReplayFast.packedGroup 6 0x2f840258c1f114e202441988750682117c54e8bcb074e509445f8c170a26250ca6983af273e2fdc1f58aeb01960b0c21d4015953a01c419d8215002a306c8b888090f42001c04580352be1025e0258c1e8117136c0a189430b4e56c4af3954b073d00d619d8a9d002a08540388c1b22e220243d08007029e05542d38c10802b04b459c801506762a7410a80350f3e201c1c54035953a01c407881df041500560598a9c800f2a745fb81f9246100060038001081e025a003c419012d000600380d70846001c084801504fe188404080110ed603841a18ccf03ba0004055804b07ba226c4884015800e04240ee834101ae02ac99e81250096020413c946707ce025c20781410d7e10649758189027a13f2000c12527ae0054045800d000e186c14b93db050e02ac99e804b034a020400881090c8a098430581dd199e025c0a0841906ca35544fd8ceb040a03fcadb800127ce09fc3148019061a0f7448880350aee220444387cb0f2a2574193819102b20e2c400880323f61f5c15582a9016e03ac15a8eb1215a0ba47be4125a2ee001a07fd1770ed60d0412f40ab82120d0c1bb8623000f001c00c40a7a5ae4bac1b64007812e008420785bf0022029c0848007015610641dc80ff07e656ec3dc814111ea1d3c0fc81e908960b6c09287d927cd03fe0558097004216fc008861d0ec60d243c48b088157025c1eb84db000e008405381090d7e07a40fc832706820d0c05c81bd03c604e41c58731100a1eb40bd815326e22f042288bb8800f03fc04b8021081e16fc00880a709d634b40eb8c4f09a20f240f981eb03f607e420c83b9083a001c047824301561d3c0e4813681ff03fc38c87b881ff025c27580210832029c0ca81f9012e0ea416580fe832b0f240f44191848a1afc33b40a78042025c7b28419115210740538191043e064e0e7819506dd06467b28236823b15e41cf830f0fc20bb43e641098572042400c411580ca0d12084c09702120474322840f083a106431181411aaa04541c993390106000c48c83d70d7e064208ac109012e107420c811d0c4605044ad840f022a00840ee8d550c3616fc008876b2b6e0384319819327ae0dbc0ca82d306c5064e04b85bf0042004400a81930b2a1e0467589b1144106460c88270823b042408a8021012e16fc008840f0096189cae29507028237841dc841d08320474049851b073e4bf4188411d91e21d5a084c097083204243118141023a0eb47c3862304ee0dda08ec109022a025c207841d073e460c08e899b1da61e9c00a953d032104760848623141d042608a8021012e106408e80930dca07e41cf831702121dccae2831d0fbe149c188411d8042025c20c840f0f7a0e7c1e981a90e8e1ce43c480df07ae04720d4c115012e103c3de839f083210744b884470fa20f240f681fb098228a208ad1770006008404b840f089607e4049839f08320ee420e85bf0f4e0c440dc804b0dca148c28e80b303522a94383897f12824e7c0c88ab5022a177a0dcc44b002257144b58a6f0a35068e28e80b31549064630383830322400c80081a31fdd0646303829f020223cc04b8019053e10642079097211e426414f8273013242341eb95790b1e156c53a418f840e16cc4dd413d803217442f280ef13b60bd477d4133828e1e1c7bc40f9866e20342ad91c880c3095c03081908147028ca924083810603e419f83430042041c04b841900ca00641e980ff00961c6408ec147075103fe04b81410f720ea2041c0f906860cfc322862300ca025c0a0808281f3503c07c821d028d03e632d81ed01aa008400883ef01f2186c3cd40f98b7a065c4b5876f117a066206ac04b0e32051c1f740cd9072074c86c40838106035413b408380aa035400180cd010603e41d683e9127e02047e389811d1a03bc77980d7037103e606680d500aa000c04186bf075a01547c3854509de047409980f91eea3f04a30881b101e03fc04b8509114a3eb2099ce8f1cfe3a242bb948328c10476209865e81f315dc44388171b0a03e407f8f7081f303e407fc41b0832176a07cc0971f5e0a847a840cd8aea0152041c083067e041c27486b90199020e07c80ff22ee08d432f93d707f2000c040808300320eb446e898081ff24e436186970d6e181408e81c309ae11b414b40f98d720cfc27580cd87261f1406686370a51035602a876b06ca03fc06a9287267d03564bb805501f203fc1b58365043a1dac4d4833f01aa04cca7180a68267035c04b840f0b7e04ccabc81571c86301438083b907d904ce35f824481ff197c02a40f9a67a0152076ce811d660ba474a40d581fe154202ac0d5158e2e0402a8b5d02a60cb4a898b8f01da2dbc09e8b190a7e03b45b780d5158e2e0402a8b5d02a60cb4a8988a9171d03b606a8ac7170201545ae8153065a544c5c7813907121d6c0998a11068a2c6426d8f79039650a202acb81158e03540768b6f02662c6402a84ed01f104ce19b869102724fe440287eb05f620243dd852712ea0a94a6a40f980aa1db456380d501da2dbc9fc880311422e0434894290a6a15c2076c055044a47aa02acb8f158e03545c0852110f2202c9fc8b6f10de1ed402a8a7705ae03b45b28365163103b629380b329a903565c9804b158e2e0458c80d516de19547b28b8e81ab2e4c0258b19170204f45c78523269a2b1c099805514ee)))) (q (q (ReplayFast.packedGroup 6 0x2a6c10a8a1714360cdc33888011006201c8fd88a1112e008c004862d019222ac90d823f051600540258c1d1182184c25a889d0b9a0e7c5158c150d9e1ec42d5868d0b0900563af8a9b166e1b244ff8015003612d460a851325b1008e011800700162f7c3af8a9b15ee0cdc33888091066200410a8379142e286c0128155006a07e401e8bf50c561fe417b80cb1126312421e83bf0b52024401587ed01e63504440881b0eee062cb1040358c824a9401186a9000e002c5ef875f15ee0cdc33888030fae0a4c01a93c3040100d61498287000e1d8c60e8613055208e45bf824906822bfc4b2402595ee303c01284eb2b61008e0058bdf15ee0cdc0118c0f2bce0096003800b17be1d7c54d8671101220cc0fc803d17ea1fe40658893189216a43f6885080472bdc5dd8153000e002c5ef875f15360cdc3388807112e200c45087d7100a1fbc40086a12746507c11f802500462cdc105806b00e209fc5bf4023859a2f7c3af837906d2307401a8c150046252a01ac6cf01c618ac5fa852f00470a1c2628613004500960038a9b274a12d2011c2eb0551005619b8812801753cc00a838915ba063c012800b012e051c1c48add000e2cdc09880231ef231041968b7f17762264004862d0462051c59b838915ba04c40118f7918822dfc1968bbb11320024064837f0d52303c0aa876f0fca046c0c28187179e305416891db0afa385c42b83670bfe2e7c1fd8642801700540a3802529e60e2456e800b166e04c40118f791882022c5bf402382620d0c0118b7e8017001ca798015004a00d41b3800b263e4b1404580670759002e59d92050c26144c005812a806b051c01a808b00c62c5201ac035000e0e2456e8457009a2eb4098832d02a63de43ce80aa809b001c22b875d07122b740c28131124a013428980b5070201c40458b56816b0e2456e8131065a0b3c7bc834300463ddc45a8b7c81570d0c5b04035867e13ac4894025800e53cc1c48add002a063c54d8a6101562a7c3c38025152e00d416481650b4e07e2012c52507122b740aa84e129c22c1c620887110de1eb442787b5114205e40c080251c8a184c015872b0e5a1a3c15686e9097d02ae00a8147006a1584728823f002e042a01ac38915ba29f41968133068604545384015843a005401a8097800e01de22b801880cf0e2456e8071000e115c3ae8c4122de304c031c4eb04c21dbc03188bd022900d6a798ee916fe1dbc944833f0229005677491eb00ca29c2005d2d725b20fac03b8b2a800f0054003805500162a7457c8921028e008e03880031d01001e00a800715f2008c033832d126a2ef2011c01516722be4003876d00162a74059800106862f8400d851300461afc2b64007802a2ce40058a9d0166082460d800717c21d84ae5880510121eb43dd8af9124203e40d581db2625001e04b8c1f1836005459c800b153a02cc1048343016a2be405b800906fe0324045803518220554033800702d60d9c05540b7868600540338af911320cb45de40b595f2005480c40979836005459c800b153a1bac0bb80b5016d018610e876f1dd247ac944811500a900d60458142802b00640968c1b012e2be4030800b17c2005402a80350ab207e41c880c1100a144c28b884f182e308c1fd8bfb1822052c0aa84ba8183002c00a9257006a015205bcbe100c3002c0308ee9068653fc0fc80b700cd0186a79805500162a7457c8071000607e40608eb5067e2ef44f2800900c223aa060c00b064e0e5c0fc80b71882015205bcaf90ede0c9c8f481eb0b4e30440aa83970286306c9448921065a001c5de806b121502d660f85250eb2002c54e821715f24fe449e81b5066e20140ec80ef0f5a3a0a003caf900162a7410b855902f21ea43d587af0f5a1ed43cf800710e2212c0058a9d042e02d460b8223183e012c59c891f0a32061c3948565035a03ac07940b590e2002c54e821725ba0fec004837f019205d40c18dd7183e2c1c3018b390a26052c6118bfb09763042055c18517a1019e0a389211ef1002e07f80ab009602ac05a836f0a72002c15780c3285a019c23e40ab86ee2f8405a800b26561b6c29b8c1b273e4f4c40091fb016e2fdcabf8bd100ce02aa05bc53725b20db205acbe115f2305c1958b39016a4cac60d93d310121eec2bf40b5982e2ce40c38be100162be4108837f143e307c1a693490466147c05a880910024cdc3dd91fb054606bc9a881290efe0544067811a8157002c15780ab053a2132055cbe10a2614c460d814324ad019e07f8067010e02aca9580c08157002c5f0806707d60ac45fb80d30c5e144c0788c1b0156119c9e9406780ce14e429b80b680cf03fc5f0800b05622fdc069898f00ce03c496b8b3918362f449e981a7100103fe110802101c3021c16240b78042021c05b83768183021c4c7806701822f8407880e1183503c627384c281c32ce457c91c1101903064c7806700160abc11081471242030426d941d00aa1e0c5de878f04823daa060c147124213ac7e840ab8042021c4c785130ab6157c03380ab016f088416240678042086ca5e80c100ce37842fe81fb0856091c2f583b707ae1362055cbe115f22ce419b845c81170d0c4a4403589b6084c2ac8143006a012c045832b03f1022e35385a72a121e2c13540358ab21b1c1d383430682117c01a894303f100d636383270686) (q (ReplayFast.packedGroup 6 0x5ac02580290e3222540918018808b0004022871900e101de38c90a4808b00a400d800b0022136c305820d0052006c00383090e3a05ac0258077010e030492b842307f6057a00dc71d02d6012c38c8894802300a400c80490022044400d80450106072c78b40838052012c1f98d18808b00a402583f32b8a06845d980cd04a2065c08289d2803700640148011022201240418417083e04f40d08bb3019a347c0cb80450035020e00c80290022044400c802901060454084814100920f7c04581a11766065c33d80af02c9022e01480010c16144c38e81252692200c45088a30b4500460418019009200a4305801101160684003801508ae021c10c80ab0d1616f438c8df92b8a02ec04e861f0d9e027a045c0010d8e000438e808a8023020c014800100221c7420983f30896346c4a187d108f248fc0f681fb0a7213042c183728023000436380290b7a065c38c8df90cf617ec00888f482d7012400c40fd8d4e03f2067c0cf1f1104be33c812e829b1a9c186810109d607ccaf4850f03cd033e1598018804b098c0a6802481630264836401b8036033a026c01b01610046008804c8117004404541198022046200ac01b0029028e00880a28047006c0114133803604ca005c01b00150596008827482c30044123415f80360c120aec01b03d1056e008815c82b3006c117408d803602320aac01b0f45054e00d8ab082a3004411e409d80220272057c011015d053e00d8554818b006c062414b80221b7a0a4c01b12d9050600d81e2827f006c15d40b9803602e209ec01b0d0104de0088692825700440cd4129803612c2092c01b0639048e00d846e8237006c1e9411580361b92088c01b03f1024e00d8092821f006c3c3410b80360ada084c01b021d04160088cd8820300444d240ff8022268207ec01129e903ee008899881f3006c9e440f380362962013c011004d03ae00d8a7281d3006c53640e18036296a06dc01b1541030600d8a8a817f006c53040bb80362a7a04fc01b1531021e00d8a828103006c551405980362a6a028c01b14f1008600d8aaa8023004400dc32b010e008400d8255108e50741bb8703002e02ec9b7827f10ca563404f401b804203fc1b683770dba17e41a2808726de211c00d80bb073e56343a2401b81fe0084423940b0036006404080550002014421a80bf026203f40748f8a8037016442380210176000404380db0036105420d81110f7a55ac4ac807d0e36538c2dc80ea8037021ca888059004200041a2894d0d521d8c00d85b680b3502c557884700b2020402a80ad00420004193801917222c6c5b8893308a201441ab917116f22e34404956d10ea0f241d680b50acd016607f817e8043499c04381010042016411080e0817f020402a8019157a114456240598042021c02881050032502c04085330182008405f882700aa021c02c84db03d606fc07b8a3b0e4e1d442e789c9090205bc074c64b1f11030604380db00b217641f183cd0796008405d80bf0182096c12e85df27421aa416840c1810e03a41d080c081e3032c02a40eda23e4484378911881d703a402788c70ef6371a071c32915ba0cb45d840df8af6204206bc40d201503563258ce281a706dc63c40498052008402440058b760012068cef5054a3f6a067c01110c64bac25840cb8052197a04cc2fd02450176010805c80df0f8c575805f80060f8a014c1dd00be186c31080010052000c46989a2805300a430d8081002200044af879a8053017c040864500020f8c1ef800300ba0984014841709ea02640378f7b1efa1f8c7c44099a17a43243f190ba80df01bc177900080df032c3f182ef201900a6311800100521dc41cb94aa8053017c1f183df00060214000827d00fe020402e81dd0c36188c310801101ae1dac0148903084632d4a5980d1148a01bc28140978002257a02fc001005216fc073805e80930124033c00101a901261dc8419083a019c02488a9043e02640c94067883207d4024c55d081e16fcadd841900ce4bac20e81372a0e025c3e8895b00920266a58805e812f07e418e851b0d2207da033c4190b7e56eca83840f00ce04ac9ca873c80cf16fc2078419083a017c07d950700020ee403381f912e21b1a033c41d08320fcc2df95bb2a0e103c000806712e21a1c3a740678d8e057c1ee83d711ea02c43fb85631f6e125404c8fbe80bf000403380cf012e017a067c067019e04d42ae40cf8bd6106403385bf000205b405583d7081e1074010801901be04fc16e80cf11523d9409b95bb1b39033e0fc851b00961b9428a81a28157000436340678032019c0248149028e56dc11383f480cf1074000805f199e020438c8b9f0ed656dc68d80ab289624bc0b080ed03e2291403380ef1061032e1778ffe806f00dc3a381610bae06ca031c1471ef2004e03180128187184c5c840c180fa55ac4ac82f32b0502de13689fc816b0b8419c84e30a5502ae000815a812f32e438c83f28123223c369408b980a1e6c2ae407187de473400f40679e360b947724063827254d2026c59907fa110201ed59d1e9900d652a851102e25012012c2591ea1005600a804b004500560058bdf002a30745e78a9b000e571c30980090ff24e845fa4023800e002c00a8bcf166e1b245ef92d310121eec0c28a9b042a06ac0988af680372674052401595ee001c0058bdf0ebe) (ReplayFast.packedGroup 6 0x1ac03d900f013600bc8b3911f00be43ac50086e880bf017c88a806b00660a14002918b230651fc35492a5057a040c065805f222a01ac019828500f6403c04d916707ae23fc27590dd0032280408d8067261a1cc4074405f80d600cc26d88b6806700cc891800500f63d0488f8f2f140202dc02f4033806601fc88a807b00d6459c0028f41010a021c13f8135173e093415e8068810f18140a3864d068a0d9414d40858bd646e41a0814725e6055a034c6050c9a0a62019c07b201e026c0359167223e437465d8f4110221df46a090eb0066448c015906d00d202143e19182810b0d7415e866e80d3403c04d90dd197601ac8b3911f10221df46a090eb005641b403485dd00f63d040f2917f1ce2165c482825c805701ec797806b22ce00ac88f408380b65322019d00f21ba32ec408877d00f63d0488f8005050217a4019407f80f6447c00286bf22463d04a71911b00fe4374251828100b608b4058869a80ff001435f9123201e09a413d407b99160012037cc8b1e82016c0f2833f0d35018ea58828080c300140308c8b08550186a7180048077445400c855b21d6443424184af0196303c59e8110800b447c7c588290076459c8078061007643747c580631d86216433e807b00fe10dc09e81a5000a01ba03fcf8b00763b0c016806121ba463c836407b80c2018c01d8ec31e5e016c0158c3920d901de02d8c3880df1afc88a403b8076018641685c1001252cc42c403b9f16018488a90dd093e00ea030cf8b00c6018435f912280cf032c02a80eb08ae2e1201dcf8b0076432c177900e8077000c7c5803b04f2447c807906d078e01b2032c33d03c9018e8078f8b05de432a030c2f5201d017e1408033845a41b2015c5cd0056399c86e4027ab06009c0688f49031a3cd2013c1531f11004605c80270066012c09280b900223de47c583370c2601840a0405d8022045404681310111016600180850172009c00880bd039a0444066813907b203f47c280cf0285010e013801114aa00ce09c8110804f010c35f802707d20f9ca5d81470c9a5224019811302c20be41ea404380ba009e3268003008201fc013811300861afc1ee8011028e00cc37c80c501ca04fc13e4043808201ac05c81270022010c193944f028e000c3268033038e1be402585c1024a01641a1817d2a420502021c011008616242e081470c9a322c37c40438006051c7748147008248ac02f80090022071c0e581c10086023c213803308150176142805c80bf5234a239197026e14e41e7939f01f9016608884db0c9a02e401984e309be052c06c80da809b192c00fc28503e203c200ac7230bb612a463a4009802a013445b801f06861adc026801b06ce22f409a800900960544052952900ca0a3c044404d803e005402581350d7e005c48281f104ee3de47a682e31eed007e00a801f0d7e0a140f881350d2a1a5c02587030aa6005c0dd81d5006e3de200fc015003e01343e183e6809b007c00a80171eca04d40258059068a0bfc02684fb073d016600a8135009627cc0f8804d82ae07547c2401f802a054445b4015802a007c2a983dd0e36002402581010e2e051c08f401f80961c6c34b869501f6005400f83dd085604f409480a2802b005468d871b002a0024025814700b2033434a86970376233c114804b028e070c07d806b00120f647b2834504c2006405c804d022a05047b18f7d03a2082a02cc3430005005606380030d2a1a5c37986a92456012c3b180150332357407c40158096051c38d86950d2e1bcc4f9922b0012033400d83d900ce109cacb87f280131c0c3b18009001611dc071800b0e0600242a98763002e012c7b282010d4e19bc23b90c5028e0a2403181330a023de48b8813100be2014404880315e61fbc3dd87d7274654ec174805908e602cc57a8291054d00267b286970d2a03ec381806f001606ec0e18007001218a40258aaf022200543ae807700f6461c18380bf10020324a1e91fb05460ad203dc75d0a264b4c404883300f6057c060935307d6029a03dc0c913fd01de34a86970386001c00a806f0a26002c0dd800901f6007c025808708b62f4c07a8b0518920fac1dd814d0a9d01be00586950d2e070c00380fb00de3d940888015258a0522037c00b0d2a1a5c0e18007009602fc5928e051eca2cda033c6a70fa603fa005c0cb0015017ea938ace80b32b5c0988b20808b07ac0f0402985720042011c2eb1e35007e033801900520fcc00f8d050572049408880b9028e037200fc06700520fcc68295c50032012400d8001025a13ac092811101720374920864d29124dfc037811729c609ba00dc58f0023006400d802302d60044022805900be01dc1e4802907e601ec920846b0826000400f81cb022e02540b3854480f7006c0b5805900be01dc1e480230022011401483f3214a4854160841308fa48fc23c844b003a0484a6993d706c60dd203bc059000600a4000805d83e2024a02cc011003601140b5800100b20f8c02e83ee80b3025c0084023803600a41f980110002008c00c811100b204ac4af811104ce046a02cc011004600641ed80290002053c0f8811a8047006c0118018808b00a403d4023805204440ae81191bf1006e014804b02d61c740228083003602cc01180591e563c7c25187191e610166025815500ed006e022801b00b1011602280838e3a))) (q (ReplayFast.packedGroup 6 0x4a241cb8009000a14cc00a828501e2184c061805117062c6c51192c4802b3d0400980070d7e003435d92890012000c411837506aa0d747288553057a0662006c0070012004c35f8f410e0a230ca548553002a0a1413e958d00d2003400e80a907b600e200ac1b3057a00da003c001003e00540028007001500563a98f41000a52a4015801f000e19ac53182451192538c1cd89c101222052003c60b14c6001c01684a329c6182c4e04007805a182c78b9215002a008c00384a91d02182c43e8019019e179421687fe800f182c90a80151e2e008c0a28f7b1d6e006400389cb2176192c0b78064805b182c3a9402387b60a5443e401b8aee184c0d840138036007c002800114c63d04a0280130e0a008c77d802d14aa05cc08680b301c2184c032402d803e04ea011c0130e0a0bbc52a8005054a0b8c1788f1b01061d4a009c01f14c650140008023009e295424f80050026000c01a80168027007c53180050cae5014011804f14aa127c724806d10221df4009802e80471d4c0028031005a0a94011402d806200b47fd4031803e004c5319405006200047a0806f2952194c01a8960805b1d4c01682ed29c62952018c753000609840d88e488027007c5318005280a00c43a9849d002500c60028613280a013c52a849f00bd00be13080330b1900b600f842a80573fec1528f1a803f007c0158511000a006472480070062192ca02802f079200b4077806500aa137c02f402d803e3d0401781c500b600ac003802d14aa013c464402f803e00ac0028007280a0064724864b0a2200bc130804101de00b452a94e3084e17ac365404180f2017a017c019000a007c015802f1c92192c01880070a221ff407887a701de01942f58034805f00ac00c801f005e00c600383e6805f00149f38e49073e192c078402b803e001400183d9104209847248019005600bc4b182af00820a9480080311fc501067908f110063504c633402f84a63c8a015c01900560a947908f1100e6319a015c0191df640040298fe2803f0064002801f07ba0134724401f8032007c3828f41280a196c9f28295116e208c0158173008601ac52a402b8cb64f9414a806900ea01ea00bcafb0027184c02f40018002049c00480630002012c0048081021e006422b801325c61d9c29e85b68003012c0a380011ef200ac7a682e3002e3dda015c3ef0003000409a8a55026a00040028f8900961bac7a6823b04720a847b781591ef6033c1d840278176017c5f192b917f1009603f805e8043001c2998021005200140038019015a03c407b864b201a0bc417782e3004d008614280078002001400c80070042009474a8fff201a00c432582e71fc600ac130920100821a2c017824480831afc808402ba01a01247ff40258002001400c802b0c96001c0208025047203c413f8049148e298cac0830f1369012600080050c964844408877d0aed00ae02086bf13a100861f180078d7e000400380211d2a3b14015892280430004003801907ae02140208efb201a4044077804900be1a4409a8020810b001c0428efb1e620bd47724085800a006407780851e9a403480890010092273c02f9003094e035a042c2a500090046065801080bb032c02e405981960162021c0cb00850206065892080f7032c05c407781960442034c0cb1fb9019e065814280cb032c079405581960202010c0cb0041013e0a381c70d7e00047a0814703821af435b81ff040613c4a5d83e8805b3ca47968e79094200b40338f11009e07bc3c88f31103222c40328f1e805b3cb424f8f1f005a01dc02a402d9e5a127c78f816b000a16a473c802d073e3c4403484b680ef1224793860f134e3bea033cefb05de0bd41748f1d1e62006c78d867d00ed013e1cf8f11009e26fa032c5c11df6039c4d3400780f6007c0428007201a01044e84007819601ec20d8019003e0004002864b00ca3b1474a8ebf00823a04253800680cb032c03d8019003e0004002864b00ca106c20885b107ae001c0338089010e40048738041094e3df2044d00321e601042538f7e810f192c2f78c790df6185a033d0f90af222e48764065819601ec20d84110032007c00080050b6203b4325806707ae01940038691234243e4069911c810b0f7403d407f849602ea03dc41b0196006464583a9000e01244e8401f803e1b1a035d2f3028d007e1ee801f00aa4324178912080ab032c0f8828500aa01a600c80498092192c002401f8032403402480050c96007c1ee86c680cf3b143788ebe80cb43b437890e680c700041f7403ba2420fbc031803b0dc215e201dc0cb000200ec002406387de40441228001000a0a947988001033a26d41aa806480c3032c20d80190752192c003405f8196001a020c04107ba322c41083db000200141528a6328123c841158f1080830004645802a80770154019c64b003100ae00282a500561d4c35f80831e3a0b8c78d402b800a0a9401582f11e3900ae34580052812144415288c929c62704002819f04d2016c329822d1e3e1a6c27980991e210016019900f000a00ac76180410076448c35f90cb05c652c485b403b80563b0c002804100c500ce0158ec30066437401d83d921d500ee00294e300664374002803b0bd6443201dc46122360eecb2b803a80670eac030402f991604ea015c005201e00cc865802f20da00ac1348282805f) (q (ReplayFast.packedGroup 4 0x4e7400c813d06ea041c4aa88571c2e4d9c1f4805d00f500260038003191600140008047001a1c2420d85c1180a52cc3c596570cee006400484710142192c0a58066801b0034003400b800e000c6458005007a1c3425289588013001c0018c8b000a00f424d870c8007001c00480710032000c0038327015a0014000801700be184c3258647004a02ec4578c1d025a31cc0b18b3b1832304c0c392b480070024001800719162742001c4db000e322c004800500c229040058261073e000c08e83e48017015c1da88110efa006c01d40098026001c00280010032004445b83e9064e1704a59812f00be002c337864b0012367432095008023001c6458013003a0f7c00a800304c2006402b801f000e023400c800500024bcc21280111cde0f2433b80b50c26019a00fc0052b06256406f806c803b001c01f8019000a00041ec84110b82322c02f815b0c26009200ac007007e00640098c8b002a0f64208841b0b82056caef8076802b20840038c8b0006098400c8057002a0234979842510fe016200ac0150009004e35f8012802b560c4ac80d500f9004e0098007001a00140008533002a14340784015800e27bc0a98285011a05a42124013800a000400b805f0c26002c19b8be2801b0f74010400980be184c01340078026001c35f800d0d76) (ReplayFast.packedGroup 2 0x148007000a000c64580090002485401d82451482194c254803c8003003400480070006322c0008c050d6a1aec008811f0016011427581ff10be07f470b800f02150046000800d000e10540e6939d027a0dd4a7984eb0a8a385c42b400d8012001c0018c8b0002033478b8415039a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36375 : (runProg 6 (evenMask 217) (s36375,get4 s36375 0) p36375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4634,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1905 102),Z5828,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2739 113),Z6568,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z179,Z3793,Z7366,Z179⟩,⟨(R (R Z1020 u82 82) u116 116),Z4851,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2135,Z6030,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4052 u76 76),(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),(R (R Z402 u88 88) u104 104)⟩,⟨Z1355,(R Z5044 u76 76),Z1355,Z1355⟩,⟨Z2319,(R Z6170 u82 82),Z2319,Z2319⟩,⟨Z3209,(R Z6907 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z591,Z4318,Z591,Z591⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5295 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R (R Z7231 u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),(R Z4662 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5853,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2791 102),Z6611,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R Z7458 u116 116),(R u65 Z226 65)⟩,⟨(R u22 Z1083 22),Z4890,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2152,Z6068,Z2152,Z2152⟩,⟨(R u63 Z3037 63),(R (R Z6761 u82 82) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4104 u76 76),(R (R (R Z7565 u24 24) u88 88) u116 116),(R u65 Z450 65)⟩,⟨Z1390,(R Z5131 u106 106),Z1390,Z1390⟩,⟨Z2360,(R Z6200 u82 82),Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4360,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R Z7111 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R Z7279 u82 82),(R u65 Z63 65)⟩,⟨Z922,Z4718,Z922,Z922⟩,⟨Z2015,Z5956,Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6656,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3884,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u102 Z288 102)⟩,⟨Z1174,(R Z4931 u76 76),Z1174,Z1174⟩,⟨Z2215,Z6100,Z2215,Z2215⟩,⟨(R u124 Z3116 124),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z481,Z4160,Z7677,Z481⟩,⟨(R u124 Z1429 124),Z5183,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2390,(R Z6230 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R Z7020 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4468,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1785,Z5640,Z1785,Z1785⟩,⟨(R u113 Z2575 113),Z6428,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3462,(R Z7149 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R (R Z7312 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z970,(R Z4761 u106 106),Z970,Z970⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6692 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z4006,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u79 Z343 79)⟩,⟨Z1287,(R Z5007 u76 76),Z1287,Z1287⟩,⟨Z2249,Z6132,Z2249,Z2249⟩,⟨(R u127 Z3163 127),(R Z6884 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4208,Z7833,(R u79 Z555 79)⟩,⟨Z1492,(R Z5251 u106 106),Z1492,Z1492⟩,⟨Z2469,Z6288,Z2469,Z2469⟩,⟨(R u63 Z3274 63),(R Z7052 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4530,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5735 u106 106),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6484 u116 116),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3539,(R Z7173 u82 82),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4648,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,Z5834,Z1917,Z1917⟩,⟨Z2750,Z6580,Z2750,Z2750⟩⟩,⟨⟨(R Z188 u76 76),Z3800,(R (R Z7399 u24 24) u88 88),(R Z188 u76 76)⟩,⟨(R u22 Z1025 22),Z4858,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2140,(R Z6036 u82 82),Z2140,Z2140⟩,⟨Z2961,Z6740,Z2961,Z2961⟩⟩,⟨⟨Z406,(R Z4064 u76 76),(R (R Z7553 u24 24) u88 88),Z406⟩,⟨Z1363,(R Z5050 u76 76),Z1363,Z1363⟩,⟨Z2342,(R Z6176 u82 82),Z2342,Z2342⟩,⟨(R u94 Z3213 94),(R Z6912 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z630 15),Z4328,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,Z5303,Z1606,Z1606⟩,⟨(R u113 Z2526 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R (R (R Z7092 u24 24) u88 88) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7252 u82 82),Z35⟩,⟨Z811,Z4676,Z811,Z811⟩,⟨(R u102 Z1975 102),Z5863,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2806,(R Z6619 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R (R Z7489 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z4900,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2156,Z6079,Z2156,Z2156⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6767,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z460,(R Z4112 u76 76),Z7574,Z460⟩,⟨(R u26 Z1395 26),Z5144,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2369 u38 38),(R (R Z6208 u82 82) u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3236 63),(R (R Z6954 u24 24) u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z689,Z4426,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5493 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,Z7132,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R Z7285 u82 82),(R u65 Z70 65)⟩,⟨Z948,(R Z4733 u76 76),Z948,Z948⟩,⟨(R Z2025 u104 104),Z5968,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2865,(R Z6664 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u15 Z308 15),Z3930,(R (R (R Z7509 u24 24) u88 88) u116 116),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z4936 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2224,Z6106,Z2224,Z2224⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z6822 u104 104),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4170,Z7754,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1464,Z5189,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6242,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7035 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,(R Z4486 u106 106),Z715,Z715⟩,⟨(R u100 Z1796 100),(R Z5680 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2596 49),(R Z6440 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R Z7157 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R (R Z7316 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z978,Z4771,Z978,Z978⟩,⟨Z2096,(R Z6004 u104 104),Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R Z6702 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,(R Z4022 u106 106),(R (R (R Z7536 u24 24) u88 88) u116 116),Z353⟩,⟨(R u26 Z1296 26),(R Z5030 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u124 Z2274 124),Z6140,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3175,Z6891,Z3175,Z3175⟩⟩,⟨⟨Z569,(R Z4226 u106 106),(R Z7841 u116 116),Z569⟩,⟨(R u94 Z1536 94),(R Z5261 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2478,(R (R Z6296 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u127 Z3294 127),Z7063,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4538,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5740,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6536,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3563,(R Z7184 u82 82),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4653 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1957 102),(R Z5840 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u22 Z2766 22),Z6588,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3826,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1039,Z4879,Z1039,Z1039⟩,⟨Z2144,(R (R Z6046 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u26 Z2984 26),Z6747,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4080 u76 76),(R (R Z7557 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1370,Z5060,Z1370,Z1370⟩,⟨Z2347,(R Z6182 u82 82),Z2347,Z2347⟩,⟨Z3217,(R (R Z6918 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z645 79),(R Z4343 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5309,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2530 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z7097,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R Z7256 u82 82),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4684,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1980,(R Z5886 u82 82),Z1980,Z1980⟩,⟨(R u127 Z2834 127),Z6628,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3875,(R (R Z7496 u24 24) u88 88),(R u22 Z259 22)⟩,⟨(R Z1150 u24 24),(R Z4913 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2192,Z6087,Z2192,Z2192⟩,⟨(R u127 Z3062 127),Z6791,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4130,Z7626,(R u26 Z471 26)⟩,⟨Z1400,Z5169,Z1400,Z1400⟩,⟨(R u102 Z2376 102),(R Z6215 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3241 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4442 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5601 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z7136,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R (R Z7290 u82 82) u116 116),(R u1 Z92 1)⟩,⟨Z960,(R (R Z4744 u76 76) u106 106),Z960,Z960⟩,⟨Z2038,(R (R Z5976 u24 24) u88 88),Z2038,Z2038⟩,⟨(R Z2881 u24 24),Z6675,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3980,(R (R Z7523 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1273,(R Z4985 u76 76),Z1273,Z1273⟩,⟨Z2236,(R (R Z6114 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u63 Z3128 63),Z6842,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4180,Z7762,(R u15 Z517 15)⟩,⟨(R Z1470 u30 30),Z5219,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6260,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3262 127),(R Z7043 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4498,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1800 100),(R Z5690 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2608 49),Z6454,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,Z7163,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3760,Z7331,Z158⟩,⟨Z985,(R Z4777 u106 106),Z985,Z985⟩,⟨Z2121,Z6015,Z2121,Z2121⟩,⟨(R u49 Z2929 49),(R Z6708 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z374 u24 24),Z4030,(R (R Z7541 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R u26 Z1303 26),(R Z5035 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2300,Z6155,Z2300,Z2300⟩,⟨Z3194,Z6896,Z3194,Z3194⟩⟩,⟨⟨Z580,Z4236,Z580,Z580⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5267,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2503,Z6314,Z2503,Z2503⟩,⟨(R u127 Z3298 127),Z7072,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4550,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),(R Z5817 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),Z6551,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3577,(R Z7192 u82 82),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R (R Z7220 u82 82) u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R Z4658 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1967 102),(R Z5846 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2781,Z6600,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z212 1),Z3830,(R (R (R Z7408 u24 24) u88 88) u116 116),(R u1 Z212 1)⟩,⟨(R Z1072 u86 86),(R Z4884 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2148,Z6052,Z2148,Z2148⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6752 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4095 u76 76) u106 106),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u65 Z441 65)⟩,⟨Z1381,Z5070,Z1381,Z1381⟩,⟨Z2352,(R Z6194 u82 82),Z2352,Z2352⟩,⟨(R u94 Z3221 94),(R Z6939 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4350,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,Z5450,Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R Z7104 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u1 Z43 1)⟩,⟨(R u26 (R u22 Z875 22) 26),Z4700,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1998,Z5922,Z1998,Z1998⟩,⟨(R u127 Z2846 127),(R (R Z6644 u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z3879,(R (R Z7500 u24 24) u88 88),Z275⟩,⟨Z1155,(R Z4924 u76 76),Z1155,Z1155⟩,⟨Z2204,(R Z6092 u116 116),Z2204,Z2204⟩,⟨(R u124 Z3107 124),(R (R Z6798 u24 24) u88 88),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4144,Z7651,(R u26 Z475 26)⟩,⟨(R u26 Z1408 26),(R Z5175 u106 106),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u102 Z2383 102),(R Z6220 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),Z6999,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4454,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5626,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2550 49),Z6412,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,Z7144,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R (R Z7307 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z965,(R Z4748 u76 76),Z965,Z965⟩,⟨(R (R Z2051 u36 36) u38 38),Z5991,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2885 u24 24),Z6683,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3992,(R (R Z7527 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R Z4998 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,Z6123,Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6870,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4196,(R Z7767 u116 116),(R u15 Z530 15)⟩,⟨(R u94 Z1480 94),Z5241,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2454,Z6276,Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z7048 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4522,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1848 100),Z5731,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2634 113),Z6472,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3530,Z7169,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3764,Z7357,(R Z166 u36 36)⟩,⟨Z1004,Z4783,Z1004,Z1004⟩,⟨(R Z2130 u106 106),Z6022,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z380,Z4038,(R (R Z7545 u24 24) u88 88),Z380⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5039 u76 76) u106 106),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2304,Z6162,Z2304,Z2304⟩,⟨(R Z3201 u30 30),(R Z6901 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z587,Z4243,Z587,Z587⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5291,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),(R Z6340 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R (R Z7083 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R Z4624 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,(R Z5822 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2731 113),(R Z6559 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,(R Z7196 u82 82),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4636,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1906 102),Z5829,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2743 113),Z6571,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3794,Z7387,(R u100 Z180 100)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4852 u106 106),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2137,Z6031,Z2137,Z2137⟩,⟨(R u113 Z2955 113),Z6735,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4054 u76 76),(R (R (R Z7550 u24 24) u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1356,(R Z5046 u76 76),Z1356,Z1356⟩,⟨Z2326,(R Z6172 u82 82),Z2326,Z2326⟩,⟨(R u94 Z3210 94),(R Z6908 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z618,Z4320,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5297 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2520 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3325,(R (R Z7089 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7234 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z793 79),(R Z4664 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5856,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2793 102),Z6612,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R Z7465 u116 116),(R u65 Z227 65)⟩,⟨(R u22 Z1086 22),Z4891,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2153,Z6071,Z2153,Z2153⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6762 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4106 u76 76),(R (R Z7566 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1392,Z5134,Z1392,Z1392⟩,⟨Z2361,(R Z6202 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,Z4366,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3399,Z7128,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R Z7282 u82 82),(R u65 Z65 65)⟩,⟨Z940,Z4720,Z940,Z940⟩,⟨Z2016,Z5960,Z2016,Z2016⟩,⟨Z2855,Z6659,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z291 102),Z3885,(R (R Z7506 u24 24) u88 88),(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),(R Z4932 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2217,(R Z6102 u82 82),Z2217,Z2217⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R Z6804 u24 24) u88 88),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4162 u106 106),(R Z7682 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R u124 Z1438 124),Z5184,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u102 Z2394 102),(R Z6232 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3255 127),Z7023,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4470,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1786 u36 36),Z5643,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6432,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3463,Z7151,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z972,Z4763,Z972,Z972⟩,⟨Z2084,Z5999,Z2084,Z2084⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6695,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),Z4008,(R (R Z7533 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1290 26),(R Z5008 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2255,Z6135,Z2255,Z2255⟩,⟨(R u127 Z3164 127),Z6885,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4210,Z7836,(R u79 Z556 79)⟩,⟨Z1499,Z5254,Z1499,Z1499⟩,⟨Z2475,Z6290,Z2475,Z2475⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7054 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4532,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5737 u106 106),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2669 u60 60),Z6488,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3540,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4649 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,Z5836,Z1923,Z1923⟩,⟨Z2753,Z6583,Z2753,Z2753⟩⟩,⟨⟨Z194,Z3813,(R (R Z7401 u24 24) u88 88),Z194⟩,⟨(R u22 Z1027 22),(R Z4876 u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2141,Z6038,Z2141,Z2141⟩,⟨Z2965,Z6742,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R Z4070 u76 76),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u1 Z414 1)⟩,⟨Z1364,(R Z5051 u76 76),Z1364,Z1364⟩,⟨Z2343,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2343,Z2343⟩,⟨Z3214,(R (R Z6914 u82 82) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z631 15),Z4338,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5304,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2527 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R (R Z7093 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7253 u82 82),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4678,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5865,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z2814 63),(R Z6620 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3868,(R (R Z7491 u24 24) u88 88),Z244⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4902,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2158,Z6080,Z2158,Z2158⟩,⟨(R u127 Z3056 127),Z6775,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z463,(R Z4120 u76 76),Z7596,Z463⟩,⟨(R u26 Z1396 26),(R Z5165 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2370 u38 38),(R Z6210 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3237 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4428,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3433,Z7133,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7286 u82 82),Z88⟩,⟨Z949,(R Z4734 u76 76),Z949,Z949⟩,⟨(R Z2027 u104 104),Z5970,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2871,Z6667,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),(R Z3974 u76 76),(R (R Z7510 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1181,(R (R Z4959 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2225,Z6108,Z2225,Z2225⟩,⟨(R u124 (R Z3123 u116 116) 124),Z6825,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4174,Z7755,(R (R Z510 u90 90) u106 106)⟩,⟨Z1465,Z5211,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6244,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7037 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4488 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1797 100),Z5683,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2597 49),Z6442,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7158,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R (R (R Z7317 u24 24) u88 88) u116 116),Z141⟩,⟨Z979,Z4772,Z979,Z979⟩,⟨Z2104,Z6008,Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R Z6703 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z357,(R Z4024 u106 106),(R (R Z7537 u24 24) u88 88),Z357⟩,⟨(R u26 Z1297 26),(R Z5031 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z6144 u104 104),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3177,Z6892,Z3177,Z3177⟩⟩,⟨⟨Z573,(R Z4228 u106 106),Z7845,Z573⟩,⟨(R u94 Z1542 94),Z5263,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2479,Z6298,Z2479,Z2479⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7064,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4540,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨(R (R Z2673 u36 36) u60 60),Z6539,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3566,(R (R Z7185 u82 82) u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7215 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4654 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1958 102),(R Z5842 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u22 Z2768 22),(R Z6592 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3827,(R (R Z7405 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1063,Z4880,Z1063,Z1063⟩,⟨Z2145,(R (R Z6047 u24 24) u88 88),Z2145,Z2145⟩,⟨(R Z2986 u60 60),(R Z6748 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4090 u76 76),(R (R (R Z7558 u24 24) u88 88) u116 116),(R u65 Z434 65)⟩,⟨Z1371,Z5065,Z1371,Z1371⟩,⟨Z2348,(R Z6184 u82 82),Z2348,Z2348⟩,⟨(R u94 Z3218 94),(R Z6929 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4344 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1644 94),Z5311,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2531 113),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R Z7260 u82 82),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4692,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1981,Z5890,Z1981,Z1981⟩,⟨(R u127 Z2837 127),(R Z6632 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3876,(R (R Z7497 u24 24) u88 88),(R u22 Z261 22)⟩,⟨(R Z1151 u24 24),(R (R Z4914 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2197,Z6088,Z2197,Z2197⟩,⟨(R u127 Z3063 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4132,(R Z7631 u116 116),Z472⟩,⟨Z1402,(R Z5172 u106 106),Z1402,Z1402⟩,⟨Z2377,(R Z6216 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z6959,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4444 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1736 u36 36),Z5604,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2547 49),Z6404,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,Z7139,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3725,(R (R Z7291 u82 82) u116 116),(R u1 Z101 1)⟩,⟨Z961,(R Z4745 u76 76),Z961,Z961⟩,⟨Z2039,Z5980,Z2039,Z2039⟩,⟨(R Z2882 u24 24),Z6676,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3982,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u15 Z320 15)⟩,⟨Z1274,(R Z4987 u76 76),Z1274,Z1274⟩,⟨Z2237,(R (R Z6116 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u63 Z3138 63),Z6847,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R Z7763 u116 116),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),Z5236,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6264,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7044 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4502,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R Z5725 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2610 49),Z6456,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R Z7164 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3761,(R Z7336 u104 104),(R Z163 u36 36)⟩,⟨Z986,Z4778,Z986,Z986⟩,⟨Z2122,Z6016,Z2122,Z2122⟩,⟨(R u49 Z2930 49),Z6712,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z377 u24 24),Z4032,(R (R Z7542 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R u26 Z1304 26),(R (R Z5036 u76 76) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2301,Z6156,Z2301,Z2301⟩,⟨Z3198,Z6897,Z3198,Z3198⟩⟩,⟨⟨Z581,Z4238,Z581,Z581⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5285 u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2504 u104 104),Z6320,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3299 127),Z7078,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4552,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R Z5818 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2713 49),Z6552,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3578,(R Z7193 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7222 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R Z4659 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1968 102),(R Z5847 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2782 102),(R Z6604 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3831,(R (R Z7409 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R Z4885 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2149,Z6056,Z2149,Z2149⟩,⟨Z3018,(R Z6754 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4096 u76 76) u106 106),(R (R Z7562 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1387,Z5072,Z1387,Z1387⟩,⟨Z2354,(R Z6195 u82 82),Z2354,Z2354⟩,⟨(R u94 Z3222 94),(R (R Z6946 u24 24) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4354,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,Z7106,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R (R Z7276 u82 82) u104 104),(R u1 Z44 1)⟩,⟨(R u26 (R u22 Z881 22) 26),Z4706,(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1999,(R Z5926 u104 104),Z1999,Z1999⟩,⟨(R u127 Z2847 127),(R Z6648 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3880,(R (R Z7502 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1167,(R Z4926 u76 76),Z1167,Z1167⟩,⟨Z2211,Z6094,Z2211,Z2211⟩,⟨(R u124 Z3109 124),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u26 Z476 26),Z4146,(R (R Z7670 u104 104) u116 116),(R u26 Z476 26)⟩,⟨Z1411,(R Z5177 u106 106),Z1411,Z1411⟩,⟨Z2384,(R (R Z6224 u82 82) u116 116),Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z7006 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4456,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1765,(R Z5634 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6416,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z7146,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R (R Z7308 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z966,(R Z4750 u76 76),Z966,Z966⟩,⟨(R (R Z2052 u36 36) u38 38),Z5994,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6684,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3998,(R (R (R Z7528 u24 24) u88 88) u116 116),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R Z5004 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2242,Z6124,Z2242,Z2242⟩,⟨(R u127 Z3153 127),Z6873,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4202,Z7768,(R u15 Z531 15)⟩,⟨(R u94 Z1481 94),Z5243,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2465,Z6280,Z2465,Z2465⟩,⟨(R u63 Z3268 63),(R Z7049 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4524,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1853 100),(R Z5732 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2635 113),Z6476,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3531,(R Z7170 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3765,Z7361,(R Z167 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4806 u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2131 u106 106),Z6024,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),Z6729,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z390,Z4040,(R (R (R Z7546 u24 24) u88 88) u104 104),Z390⟩,⟨(R (R u26 Z1314 26) u30 30),(R (R Z5041 u76 76) u106 106),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2312,Z6163,Z2312,Z2312⟩,⟨(R Z3202 u30 30),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z588,Z4244,Z588,Z588⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5292 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6348,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R (R Z7085 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),Z4628,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),Z5823,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2732 113),(R Z6560 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3594,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u1 Z9 1)⟩,⟨Z758,Z4638,Z758,Z758⟩,⟨(R u102 Z1907 102),Z5831,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2744 113),Z6572,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3795,(R Z7392 u116 116),(R u100 Z183 100)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4855,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2138,(R Z6034 u82 82),Z2138,Z2138⟩,⟨(R u113 Z2956 113),Z6736,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4056 u76 76),(R (R (R Z7551 u24 24) u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1361,(R Z5047 u76 76),Z1361,Z1361⟩,⟨Z2327,(R Z6174 u82 82),Z2327,Z2327⟩,⟨Z3211,(R (R Z6910 u82 82) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z621 15),Z4322,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5299,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R Z7090 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z7235 u82 82) u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z794 79),(R Z4670 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5857,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2796 102),Z6615,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7472 u104 104),(R u65 Z232 65)⟩,⟨(R u22 Z1095 22),Z4894,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2154,Z6072,Z2154,Z2154⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6763 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z455,(R Z4108 u76 76),(R Z7571 u104 104),Z455⟩,⟨Z1393,(R Z5141 u106 106),Z1393,Z1393⟩,⟨Z2364,(R Z6203 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,Z4368,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R (R (R Z6391 u24 24) u88 88) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,Z7129,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,(R Z7283 u82 82),(R u65 Z66 65)⟩,⟨Z941,Z4726,Z941,Z941⟩,⟨Z2019,(R Z5962 u82 82),Z2019,Z2019⟩,⟨Z2859,Z6660,Z2859,Z2859⟩⟩,⟨⟨(R Z294 u86 86),Z3886,(R (R Z7507 u24 24) u88 88),(R Z294 u86 86)⟩,⟨(R Z1177 u88 88),(R Z4933 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2218,(R Z6103 u82 82),Z2218,Z2218⟩,⟨(R u124 (R Z3119 u116 116) 124),(R (R Z6805 u24 24) u88 88),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4164 u106 106),Z7684,(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5186,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2397 u106 106),Z6236,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3256 127),Z7026,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4472,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1788 u36 36),Z5646,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2594,Z6436,Z2594,Z2594⟩,⟨Z3464,(R Z7152 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R (R Z7314 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z973,Z4764,Z973,Z973⟩,⟨Z2087,Z6000,Z2087,Z2087⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6696,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4018,(R (R Z7534 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1291 26),(R Z5009 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6136,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3165 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4222,(R Z7837 u116 116),(R u79 Z557 79)⟩,⟨(R u94 Z1529 94),Z5255,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2476,Z6292,Z2476,Z2476⟩,⟨(R u127 Z3292 127),Z7058,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4534,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5738,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2670 u36 36),Z6492,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3542,(R Z7175 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4650 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1955 102),(R Z5838 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u22 Z2757 22),Z6584,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u1 Z199 1),Z3814,(R (R Z7402 u24 24) u88 88),(R u1 Z199 1)⟩,⟨(R u22 Z1031 22),Z4877,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2142,Z6040,Z2142,Z2142⟩,⟨(R u26 Z2972 26),Z6744,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4072 u76 76),(R (R Z7555 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1366,(R Z5053 u76 76),Z1366,Z1366⟩,⟨Z2344,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2344,Z2344⟩,⟨Z3215,(R Z6915 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z633 15),(R Z4341 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5306,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2528 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,(R (R Z7094 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R (R Z7254 u82 82) u116 116),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4680,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5870,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6623,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3873,(R (R Z7492 u24 24) u88 88),Z247⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z4904 u76 76),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2189,Z6083,Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R Z6776 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4122,Z7604,(R u26 Z465 26)⟩,⟨(R u26 Z1397 26),Z5167,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2373 u38 38),(R Z6211 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3238 63),(R (R (R Z6956 u24 24) u88 88) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,Z4438,Z693,Z693⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5591 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2544 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R Z7134 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R (R Z7287 u82 82) u116 116),(R u1 Z90 1)⟩,⟨Z950,(R Z4740 u76 76),Z950,Z950⟩,⟨(R Z2028 u104 104),(R (R Z5973 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2873,Z6668,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z315 15),(R Z3976 u76 76),(R (R Z7511 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1235,(R Z4980 u76 76),Z1235,Z1235⟩,⟨Z2229,Z6110,Z2229,Z2229⟩,⟨Z3124,(R Z6826 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4176,(R Z7756 u116 116),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1468 u30 30),(R Z5215 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6248,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4490,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u100 Z1798 100),(R Z5688 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2598 49),Z6446,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z7159,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3758,(R (R Z7318 u24 24) u88 88),Z146⟩,⟨Z980,Z4773,Z980,Z980⟩,⟨Z2107,Z6011,Z2107,Z2107⟩,⟨(R u49 Z2926 49),(R Z6704 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z360,Z4026,(R (R Z7538 u24 24) u88 88),Z360⟩,⟨(R u26 Z1298 26),(R Z5032 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6148,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3183,(R Z6894 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z574,Z4230,(R Z7850 u116 116),Z574⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5264,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R Z2501 u104 104),Z6304,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7067,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4542,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,Z5747,Z1885,Z1885⟩,⟨Z2700,Z6547,Z2700,Z2700⟩,⟨Z3572,(R Z7187 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7217 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R Z4656 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),(R Z5843 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u22 Z2771 22),Z6595,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3828,(R (R Z7406 u24 24) u88 88),(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),Z4882,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2146,(R (R Z6048 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u124 Z2992 124),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4092 u76 76),(R (R Z7559 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1375,(R Z5066 u106 106),Z1375,Z1375⟩,⟨Z2349,(R Z6186 u82 82),Z2349,Z2349⟩,⟨(R u94 Z3219 94),(R (R Z6932 u24 24) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4346,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1645 94),(R Z5436 u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2532 113),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R Z7100 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R Z7264 u82 82),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4694,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1983,(R (R Z5898 u24 24) u88 88),Z1983,Z1983⟩,⟨(R u127 Z2840 127),(R Z6636 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u22 Z264 22),Z3877,(R (R (R Z7498 u24 24) u88 88) u116 116),(R u22 Z264 22)⟩,⟨(R Z1153 u24 24),(R Z4917 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2198,(R Z6090 u116 116),Z2198,Z2198⟩,⟨(R u124 Z3100 124),(R (R Z6794 u24 24) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u26 Z473 26),Z4140,Z7646,(R u26 Z473 26)⟩,⟨(R u26 Z1405 26),(R Z5173 u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2378,(R Z6218 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R Z6968 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4446,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1737 u38 38),Z5605,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2548 49),Z6410,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z7140,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3726,(R Z7292 u82 82),(R u1 Z103 1)⟩,⟨Z962,(R Z4746 u76 76),Z962,Z962⟩,⟨Z2040,Z5982,Z2040,Z2040⟩,⟨(R Z2883 u24 24),(R Z6679 u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3984,(R (R Z7525 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1277,(R Z4988 u76 76),Z1277,Z1277⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R (R Z6866 u104 104) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4188,Z7765,(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),Z5239,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6268 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,(R (R Z7046 u82 82) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),Z4504,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z5728,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6460,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,Z7166,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3762,(R Z7340 u116 116),(R Z164 u36 36)⟩,⟨Z990,Z4780,Z990,Z990⟩,⟨Z2125,(R Z6019 u116 116),Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z6713,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z378 u24 24),Z4034,(R (R (R Z7543 u24 24) u88 88) u116 116),(R Z378 u24 24)⟩,⟨(R u26 Z1308 26),(R (R Z5037 u76 76) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2302,(R Z6159 u116 116),Z2302,Z2302⟩,⟨(R Z3199 u30 30),(R Z6898 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z585,Z4240,Z585,Z585⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5288,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R Z2505 u104 104),Z6335,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3300 127),(R Z7079 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4621 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R Z5819 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),Z6555,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,(R Z7194 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7223 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z787 79),(R Z4660 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1969 102),(R Z5849 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2787 102),Z6607,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R (R Z7410 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1075,(R Z4886 u106 106),Z1075,Z1075⟩,⟨Z2150,Z6063,Z2150,Z2150⟩,⟨(R u63 Z3031 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4098 u76 76),(R (R Z7563 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1388,(R Z5095 u106 106),Z1388,Z1388⟩,⟨Z2355,(R Z6196 u82 82),Z2355,Z2355⟩,⟨(R u94 Z3223 94),(R (R Z6947 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4356,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5481 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,Z7109,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R (R Z7277 u82 82) u104 104),(R u1 Z45 1)⟩,⟨(R u26 (R u22 Z882 22) 26),Z4710,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z2001,(R Z5942 u116 116),Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R Z6652 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3881,(R (R Z7503 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1168,(R Z4929 u76 76),Z1168,Z1168⟩,⟨Z2212,Z6095,Z2212,Z2212⟩,⟨(R u124 Z3110 124),(R (R Z6801 u24 24) u88 88),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u26 Z478 26),Z4148,Z7673,(R u26 Z478 26)⟩,⟨Z1425,Z5178,Z1425,Z1425⟩,⟨(R u102 Z2388 102),(R Z6227 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3252 127),(R Z7013 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4458,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1782,(R Z5635 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2572 113),Z6420,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3458,Z7147,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R (R Z7310 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z967,Z4751,Z967,Z967⟩,⟨(R (R Z2053 u36 36) u38 38),Z5995,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6688,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4000,(R (R Z7529 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R (R Z5005 u76 76) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2243,Z6130,Z2243,Z2243⟩,⟨(R u127 Z3154 127),(R Z6878 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4204,(R Z7821 u104 104),(R u79 Z550 79)⟩,⟨(R u94 Z1482 94),Z5244,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2466,(R Z6284 u116 116),Z2466,Z2466⟩,⟨(R u63 Z3272 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4526 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1859 100),(R Z5733 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2636 113),Z6480,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7171 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3767,(R Z7363 u104 104),(R u100 Z174 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4831 u106 106),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2133 u106 106),Z6026,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),(R Z6731 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4046,(R (R (R Z7547 u24 24) u88 88) u104 104),(R Z400 u88 88)⟩,⟨Z1341,(R Z5042 u76 76),Z1341,Z1341⟩,⟨Z2313,Z6166,Z2313,Z2313⟩,⟨(R Z3203 u30 30),(R Z6904 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z589,Z4250,Z589,Z589⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5293 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2516 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3320,(R (R Z7086 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),Z4630,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1900 102),Z5824,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2733 113),Z6563,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4646,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,Z5832,Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z6576 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3799,(R (R Z7398 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z1023,Z4856,Z1023,Z1023⟩,⟨Z2139,(R Z6035 u82 82),Z2139,Z2139⟩,⟨(R u113 Z2958 113),Z6738,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4062 u76 76),(R (R Z7552 u24 24) u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1362,(R Z5048 u76 76),Z1362,Z1362⟩,⟨Z2329,(R Z6175 u82 82),Z2329,Z2329⟩,⟨(R u94 Z3212 94),(R Z6911 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4326,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5300,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R Z7091 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R Z7251 u82 82),(R u65 Z34 65)⟩,⟨(R Z810 u76 76),(R Z4672 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5859,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2801 u86 86),Z6616,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,Z7485,(R u65 Z237 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4897,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2155,(R Z6076 u104 104),Z2155,Z2155⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6765 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z459,(R Z4110 u76 76),Z7573,Z459⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨Z2367,(R Z6204 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z680,Z4422,Z680,Z680⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R (R Z6394 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3420,Z7131,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R (R Z7284 u82 82) u116 116),(R u65 Z68 65)⟩,⟨Z943,Z4728,Z943,Z943⟩,⟨(R Z2024 u104 104),(R Z5964 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2862,(R Z6663 u116 116),Z2862,Z2862⟩⟩,⟨⟨Z300,Z3895,(R (R Z7508 u24 24) u88 88),Z300⟩,⟨(R Z1179 u88 88),(R Z4934 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2219,(R Z6104 u82 82),Z2219,Z2219⟩,⟨(R u124 (R Z3121 u116 116) 124),Z6817,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4168,(R Z7752 u104 104),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1447,Z5187,Z1447,Z1447⟩,⟨Z2401,(R (R Z6240 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7033,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4482,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1789 u36 36),(R Z5656 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2595 49),(R Z6438 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R Z7154 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R (R Z7315 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z974,Z4765,Z974,Z974⟩,⟨Z2095,(R Z6002 u104 104),Z2095,Z2095⟩,⟨Z2912,Z6700,Z2912,Z2912⟩⟩,⟨⟨Z349,Z4020,(R (R Z7535 u24 24) u88 88),Z349⟩,⟨(R u26 Z1292 26),(R (R Z5029 u76 76) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u100 Z2273 100),Z6139,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u127 Z3166 127),Z6888,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4224,Z7839,(R Z562 u76 76)⟩,⟨(R u94 Z1530 94),Z5260,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2477,(R (R Z6294 u24 24) u88 88),Z2477,Z2477⟩,⟨(R u127 Z3293 127),Z7062,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4536,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5739,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6535,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3543,(R Z7176 u82 82),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4652 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1956 102),(R Z5839 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u22 Z2762 22),Z6587,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R (R Z7403 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R u22 Z1032 22),Z4878,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2143,Z6042,Z2143,Z2143⟩,⟨(R u26 Z2983 26),(R Z6745 u116 116),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4078 u76 76),(R (R Z7556 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1369,(R Z5055 u76 76),Z1369,Z1369⟩,⟨Z2345,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2345,Z2345⟩,⟨(R u94 Z3216 94),(R Z6916 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4342 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1629 u30 30),Z5307,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2529 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z7095,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7255 u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4682,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,Z5883,Z1978,Z1978⟩,⟨(R u63 Z2826 63),Z6624,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z250 22),Z3874,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u22 Z250 22)⟩,⟨Z1129,(R Z4910 u76 76),Z1129,Z1129⟩,⟨Z2191,Z6084,Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4124,(R Z7617 u104 104),(R u26 Z469 26)⟩,⟨Z1399,Z5168,Z1399,Z1399⟩,⟨(R Z2374 u38 38),(R Z6212 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3239 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4440,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5594,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3436,Z7135,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R Z7289 u82 82),(R u1 Z91 1)⟩,⟨Z951,(R Z4743 u76 76),Z951,Z951⟩,⟨Z2029,(R (R Z5975 u24 24) u88 88),Z2029,Z2029⟩,⟨Z2876,Z6672,Z2876,Z2876⟩⟩,⟨⟨(R u15 Z317 15),Z3978,(R (R Z7522 u24 24) u88 88),(R u15 Z317 15)⟩,⟨(R u26 Z1236 26),(R (R Z4984 u76 76) u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2230,Z6111,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z6828,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,Z4178,Z7758,Z512⟩,⟨(R Z1469 u30 30),Z5217,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6256,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7040 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,Z4494,Z719,Z719⟩,⟨(R u100 Z1799 100),(R Z5689 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2606 49),Z6448,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3505,Z7162,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z152,Z3759,(R (R Z7319 u24 24) u88 88),Z152⟩,⟨Z984,Z4776,Z984,Z984⟩,⟨Z2108,Z6012,Z2108,Z2108⟩,⟨(R u49 Z2927 49),(R Z6706 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z366,Z4028,(R (R (R Z7539 u24 24) u88 88) u104 104),Z366⟩,⟨(R u26 Z1302 26),(R Z5033 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2295,Z6151,Z2295,Z2295⟩,⟨Z3189,Z6895,Z3189,Z3189⟩⟩,⟨⟨Z579,Z4232,(R Z7852 u116 116),Z579⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5265,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R Z2502 u104 104),Z6311,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7068 u24 24) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4544,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,Z5751,Z1886,Z1886⟩,⟨(R u49 Z2706 49),Z6548,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7218 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4657 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),(R Z5844 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2774 u38 38),Z6598,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3829,(R (R Z7407 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),(R Z4883 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2147,Z6050,Z2147,Z2147⟩,⟨(R u124 Z3002 124),(R Z6751 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4094 u76 76) u106 106),(R (R Z7560 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1376,Z5069,Z1376,Z1376⟩,⟨Z2351,(R Z6188 u82 82),Z2351,Z2351⟩,⟨Z3220,Z6936,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z648 79),Z4348,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),(R Z5447 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2533 113),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,Z7102,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R Z7267 u82 82),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4698,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1984,Z5918,Z1984,Z1984⟩,⟨(R u127 Z2841 127),(R Z6640 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3878,(R (R Z7499 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R Z1154 u24 24),(R Z4918 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2203,(R Z6091 u116 116),Z2203,Z2203⟩,⟨(R u124 Z3101 124),(R (R Z6796 u24 24) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z474,Z4142,Z7648,Z474⟩,⟨(R u26 Z1406 26),(R Z5174 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u102 Z2382 102),(R Z6219 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),Z6981,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4448,Z702,Z702⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5625 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2549 49),Z6411,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,Z7141,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3727,(R (R Z7293 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z964,(R Z4747 u76 76),Z964,Z964⟩,⟨Z2050,Z5984,Z2050,Z2050⟩,⟨(R Z2884 u24 24),(R Z6680 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3990,(R (R Z7526 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1280,(R (R Z4995 u76 76) u106 106),Z1280,Z1280⟩,⟨Z2240,Z6120,Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z6867 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4194,(R Z7766 u116 116),(R u15 Z525 15)⟩,⟨(R u94 Z1479 94),(R Z5240 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7047 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4510,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1846 100),Z5729,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2633 113),(R Z6468 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,Z7168,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3763,Z7356,(R Z165 u36 36)⟩,⟨(R Z991 u24 24),Z4781,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2128,(R Z6020 u116 116),Z2128,Z2128⟩,⟨(R u113 Z2940 113),(R Z6714 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4036,(R (R Z7544 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R (R u26 Z1310 26) u30 30),(R (R Z5038 u76 76) u106 106),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2303,(R Z6160 u116 116),Z2303,Z2303⟩,⟨(R Z3200 u30 30),Z6900,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z586,Z4242,Z586,Z586⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5289,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2509 49),(R Z6338 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R (R Z7082 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R Z4622 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),(R Z5820 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2727 113),Z6556,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R (R Z7195 u82 82) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3645,(R (R Z7224 u82 82) u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),(R Z4661 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1970 102),(R Z5851 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2790,Z6608,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z225 65),Z3842,Z7451,(R u65 Z225 65)⟩,⟨(R u22 Z1082 22),(R Z4888 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2151,Z6067,Z2151,Z2151⟩,⟨(R u63 Z3036 63),(R Z6760 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4100 u76 76),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u65 Z449 65)⟩,⟨Z1389,(R Z5120 u106 106),Z1389,Z1389⟩,⟨Z2358,(R Z6199 u82 82),Z2358,Z2358⟩,⟨Z3224,(R (R Z6949 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z659 79),Z4358,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5484,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7110,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R Z7278 u82 82),(R u65 Z62 65)⟩,⟨Z917,Z4712,Z917,Z917⟩,⟨Z2002,Z5955,Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z6655,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3882,(R (R Z7504 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1171,(R (R Z4930 u76 76) u106 106),Z1171,Z1171⟩,⟨Z2214,Z6096,Z2214,Z2214⟩,⟨(R u124 Z3113 124),(R (R Z6802 u24 24) u88 88),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u26 Z479 26),Z4158,Z7674,(R u26 Z479 26)⟩,⟨(R u124 Z1427 124),Z5179,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u102 Z2389 102),(R Z6228 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3253 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,Z4460,Z708,Z708⟩,⟨Z1783,Z5639,Z1783,Z1783⟩,⟨(R u113 Z2573 113),(R Z6424 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z7148,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R (R Z7311 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z969,Z4760,Z969,Z969⟩,⟨(R (R Z2056 u36 36) u38 38),Z5996,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6691 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4002,(R (R Z7530 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R Z5006 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2246,Z6131,Z2246,Z2246⟩,⟨(R u127 Z3162 127),Z6880,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4206,(R Z7832 u104 104),(R u79 Z551 79)⟩,⟨(R u94 Z1483 94),Z5247,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2468,Z6286,Z2468,Z2468⟩,⟨(R u63 Z3273 63),(R Z7051 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4528 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5734 u106 106),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R Z2645 u116 116),(R Z6482 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3538,Z7172,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3773,Z7364,(R u100 Z177 100)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4842 u106 106),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2134 u106 106),Z6028,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),Z6733,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4048,(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z401 u104 104)⟩,⟨Z1343,(R Z5043 u76 76),Z1343,Z1343⟩,⟨Z2318,Z6168,Z2318,Z2318⟩,⟨Z3208,(R Z6905 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z590,Z4252,Z590,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5294 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2517 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3321,(R (R Z7087 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z754 79),Z4632,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1901 102),Z5825,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2738 113),Z6566,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36375 ok36375)
