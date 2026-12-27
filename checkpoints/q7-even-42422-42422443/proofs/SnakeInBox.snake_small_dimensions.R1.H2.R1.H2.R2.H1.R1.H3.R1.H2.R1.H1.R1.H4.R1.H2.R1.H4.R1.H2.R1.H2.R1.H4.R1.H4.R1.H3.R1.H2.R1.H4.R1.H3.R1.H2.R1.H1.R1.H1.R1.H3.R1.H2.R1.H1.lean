import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s41375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 14093533244) (lf 57349)) (node (lf 8191210140627507527822) (lf 981891933633462330) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 1116994970222805032) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 101164197052424) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79791760605869320014209030) (lf 3277139) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994736881380318601250) (lf 702640709391581200) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16376365204) (lf 8855401024664405458996) (lf 16376365204) (lf 16376365204)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 3416479) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412517) (lf 117653515862040) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103322218715) (lf 9150593984532266614870) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 909817289648865316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946378259) (lf 927848736091652124) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998013082) (lf 6862999529118679597084) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099008067021611172) (lf 14094426194) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 1958111) (lf 909820588183748650) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3359023) (lf 1098999263142838332) (lf 1204363)) (node (lf 1335331) (lf 1135017070347386952) (lf 1335331) (lf 1335331)) (node (lf 43435743043599) (lf 1080981565829988392) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 111059801817096) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3178845) (lf 11476770955) (lf 11476770955)) (node (lf 1351821) (lf 1134986279256391696) (lf 1351821) (lf 1351821)) (node (lf 1108007568553853078) (lf 9150485880549023481910) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662517) (lf 97866467393556) (lf 16443662517) (lf 16443662517))) (node (node (lf 10134659219) (lf 89619861667856) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1008905279020367896) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827031) (lf 12818907144) (lf 1827031) (lf 1827031)) (node (lf 16846250203) (lf 8560181053094384680996) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 113260637044776) (lf 1286173) (lf 1286173)) (node (lf 21475328032) (lf 7896107269240841109532) (lf 21475328032) (lf 21475328032)) (node (lf 15503777959) (lf 16376389748) (lf 15503777959) (lf 15503777959)) (node (lf 17249050849) (lf 11945869362) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 14093582418) (lf 10000375941)) (node (lf 12148056197) (lf 1135024766928781398) (lf 12148056197) (lf 12148056197)) (node (lf 16175079625) (lf 8264952088618760306734) (lf 16175079625) (lf 16175079625)) (node (lf 1657395039200723052) (lf 828743704692031500) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731940485) (lf 3342691) (lf 9731940485) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 7600959357463881646096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 7896134315027861192776) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798647) (lf 127553281785876) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931263069331474) (lf 1080953530431176720) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107859607) (lf 981897974504865816) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 11006631972) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 12349390886) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230797) (lf 963865988708352046) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 8855419025868775440412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 8559955857719852957704) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227913) (lf 9002920932959310135346) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 9003056051943247773766) (lf 13356032135)) (node (lf 819750800901554310) (lf 1117024662070427760) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512453668770955282) (lf 7379535397975390371892) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1990771) (lf 12349177868) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 3539313) (lf 11745222795) (lf 11745222795)) (node (lf 133602945179827) (lf 9298275985030361579536) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029675162) (lf 9298167929425630068808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943320) (lf 8560054952304818077732) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838921751) (lf 117660831105048) (lf 5838921751) (lf 5838921751)) (node (lf 16644513974) (lf 783712100156768284) (lf 16644513974) (lf 16644513974)) (node (lf 1990819) (lf 12819300412) (lf 1990819) (lf 1990819)) (node (lf 1007735) (lf 115459861659686) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 1080962877555081268) (lf 188431) (lf 188431)) (node (lf 8486466154191170060422) (lf 900818886352863272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266859) (lf 91268592222216) (lf 8255266859) (lf 8255266859)) (node (lf 3293461) (lf 13557497930) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 15838576700) (lf 155659)) (node (lf 270365) (lf 1116999922454822970) (lf 270365) (lf 270365)) (node (lf 1053962173398212802) (lf 981894675969933352) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177957) (lf 1044936277747367944) (lf 16175177957) (lf 16175177957))) (node (node (lf 900799099506311300) (lf 3424599) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452171) (lf 7895909104260166680592) (lf 11745452171) (lf 11745452171)) (node (lf 65426915254343) (lf 8855419039062914973748) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329300533) (lf 7748542315054057996300) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1187981) (lf 3539325) (lf 1187981) (lf 1187981)) (node (lf 64325524299797) (lf 136347495235608) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053766813) (lf 9298276023513268551766) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615731) (lf 1044925280483246116) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959644179) (lf 1008913529384468508) (lf 3959644179) (lf 3959644179)) (node (lf 8389107771) (lf 8043591149838238384156) (lf 8389107771) (lf 8389107771)) (node (lf 7449927751) (lf 778328) (lf 7449927751) (lf 7449927751)) (node (lf 8658067577) (lf 111062083518506) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3227955) (lf 115462009143366) (lf 1597587)) (node (lf 417827) (lf 1080977171206242382) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 1080983764853276712) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 127552476479496) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3375457) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 6862999522521609830416) (lf 1433647) (lf 1433647)) (node (lf 53332287348761) (lf 9150485882748046737466) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114405) (lf 12349243412) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 810737552788455440) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 1008906378532012056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 106390194929471084095537184) (lf 12818939916) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2072701) (lf 1044925280483475492) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 123151745089571) (lf 33537050976269) (lf 33537050976269)) (node (lf 21475885088) (lf 9150485866255372320796) (lf 21475885088) (lf 21475885088)) (node (lf 66528037642341) (lf 6051162634893771505672) (lf 66528037642341) (lf 66528037642341)) (node (lf 1157563659344281824) (lf 1044932977064640562) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1105927) (lf 3350935) (lf 14764703832) (lf 1105927)) (node (lf 1368103) (lf 1080983768276009050) (lf 1368103) (lf 1368103)) (node (lf 131956429406408) (lf 8855337970971087274030) (lf 131956429406408) (lf 131956429406408)) (node (lf 16175194349) (lf 90169349013516) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 1974417) (lf 8855337954478412857360) (lf 1974417) (lf 1974417)) (node (lf 121510733439179) (lf 9150512912042392404040) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130775) (lf 6567788577942053109796) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 1135014318145765392) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 1008923970718318616) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 12819152934) (lf 1925349) (lf 1925349)) (node (lf 141304224653533) (lf 1062950678270148646) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 1008913530592428078) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393167559) (lf 9298167905236374257692) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899593) (lf 738665109706276872) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 9003001997752602951730) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133315338247) (lf 3244363) (lf 1099005860212703320) (lf 40133315338247)) (node (lf 8486322024707295297670) (lf 79167521751056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309248211) (lf 9150422829054728552500) (lf 16309248211) (lf 16309248211)) (node (lf 7852679219) (lf 1098979473544347660) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 3309941) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 900805692213133336) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321755) (lf 8043744299713359953998) (lf 6510321755) (lf 6510321755)) (node (lf 13872528070710259417176) (lf 7453286336677250744356) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14429642887) (lf 131954482479128) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 900805692213231644) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 1827000) (lf 7315726437) (lf 7315726437)) (node (lf 2105595) (lf 129753513033766) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 1008906383028650038) (lf 1319063) (lf 1319063)) (node (lf 48933166964745) (lf 1080962874132037672) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 8560036922513145774088) (lf 15906726091) (lf 15906726091)) (node (lf 3490073) (lf 15570763880) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 945866977925742652) (lf 1138821)) (node (lf 6509830169) (lf 981894683016511560) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1135017065582231592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 891787497708158984) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 3277145) (lf 1812045835) (lf 1812045835)) (node (lf 15771984011) (lf 810727101253877776) (lf 15771984011) (lf 15771984011)) (node (lf 103367511432038939215052822) (lf 9150593965840568942644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724918087124272316468) (lf 1098955282677694476) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1008901980485435416) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980353181) (lf 9298239996915272777818) (lf 16980353181) (lf 16980353181)) (node (lf 8255332411) (lf 111061680865316) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 1134996726765027356) (lf 12550643867) (lf 12550643867)) (node (lf 4094074909) (lf 9297969746852769595420) (lf 4094074909) (lf 4094074909)) (node (lf 16040927463) (lf 15570821224) (lf 16040927463) (lf 16040927463)) (node (lf 8658034801) (lf 129753781469226) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 129755660517446) (lf 1409359877)) (node (lf 1466531) (lf 1135020368882270286) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 1117015860944044072) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 8560199052099731406856) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 1360147563759845390) (lf 8043591143241168617488) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 66526963769417) (lf 9298122885732774887482) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664461493) (lf 909808493555843092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161436819) (lf 900827137522073616) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 1135009369000722456) (lf 1499191) (lf 1499191)) (node (lf 15101304993) (lf 12819005460) (lf 15101304993) (lf 15101304993)) (node (lf 68727329235005) (lf 8707908128071660404772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85835946946058649289785356) (lf 131952334995496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 8265069172313467502620) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 76974940848136) (lf 66527500509225) (lf 66527500509225)) (node (lf 3219847) (lf 115460666966066) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 127558113624156) (lf 9597689991)) (node (lf 30239321546759) (lf 1135026965952036954) (lf 30239321546759) (lf 30239321546759)) (node (lf 131956429357200) (lf 9150512897748741242926) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175177961) (lf 91268860657676) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 3260781) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 8265069165716397735952) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733373595) (lf 8855401035659521736776) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781975) (lf 747687704002871332) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 107214061027352) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 1008926169741606936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 93464864194602) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975708) (lf 909818389160493094) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 819754099167117364) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118210990497927) (lf 810743593928343592) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461640) (lf 738665111585325064) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440913) (lf 111063023042620) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 900799095143333904) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443482323) (lf 8855337974269622157364) (lf 16443482323) (lf 16443482323)) (node (lf 16443662547) (lf 1044912086343712780) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143082815497) (lf 3449251) (lf 18143082815497) (lf 18143082815497)) (node (lf 8929043885775664726162) (lf 1080949679992307736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241869853) (lf 8855419053356566134862) (lf 6241869853) (lf 6241869853)) (node (lf 136905775456441) (lf 101166076100644) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48929945329673) (lf 138551552344088) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104749883086422042) (lf 1008892084880736284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7315693605) (lf 778300) (lf 7315693605) (lf 7315693605)) (node (lf 2105535) (lf 8707908129171172032550) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 1116992774085738550) (lf 1269911) (lf 1269911)) (node (lf 13490512009) (lf 1080963973643681832) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 93467615510536) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 127555697705048) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 120952453791804) (lf 1138823)) (node (lf 10805813393) (lf 1080973869248479299) (lf 10805813393) (lf 10805813393)) (node (lf 7315628045) (lf 1117005965339246632) (lf 7315628045) (lf 7315628045)) (node (lf 7584210991) (lf 1044909887320457224) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3391835) (lf 2885902347) (lf 2885902347)) (node (lf 1400997) (lf 981863889644093456) (lf 1400997) (lf 1400997)) (node (lf 135804116066455) (lf 9298276004821570879540) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114419) (lf 747678906030800916) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570224147) (lf 123156241842243) (lf 5570224147) (lf 5570224147)) (node (lf 134702322573477) (lf 900818886352863256) (lf 134702322573477) (lf 134702322573477)) (node (lf 778327) (lf 9298276029010826690656) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 127554355527716) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 102265520603176) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227950108) (lf 8855274910680699322396) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040911047) (lf 15838576735) (lf 16040911047) (lf 16040911047)) (node (lf 1056881) (lf 101167015624754) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 120959835799626) (lf 2483200005)) (node (lf 10773348927599102173218) (lf 1008923977362178134) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16174932169) (lf 1135043453861691432) (lf 16174932169) (lf 16174932169)) (node (lf 70926084186217) (lf 8560280116893024223240) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321394720907) (lf 3195235) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745419407) (lf 9297969740255699828752) (lf 11745419407) (lf 11745419407)) (node (lf 12691900407449987498056) (lf 9298167921729048674362) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023543) (lf 111060607123476) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 981874338628845584) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396180759362191382) (lf 1008916274136809496) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 876645) (lf 1099000914557960212) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 8560054953404329705510) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663780156267462668) (lf 810743601377476654) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 8265105201110486532124) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 9002641686692668473352) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326211) (lf 129754318340146) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 134155988795496) (lf 11208351879)) (node (lf 100617059360903) (lf 1117015863829921888) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026183699) (lf 9298122879135705120814) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952553) (lf 765688908372852748) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301985295) (lf 3441009) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 8855419019271705673744) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855771) (lf 8855419050058031251528) (lf 138003407855771) (lf 138003407855771)) (node (lf 2039929) (lf 828755800930730020) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 107214866432024) (lf 1237015) (lf 1237015)) (node (lf 12416630964) (lf 1135030259721961496) (lf 12416630964) (lf 12416630964)) (node (lf 1990891) (lf 122607895986226) (lf 1990891) (lf 1990891)) (node (lf 1056891) (lf 1044926379994873894) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 981883685752750132) (lf 270359) (lf 270359)) (node (lf 127007486173319) (lf 1080959575597105192) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925227) (lf 9002749773083725561864) (lf 1925227) (lf 1925227)) (node (lf 3424531) (lf 127555697705020) (lf 3424531) (lf 3424531)))) (node (node (node (lf 79790579942186610048679940) (lf 3490127) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 1008885487810838544) (lf 1400875) (lf 1400875)) (node (lf 16376365266) (lf 8855364995867386429492) (lf 16376365266) (lf 16376365266)) (node (lf 16846315731) (lf 115458116829196) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 3187075) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33538661834789) (lf 98959536488472) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057693) (lf 9298167932724164952142) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 1044936279626416164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330573011789929414664) (lf 837759151358033948) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001260044443) (lf 7600842270470639566876) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241445) (lf 14966898758) (lf 15638241445) (lf 15638241445)) (node (lf 2056383) (lf 101166478753834) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 900822190994817082) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 927843783054671912) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7748434226463977652232) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 1062977067757174888) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 720956) (lf 90117)) (node (lf 1318945) (lf 1008908582051905594) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 1135009369000722472) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177963) (lf 12349145096) (lf 16175177963) (lf 16175177963))) (node (node (lf 79791760605869320014209028) (lf 3293523) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10994736874783047434250) (lf 6641530507245635469328) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 9150548929844295155764) (lf 1761367) (lf 1761367)) (node (lf 68727597867123) (lf 134149814779916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731940489) (lf 3441021) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412501) (lf 119852807553048) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890977949) (lf 9298167937122211463254) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315186360) (lf 945846087204700196) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946378251) (lf 963877533110681628) (lf 1946378251) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 7379508363183486566428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 14093639762) (lf 1892455) (lf 1892455)) (node (lf 1958079) (lf 1044928579018129450) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3506479) (lf 1062977062656868412) (lf 1335435)) (node (lf 303139) (lf 963883583041880142) (lf 303139) (lf 303139)) (node (lf 12322920488879339946054) (lf 1117010363385823272) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194343) (lf 115457848393736) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3277149) (lf 13624254603) (lf 13624254603)) (node (lf 1941669) (lf 6641611572038928285712) (lf 1941669) (lf 1941669)) (node (lf 9076798001593970114710) (lf 8855446061760190873654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 801722103438393364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 107212047712272) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 1080962874132037656) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827023) (lf 9127583752) (lf 1827023) (lf 1827023)) (node (lf 16846250171) (lf 909817290588504100) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025421) (lf 113262784528424) (lf 33537051025421) (lf 33537051025421)) (node (lf 21475885116) (lf 8043681221830785957916) (lf 21475885116) (lf 21475885116)) (node (lf 9076870068535266164902) (lf 1062964968028889170) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018097) (lf 909824986230259762) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074117765) (lf 3178813) (lf 127557442535506) (lf 11074117765)) (node (lf 15369412773) (lf 1008926169741606947) (lf 15369412773) (lf 15369412773)) (node (lf 15101141137) (lf 9150395804158429397038) (lf 15101141137) (lf 15101141137)) (node (lf 1657395039200723048) (lf 81373255860236) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537279629) (lf 3539303) (lf 10537279629) (lf 10537279629)) (node (lf 1433745) (lf 7896107262643771342864) (lf 1433745) (lf 1433745)) (node (lf 104575551798932480008470554) (lf 8043708267617806041160) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7986667575) (lf 129752305074196) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 1080971122617221136) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 1008919572671741976) (lf 135802102669479) (lf 135802102669479)) (node (lf 942115) (lf 14966620196) (lf 942115) (lf 942115)) (node (lf 139105067180253) (lf 101166210547750) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223348365) (lf 963877534318641198) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 9298140883638609985564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 6272631650169745866760) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293449) (lf 945853784188928050) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 8707809069770579001418) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 1135039058432458864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698602707) (lf 7600896326860307644468) (lf 14698602707) (lf 14698602707)) (node (lf 7986913395) (lf 101164465717260) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706443) (lf 3178869) (lf 13892706443) (lf 13892706443)) (node (lf 102816485367955) (lf 85764591550488) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029609626) (lf 9150666034429723279432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515496) (lf 828760198977306660) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159251) (lf 119859854393368) (lf 12282159251) (lf 12282159251)) (node (lf 16644513972) (lf 810733698323644444) (lf 16644513972) (lf 16644513972)) (node (lf 1597603) (lf 14966784060) (lf 1597603) (lf 1597603)) (node (lf 1007727) (lf 11140792358) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 837769597188259894) (lf 778255) (lf 778255)) (node (lf 8486466157489704943750) (lf 927840484519739432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 7453232278088559411208) (lf 7181262891) (lf 7181262891)) (node (lf 3326229) (lf 14094368850) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 16375513148) (lf 286739)) (node (lf 6509830173) (lf 1135009371618508858) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 1008916274136809512) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980517101) (lf 1062950676256882696) (lf 16980517101) (lf 16980517101))) (node (node (lf 109960827576454) (lf 3490135) (lf 109960827576454) (lf 109960827576454)) (node (lf 15772016811) (lf 8264843985735028801552) (lf 15772016811) (lf 15772016811)) (node (lf 48934106488855) (lf 9150566944242804670516) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936103172250681444) (lf 990868890010189836) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (node (lf 64324987297813) (lf 138546786926616) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980386013) (lf 8855446081551400173658) (lf 16980386013) (lf 16980386013)) (node (lf 8389615723) (lf 1062939679261163556) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107389979) (lf 1080953531236483100) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 8264952078723155656732) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449927719) (lf 1826904) (lf 7449927719) (lf 7449927719)) (node (lf 8658067569) (lf 11409227818) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 13288276038) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1080977173353726030) (lf 1351843) (lf 1351843)) (node (lf 13893198023) (lf 1117012562409111592) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 129751499767816) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3408225) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 7379508356586416799760) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526426882121) (lf 9298059835337991585850) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641205941) (lf 990893083024130068) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 900822184887795736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12987084341976450695200) (lf 9396019212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084797) (lf 1098968476817227812) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237020685) (lf 123156241842216) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 9298059818845317169180) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 6124949611188743929864) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162371) (lf 1062947375842558002) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 15570108504) (lf 2617319431)) (node (lf 30239724216359) (lf 1080983770423492698) (lf 30239724216359) (lf 30239724216359)) (node (lf 123159128375440) (lf 9150485876150976970798) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175194345) (lf 8560027917512914272268) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973579) (lf 3342697) (lf 1140973579) (lf 1140973579)) (node (lf 16107552912) (lf 9150485859658302554128) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139091) (lf 9298086864632337252424) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130743) (lf 828753601907441700) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 107212852920344) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 1080981565829988376) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990885) (lf 11140849702) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 1098979475289178150) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 720662262378037388) (lf 1080959579020197934) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007486189767) (lf 9150666010240467468316) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 90169080578056) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326221) (lf 9003056040948131495986) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666164743) (lf 3260747) (lf 22541666164743) (lf 22541666164743)) (node (lf 22542605918217) (lf 783705503086870544) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 9297996781644673400884) (lf 14698569875) (lf 14698569875)) (node (lf 7718199347) (lf 9395732492) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 927827290380009496) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 8265105228598277226574) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710125199448) (lf 801730899531415588) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 14429905047) (lf 136350381572120) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 927827290380107804) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 127556168122472) (lf 7852597349) (lf 7852597349)) (node (lf 2105591) (lf 134151559610406) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1008913531129298998) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 1116991671687872552) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 8707610875103090622472) (lf 15906726059) (lf 15906726059)) (node (lf 3375389) (lf 15839199340) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 111056580591676) (lf 1204357)) (node (lf 270353) (lf 1008916278633300040) (lf 270353) (lf 270353)) (node (lf 7315628107) (lf 981897974504865832) (lf 7315628107) (lf 7315628107)) (node (lf 7584211051) (lf 909801896486076424) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885787659) (lf 3293529) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 900799095143464976) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116164807) (lf 9298167918430513791028) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781798452) (lf 828752501322055700) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 1116988373152940056) (lf 101716973740181) (lf 101716973740181)) (node (lf 1135030266232520860) (lf 9298276025712291807322) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255135803) (lf 115459727441956) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 1135014318951071772) (lf 14698127515) (lf 14698127515)) (node (lf 8389107765) (lf 7379535384781250838556) (lf 8389107765) (lf 8389107765)) (node (lf 16577798375) (lf 15570108511) (lf 16577798375) (lf 16577798375)) (node (lf 8658034785) (lf 134151828045866) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 134153707094086) (lf 2483101701)) (node (lf 1351717) (lf 981902377450422358) (lf 1351717) (lf 1351717)) (node (lf 13893165199) (lf 1135030259721961512) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 8707809033486695284744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559947) (lf 3514795) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452199) (lf 8264952072126085890064) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 8265123232001670463546) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549813) (lf 81369766526996) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 927831143100301328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 927851479636181016) (lf 65424633258023) (lf 65424633258023)) (node (lf 17248821409) (lf 9932890132) (lf 17248821409) (lf 17248821409)) (node (lf 68726792364093) (lf 9003056033251550101540) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127537679366701088780) (lf 131954482479144) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 8855364982673246896156) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 7305541231908302716936) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260675) (lf 11946098738) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 129757136912476) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 1080987066810892384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 9298086850338686091310) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 8560036924712169029644) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723147) (lf 3285391) (lf 5301723147) (lf 5301723147)) (node (lf 63225878470707) (lf 8265105194513416765456) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139035) (lf 9150548940839411433544) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781943) (lf 8117315080136474017828) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147990677) (lf 107214463729688) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 1135026961187029016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 12819185706) (lf 1990887) (lf 1990887)) (node (lf 1153060609606910172) (lf 945847186716327974) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990878240020267148) (lf 837768497676632116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007083520135) (lf 900815587817930792) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129425608) (lf 8117306057544056471560) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457297) (lf 115461069619260) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 40133852274697) (lf 40133852274697)) (node (lf 1333122667058085924) (lf 927820693310210064) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14832787605) (lf 9150485879449511854132) (lf 14832787605) (lf 14832787605)) (node (lf 16443662515) (lf 1098955282677465100) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 3473785) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061900174174208146) (lf 1116978477548142616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605853) (lf 9298140911126400680014) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283625) (lf 12349374500) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 48930482233353) (lf 89620666974236) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816351084699) (lf 1080949679992406044) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 1826876) (lf 7852564517) (lf 7852564517)) (node (lf 2056439) (lf 9003056034351061729318) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 1116999922186387510) (lf 1269903) (lf 1269903)) (node (lf 128106595147913) (lf 1116992771199516712) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 8560054936911655288840) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 134152767570008) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 127550328864828) (lf 1204359)) (node (lf 15100813469) (lf 1080973874818842696) (lf 15100813469) (lf 15100813469)) (node (lf 182526178574348) (lf 1135020364117164072) (lf 182526178574348) (lf 182526178574348)) (node (lf 7449960527) (lf 1062924286098374664) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 3473755) (lf 5033517067) (lf 5033517067)) (node (lf 1400973) (lf 1008885487810969616) (lf 1400973) (lf 1400973)) (node (lf 1108007568553951430) (lf 7379535399074901999670) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641320629) (lf 91269397528596) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570256915) (lf 107212047581200) (lf 5570256915) (lf 5570256915)) (node (lf 134702322573461) (lf 927840484519739416) (lf 134702322573461) (lf 134702322573461)) (node (lf 778319) (lf 9298276037806919712880) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 129753378816036) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 109955994943523) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 9150422815860589019164) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 15839518828) (lf 16040911015) (lf 16040911015)) (node (lf 1056865) (lf 12349489202) (lf 1056865) (lf 1056865)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 127556905664586) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 1080981571400237142) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181585) (lf 7379508373079091216430) (lf 13893181585) (lf 13893181585)) (node (lf 13577380161132323242088) (lf 8707908112678497615880) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940491) (lf 3228003) (lf 9731940491) (lf 9731940491)) (node (lf 16040452263) (lf 7379535378184181071888) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438467608) (lf 9150666026733141884986) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147495) (lf 115458653700116) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465157) (lf 981891930814890000) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 1080973869248479256) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 105015709827108) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 801731997163995174) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 837765199141748782) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 8855401011470265925660) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487591464) (lf 6051198663690790535176) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3350935) (lf 134152364916786) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 134156257230956) (lf 13355835527)) (node (lf 127005875364007) (lf 1117015865977405536) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668972421186) (lf 8855446057362144362542) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17248952553) (lf 801717703512834060) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 3457393) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 9298140877041540218896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407790235) (lf 9298140907827865796680) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528440295513) (lf 765702100633337892) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1677910023) (lf 109964249595928) (lf 1677910023) (lf 1677910023)) (node (lf 136351858475188) (lf 1117024657037197336) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925315) (lf 12819251250) (lf 1925315) (lf 1925315)) (node (lf 1056887) (lf 1062940778772791334) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 1008905279020367907) (lf 270351) (lf 270351)) (node (lf 8486466157489772093634) (lf 1116988373152940072) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 6272640657369000624136) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 129754720993340) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760533807327459983364) (lf 3539279) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438747488267) (lf 1080943082922508304) (lf 32438747488267) (lf 32438747488267)) (node (lf 14765670548) (lf 9150512901047276126260) (lf 14765670548) (lf 14765670548)) (node (lf 16846315699) (lf 9395961868) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 3219847) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33538661834773) (lf 102258474024984) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389369885) (lf 8265123247394833252438) (lf 8389369885) (lf 8389369885)) (node (lf 1153058410315284712) (lf 1062950678135930916) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10330573015638421454856) (lf 900809546141335580) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 855786745484361882) (lf 7895990175650529263644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 13557555274) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 12349423658) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 927843788759089210) (lf 1564823) (lf 1564823)) (node (lf 6107553867) (lf 981886979388424232) (lf 6107553867) (lf 6107553867)) (node (lf 68727060930667) (lf 8560090965708674318344) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522847) (lf 1099008063799459948) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 14764703804) (lf 155653)) (node (lf 2214830105) (lf 1008913531397734458) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 927851479636181032) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484331) (lf 101164197281800) (lf 16980484331) (lf 16980484331))) (node (node (lf 79174032212100) (lf 3342675) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736881380117200906) (lf 6862891436130552741904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106587207) (lf 9298122882434240004148) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329415221) (lf 7453376395475658784780) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10805715085) (lf 3473789) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 123151745089560) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353243) (lf 9150666042126304673878) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410180968632) (lf 90165859549220) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3959660571) (lf 981891931620196380) (lf 3959660571) (lf 3959660571)) (node (lf 4094124085) (lf 7600869292068403839004) (lf 4094124085) (lf 4094124085)) (node (lf 7047274567) (lf 14966997074) (lf 7047274567) (lf 7047274567)) (node (lf 9445859000902036996286) (lf 1098971775351881770) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3522863) (lf 1099005860212703292) (lf 1597579)) (node (lf 319523) (lf 1008919577168183374) (lf 319523) (lf 319523)) (node (lf 12322848423038629232654) (lf 1135024762163740712) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194319) (lf 9127526408) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3342685) (lf 11476787339) (lf 11476787339)) (node (lf 1941645) (lf 7379481334988652527632) (lf 1941645) (lf 1941645)) (node (lf 53332287348809) (lf 7896107285733515526202) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980582645) (lf 8560090972305744085012) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 783715955024183312) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 1116991671687872536) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1843297) (lf 14966390792) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 945846087607533604) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569883) (lf 117658683621416) (lf 51131384569883) (lf 51131384569883)) (node (lf 175930450870304) (lf 8265042150715703230492) (lf 175930450870304) (lf 175930450870304)) (node (lf 1908841) (lf 129749620613208) (lf 1908841) (lf 1908841)) (node (lf 17249018081) (lf 97862440943666) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3244349) (lf 129756465823826) (lf 11074183301)) (node (lf 15369281669) (lf 1008926174237950042) (lf 15369281669) (lf 15369281669)) (node (lf 16174882961) (lf 7600959373956556062766) (lf 16174882961) (lf 16174882961)) (node (lf 1657395039200706664) (lf 6125057699778824273932) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537246853) (lf 3178857) (lf 10537246853) (lf 10537246853)) (node (lf 1974447) (lf 8043681215233716191248) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961242) (lf 8265069196502723313736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130803) (lf 134150351650836) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182836931262867980292) (lf 1116999919636250640) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 1117005965339246616) (lf 135802102669463) (lf 135802102669463)) (node (lf 106994141370981130044981282) (lf 1099000915631702052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719085) (lf 990893084232089638) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682645) (lf 981880387217866798) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 8855446047466539712540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 6567779555349635563528) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 1044932977064869938) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3162443) (lf 1044946171204403274) (lf 1122313)) (node (lf 1035923583015338118) (lf 1135043458626453624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16309215443) (lf 8264979113515059462196) (lf 16309215443) (lf 16309215443)) (node (lf 8255348851) (lf 990893082487259148) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222791) (lf 3195253) (lf 11745222791) (lf 11745222791)) (node (lf 133603213615283) (lf 810733698323546136) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956382669815962) (lf 9298239987019668127816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515480) (lf 801730897652367396) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14429642899) (lf 123156241842200) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 819740897712603164) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 1564856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 974959) (lf 120957419880486) (lf 974959) (lf 974959))) (node (node (lf 10551960966120767406094) (lf 900819991971561526) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1646665) (lf 981883680853491752) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 747672310840082440) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 1507416) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 909835981346619452) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 927851487487967304) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 1080973869248479272) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484325) (lf 1098979473275912200) (lf 16980484325) (lf 16980484325))) (node (node (lf 109960827576452) (lf 3539287) (lf 109960827576452) (lf 109960827576452)) (node (lf 12550758539) (lf 9150287701274697891856) (lf 12550758539) (lf 12550758539)) (node (lf 47834326425623) (lf 9298140896832749518900) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187077582389300) (lf 1044912086343942156) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 11363716799950764785684) (lf 900815587817930776) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101304989) (lf 9150593986731289870426) (lf 15101304989) (lf 15101304989)) (node (lf 8389615707) (lf 1098968476816998436) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 1080971123422527516) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 8855247889082935050268) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 14764728412) (lf 6912794663) (lf 6912794663)) (node (lf 8658067553) (lf 120957688315946) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3309875) (lf 120959567364166) (lf 1089541)) (node (lf 1368227) (lf 1117005970372755534) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 1135026961187029032) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 134149546344456) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 7600869285471334072336) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106505241) (lf 8265069188806141919290) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712114357) (lf 1098979474081218580) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013756563) (lf 878301992559493136) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 963872580610506776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12987084341976450662432) (lf 14966423564) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 68727329366109) (lf 8560280132286187012132) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 123151745310760) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 7896134290838605381660) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 6567671468958578475016) (lf 66528037642281) (lf 66528037642281)) (node (lf 3187075) (lf 108863597101106) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 15838576728) (lf 4764803079)) (node (lf 25841275035655) (lf 1117012567442522202) (lf 25841275035655) (lf 25841275035655)) (node (lf 131955221397648) (lf 9298059828740921819182) (lf 131955221397648) (lf 131955221397648)) (node (lf 1974511) (lf 828753600296828940) (lf 1974511) (lf 1974511))) (node (node (lf 1140973575) (lf 3178861) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 9298059812248247402512) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 8043744296414825070664) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880279) (lf 747687702123823140) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147925139) (lf 10939072536) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 1117010363385823256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 14966636582) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 11140562982) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117288054694580748428) (lf 1116988376039227438) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 113812943986823) (lf 9298239962830412316700) (lf 113812943986823) (lf 113812943986823)) (node (lf 9150666052579048063176) (lf 7305649318299359805448) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375377) (lf 1507388) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241189) (lf 810727101253746704) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605092909203) (lf 7896107282434980642868) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 909804095509331980) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 963856087935844376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555816989) (lf 9150548944137946316878) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775554793) (lf 8117369123332002562084) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 963870385950048390) (lf 136352529055768) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446281242) (lf 963856087935942684) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7047258149) (lf 134155385372788) (lf 7047258149) (lf 7047258149)) (node (lf 2105583) (lf 1044926379995103270) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1080963977066709046) (lf 1564833) (lf 1564833)) (node (lf 57730333745161) (lf 1135006070465789992) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 9002758780282980319240) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 16376070260) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1062960569982206012) (lf 1335429)) (node (lf 6509830161) (lf 1008916280780783688) (lf 6509830161) (lf 6509830161)) (node (lf 6241738765) (lf 1008919572671741992) (lf 6241738765) (lf 6241738765)) (node (lf 7584211047) (lf 74772696760328) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 3342681) (lf 5033271307) (lf 5033271307)) (node (lf 129205167055019) (lf 927820693310341136) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 9150666023434607001652) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250566708) (lf 90169885884436) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 1135002771930857496) (lf 134702591025331) (lf 134702591025331)) (node (lf 794719) (lf 9150666047623862812768) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 11006574628) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 95668450738216) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 7600896313666168111132) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 15571083368) (lf 15638257863) (lf 15638257863)) (node (lf 1056889) (lf 1044928579018358826) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 115462277578826) (lf 1409392645)) (node (lf 29139809902597) (lf 981902379597906006) (lf 29139809902597) (lf 29139809902597)) (node (lf 8781650092016033906830) (lf 1117024657037197352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 9002956938666584981512) (lf 1974385) (lf 1974385))) (node (node (lf 1946296333) (lf 3539297) (lf 1946296333) (lf 1946296333)) (node (lf 11745452175) (lf 8855247882485865283600) (lf 11745452175) (lf 11745452175)) (node (lf 66526963769369) (lf 8855446063959214129210) (lf 66526963769369) (lf 66526963769369)) (node (lf 16443547829) (lf 1044916484390223892) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 927848735286345744) (lf 1220629) (lf 1220629)) (node (lf 1396146124410372118) (lf 963880277192015896) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1153045214564941984) (lf 14966489108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672658419804) (lf 765703200144965670) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280084) (lf 136350381572136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 9298086840443081441308) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 8117197971152999383048) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3285391) (lf 120958225186866) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 134155183489116) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 1080987068958376032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618214931) (lf 8265105211006091182126) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952557) (lf 765688906493804556) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154239495) (lf 3375473) (lf 3154239495) (lf 3154239495)) (node (lf 92484965266054652776169490) (lf 9150548910053085855760) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138003407855819) (lf 9298122893429356281928) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577650871) (lf 8707610890496253411364) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925125) (lf 107214597963800) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 1080987063388209176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 11409285162) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703836) (lf 91265371176998) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489035404) (lf 837768491234181172) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023109831) (lf 927837185984806952) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465800) (lf 8560027915313891016712) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490065) (lf 12348751932) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 40134926016521) (lf 40134926016521)) (node (lf 1333122667058085896) (lf 963849490866044944) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16443400341) (lf 9298059832039456702516) (lf 16443400341) (lf 16443400341)) (node (lf 16577880275) (lf 108861046964236) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 3506553) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 1134992876326060056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389402717) (lf 8855446074954330406990) (lf 8389402717) (lf 8389402717)) (node (lf 141303956283577) (lf 101166076330020) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330320810210796666888) (lf 783715955829489692) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 1116978477548240924) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 13289119814) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 801734196187250730) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 1135007172595253302) (lf 1564827) (lf 1564827)) (node (lf 15638012041) (lf 1135007169977434152) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 9002776794681489833992) (lf 15772246187) (lf 15772246187)) (node (lf 3440927) (lf 1044956072177893468) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 129749620555836) (lf 1335431)) (node (lf 15100813457) (lf 1117002671837872200) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 981902372551442472) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1098953083654209544) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 3490139) (lf 9597722763) (lf 9597722763)) (node (lf 1941675) (lf 1080943082922639376) (lf 1941675) (lf 1941675)) (node (lf 999917328870719638) (lf 7896107283534492270646) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549875) (lf 93468420816916) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 5570453523) (lf 5570453523)) (node (lf 101716973625493) (lf 963869282075574296) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843423) (lf 1564767) (lf 1843423) (lf 1843423)) (node (lf 16846315739) (lf 134151425392676) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 109955995164712) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 9297996768450533867548) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 16376127604) (lf 16577781959) (lf 16577781959)) (node (lf 17249050873) (lf 990893085037396018) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 129755928952906) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 1117010366271782998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16175079631) (lf 7600869301964008489006) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132323242088) (lf 9003056017858387312648) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246859) (lf 3260771) (lf 10537246859) (lf 10537246859)) (node (lf 16040452239) (lf 7896044212248988041232) (lf 16040452239) (lf 16040452239)) (node (lf 12691900403601495359512) (lf 9298239979323086733370) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 9932832788) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 1008895936393117712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 1117002666804314136) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 122607895871524) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 97867675353126) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86322065875085) (lf 900827139535339566) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687948871) (lf 9150548916650155622428) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 6567707497755597504520) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178761) (lf 9002902918560800620594) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 8707773038774536716358) (lf 11208417415)) (node (lf 127005338427527) (lf 1135030262339436640) (lf 127005338427527) (lf 127005338427527)) (node (lf 12470404365078690807826) (lf 9150593962542034059310) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1974505) (lf 97865930522636) (lf 1974505) (lf 1974505))) (node (node (lf 9731956871) (lf 3482023) (lf 9731956871) (lf 9731956871)) (node (lf 102816619602099) (lf 9150593946049359642640) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675210) (lf 8855446071655795523656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621122649) (lf 93469494558756) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 3691192343) (lf 113262784528408) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475188) (lf 1135039055815114776) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 11946156082) (lf 1925283) (lf 1925283)) (node (lf 1056879) (lf 1098969576328626214) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 1008905279020490804) (lf 221207) (lf 221207)) (node (lf 7896134315035445444742) (lf 1135002771930857512) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 828753600028393480) (lf 7315742763) (lf 7315742763)) (node (lf 3195157) (lf 134152767569980) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605864921497911300) (lf 3162451) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 1116971880478343184) (lf 58827831894059) (lf 58827831894059)) (node (lf 134155184259220) (lf 9298086853637220974644) (lf 134155184259220) (lf 134155184259220)) (node (lf 16309182643) (lf 120955675049996) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 3375485) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299827) (lf 109955994943512) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492374438441861148) (lf 9298140915524447191126) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854497302812360888) (lf 1098979475154960420) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573015638421438472) (lf 900827138327379996) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1126004372998078634) (lf 8264925057125391384604) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676901) (lf 13556768842) (lf 15906676901) (lf 15906676901)) (node (lf 2023647) (lf 11408998442) (lf 2023647) (lf 2023647))) (node (node (lf 1826967) (lf 963877535123947578) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 1008908577555300392) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389533805) (lf 8707664918298619166728) (lf 8389533805) (lf 8389533805)) (node (lf 3178789) (lf 13288128572) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 15570108476) (lf 155655)) (node (lf 2214830097) (lf 1080966176089964602) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 963880277192015912) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104396091621) (lf 990893082218823688) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900799099506311300) (lf 3359063) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550791339) (lf 7379400270195359711248) (lf 12550791339) (lf 12550791339)) (node (lf 48934106587159) (lf 8265123228703135580212) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727597867061) (lf 8560181039900245147660) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299813) (lf 131948911853592) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832853149) (lf 9298239994716249522262) (lf 14832853149) (lf 14832853149)) (node (lf 2056315) (lf 990882084149493796) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 1008895937198424092) (lf 6107144219) (lf 6107144219)) (node (lf 4094124061) (lf 7896017197248293535772) (lf 4094124061) (lf 4094124061)) (node (lf 7047274535) (lf 1564760) (lf 7047274535) (lf 7047274535)) (node (lf 2105473) (lf 108863060230186) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3162419) (lf 111063962566726) (lf 1335443)) (node (lf 352291) (lf 1008919579315667022) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 1008926169741606952) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 120955406614536) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 129753781928076) (lf 8264925050528321617936) (lf 129753781928076) (lf 129753781928076)) (node (lf 66526963769431) (lf 8855337977568157040698) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028021) (lf 101165002358804) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161191059) (lf 878297594512916496) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 1135006070465789976) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12987084341976450695256) (lf 1062924286098661384) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9298289549712696230074) (lf 990882084149723172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143888187405) (lf 119857706909736) (lf 18143888187405) (lf 18143888187405)) (node (lf 175930450870304) (lf 8855337961075482624028) (lf 175930450870304) (lf 175930450870304)) (node (lf 66528037642343) (lf 5460866824533992112136) (lf 66528037642343) (lf 66528037642343)) (node (lf 17248952545) (lf 990889780730888242) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 738671712145571973) (lf 3277117) (lf 134154512400466) (lf 738671712145571973)) (node (lf 1026919682161262724) (lf 1008926176385433690) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16175079569) (lf 8265042160611307880494) (lf 16175079569) (lf 16175079569)) (node (lf 132507192107241) (lf 828752500785184780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 702640716170477700) (lf 3211625) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174669969) (lf 8265042144118633463824) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825608357357895706) (lf 8855365006862502707272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130791) (lf 6272640672762163413028) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931263069331460) (lf 1134996725959720976) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 100617327796375) (lf 1135020364117164056) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 122606687060006) (lf 1892581) (lf 1892581)) (node (lf 141304224719069) (lf 1044936279760633894) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 1008901984982138926) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 9150593952646429409308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789388489) (lf 828752500516749320) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178765) (lf 1098976173398622258) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13745036271623) (lf 3195211) (lf 1062977062656868440) (lf 13745036271623)) (node (lf 1035927981061849222) (lf 702640708586242064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134419) (lf 8855274923874838855732) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 1044936278015803404) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 3277173) (lf 13892706439) (lf 13892706439)) (node (lf 102816619585683) (lf 837755296490422296) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 9298276015816687157320) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164312) (lf 97867541135396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159239) (lf 123158389325848) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 837755296490520604) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 1507423) (lf 1876069) (lf 1876069)) (node (lf 14093889000144529899614) (lf 127554489745446) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1319067) (lf 900827140072210486) (lf 1319067) (lf 1319067)) (node (lf 57730333745223) (lf 1008905279020367912) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846266603) (lf 8117315064743311228936) (lf 16846266603) (lf 16846266603)) (node (lf 3424537) (lf 14765457500) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1044943972181000252) (lf 1106053)) (node (lf 270361) (lf 963880284506996808) (lf 270361) (lf 270361)) (node (lf 1053962173196812426) (lf 1117002666804314152) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 9127297032) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1138699) (lf 3178841) (lf 1138699) (lf 1138699)) (node (lf 15772115115) (lf 9297861653864642740240) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215151126) (lf 8855446060660679245876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250681396) (lf 1062926485121859596) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 11363716799950764670996) (lf 963865983540641816) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 139103322218653) (lf 9298167939321234718810) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 108862657576996) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 9150395794262824747036) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118569510) (lf 14967079004) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1056893) (lf 127554758180906) (lf 1056893) (lf 1056893)))) (node (node (node (lf 872488965) (lf 3391797) (lf 127556637229126) (lf 872488965)) (node (lf 1400995) (lf 1135020366734786638) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 1080987063388209192) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 9002902895471056437256) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1360147563759878158) (lf 7896017190651223769104) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 66526426882073) (lf 9298086856935755857978) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549861) (lf 9932603412) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296204436) (lf 1008908577555300376) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 17248821469) (lf 122607895740436) (lf 17248821469) (lf 17248821469)) (node (lf 68727329366077) (lf 9003001990056021557284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 123158389325864) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 8043708243428550230044) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 828739306377019400) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195139) (lf 111062620389426) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 16375513176) (lf 4765048839)) (node (lf 56628003282983) (lf 1135026963804553306) (lf 56628003282983) (lf 56628003282983)) (node (lf 131956429406352) (lf 8265069182209072152622) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177961) (lf 747674507984289804) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154255887) (lf 3244397) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 7896134284241535614992) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139083) (lf 8265105225299742343240) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880247) (lf 91270471270436) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626117) (lf 95668450738200) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1135024762163740696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 1099000915765919782) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975724) (lf 891803990382575654) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489084564) (lf 1135002774548742190) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023060679) (lf 9298275991627431346204) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465828) (lf 7453223270889304653832) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408145) (lf 108863999754300) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541129293829) (lf 3391821) (lf 22541129293829) (lf 22541129293829)) (node (lf 57727112241161) (lf 837748699420622864) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 8265042163909842763828) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 76971720015884) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 1008892084880637976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8389369947) (lf 8265123242996786741326) (lf 8389369947) (lf 8389369947)) (node (lf 136905775554745) (lf 8560090981101837107236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 48929945346069) (lf 138549404860440) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104750433446215706) (lf 981870486713860124) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852630117) (lf 1564732) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 8560280133385698639910) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 1080971125167358006) (lf 1826977) (lf 1826977)) (node (lf 15638012103) (lf 1008906378532012072) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 765686707470549000) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 120958627840088) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1044950569250865212) (lf 1597573)) (node (lf 794657) (lf 1080973869248479267) (lf 794657) (lf 794657)) (node (lf 7315480589) (lf 1080977167783411752) (lf 7315480589) (lf 7315480589)) (node (lf 7584211023) (lf 990866690986704904) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033287691) (lf 3359067) (lf 5033287691) (lf 5033287691)) (node (lf 8633913991695749628042) (lf 963849490866176016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164759) (lf 9298239976024551850036) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028083) (lf 738671708655091732) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 102265520676922) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 837768490630152216) (lf 99517816152213) (lf 99517816152213)) (node (lf 778331) (lf 9298240000213807661152) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 120957285662756) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 100066497314856) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 8264979100320919928860) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 15839256684) (lf 15638257831) (lf 15638257831)) (node (lf 8657969249) (lf 1098971775352111146) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 13556711498) (lf 2483134469)) (node (lf 10773132748219717271556) (lf 1008923975214694486) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15101190345) (lf 1135039055815114792) (lf 15101190345) (lf 15101190345)) (node (lf 62129856946281) (lf 1044909887320686600) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 9150395787665754980368) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 9150593969139103825978) (lf 66526426767385) (lf 66526426767385)) (node (lf 9298276040563618513076) (lf 108861583835156) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15944596496403) (lf 963877532305375248) (lf 15944596496403) (lf 15944596496403)) (node (lf 1396180759362289686) (lf 981894675969933336) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 843877) (lf 1062930883168428052) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419772) (lf 93469628776486) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280076) (lf 138549404860456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 8043744272225569259548) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 8559919828922833928200) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293443) (lf 127555295051826) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 129757942218856) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 1117015860944044067) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 63227757748243) (lf 9150548926545760272430) (lf 63227757748243) (lf 63227757748243)) (node (lf 1974509) (lf 93467883945996) (lf 1974509) (lf 1974509))) (node (node (lf 5301723143) (lf 3408241) (lf 5301723143) (lf 5301723143)) (node (lf 92487031319406406334308386) (lf 8265123208911926280208) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 120410684874907) (lf 8265123239698251857992) (lf 120410684874907) (lf 120410684874907)) (node (lf 9150697582724241866934) (lf 9002758795676143108132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 810733704834072708) (lf 102265520603160) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 1117015860944044056) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 14966669354) (lf 1892515) (lf 1892515)) (node (lf 1153060609204256988) (lf 990883183661121574) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270363) (lf 963877534721294388) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 1008901980485435432) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621449416) (lf 8707601867903835865096) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522833) (lf 120958627840060) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (node (lf 1333122667058069512) (lf 981863889643962384) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 16443482261) (lf 8265069185507607035956) (lf 16443482261) (lf 16443482261)) (node (lf 16577880243) (lf 111060070252556) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 3539321) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1482805) (lf 95660598951960) (lf 1482805) (lf 1482805)) (node (lf 6510321693) (lf 9150593980134220103758) (lf 6510321693) (lf 6510321693)) (node (lf 136905641238713) (lf 990893084097871908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330573015638421454868) (lf 878301993364799516) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 138001260109979) (lf 1134992876326158364) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 13288333382) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 97867943788586) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 1135014320695902262) (lf 1826971) (lf 1826971)) (node (lf 127556839325832) (lf 900822184887795752) (lf 127556839325832) (lf 127556839325832)) (node (lf 9224444023324234301610) (lf 97865662087176) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473695) (lf 1098999267706437724) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 134148203937852) (lf 1597575)) (node (lf 123156108116112) (lf 1135017068199903304) (lf 123156108116112) (lf 123156108116112)) (node (lf 61028197556295) (lf 1008923970718318632) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 108860778528776) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3539291) (lf 10403029131) (lf 10403029131)) (node (lf 11476967565) (lf 1116971880478474256) (lf 11476967565) (lf 11476967565)) (node (lf 1108007568553951382) (lf 8265042165009354391606) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664576181) (lf 828760197903564820) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82814444134824463330082835) (lf 878287698908119056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025317) (lf 981883680853491736) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827035) (lf 105015709597704) (lf 1827035) (lf 1827035)) (node (lf 16846315707) (lf 891802892078989348) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 109964249595944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 7600959364060951412764) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 16375513183) (lf 16577781927) (lf 16577781927)) (node (lf 17249050865) (lf 1098979476094484530) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 134153975529546) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 1117010368419266646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15101190289) (lf 8043591159733843034158) (lf 15101190289) (lf 15101190289)) (node (lf 1657386792662171752) (lf 6051198665889813790732) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321394720901) (lf 3309923) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 9297996761853464100880) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 9298276008120105762874) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 120956211920916) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 1008913528579162128) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669491) (lf 1135017065582231576) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 12819136548) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 101166210318374) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230805) (lf 927848737299611694) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768226848834) (lf 8265123215508996046876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803303) (lf 81372987424776) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211529) (lf 8560199075189475590194) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 8707908146763358076998) (lf 13355901063)) (node (lf 127005875298439) (lf 1135030264486920288) (lf 127005875298439) (lf 127005875298439)) (node (lf 12470512451469747699730) (lf 9298167915131978907694) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105585) (lf 101164465487884) (lf 2105585) (lf 2105585))) (node (node (lf 13892722831) (lf 3506545) (lf 13892722831) (lf 13892722831)) (node (lf 100617462112403) (lf 9298167898639304491024) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191345281055680184474) (lf 9150593976835685220424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077785) (lf 765702102512386084) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838675991) (lf 117658683621400) (lf 5838675991) (lf 5838675991)) (node (lf 136351858475188) (lf 1135043453861691416) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990851) (lf 14966734898) (lf 1990851) (lf 1990851)) (node (lf 1056863) (lf 111061815083046) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 1008913530995081268) (lf 221199) (lf 221199)) (node (lf 8486430125394151096454) (lf 837768490630152232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 747672308961034248) (lf 7449960491) (lf 7449960491)) (node (lf 3277077) (lf 13289062470) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869319544422404) (lf 3195219) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994520702000933650442) (lf 1134986279256260624) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16376283284) (lf 8265105214304626065460) (lf 16376283284) (lf 16376283284)) (node (lf 9224480056519836713138) (lf 127552744914956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187983) (lf 3391869) (lf 1187983) (lf 1187983)) (node (lf 29140480991253) (lf 113254932480024) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305051) (lf 8855446079352376918102) (lf 15101305051) (lf 15101305051)) (node (lf 1153058410315284664) (lf 11006345252) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 927831143905607708) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 9297942725255005323292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547813) (lf 14966931530) (lf 16443547813) (lf 16443547813)) (node (lf 2023615) (lf 891806189405831210) (lf 2023615) (lf 2023615))) (node (node (lf 1564815) (lf 981886984287633466) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 1080966172666970152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 9002812823478508863496) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195173) (lf 13556596796) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p41375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a1efc3b307bd0f6e1d983da87bb0ecc1ee440d876a1032207c3b5081d126e290849a893b148424e45358a3a14d2272c51f09c9138628f84e089bf147c26f44e38a3e138a83ec3b520f9463e1d991ba8ac7158c8c743238afe0c8a85ec5212179075611881d4a1930e7486450af845a42ba8ebc03d230a055a8eac5770d6d474e08a82d9228605128e8c8ad0fcf23c43f351cfa10e099c2cb83f684cb16841324c838952320a8e6c5770b9e472e2a986b6902723c4409488b9166222a41bc8f1106d4726143837aa38f06440e551c584c2098c0078547048d470e3f088e8a38318043038564a37f066c04651bd80aa01841fb51bb80c216841f151b984621c6c38a82f481c30394070802a803f155400f910ea36f14543cd8528a36b142c29a5071833241c28d9c209070e06140da51b18aea174a3f8c8570fe1464e10b9192a35f1c6c1be4295852a0df2296c5150a59188631186210ac946b645688ef91e223ba8d5c0c303a546a62cb85cea34f01548d2c03d0109468e3b587730e9946861db847ea33f063c05e81caa33b1e7c305874ea337148436883cf09414666290908723021b442505197967a01c4565519587ee10ac1f151938a2a1e6c29490f5074d46461da85f50ac9463e2aa801f04cd0dfe1cd837ea31b00fc02a8084a317177404985450506230440fc849103d462600b801f0109461e8bf9180a30b006c042429385ea00ac149918383320e028c0c05504cd45fe2cf859b0f0945f6143837c85b308a416c517b8e360dfa876c79f21d945e62c2804d0b7201fc8bbc8c90f87229c3e150a1845a165c1314821a14220828bac0cf05610e061cd8380a2e70e6c38d8380a2e306440e8516f8f121a1c39c516d844e024c13f516b8c5e18ac2b25169890a12f28b3c22701260a128b2c3f708620f8a815d04b07d640aa8b1c4b7199d458625784a9095a337a73ece7d1d02104c73b515f808a055a8aec7730ed21c0a8adc41520a545661cd866f0ce60df28abc22701360a128aac57f0d6d454e08b8039061642fc85b81428fc3229c3f047e390921f8a8a8c5510aa61c9a843c5a1210d453e2ba8597222545363bc87750ee6096c1aa81f90581235e3c5870d0bfa13bc39d864111fe240446b514b8f1e0e92899c5150f2e14aa3abc0c3017a1d5c02c802a864708ac1919132a29315bc01990d0a28f089c334836705ae20a41405145902a1ff28a1c8270fb54506889879d0f0944fe1d985230a420f8a89ec1711d5144ee37886f90f0944e60b88142a26f026c141482791f2209a89ac22b063a44ce0228246a2633d041358ef2a25f44bc2b9857120b544be78d856f1e3944b62b286970c1d44ae098846ea2530ecc02d80e907c50996116806105760992893c33b210d4496051840aa247064c0c7840aa243212c88fc90d1041447628a852b0366446e455911992021fb288bc643222b428443851138e2e1c542b251118bda18ca887c22d04c94436051840ca10f08b4843510b8be2103420480230e3a1592884c5770d4a173a883c5770dee173a882c1df01ed440e38c85090ea544060c384c6a1ff186432150fd8c32092c15850fb8146103a87cc71d08d2138287bc515042e43cc29590f590a622c645988b0a1e7085c1d450f18e26062c1b650ef87361c8c876c6210f0943ae28e850d0a6943a628f839b0e4a1e12873c5c30df54396352875083ab19f409882f083a7074c0f381d4a1c715b411e50e18b1a013c1e250df84d608ec86ec07d11f71ffc3dfc8fb0f7d436e1fa8088a1b3040c06347058e361e12380c7050ed61c0286bc79f0e994356138823a8473088c11c50d3844600dc11f50d18446433e183823e919f23b446750cd860e432e3978692a1931b540b58350a18f042c044486590ca23e43fe50c58206021a861c67b0e4a0bca860c117028942fe2b9830b047d42f636a816b093d42ee1d88667022e118285cc145216f200c3efc8d30fbd42d637686f30f0942ce0af86bd02f61ba4858c7e9116623d2046c71909c1022e046800f011542ae1da90aaa15f165c1a0805d04cd42b68538156a15717d4056840ca13b0a8484e50a98e460df2853c12302420802440c5b9101322044044e3f8a4618c421a4757837a070c05e8201024238fa3aac7550ed21d5a71fc22d018e00ac0de81c31c7d429602f802aa10708c418d9082902323142dc47bb8f762042430c8a710c1428e3b386431216428648688d490b323e443247ad8f5a2162440c8f91189205647c88148f6b1ed444048c78b0a0f0a3d8c7b1118d20ae3da882a90b71ec442d509f805e392284ec2a31d01202e47d880aa13719742e85099854239aa84bc80b11f6205a84ac8f9101120a6414881991da2062849c5870b71424645787d391ba1f4a847c16502d200aa846c16702c600aa845c71903261382844c0cf01f1421e0308266a10b0c4c09282f0a107049433982f0a10307a40f881d0a0ff3f9c20a8fe0a0fb063c0c9840ea0f73f8420b8feaa0f31dc43b781bf038a080283bc1eb03e6074283acff7060e3bda839c33b06b908ee111823a85d308b42a982e904d141c63b88769051a0e02837d06f20e20bf41838ee2a0e33bf417c8f9ea0df3bc47cc83011fb941b63b8876f20d7016471fc05d0401369e8358da7005e00cc71f4da7a0d636ec01b8da6a0d700c401a80391b51) (q (ReplayFast.packedGroup 6 0x187c21383fb191649e464c923f8e3214043a951df992a49d455b8b8f016a1e641038beb23be47e63e988510751477e10391f923be48fa940c0f722f21f5430b88df18f618fc21b85af18e549fe285875292231e84488527d819e18648bc527b830a0e1c0db5279872a452a8f8d1f101ed49d655b8b8f016a081c64884f724ee32543cd852b115e0b1493a527789ee1e5c87b527598861f4c939c0cf01ed49c63bd82c0a4df13e43c6852aa47b0e5491e526d8f1e49ae1d3873b24d3234c426526790e2109c1fc83fb19161c649195211842e4842932d1ff0c81474629691d102f549263cc92488fa31f9c3e8526383be4932930c71307f6131a92fc28b0bed49768468352a4b70364214523d841248f292cc72509c9495e1248338a4ab030405d802aa4a7034421483eb0c854946067924ca49f0104063524d874e487407b524b8c3249269119247a40e1902922c5fd0f1613ec0c3870d07f61cec91384c6a4871cec3f8c7f11211490687c90faa47f01d4639523d89f2484291dc18b098d48e602a910ea3cb47942955105a20a06da91bc597221d48d60af817aa467064c27152318c2e109a917c5a107c148b60c384f324571c342635229841e2c92913c849120d48960ce872509c519163bd84a08c7f19143ae863ea4470824910c799074d487e39d87630c8148763ea8852a4371484231908aa4331e6c1d35217807e091a90ad11b036d484e3ed8142a4231e6c8ee520f91b6190a906c1b7223614aa905c79b21ed482638c84e2a3bf10dc8ef80f6a40f21544705205843a14d2901c03f2369480610e8910a3ff47cc29651fd843614d23f4c7e910a547ee8ca8088a3f302d407d51f7888e10fc64a8c7b0b5e185c32151f58a5647ce45888dea3e321c43e651ef8216022a8f6c2c5188547ae30f82b0a3d3165c8c047d781f21f5c32151e78e1a13128f2c73b23c7234c45551e1a3b6424407c51df81a231ea8eec3a7239f214c458852a8ff3207c3fc51c9808a46d62bc8246a333064c645519580a2014c100518b8f6e1fda8c3c5750b9d45f60f288bea2f303dc32087d78fae23828adc0190109454e2ba91a8a29f0f2425051478e1a23c289cc0d101f144de46d8640a25b04c433e82f2a23b234c39e429384620a4a3abc0410ead442e1da9194a203089c8c550ed8af644b2873c22d239d43961f59178a1c708b48c350df84164472868c2fd228d433601990dea16712bc85950bf845a4662844c031227124562b990cc92270e6c8e449118a3a46d214ac39f0529243e20b915a921b1c5c876490b873e45f2480c22d229d23fe111915291f3178c89b48f18a2e4402463c3ad118d23b601c90be91cf15cc86848dd8446438a459c3b52215229e36390e6913b1e7487242d584520b5211bc223046d0a061138280850b089c1424283844e0a0a1ffc3af07fd215e10990888a57145429543bf875a0efa1e2c3ad07890956112825484a708941294257844a095a11ec223047909fe113827e847f088c11f42db84520b6a16bc22905ad117e1d8845e87830eb41e043c3875a0f0a1e3c3ad078d116e1d8845a88bb0ec422e44c38a2e130a263c517098d109e28d84268fe7215c3f9485590ae2152412c85710491f5e42b87d683cb22cc0f247ef91661fba43cc8b310f12126459889c8fab22cc3ea47e991661fa2006c8490019201e42488068f9721243e547c590921f123dbc8a70f6d224e45388929107229c44148db91ba236a43bc8dd10ed047e478811e906323c4418488991e22222469c90111fd2266480889890df2404437483d920220f2417c901105d22ee48688ba8f7324343dc4897921a225a443c90d110d21c648688709077243441d4833921a20ca461c8d311cd228e46988a29123234c448484791a6211a434c8ed10d1211647688448f9323b43e447fb91f21fea3d5c8f90f5521f647c887c8ecf24543b348c1921e1d9a45fc9130ecd22f648887669177242c3b3458f9186163a2a2c8bd0a8922e645d8544916f22e42a247fb916e15123fcc8c10a891fde45f854483cb1fe40f247f58fee07923f9c7fb03c91f663fa81e48f731fcc0f2411f8fb2047a006c7b900191ede3db800c8f671ecc00647af8f5e00323d5c7ab00191fb610585150a5622ac48087ed030a06d447f870f0e7222a4486883b06060db2867c2230ade433a262c5170989123e28c848e8923146424844258a361092211c51b084510a628d842888c30ec423045298a2a14a2293c5150a4d46fe28f91bea36f085c8db51af873646ba046c51f011946061169180a32308bc8c8517b873645ea893c5a1224d476e10a9132a3b31e6c87951578bc6455a891c3b5224544961da9124a25719f489550fb876a43ea8ddc57121a543ae10d90eaa18708c4861510d876a4432870c3ad21c143e628f90f8a1530e6c854508b8a12422a160c39f0581091e1158246886b148c21a44dd8a3e1372208c3b50821102e1da840a88130ed42045085846242121a7c39d069d0d4e1ce835286ab0e741aa438387360e0a1bec39b06f90dee1cd837a84cf08b41334263845a098a134c22d04d10bb611882ec85e308c4178446f876e11ba130c22d04c10f861d983e08947148425144a18a42128224fc521093d0d361ce834c86a30e741a842f584620bd2177c23105dd0bce11882f2852f08bc14b43e38766) (ReplayFast.packedGroup 6 0xe741cf939f8b420184134539d873a0e7c850539b8b961bea9ccc5e921f54e5e00c80c6a72b19742245393885642aa9c8c585077d4e3e26490faa71b015c1f0538b8dee0d829c4c6df0d214e1e1cd839d270b04c433e82f4a70717a43075381919e17fa9bfc003000a0a1441482daa6fb19cc177537b870e31aa9bcc36726ef17748b353758f9220029b9cb8107122e429b8c6df156d4dbe0a190b711b94db61f58585009a0f129b5c039028642dc11e53698b2a0f829b3c66b023a117a9b2c8c310054d8e1cd839d05de0bb42a593618026091a1add35506b54d7e0a187df100608fa9aec6690d214d6e2b9866911d71a444758807047d4d6632e82caa6af0e741ac53558ee21dfc37d5353807e4d462bf8246a69f0e741cf934d80aa09829a5c6190c814c562579314a6931c3c45d534787260e2463053459066212a9a1c799249b084c926534188da128a1b8c71303160dc2947c67b251d4cfe387873aa67b00e411b533b816a081c0db53398d3a1abc8b553378a6a1dac25045eb8bd6183a949c0d925254cd645888490a56075c263533380fe4cc647d823ca14b080409590a4a65f08440bb87e7115a14b2996c19d0e4a1382995c79d0d4a1bfa8f1c78d23c54ca63d286fea64f036c06e802aa64b1434991c7a523f94c860c2931f8e1e0db298ec6d306a94c6e3c684eb0a554c6610a852c86731b0c0b08338a62f13e40db531582be1af4247483f906e20fa921c38f24854c4e37487650c75342625a84a91a114c2630b8640a42b082c0c384ed242a14a28b1c15d0d7e0ce27fdcff90dbe3fea8b0c5ab185d34066808b57167212ac5a44d01a2c2458c6804cd3a612334a988c4b309622bca987c5ab18714c262599308a61b05ac2514cd3a616334c25a8b34a617129c2548b3ca61312c42528b4ca60f1af437251d182ba4742982c18d039540e673e890f207104ae097812b04014c0e2538aec978713d427b84e917854c06231849aa5ff13d427b8af4a5fb10d422452fb82a6072a97cc3f50ba947463c98211096a474297bc20f25eb0e4c8a552f38f1e1c34277926aa5e30e6c0c88200a54f06441c042e985d24a9a965c161259549be17b92d320dd20f641e884ca433085c90c5137832245ea64ac4fb0bfa1e2c105926f226e479246ac2070f1602d464a45d7917623522eac5d50a8e175a882c2070faa1fbc8825091a12203da977c191171d4bb61438380a5d7058436181e510720cda3fac7f501ed4ba610a851501f21f343e987b9115e05bc29652e788c6127a972c57b0d6d4b8e0258254a5c301cc0bd52df827208140da52dd841649ba96dc70d0e754b0e96181b4a5b313d427d8bc6a5af06340a581cca5ab0b3c87852d3824a0bb2968c16b0941478e29491e30e7147963c691e4a59f0edc1da84dea59b06440e752cb8d860cda964c01b02ad4b1e3f9887aa58b1fc40db52c38fde2102921c1850e1e490c0db5137915e1d8c89b47ed89f21fb2960c36f098e212442052bf8f6222da95ec7e110394aee23190bca5731edc40e52b78ef21d4a95ac723051e0e02948c39b25214ace01e92b1a32a0212957c0d904f24a32954c7e7109e0ea294ec59d07c14a6e2869170a503064c28181d0a4fb1e84900527791b618fa933c52b212249ca914c899115547e615c8352a3ef0e9c8f6c1b723bf1fbc429519981a203da64cc635059532562fe927c98e701141234b25910e22a42964ab7956e0b245924beb8af2174a592d229192a1e6455b8b25088631cc5f591f71923238463dc85507512e3e1439172964b32546488797156e49dc5c7821902122c9487b4c69831a063c0154b2589ce13a48cc4ab7a3be2c9455b8c438cbe43aa55bcab704262c94621878723be086c64a878b1932143c29a4c43992a477c592821b156e2fac6218c6901a231ec21b8c730b5e01d495485fd0c7e237c47087d510aa03ec91080b123d931a65f58b25156e31a421b8c7300ea322e8fc80f898d3310c64a91df164a086c55b8c7b0c2e499c058929c98874a6c621839f192a477c592821b0a3a139c281850f191632642fe870d24d60e24634819112260a1c1c087750e3e4a040648201058204a4953c34705e14a0659291df0a1e326494d8c430a06322c38684e7192a17f4935838918d2064414383810e3e1dd44898beb073e086c28e8ab7250202c40e5812505e24a9c63d80e9255708041a382c0a54f185c1fd92a6a5372adc94d92af25551fd63e987f4a55f033c05892ada3f203da955cb2523be086c64a929da2e231a494e92a999321e8429a52a78c8244542135267a2f203dc2fe87cd24ce3262951c89910e54a6e592850d23bd235646a8640964b2c9464891df0f364a6c87b4c83831a052c0e74b25992232543cb8ab7042a477c9518c99089e148c1d490f710a613a44588c8b0a5a422c592846319054a963b587730ea54a8e6488c950f2e13d487b52a18f421c6c3a9529f8f1e0e24926529d8f3217f4387838924d6139c2779198a53713d42748c9919161e7c94cc60b22054a5e3668784a52b0fec949c61f084d4a4638f837f251f19dc3c2528d8c3e0aba945c5b925131ec43ff5287a0fa10d2942c853116214b2941c057010d49d63918380a3db45c41c48c68a33346640e851df956e2e3c93a91df0cbe195c21e8c7b23da081c05a80d101ee1f4c42887cd10e2))) (q (ReplayFast.packedGroup 6 0x350a6a3c47308ee36846ca856d0446351c6bf8d85292e357c1d7866b0602434c3fe87fb0bc60a746ab4d479b2a1ddc0fb9479024a11dc151829d0702350c111856d1a8e1ff46bf8da11b0a525c6ab83af0cce178c3fd4d47806e15b411d90d31a8e09b417b8d6d2876353a6a3c0370ada08ec869826d05ee0c1c1768d630676351aa4ec2170f360ea48dbd0f5236d526e08583f6a933072c28952c7a58e109aa4bc5210a46161c2c294959a9a463c6bc5493824a0bcaa48c0f10fe5434e2b690d2a91f363c20a8d7ea91b19cc092831b05e5522e18f9216a913147c2919124a90f00eca42c1030109520e027858d07855206333946f218133b625a8ceca8ff1ed43d9547d8ab211baa3dc4770e9d45f628f8523015a17d420844218ce60bca20fc421083e45f25a9c4e916a551e6290851f225551de3528362a8eb0d541af54738d661d42a38c14328df470c349528d81b24a32a36c7bf00f551ae3cc8617042651a690783a8a3e71e5c8ed91f30c85519e3cc83a2a41f483c4285465842e1e6c38684eb07264bd4a31d2690e71518602a803d28bf042c042545d824e11baa2dc57d18e5516619d835898ff12bc63f5457824a457a895c3b72255515628f852328a717a4204545180ae0f7239ec78d0e79498e3d0850f23f947de27d80b5040e1e2c1ca926323ed513e35e815f0f2a0ea442787e7111223bc0bd849107d61ba2a26c725033a0e02935c78f0e1a49aa878c385060643c2294c4b509ea1b948d68528a45f0184917544b8f461c0a382c79f0e09512608a86690606050c8a1d14305b54ebe9d793aca88f013c12954458b2e506aa21c2b3221d510616d882926ed50fe2ca83dea87b220c416543b86760bb2a1cd3b108b550de36f84b8a86b0c240d490c0a8671c6426e54318aa6099aa17c305035242e411f542d8bd21032a15c68b0bfa16caa14c6df0b65509e2fa840ea84b4a2411d54238a820ffa048c3b1023602443d554218b0a0fac02683c2a83f220c40e541d8612432c0d488e90fc24302a0dc33b04cd4b8e2c392e2a83316141f585b89017202c3d75417a7621172a0ac33b05e1504e44287e3028550463b9876b281f1ac43a7530d8daa4c32a06c5490a8e10ac1ef940b80321032422c23f073221144005409806e00cc6d85403851a06641bd482b823a0be416d9403047d206e01c8367022a0a1440d881510561ff416d853b047d1ffe40587fea80f12dc5e35405812e35941ce835906c21ab41965403904e1ff2a00c20923ed4ffe08e866b08c14ff600482da91ef215447b48d1918623429fdc827108531ee3ca86e518f623da9fcc79507514fde264840aa7eb033c94fc213253d4fce3d587daa7e30fbc2e653ef87360e74339831905dd4efe84a8252a5a70e6c1ce831725a5025e04b8d3f054234a204bc2cd012e15cc9df53ed8aa6152c2e953eb8026008406353e9922a4d9486753c38a32117a47ac39b073a19cc18a82ee812f4fa49e19387059a1fe468e8d291b0234c401c93ed27d64f6404b823d04d64fba04bc667022e0ec43fc82250ffa2014401887d0fc2230c22f84612182050c3488693095e1af40af870d09e6061c10287890dd242cc47a804b109207943d58097098d4f6616693bfa7b24efa9f7c1011a414fb617b830b277d4fae1528d971ade00e49c38d8107360e7411f880510061f8446190cb1b3a19cc17a8013004243040d080c6a197199c86553e987360e7496993e7862635929f2c2c90ba14f8e32e85cca7c3004c00d90c6a7bf004c01093db8212031a9e1c2cd07360e749e182f725a64efc1858d30a7874e1c6c083b11a521fe42c3826d044a0e6c1ce839f27860bb496982ef021e008469886610ab200e414b88dd1aa61ff443e87fb08c217742f184bf1b2e4e646bd53c38ff209b49e18238a18b00ec86253c39a524f0c1528d96a787200c46193c327b3367418a8d64a7874e1c6c08667122a35ba9dec39f05954dfe2c18262a38b0d9c9bf4d918b0a16da6c3c39d06c135261b38d528ff335249ce87f89aeb156414b47f99a92361c9a78d2107360e7c1ce82630aa2098400c8297045a471417b85830a8e01249e18d9127b24e846ba8d651ab6354c1d683eb226a4f6c1148d311b3a35bc08a866906ce1fe416d8d7b277a20b29eec8610fed1fe62f187f922ad4f669ec8d90a7b708b41ce839f063e47129ecc22d073a0e7c2b58d9d238a0c7c6b24d879b0e4f5e6c8856d1a7d4f5641b87d8a7a715443074d879b0e35229e8c12505e94f3e0af9307279b42c40bb53cb809a01fa9e4c5590d6d4f1e3d593c58f8e02da1adc39d06b516d694485b4a77b21849de840ca7870e6c1ce839f04c2006c17a855304c54f0617782ed0aa6006c13453bf87360e746ce937d1ab5361e6c38d90a77b10741e14d879b0e4d3c6904d879b0e09c469f4d87a74235d469f858507d60134019823b0ffa20143ff87ad0f861ec41e2807f0b7212bc6c353bb900e08ea9dcc5f5015a0a5a95fd2bf0b714ede2ee87faa76b0bdc1ac53b38aa210329c4d389238642229c4c56b06064e229d8c7b510bd4a2e2b6928b11b943de3cd84e921ed4ebe25784b515a54eb656a8a7d09522b729d3c771073a1dfc9d353ab8a3603640f253a990b61eba9d3c36106b21ab437d536f822a0bfc9b753898cd24e229d2c485077d4e8e4418804a743) (q (ReplayFast.packedGroup 6 0x45c85c45298f1213d425a821123c61d84294558d8afe416a8e7c79b041e13d48e792f6a4671424919558b8f2614b2ac4c021003603aaac3c2dd219156160b5835482c3058424755838eda1dec37d53cfa79e2a5aac0c793186955fe2548c22a66701349b6933300f954fea9f9446aafb0b74196557b83ce1382aa4d54919ba12dc68a55798432538aabbc5110ea155d62858480aae70b748bd81f106a955c60ae9500a3bb13dc8ee44918d7a1242ab7c7970a5940ae8158e24a6630fac7874079a66201e2ab6d0a702d955ae1b98200aad31ad42c0511da23a2132858d0b102f5559e83d8e60aacb16341e355638066353c1f5804d21b9558601b8e80aabf05ac1a953bfa77e1ff2a23c58d288d557644c884ca58b061c96292daaab738ac81883e9209906e60dc81d70375503e01c823a82fb1dd43b6940e82f305f40ec8178a5bb11cc24f511b89f24b7488d81ba8fdb1e343f655599a2a2d6c2548d04aaaf01741335555a25a0d52aa9cbe115fa04e45b45551960e30d42578c20aa9f119c0155523aa463c6aaa6c061221d54f602e953c901320242db554b874a23dc3745549896612d467146e5842212d435f815d0f261b92a94d529185d551e9228ab08dcb14b445687e7106e23bca80817706061b9290ac4b5242955163c486870dc9550e02a805306a955063c98211096a14b284bd09704a554fe407886121c154f61a08266aa773c546e583e91e1d54e620b8426a46b12bc91a5537842e54a2043c011010d54d60188dcaaa5f083ca97553390aa0e92a98c3bb092154be25a9528aa5b0494178552b87d640c2a94c79b250a4862a93c50d089d5496095846eaa473c5c2098f1087e70fcc02b943eaa430fd404551ada35a14b2a8fc19106fd547645788db0c75546e78884171c914fce9f98144810f006404355198432072aa8bc42d2219545602b83deaa2719a408a82daa617045498555058a96151c19d941b00360bd23abc22d0ead20ae335882a90370bec40d53cf895e4f3a975c51925d5513e3669504a83b12aca27536f8ade50729a7c03926dd0ba602e82e8a62f082c98b524b8f32492a928c21324a11fb61c687eca1c74d3c87154f38b2253ca848c215212152de2b694b6964b129c5925511806e08ea382c39b0e0950d601a9434a52b036494a526183164982939c21324e50d6e18e835aa5c709bc97153418d9a4d02990c38f2641543e1049278a503086c94042958e460a5247cc22711f123b611188ecaa1b04d4a53508b8a3e422aa85d50b14160e1c4c8550b87120e544bc55098126177414155078992103aa82c5610abe423c01583d109414b4636a92d0aa0716442c98784a887165ca2154fd8a0e53f2a80c6bf066d53fe143944ca9fb118ca7dc19309c153e62aa854d0b9953de02f83dca9eb07c40f481cc882317b420854f38bca15d42b254f18b320f7aa77c05b04013a8e06884249d2f53bc75182f91d2d53be18282fb1dd553b61ab8262a9d7045485c54e9a0660c047d654e78ff209b46b5435b864644d42bc835aa9cb4a3c17954e38a46037c10054e1841e05da4b0c22d07661684889495f92be25842b254df8412084c1078a66a903129ca404a3d947a12a452c54dd842e083c5ab54dba00a104c7ff54d9870a0e1c5c5430d859e0c32929c61701a2214c42887d510f2236c92980f8a9af18a42b25091819e42448ed54d581a2185c21454d38156134420754c98eda1dd43a654c78f3a1beaa4fc6ad0e01522610581b4a4f7082493d54818f264c1aa17c03906165202985c66905b12c963c98211164a4c526abc48526cd351e338846e966b5254a5483b90a3a148428f85a51b16351c6ab8d2507ee05c459a8b37167212149858d850d4a11c459f84eb1b1d355e290851f1aae3614338846f0026527c6a64d579a8e04d46a681171aae350c2b68039291250bc6b95489a98e34b4a648d4c9a8f362ca4a94a91a9a0ee42d28d471a6a34b423a8d85090a11dc6c79489297a0fdaa44c5210a3e333426094891afd534633986b6a17300e485c823ca99f19cc17994cd85320e02a65c57f063e091a90ac7932429532602a9484a98f00ec69650d5844623b48a288f89aaf08ac22981fd03ee1df401f8055297e52bc9a98d7306a2357c09982f70ac60984335802b05120a841518d571a5a43546cd54c590c22012a4ac5210a4652526a7c0331a9d42de85b94b0a987042c8c654c1807250ba86cc03b01424362a5fc31f26a552f602a9486a977463c1fb54b986760bc400d941aa96f09c411e54b58036099aa59d365047952c601c8142a95f15fc18c9216a95b0a7416053338f8a218a63fc04b26652c7658e8c7f16412c7625384b5163952ae1528d2ca94f0a84a5354a987ce362aa53cd471a5950ae471942aa94b17f434553b7844e15a49db517d824a0c5c179854b048d44fe0bb87e9074934466888bcc9a2713a46894d479a8e515469a8d951b3615a46a3917d0a3e148ca5284731b16529c6ab94971b0a089c2ee83b1116e440442d82a90816102400c8551227e35e41f3848521c2443c6a645fb8bf616caa53c4731b0a199c23b8da0a94b10646c754a385ee091aa50c02102ad433602590cc9a2334442768d16a93f0154a2f548f824a055aa1dc11d05b5351e6a38d9b082e35fa86ac3672881353e2b690d49a8f523c69a8d470546) (ReplayFast.packedGroup 6 0x17943c187750f021db421d96a70c6645fcabb86b30bf21dd43b6875109ce18443bd83612cb655cc96896af2aa2482c5b8968b24915abe6f3949d2d155ab62c88f718af21742798d20b18153b562bc95aa9bcb38dc6f2826d1ba137ae6f58f711e6209ac71d4deb9daa375c1368dea9dab09c476a56ab88621122b54c2a31bb95a9e2cc84310c6549966058c0d15fa5a1c9325607ac0e400ab52d18b244154a603b817a9bcf379ca9456a38b6216bc5ad541d841e50728c5d2072ce143762b990dc9ca70d9c4154e39a37e50b26f3d2492cda2dc26e9cde71ba609b471c4e4b9c9609ac7294f4b84d63d2a796c04f231536ae6d5826d1b6d3916725826f1c893b4e796826f1da55a8612c83609e8f3d1c1b04ed59daa09bc798564187ee10ecb20569f865e3d1e19d832c9d9700cc03d88fb047d37767658dc71bba3822765cf471d9609bc77c4f4784e209ac7a3569d8ada15c482b569b8b36443a6eec26d1bb95a662c3969784da4a2a0bec60d02f937e633386691bf1437613590dcad2b19a434956939e323b3e767826f1b95376e6f9826d1bb53c2633386929b933c2470c8dc904da377a784d6931e1209bc766569384d609c47ac56918b225a3e2ba85d0ad1b2ffc1c38b729e87381477a826b1e8559f61c3967cad172dc41c38bfcad13482c66e5687981e302c25a8afc9e733ce425884b316113ce658284b718613b8635394c69d8f3b8413782711d8d3b86770826b1e71437602590dcad0b1db43bd9662a1bb00cc86e823cad0700e46df5681a4162812358c6b10b0159fe2f78632a41f1e649079222acfb0614a0052658f2e0844932567b841e59ca983c795260e0ea2b3cc217041e2ce2b3bc2172ceb083c4b246bf93d6289c4c48a05148e1afc27888c0ace71e641d456718f321902abbc7750eda55da942d28523b159be0a9832eacdb1e5c932566b8f3218f2b34c1711d4d599e3b6877b2ccb1a9c37e56638d4e1bfab30c7990c7a481c910565f974a12d4574565d87660fdab2dc217041e08245775659acb20e241ca8b96acb332e41c38bc8acaf04c423f5655850e4a9ab26c4ef2c99594e14382e5235d1316386818709e61312b28d2e70a252e6eb288389072a2e6ab28cbcf070e32fab27c57b29a1520627a852aa35b1e4c25391ad290158162f6842d081148363c187810bde0a5cb0280a5040140e6282874c9cfb0854906490f9cfa40e44878419207959363c7838924c2489c99f564b8d0e4c1c97b520d816a13dc906530791ee1b9a12ac04f04a942c60af90b1260d59260a981d2ab4b12bcad256478bfa4cfab22c1e90a69590e2858750ac831664319563f81a2033c627563d8076031a0ddc13903752a161c4839515094bd6343878904264bd4aa2c8f7260d1d863b09544ac771dd43b6850b28e558e62f2860eac6f3a9c7cc82ff1de114b610b852cac6b18342b2563391a61cd28b7c79b22dd579616e95e506fd55960279564ac6358c41c98395150558c65478391157158be1eb8062ac5b44b485e562b84120e44aa554d78ef6535c3164c578952315a62ac4b5095e3152b14c12708f1589e896948d08f5589600a8023018d588e1e68062a72f003c9cb562185c219faa1dc6692875587e0a481ca8eb700dc3ad561d85ba500ab0dc69f05c20c9ab0cc28d015d585e2109613a25a11fab02c0a92c09344e6899612ac2b1e541d24caf870e32bab09d2d91a31344e96c8d12866b057419a555987122e4a5a5d5592c262d2c5aa5613896a12bc67f4b4b894e2d2ab08d09525c5583e2fe91e4ac1b19cc178554b8f2a552ab05c0dd00c55826233849eac0f401c1f68e0eac0b17bc14b5603a5a2334ab00c59907b557fe06e816700c557ee2a395fa9f3f0bec7cf4d019fba3a9c1818f9899a7334c6804c9d82be057464e55fd8d3e4672375d5a10dd52e761c2839107262e728a5d5c92295577e00c8296ab4b057cad255c38ce6577a8b2d1650b320fda0ddc3912b86477c0dd55fb8a9218caafcc39107262f3aafbd5f7171a0e1c63355f787220e145cc55f587220e4c5e655f38bda1032af8c67322a957be04f809d040157b6007801101d557aea99888cabd357a468284a519c557a625884a719a1579e16e917b2bcb07c41a855e388f6120433886b6abc3567c23c55dfab3e11faaa7c3b72a9d57760b5959f06a9576e25a84f7232557660ac8354abaf1c3465955d59116214a9e6c6bd02be4f3437455d389562c02ae8c505033d573e359874eab9b08c41aa55cba52a572643c8852ab8f16442e855c5803a0f7aae1c20907220e92ae0c5530ab218ca460c51b24c21c4c46055bf8a0a43e2abbc6b32aed4fee9fd8398ab7b0d441a78167221d56ee232849eab7307c404655b788a64c52adac3c9093556ce0208156ab630644ad7c2dd06fd56b61168231069d230644c88c0ab5716442e752c3a6420e3c0c292c2a9af0f24ac9462d8c5a535aad4c68108fd569e172837eab4b083c09c8391227d568e24f849b02d20f7aad0c3b70766126aacfc231076e19f42b2559d85c20d42acdd0bd06b1566685e8360ab2f0f8cacac05f06a91d6e2b8823a8dd7423c25046e78dd61d6c373559388ca126aac8c465217947760758200a2df085c1c891dc8ec31d848b7558fa4c24a8e95192948fe31c340c387390fe206d288ec78925ee0e4c343911ca3c7)))) (q (q (ReplayFast.packedGroup 6 0x205414157998ada09c46a7928928314efe9df823aaf2f1364269847aa6332c1c5b9813917d118f639b87630c7943d698c90f52ce55e560c9821b0a06073abc9c6c909355e4632e8702af1f1aa434c8564af1b086406181d0833716541ed41978336065aba9c03b2ea55e2ea998736af131c74bb384e2af0f2e9459c813918dd5e1614d944caf0715ec30757818e3a159420084e2aeff19bc33894faaefb0674392837eaa6754cc484577b8d92453abbcc8f70dc55d9e1da857b2ecd5dde0fd849e832f065c01546258c4a571abbad1df07495beeb7d8564aee707cc2725259833a496238ec71d0e4215929d1d3a3047d5dc667f82c915a55dbe2fe8d98aedb0accaa6576b85865532bb4c5e70bd21372bb3c5e90ac95d9601b88e6aec7146c28b809b0bc60ffabb0c7a32e155d7e3d2970aaebb224c25c575ba29235c2a1bc8051126362428c8515286d5d66a629390aeaf199c22d57558cce145c28c845aaea7028c01557518a3214540b884bb2e925d3e43e888eae9b224442f53918a3614649c8574b912212eaba4c5170a32045c22e5747824e00aaba2c1e909395d0e02683c08133205404c828503121eaa16cc66b05b15d06017807cae7f1ff46a7573d90c6201c6a7573b8e5e15bc2ff482381b2208ab9cc6970d4618b2b98c39d0d961e12859c20d00e242caa13c0ad284d41ae24a94e28b8b0184b9845bf8b8a16fc2b24269a0d609a2b95d72b2e6f0c2c1808ea09f0f3e1c7c783eb1be14cc66e593311e315cd6548807315f15cce58c807115555cc62d083de9be737547188db71be615cc01b88f9228a08fab97c07700ea29b2b96c6d109415cae74a83031dcd5ca694782eeae4f1214a9f48eb8ae623aab92cb6900e22ba2b91c4fb09de2e22b90c6790cea1e12251c6cd0f0a19e4251571f8b2e099ab8ec66f0cda1e12aa2c7952a8a0ea2b8dc7992e095c660a5815101c15c5e0a4814f01c147ae06c91eaae271e6cb8957158aea1732b89c21725095c4636386c50ac95c3e1d481e1109e1f9c97056358c0a58d2645c21319151f5e10980d10f32185c3eb570d8d7a12bc374570b8d921beab84c4e724155c1e2e5944aae0b084c0388c8a8923057c2578490a3ff47fc87f52e1841a4b823f4c7e92ce55c062e19700a6331e5c98c5703880610d2b80c5c922255bfe3ce874ca5070fc494156fd8eca190ab7dc023081d5be634b94c68107125402f83e081031b2425040018106000404056f787b65804b7ac59d0f095bcea8185cc90434d1c41056f18c2e186462256ef8f4a14d2b76c5ab17d15bae11682c0a4e349c41aa4d478902351c23d56e984260e9a410c3851955190630c864110420ac2411c61f2526208c15855c58aae5712b73c6172d495b9630b8146adc716b4a3556e187261e3ca3192f6adbf17c420456dd8ed21dcc37f56db8d4a5b6628887548b8f17042e39112ac5b58b4864555582d64b4485e954d2aa95b5e3598754adab0d8c86456d38d4e1d52b68c6a5298d5b3e2e285bf2225491e9469293104721e44114b35966a36520a3c799248e0e8a0a0c147000a0502b66c5750aa2179c89d85ce8c770fec30b878b0bfa13bc386863b11be212443c84c7084f077c21356cb822e04547d856c987122d9ab63c42d21555a265fb838716d12f361c48bcc857f0afcb44565d9a16345c2798bc4abfb33841ca8ba4a85f16bc31f536f8ae650ba8c1c03526dd0ba609482e8851b0a348c155bb8d9a56eaaf8c3192be1515e18b9456ab3b1c54afe558d8d9e56722bec57d2b19564e3669592a4b7187c92d54b7806652da919c7192465557e36a955eaa9b1684aa655178bda545a9a0c165268142961d990a4a58f146c96352ab873e4aaa8b2d65d22c95b16359832ea9e310c4a7856918c8e5a42b61ccdd19b213b45d356c18a0a102251ec49508dd25aeb608a3d12d55b06b608965095e28dab60c4b5094e257ab5fc4cd033d5af613a96bb9026213ab5cc5ed08115776aee90bcad6f02a41b9812d033d594eb29916aad6b30c460f84af16095ace2c88632ad630f24968401f8216007a11cc2392d574d9434a568980aa5a6ab43c1f109c15a1605584d7033d599e77081a91edd40968128f5d04da3c32ae7cf4d1dfe09b48035265a0b209b47b54f6f9d2a3ce674d826d1d813b867288e4904da39fa769cf651e2e09b48284de79e725a1a00fc2c92c76007a6e9c2092315166e6e98ed304e209ac7b7401f8eea1db4ae792651bce5a4477084490c62166c00f96a88b371834b5486310ef608b4b4d859b0c5a0174ace4ee18ef64994b488ee106c217e43ba876d0c221acc3a884e72d56599c9688cd32055599eb44967923155906151832ea4cb49943ba876d2b9d166e2cd8262a4cb0b0c93285e50ef63b842c896b0aae73cfc700826b1de149962f29572a3eb1e5c8fa86409bcf1dd43b695cf1bce5904b4896670bf21844b5592651e7240aaabfd57f1612129c580557f896a55fa8c5d18b2ce559062f28de72d0a55ce30695ab058659026f3c7750eda573cab9877b2d223b846f35577ace232463cc820f1921379eab9829d0bf218441b096af2aee379ab57c2dd235d379eb2d92651e72379cb57968b09ee59b45b955738eea1db4ab98591220e1d3c2f282c32d6310ec31956a782aa011aa8ec7972a3a14aaab9c7750eda573c3bd8ee10586) (q (ReplayFast.packedGroup 6 0x116604884171f5e505c7d6824908b2207422b91ef1bed115e4308585075a15a420c8fb5082e3ebc017804d28424db420e88232156102c7bb84c9044e024c8808fb108ae1eda22cc249082e3ebc20c8fb5294a4f8c88782632472012400d8df7212e11647bb85f529a65e9a22cc4171f5e505c7d680912842218c403885b005e0fac2c283ad045a15a420c8fb5044e024c2ee8d4f0f5e22dc77386612f425eac22c92d108dd11667d8930d08ae116466657ab8cc20ed426484011f621594333857f1f755e8620584c91f624c3422b8cc0a12f105c7d7841d104642ac84b53e385520acc84bd5091eed024620c8fb5082e3ebc7db80911d424f8c79e85970cba17442a485792e8e3b9c47687fd102a21f4ad1840f2a0e12fcb6590971f61568e20b8faf003202b48878f7705525422a52c5f1099e103aa0bc42b0b894f8e20b8faf27c610bca5280ff08994f8e0488ea108323ed420b8faf27c63eb42c6804f2b461074bd08f770bea02b4a139507097e5b2c7d88fb3090a505c1e357a786fe4ee2bd0cfb70cba10647da80911d4200d49f18fad2b46107404984171f5e5e84027858d075a08943d7885b078647bcbd38df6af4310b4b6584c923de5b2c087841d009e16340028d5f1bee5e8422885250a5e3eccb90817107d211bc1e184832f535d2c42f57a19bee1074027858d006a03b4bd080b70f8e1eb41e197a787d23ecabd0c1a91f41568e9f18fad009e16341d6822501223a8401a84171f5e42ac7bb80930bba3ecca52844d01da042c6fb817107d201ec3de87c1102a1eb404c87ab0f9254241e18111016e0aac15681a7258d529632e8fb6a7c73edc0028d5f08323ed420b8faf085650fc00c805f08161344100853127291a2e053842f081517ee022803d1dce37dc2c4c26b0eb502460488fb68447133cb6f40ef8cba1752048c0051abe10647da84171f5e02446fb803d0446426c2a480ee8447105c7d780051abe10647da855101df534c085865d08a214c48fd409188323ed423984771f76105c7d780ef01223eb4215859507b6568c36493e2812310647da847308ee3eec0778fb10cce3ecc0488ee7226a3e6a048c3e9012209ac08c8f3c81df3ec4333856f1f66105c7d785490af250347738fad090a01341f480ef0122238c1358f3d1f3642bc32e849d0baa334436c94a48233165c84d40ef8f5a21f41e0845b083a12fc2044091890a013401b8223082e1d6c3fe88050f5a21f404887c3078a0f0422f93cb00fa162408c817301de4b1a2a1c4850b0a0eb436f86670a86002c00383c510be1eb442d88c3118a22dc2fd868aa857199c47545438cce16142b784850dbe117c43f887d0f6250aa09fc171022e0ec401a804d07d21214bd085430a7e0f1443187e30f8a003409f80b300f55e860b88117006a0134242845f2f422212bd2c42b07bd5e863f187c5027e02d403d57478aee3eea90ed21d01e94f560ae93d52ae15bf61c39222a58b13cc962556384e2558a9b9cb9d26e55bae2ba864f0c1d594e05193daa94715e4a5152978a424a5ab23d28f05e9569e2a5860e82fb05f4b29556d8902541c23f54418b2e50d615c910ea7df12641f140fb807a5d1a07ac0f503b603ea9f3c791109e214447788db2dfa1ba29ecc15d0fe54f5e0f8837ea7171e3c0c384f328014dd60689342a6af1b3c1a9835505c20d8a914c52b2452131a969c71f2b4d4aa63c59646a22b445494a47818eea1e043b69503220d460e3538700a2cf1b2c3814d9d8aa2156417995bc9b2f0c4c1b142758b5a09d20bcc1791b03083c95442d9823a0b626bdd5fb2c7135bea6294829acb17a42074d5baada08026a9c22f04560a9a6a4c2332e5634fe7dd82ff1d8934c62b68fe89a5300dc11f9375016d34862ba860f1a3b15442a485ce91eb155c2a785ce901715742a7860e8bc3156c2a6860e8bbf08bcb754539a17a421a16bd2d12a9a557a13fc6cb06a1094e63481ca83db202c12940059ade0e6c1cf80051aa64ee414e829b1af6365c20b8d28800b00141b38d5b27b207b400283671ab6025c69f8037073a0e6c9c28d811a92239c40287e1286a4f9c69840059a9207b469f839b073a00146ad9385012e360401b8d65062623d416b8d311b3a20143f09434800b359413f8d4903da34fc1cf8005119a0b5c01b80331a52501469082a502020c846cb82cb1b3a177431a973a85af352417b81ed1a7e0e7411f88e727ae4e2c6ce40059a920bdc0f68d3f104e178429c8541047e001416d427f9a920bdc3fc87fd102a209c6b285e10bbe150416d82d70012092c13f45df8ffa177c2f0c827102a352417b81ed22ce0a14a02800906425e8416d45df8ffa209c6a482f70ff215042ef85e10bba0b5c199839b1b2e34748c1865717fd460e3cc85d69a934d5c6b2435b84da4d3a0f6cd652306356c1ad8d31022a07b417b831f1b3a19a48c18d5b05460a641508d491b2e354ca208d2883db0d6c69891831ab60e6c0f681f5054235246b781cb1a520bec0d48b809a930a646a48d6ea307025c1518d971ade0e6c1ce938527de4b4c6c08d9d230634c2bd1c39b073a0c4c17657a18cd23672bcfc20f042629e2bced6350e9d52ce11380930f553cb61128f2ca77f15cca598f08a12f199c230453d9f5a3ec41f497268507024c29e85390a6e425c141453d84764efc3fe853d2f37) (ReplayFast.packedGroup 6 0x165c32e8d5f08323ed420b8faf27c6568c85094a52e6210b4888444b8af244d20c4c059040213440cf40f1882e3ebc08684191f6a14c422581891e7a01847d680551bee03c4227842d0032529404883f708ae1b6c31b872f1f411b6e22581891e7a0154030810d1f5a37dc07888150d1b4f8c1654639899211ba31bc4171f5e10647da844b003252940c48f3d00c23eb402a8df701e20434298844f085a115c2b78681005e003c0028d5f0ffa238c7d088e71dce15e48d482470db244ec17b83290d1a199c2398fb088af00146af8fbb2e8e42d48d44189821a10647da853101220f9420b8faf08ae3eb41f883ef085637dc7d98fb7089e00bc2b486350311115e124844b0032043420c8fb50a6207ac0f4809107ca105c7d783b900c60fd47d98fb708ae218c3dd85fb085a10e416582a905821ebca2345fb889e102c20695f30c6a197c26485d90bf63ec222bd0e12906121420e93f71f61112e048844b1bee0fc47d684571e7a013c1fa8fb70b0a04341f28637083a10e41e188630f760214165803f05523b9c13694468c6f115c79e8091089637dc1fa8fb707e23eb47d9810d08323ed429883e5082e3ebc855844f1eee18d4326865f0bba17ec7d884c90816004404245fb8b0a15a40028d5f0a8612147dd90e12e3a21743d688cf118a17fc6c885b30e5209b436c8ee71f360c7c8aa4457821a02440028d5f08323ed420b8faf08ae0b2c88784390cbe15448bf84cf0811115e2258df701220fc47d683f51f6e16142b483ad1f66043420c8fb50a620f9420b8faf05520acc9f18f77103a205c40a85dd220221843d887fd119a198422b841d089e18d42ff85b30d061b647dd8f9b297e0d8c77382f72375115e2c283bf090612147d884c908de004c042444b821a10647da853101220f9420b8faf0896113c20e842b1f5a013422b8011002617ec79e82cb27c6207443083c109063ecc2428fb1099251f4a8345fb882e3ebc08684191f6a14c4227842b1f5a10b420e806503d602441f280b10492520c43188070bf6011c31b85b785320b0222bc4171f5e043420c8fb50a62112c227842b1f5a10b420e81eb01220f9422b948310c61eec2db8637821a0b2a2dbc24905520b04a23826b08b1115e20b8faf021a10647da85310896113c2158fad009a107404883e51e7a115c130826727c6160c40e88610785115e20b8faf021a10647da85310896113c2158fad1e7a01340f48457059608b420b8faf08563eb402683ad085a1074017809107ca0ed40028d5f05664f8c7bb881d044e024c43087b728420f040878fb70056100c7d984851f6211bc2a597210cea46a437c835088af105c7d7810d08323ed4298844f08563eb420e809107ca120c1e088630596207c9f1444b805e019404883e5000a357c20c8fb5082e3ebc31a865d0c9a10e432f8fb70ad203c47d68fb303123cf48c790e70daa42f43c284c92dbd06262c3804b04de16dc46288c9119642543e1880725c601fc6a7833102e23b9c7cd8ea1063a0d62078c65d012201941dc83f6812310647da84171f5e02442b48189002202b47bb82270bba115c7d980f10a6218dc7d683ad07ce04342258451083a18d431c8df72842218c42e87ad10b6201c46788c5116e353c2ff85b31dce1a0c7dd94cb1f3518e6078810d010e062231bc5310856043422540f1882e3ebc0c480a7015600640028d5f08323ed410080f11f5a10aca78863707be12642a88409099e1e14297865f089103c636d8f3d0c7237dc20b8faf031202ac05380051abe08040ac8fb3015a3ddc04884191f6a0ee438886df1f7611c47d8848501e11c461d6826f009600bc2ee82270ad24394a0c8173118a20543d680992a12508415582ad258d1b6e7d980910c7237dc1f684171f5e062405580a7000a357c10080230042006400885690b4a0ed420c8fb501620924a0b8fad0db63b9c7cd94cb2a7a0d047dd8fa10a8e154c13086df0a8644d416182c51f623a841298451099211bc0d48ba90a5e5c2a36dd73d2e7e508440a90968c73105c7d78189015600146af8011021647ea31bc42b29ed115e2c385851e7a505c7d641898122115c79e91ef1bee09bc025802f082e3ebc20c8fb520da3ddc2c385691aba3ecc1f681890f8a16dc2dc86390c6e1b6c257807f0f7a205484a937725c64b2c41b88bd133a1c449db47c5831247bc6fb80911f660fb422b8f3d04de012c01784171f5e10647da906d1eee177411288c51192205484a87c32a124b8c03f82ab02e64bac4ce8098831347bc6fb80911f660fb422b8f3d04de012c01784171f5e161c2b481891f761b7c2dc88c51192232c3d687c3100e4db403f8d4f1f5a05c4773940d1f3644d47504189a3de37dc0488fb308ae3cf420b8faf08323ed48368f77031211c4078842b0a7b112c1648448831310647da847108323ed47d991ef1bee105c7d7809108ae3cf48368f7701e210ac27f840a81e33ec41d883ed04de012c0178093044a15a46ae8fad0a7a4db499982ab10c61eb4078881f0f761f1400688c526ee4b8c9e5818927aa5062836d4a50bea4e4ca6995071f5a5e9c7d882a91f660f9c242953f0f5f09b422cc2991dcd115e20b8faf282e3eb412484191f6a529404880051abe11642a8917f29a61034297865f085e1144086810b040241b46fb8457103a4f8c13083411f35))) (q (ReplayFast.packedGroup 6 0x1ada9dbc6c92b414e3631883b3076a03a421a537b83e207a40e7533f83d60b02967c193259d4cce8288e2707d640b271fc0e91c7d4ba616e827ea5ab0c1c77552cb8b965d828fac5fd23e947fea8d8f1aa3f70e549b951dda6e62e749bd51118e921d0c3c25101a20212dc2588b20a20331bc25a8b18a1cb10aca1650bf85ba0d8a84bc1992c3141b61c4933e9f6b3c4401b8e769f5b1674364938c81e35cac0784f7786b210841aa4cbd8af61bea5e6c5e50bce1e125ccd5ef23b928f636a95dc910730041c48c3890eb0d1cab5483f86420d8a40bc7690cfd2046365932a8f971e7438146ab8d5616023e4c7c917320e5465e47c9870e2f323e2c54927911f0e09890bc8f8305941e247bd814a029c2fb47bb8d9258223d7c77b0eda1c0a388d69d1e3615a478c46a38d2e1a8c2b246db96e22dd425a8ae28d1b119c23f4639aafe5ad231bc165093d17ee2ce86c907c516262a082da8a731b7c7b544bd8a26132423f448d87660f3cac8856488db00fc042446187660f3c0b2849f08da159222cc16b07c505be3389766822305bc08894b088af0d9c9fe828488ab1d2cbc143c58d92127a1c6c20b09da14aa0c4c4f723e904fe2d78797096647fa08fc2152b15046e36a958481e3352478e40ad851e1c8c1c14099871a0b3c96a883f2595024618f83192191002e09f811b0122002c6fb83f11f5a3ecc08f8fb1090a02647db858507ca105c7d7840d083a0efc4318807015a3cf4078803f1dce09b43ad40ad8122002c6fb84171f5e046c206843b08323ed42fc80b1015a4634153411b81220f940058df71f6602647db83f11f5a047c7d884850b0a105c7d785510bea3ddc08d84bf03123cf491c82a92a1220744308883078a001c22e4189882e3ebc08d8407080202441f2800b1bee3ecc04c8fb707e23eb420c8fb5021613fc2fd411b882e3ebc08d840b027f0044078c00501e2002c6fb8d5f027e4654a2f411b882e3ebc2fa800501e2002c6fb8d5f027e465404885f9016210ec08d413f81220f940058df71f6602647db856907e23eb408f8fb10a863eec20c8fb5082e3ebc2fc80b109a2534ca1385491f36522c153411f81323edc048800b1bee0fc47d68585075a3ecc2b480f107ca00146af84191f6a105c7d784c9284e1a2c7bb812b044e024c2388fbb0dbe047c0bf81f10156534c2058559083a11cc2378ea109064b4401a83bf217e218c42f87ad1e7a207c3e58891118a013ca8484b9097a16cc00682ab0f2e04dc97480b6823f0014078800b1bee357c8ca84171f5e10647da84c9284e17e4058810b0237021401f82a6801702640788091000a357c20c8fb5082e3ebc032800b1f621324345812b07ee10ac20584090156156451e8200815b17d405682b329a65294bd3400b8132019404883f700163eec1d88453005e02647db809107ca10647da84171f5e4e4c2158fb31eee01f411380931e7a09bc025811b0f565b2c23b8ea082371ef43fe807f1a9e05c477383231d41002e1d8845301323edc2b4809107ca105c7d7866700163eb49c9842b1f663ddc36f807d1e7a161c13793b7102101f629c918e8017199c04c8fb7001601342c283b1005e15a420b8faf097e509c7bb82270126177445b87f710b61edc22a936c801702647db804d0b0a199c1d8802f0ad202441f28d5d082e3ebc08f848d0016508420e90ab1eee089c04985dd276e44043fb87bd10460aac94987b704de21ec08d949100f9002e33383b10ad2218c42f8861100e1ed4230800b0fee17746a784591eed047ea1c936c813302441f284191f6a105c7d783f507de37dc7d98fad009a02642fa80ad2156509ca83841d097e3ec424283c110be1ed4bab809107ea37dc7d983ef1f5a105c7d784191f6a02642fa80ad2a0e3ec409f8ea1215610741f2804d090a0f04431880708725294b638fbb08ae0c8c79e85891dcd026620c8fb5082e3ebc7bb865d013203b408f81890992581434581a785820b2a0c4c09107de3eb47bb811f1e7a16340498227075a0fd46fb804d005e3ecc1f285f901623ec424283c510c60034b658f9b1d42112c153411f8cba024c113809107de3eb41d683f51bee01340178fb301e200146af84191f6a105c7d7811f103a218444187b7021e062415d81a7097e13242678fb108ae1214bab41a78b2e19741f78fad07ea37dc0268fb307ca069c87395570032102c207841d0ab234741e08081090a11bc7d841a79abe001432e818905760ae40d390af1f35069e10080ab29a6529468e913b04fd06262cb90a1221e006402e8059294a080426894d32c0a3474b9886f904fd047e04c80ed0cba1a3204cc5dd0126089c04883ef1f5a0eb41fa8df7009a00bc7d983e508323ed420b8faf0c6e1ef43e088150f5a02643d587c92a124ddc08780b705520d940d0811f1e7a425c2cb90a103120f0496895bd090a1b3c31c8fb0823f520c87082ab055a4a4c2458485258e21d40d3811e831303c40028d5f08323ed420b8faf0b2e42bcad18189221d18de32e809107de3eb41fa8df7009a00bc7d980f107ca00146af84191f6a105c7d7807d00f605c47cd8ea108963b9c1358f3d215e18dc68e94d304020164a20463781220fd46fb8fb307de3eb4026802f07ca01ec7cd865d00fa05c4750844b1dce09ac79e8597220e3eec37c8637102a1ff44738fa08c6f) (q (ReplayFast.packedGroup 6 0x2d4221891a9cdb061c24349fd834615044fbc4a7138712bc4b345418346131c2af854d0ab615542a088fd9472226625a895e90e7141451a818709ce0ed473e80b521be04d48d086b30e96275c18291fe8a8315042858a408a831b643948541126e111c51d85e10bfa110c50794f90b56415a2a0c395016a39aa0d1c4c7076a068c2a0850b09fe290451a83950e56288c1fd92451cda28ec05a8447126d1cae9c6843f087a270c49b88d5147515064f781a30a160e5444c84ad1442122422180b51291122e9a283368347131c27383b5076e21cc0d18a39146a082c92c850513fa290438793210f1a0e3c961883b026a23f48d086810e71068e43989f7034612261db8489090a39e2244c3b31ce9068e1d983b5076e27bc0d1841fa06a121481341a383520ecc0d18485083e11dc75b441f890a0ecc7879033060e50aa0d1c3b3076e3e8c23b90290346082c28c8489091640343c68397012a0edc7899047006e1cac47388eb0ffa150442c841f07fd40361db8f13208e0c1c01b85732d56239a7d1c1a9076e3aea4f7c3b3076e27ba4fbc3b3076a0edc52392590a0a281452f838f13df40042428ffc90e7131c28b818710e65c2451c8a2713d74e344e4896702be12b41028a15087624fc06787b90f9a546a45ed38d12a122661ca897090e712fc0d084c709ce144c4198a5b14721a9441cc3fb1072061c1048387140a1c6c4b3919d02be295430b8487258e272406882c3127d20e61d983b5076e403424290109067061c10588330847157c2a6855b0aaa257c1fd879b0a5648a4454876310e2225c21184850985121e1fd92950c3e036443992c71132121c2614833876e12a451f86a508fe04d41fd820b030e1e6c29590df115202d4438893725260b0c4e144c789ce0ecc1da83b72b4212749db86b90ee61dec0ac81f103f2139421a892d066e20e4419884b117a293451684c7131e543c532850b14b60feca9f44c7a76e0ecc1db849d03f20ed4ad0877b086a28b40f8877309ca29344b686b902b224b419b8833109620e442488b109ce279c52d850b14ca1c341fd84c703ae1e3c1d449e78422144498d8a64917b0ecc1db930d2b4212740f481f9076a1dec21a81f10ee613942af8029117a12d44b1895d13ce252c0e592fb08ee0bc44f5895293cf0ecc1db849d2b421ae40ac892d066e20cc425820b27f122f645e95a10d720ecc1db930d093a07a40ac892d066e20cc42581f9076a1dec21a81f10ee613944b38a47144e27bc4f3898893df157c01483b503964bec23b82f113be27ae1fd8fc11f460c1c77448bdab421ae41d983b7093a05644968337106e07e41da877b086a07c43b984e50a1627ac286894b130a26044c984b70a2e1c343c4897d117a110430b898c93d756841d983b7093a1ae40ac892d066e20cc4258839109207e41da877b086a07c43b984e509ce279c4b1897112ee25724f3c20527f125de1fd9146925b0ecc1db95a10ed64edc986895513e612dc25a89e713d6110422190eb0a1627bc496897723ee27daa9fc8b1109254fab9ed73d07660edc24e81f9076a56843bd843503e21dcc272930d096a26244f58a47144e08140c3851727aa034406c893f2e7f0b0c4e4573d87660edc24e8159276e4c344aa896d1296259c10587930a5622b441b9500ae570ed41db91b3036a27f492c8a34836b08240c381b4ad8f1c343c78738ad6b258c2548a46ad3b242442a950eacdb157c2a6855b0aaa257c51a8a412cc71c34b7045e3812a178c142542b806e50aab0cc6cb265120f641e9320ac1307dc3c255dd8d960d3a12ad09504a9568e08e82db86ce0b6c4149156ab1706441bd53d794be13bc52351fb8cae183a8eed1fb23b9426e8269037082e39ea4dfd049206e105473d49b388ee5e32470c1012311158e470810b0ac523868c48562850700dc141456391c215342aa83b30ac6426c815499f85ba0d3c1a6877327ad158e4d988e11c4a3f944cf854d0aaa256c03889310ac60d5c50e85d3209616b41648a1a8ac7267c4f385631ec6092c16189bc936723844d18e251e2a267c138904b0a9a15549f2893100e2256a4d7c029002e055a4d1c54d002e091a491c79d2cc523864d788e1088610dc1d983f70b4a248c4d989a31c4926ce3cc89351236185c1079468934751ac038895c9247268ca358922935f238422183b307ee19744a18e2512d201c44d948e187660fdc32e88e12e262952493c8b510aa4762470c3b307ee169449389af058627243cc90ff11c22154b3d8966935f249c49f83b307ee197416589af271a289c068971b12cd249e3cb852d0f2e0ecc1fb85a50cba22bc3e988db0c8618fc30886190c2e249c21d82c3137d249e1d983b5089e4e3421a89270192085407b8417206d09562c68254ab0b1dcc3a7557f89d2563aab5c1912f1954fe47887590719546e05a80f6a883195c2f053fda7fa51044c955078686099aa78c4b5095228b49db8a229c97146c4ae4e459c8a09c47255491a922296c3cb8a60a9231e443c98a54a91737ac2cd87331b914f262af854d076e11ec9e48478a883510452f54478052005c1db847b08f21ab40ab544189da2942a1cc4a9129542ce3c885ad2165506630b966ca82f291c502838f0fe14ff69fe84f309f2291a9fec98909d626129fbc7a723f94f8e32b890ea7970b7419353c982a6) (ReplayFast.packedGroup 6 0x5cf416689a30d6645ec23f8a05063a0e1c7e844458e52035c1d995a10ef60ed41db849d03f210d4513877303e2139452393b714b64c342af80290a9a144c1fd81a113fa24b44ef82f10d6e1a1c7e040d781ae13fc285850d01a6157c014854d0ab6155400b83b5088a055c8d09155276e257c4c18a41146a275c39583950272288c1fd8eb0888b034c1db844508fe0c741da82a32acd111628580d30a9a156c1da86810d5a57c418f844514ca25c425b956714421104307444581ae13fc285850d09ce15342ad83b3076a0edc3c7841f2b4212743b981f106fe559c2fc860f0d7e5a744fb441f8abe15342ad855512be260c49b8a3e81a71224069841f088a17864e18a5a888b21dc24480d3083e139c22285110a0a291c4c481870a3227ac41c8a26888b1e4c06981a3076617842e583f7088a462243bc0d303461d2ca2081a28fe71e3c64547938912034c20f86428913034c25484a512b6034c0d1841f0a9a156c3c9860f201a034c0d1854d0ab61e4c30784a9094e120c27385050fe6246c05a84888fe710ec4ae883312c51e4e069865703451afe39a870f0e1a2802321ca15095a259a2a0c4a50952256a263c3bb24b5130e3cc86428757185c30c8a27271a27220d1c3b3076e068c1c68417075639e220fc0d701a50eae2428e74871b0ecc1da83b7083d068e1d983b7208a121481840d787660ed406b843d088e143427f81a3095a252c4b1895d12360eec1fd80b51d09068e06b844109fe111c21e8a1111fa283449883fb016a068a06bc0d70a1a142c27f85e1071a12b45088a21143623f42fe854107f628349c6843f137a2354498438d92d2252c4b889630bfa15041fd895d271a10fc4a888d51235035e22184370a1a142c27f85e101ae260451588c11461035e06b893b128625241fd85fd0a81035e06b83fb0a82068c05a898d0bfa264a0d1c3b3076a0edc74284851d11035e4c28a5123ee292a069c3b3098e56843bd83b5076e12740fc843503e21dcc2728159276e4c340d184e70756035c2619491125a1e4c10286bf14b62934516838d07f622a47da889701a51afe0d083b5076e139416684b5144e295430b837f0d7d130e06b84c70986142c4f795a10ed60ecc1db849d0ef60ed40fc843503e21dcc27286b9276e25f425b88fd088643ac4c28981131a264c48f851707f61e2c30b870d01a222fc43c92308987142c26381a3059a035c26195a107660edc24e81f1076a1dcc2728159276e139c3f9889b14a221dc525844323ee24ea3f9c3b32b421dec1da83b7093a07e421a8a2b14621fcc22188c1a3ee24d244dc20507560ed41fd8fb501a6227c42a93f914ca29841ca924489870eccad0877b076a0edc24e81f9086a07c43b984e50d724edc273896d12c625744b487910c2e23041bf895881af0ecc26395a10ef60ed41db849d03f210d40f8877309ca05649db81a309ce279c06b84471136258c4ae891b040e130a44dc4c707660edc24e80d70882111c0d189e702b24edc27382050fe6130c43bc3b3076e12740f883b52b421dcc27293b7149a12dc50844c3876a0fec7da84c28fe70eccad0877b076a0edc24e81f9086a4edc50684b71459130e0c385170756034c44f88550fe603449fc894481af068c26389e7076656843bd83b5076e12740fc843503e21dcc2728159276e139c1d58793040a035c52d8a4d145a0fec7da80d3112e22a43cd852a81af05641da84b5148e289c1fd8fb5030e145c10283ab01a6226c44f88770fe64a4c06889c9058e24fa069c187045223c42618763023a4d9c963888501a6035c006479384520eac1da896712da258c4ae8e4b0f26082c0c383fb071a3ed445488970f72130c06980d7023a51fc9b349e793ee24b61d995a10ef60ed41db849d03f210d40f8877309ca4edc273892d12ce252c4b6896312ba1e4c28883fb12e21c3499a885321e524b61d983b7093a07c4ad08773125a0b344f384b5131227f44ef82cf06fe28124fec1e903e24bea4f3c3b32b421dec1da83b7093a07e421a81f10ee613949db84e714b6263c5268a2d13ce22a444b926106fe28224fbd3b7088223f44be84b713df14344a5497d8a1a263a47ec50d12f921ce2fe8a3a898f21cc51f84c71306157c2a6855b0aaa23f4520895f126f0e54104879509ce12d451c950f09fe214c4268a350fde21244698187036e451c20b92da91fb21cc51f855f0a9a156c2aa850b11f921ce263898309ce0ecc1da86d913de29042858505147228d4419879b144621cc90889370722037c4eb801f086927be2af854d0ab615541ca89ef13ae257c09c92f723be5caa4f7c395076e1ab423f81352e56477ca874899872a4b7c8ef92f6898f139c288850d148228e4263902913ae0e4c90844c79472157c2a6855b0aaa22620d1c55f0a9a156c2aa84c7034627bc4c1850d147227dc44cc899147d27de2868a390a2229042af854d0ab6155481489d7239e257a4f7c1a313fa27bc7d1901113ee4174254896d2022068c4fe89ef1f4640a44a9839312e1417652d8a5f20520e4c4ef502982a61ab48d05011834627f4806c5111f4750e44c44f0f8f1e1cd22a0c3b3076a0edc2a049fd87660ed41db850d0a1613fc4c28993129612b44be8441086e26342f089810bfa0fec2a0d063090a41720d1c1a30a8212bc255895b13fa068c2a084af0912))))) (q (q (q (ReplayFast.packedGroup 6 0x43d249dc63d126226ec19b89cb0f3208c4115820912760e1c1968135128524ee4dc893b0c7a24c44dd89b9072208244e5879912870e9442987ef2366139c31e833712a613c44e389c50f42226638c87508c7b0cdc4e7863d12ea0e544a889b912b2214c42587ef107622644e2883913764c844a18937826a0c0c49b4899830e13cc44c894e92a3273c31e8975072a082419b8231045649e442987ef065a04d44a189bb1072271427981b4928713ec8d9463d92a2214446d884d11a6272c4e78943137225544dd83890f3226542fe92a90c7a13d44e69325138d25464e7895513760e24a3389ca9287250c19bc951139e0cdc1ca838912ea25544dd4337939625444e786810f320cdc4ba8955137617f438789098e6e242442a9466866f25444e78681066e2714b4e895a866f272c4a889cf0d021e6441c89bb0e1e13ec19b495b89e65b1a4acd2f7129d2556118822f2b15254e27b921092a30b2c4a8822b045a155c4ca810b221237224a8c231045e46bc4dd83850d6626e24a5c0851b912526118854f0aae3ea47d586510b9d2516106807102e9250e118822b127f054c196493b8272253a49bc231045634fc78649359eba3c341358e1c9073067441c4931846208bc8d7492d8c560b0248fc7951915221e2b187010d960d6231ec6870b5a18f20bec01702f910a61dd8871110e10a43b29530923718c4af948fd802e1a943b99701298d23c613782711da12386051924e91af33845d284f319ad23562c3856d04da16e2460c6c70b4522fe9058c6e87471e3ca3183a2917b022401d93e2916f144c6a3489b802e1c7c39185be912f2664497807513f121de6fc8dff0cd638d22c6c58d1e5921ce4db894700ea287a41cc231045e1c941c148358cae0a9a417c79928d11e4e2ba860e8e57383c1f590068d7f494cb394643841e1fa4a7045e187d63f7a2b1c7a32735157e3ce92008ab7186488a96708aab1e74b32454d8eea1d422a0c6cb06a513763858709116d121e38d919c88bf0a6c95344278ee61d42211d0511cfe105481d441fa0b640fc20b8e82876f536c80443b583f210d21d9c87d071b238c7844337a8c6543a186c2dd0649034e43c884907f6109c91540298f9a03ca012d6331155005e2b18029002e0ecc1da83b7004a034cad0849d0ed61dcc0f4853509ba11e423d8135061a055c359832127fa3f9a186c3b7004a034c23d93b702a64f2406983b3076e4c34012855f00520bc423c91370d020ecc1db80d3093a56840ac86b9276e4c341c689f3156e2824167830d066d0e361c683b3076e034c24e8159261a12d44aa895312b20b3ca80830d906a20bc1c2830c871b0ecc1db80d3093a07a401295a10ed614d43b98029002e11e423d838d14be1acc0ab8753054a42021c6c025076e034c1d9849d03d256843b5853512ce4edc52d8479261a11ec84181350d020ed43b984dd03e21ca43c493c927fa2624102837f282d034e01280d3071a28e420f926326464f2220fc02501a60e340148017076e260c23c847b02ae1acc1908a4107570e547e6438d804a0e34a23838d004a0edc2f083ab08f211ec35989ae87570eac25784ad143a29944c78441088629848fb8944875725b44b8894b0956256c220844312d247dc48d438d804a0e342f0926327910e3601292cf076e11e499290290d021a944b38a4713be297c38693d72dc1034e01283b70a4a11e434080d30952117ca2386a50d5a4b3c4b8895328ca5ad2069c025076e11e4340855f0a9a156c2aa895f096a28fca2386a50d5a4b3c52089d7146a13acb3640258f26107c0128541004a1cac3c98643083d009635f872b0f26107c069802509520e3421d88390f26107c254896909ce085c89988ab22321cac06980b1076a0edc0618fa324f6256492c96b5030e108a1c6c9690162139c48d9091117a113a012c793083e1cac35f80d3004a005c4b38a55095e0eac1c680c70a22141c82e8a5f11ae5ad21c6c72b0f26107c4b386bf14aa034c273843b1072030c7d18205071a17f452f85052d6a061c243973e871b1cac4b38793083e034c0618fa3040a02c427383b5076e0e3492c8505140a297c3c59242871b1cac3c9841f2d6a0fec1c646bf8e561e4c20f86bf0bc2117e253845e9073289ca78895c8d7f034c1d985cb0d7d1cae286872a90670e549c547938e5614341d983b7093a5684069872b0ef60ed40fc877303e213941d983b5086a139c061844f058a0a6c953920b2d022724523958f144d1cae0698025002e4f6a35fc8e107ed107e069841f0d7e072439584e72052141c8d089d70d0259b2395c5110d7f1afc520872b0a1628e2395c6bf1482260c20f86d90ab615542a6855f12be034c2738025002e12cc2828a0f018e28d421d883314451afe4c1841f0ab615542a6855f12be083c06980b109ce0edc3c783950376275c35f8a390d5a11fc09a911a8d7f260c1ca878f0ab615542a6855f12be083c06989830162009400b84ff018e28d422388732589107e2ad85550a9a157c4af8a3f096a28e4285850d083e2902244c66b2b45117e254896c888b0e5490840d3ae12034a0d1d169090a0474335974f08bd035e224845101be10d2069c0d7088a28e406982a30345111606b80d309ce0ecc1da83b72b4212749db87730ef607c40fc8a5b09ca10d45238a27088a0fec52f85111312) (q (ReplayFast.packedGroup 6 0x522a09dc9bd0276060411a950b0e7a0cdc15480230aba0b2c187843d08190c3e04481b9088219741878897071221ca187c22b045a373c6f1826d1c6108d6418878f0e7626644bc8235002e0cdc15485610456153c2ae822d0aae0b2c044830f2df63d44780826b1c2520c619b82a9045608b44db89910e7a0b2c40ec0890cba372239ec22b0a9e157411780c30592265239dc73b046b08ac2a7855d045e0b2411a82c9132625ca39dc33705520b2c39d89c712e51cee00b80890e1e1e3c2b0822b0a9e15741168557061e5bec7a88f011c2609ac4d389212dd213bc429884924750c3e0448337045608b494080b10cba49446e48920830326f40c0830f14ba0e24501430f8372542c19b82a90456153c2ae822f061e1ce411a82ca8e731e6c19b82c909ea251c067970512dd0c3e115822f061e0b2441a870b8f36085c19b80b10e160e24933892e8e170cdc9338946861f0cdc15482cb2a1608ac2a7855d045e08d60618994837326dc1c489988307195c1654181827626f40c08a0b13222974908921910a2236c425879b136e0cdc115822f09ce060c05882a7046a17e4164934b14c5060e3cd8515066e08c4116822f030642047278e551cb6092c156836b13ea263445d41838f360cdc0619251128d060609d89bd0f1e060c42688d3030206e4058830f018613d4384c3371396280a187c4f5130d06e6115822f054e1e3c0c1884d11a606040dc854f0aba08d4164860e849f054c1b14235845608bc1538337055200741168015059619444a541b989ea26aa0c1c3a7243259d20c0c78f027626f419b822b045e060439d85f9054e02c49088a03130e030c4e541818e1e4844501413b937a0cdc11081a12a1627044e4873d03be06140c181811332245c501950f09f2464c42788531096213441887ef223e234c0dc87630e161c2415882af0496093c126828513c6207440c896b0f6e22e44e982350d1204ec18741b98f1e08c4115822f13721ce42fc8681054e02c40dc8135126d1cf64e0873d10a6543a39ec9bd0342542c4e089c90fde08c4115822f2a1e213446989c5140613e498b9489016204d415385f90e7a1a0449bc32d13a65cdc49b8ee493974fd449e49c9938226f40d0950b1392264c4e28998932708ac2a7822d0aae08bc4c9880b054e04046e484430ba127260d0950b138a266416489c7845608b411780892c4a372432882a6938b13ec4e1d50f109a234c3c78185045608bc83689af280127064de81a12a16008c2ae8a0b1382484452e89c3087a11042238089081a21cc70949c3830a08ac2a7855d045e298c3cc9401016226524e0c9c109ee29724e0c1a1138228bc21e843f132527061048337252621ec42a83a0937b08bc11589bd054e08c4117837b0322008c00a93da937b153c2ae91fa937719ac8e2882a9373082493649af8bf202c415349a3845608b41178f3504d63b6a044c01d002a02224cac60f054d264e115854f0aba08bc30785dfac4a0a9a19bc3370586177a4c7c65d0b9d25ae2b082310a9e157411685570236263c1ab896a931f08c4116811b0ac2153c2ae85572bba25aa49dc6a50e01177e2ef83371276113c1628336931b1ae41aa4989830a39f24c2c0d11915260e4c383871405255eb828956930324bc1c3891c92ff59ac903946692fb16bc4bac20f105d1afe10987990d7d25b6109967292cf37cc71e49558d5a0d62479d27711e525062d6882e8bbf0cdc16285de924b01d448f45df858624ec118854f0aba08bc49285f9054a183c8d792630bbe25544a0891d1316084c30b918a928302d44a0892f0c2e0e1c9244955926602d44bf45df8bf208c4117854f0aba183c8d785df0f4208b42ab895512ce25b44ba91070ea214d43ba933e92eb08ac11689719c8a36ac6d4496d8a9e1574285860e92cf007400a808492ab007400a8085045608b47268e4704d636ba2efc9b1124225cc4cc83870bbd2496161893b1aa602c4b12895524c624944a08a29140e298c068929e924b58944b3850d0436073c0f9892492cf086c058851d12760e7c2a78557039206f4959896d12ce4c8c2e74967845608b4a4589670c2e26824b6c947145e26dc4b7896981a25c6a4b3c22b045a17f43c5948b13422484068821322f1258e0fc82c092bf4c941b1495d8e1e13bc1fd923a92b7084cb7345df84264d0c06496a50c22177a4acc3892dd124ee07486310bbd24962ef876d23f920e60b8934e866f24ec4ba8959139e0e5441c89c7066e0074115822d002a0b244ca89251aa619446e4808988820222492c93b124a0cda4acc337127608ac117894f8c160a9c492c2c92c4920e649d8975066e08ac117879b1072273c498879f0c1626ec15380b12cfa139c27687530e32271241cc79b127625d41048231045e0e5427c8925137620e41be89c50e0e4e2c93680b10bf2354a492c93b12ea082449280b12cf924ee19b894f138e24ec4a8c4e727ed253e49d84e7066e13d427489cf138a24fe3cf860b0e321d4a49dc3371886482c4e34925866e354c2fc860b139e0e2431ec70f24d90cde118822b066e18f449889bb127625d4492894f127e26e24a7c385129e143c90889c6929f08c41158943a0423c1c1808fa6924b18f449d8975124a498c4e349258c7a24ec4ba84e71396085c27489c50e32064c90d889d2f1a27044e68925094e) (ReplayFast.packedGroup 6 0xb3c694856d0ae63d648848f5c827700540c480c3045608bc15385f90275143e30c81468667062416880d5002a022419b8231045a08bc79a8f751aa2092c19989b128ce0dac30c8799109648cc45d8713134d0b4e35e85d685a308c41178089235e0b4419b8231045e02248d782c9140e035400a80230aba0b4c501850f087e10344fd923329b6156c4ff42d3866e08c41178089235e0b245038619002a086406a855d042e4844b5284e70bf2030c16945df9f72163e0058e5c85a7074483e890e81ab035400a8231045e02248d782c905a60dac919836f140e29241c289e10b1e43dc529458f81120054061850f2c910dbe00a80c3045608bc15383370c3217e48c5436b802e022400a85610a9e15742ab907d2df61424bc642d3802a0224931967682770cdc4d886192316083c4a640d581120cdc115822f03120b4c06a80cf0276084c1b585170316182c15380b10fea2534118822d02ba057c4cb811b13490dae09d808903121e7c00a9299134d0da628892a48277035419b8189045608bc09d91d910a61f5493980b1106904ee169838501aa0cdc0448189045608bc09d83690496182c15380b124e6084c3e687d3223e21448ba875d07510da619b80cf002a02244f489d10c16143c22096d313ca24944f8413b83120b4c1c280d5002a0224011855d06d2086c287843d081a48cc09d817f0316073c0a989d886d302243cf80150c16440c09d818b148904ee118822d023604ec1098337019e0224115822f0c160a9c05883690fea08c4116811b146e057c4b24369866e033c00a8089046208b428792a52bb21fd206ac01705a602240c4879f002a0cdc2b0854f0aba155c1c289290c16440cb7d893912420da4125892b01aa24f421e836b12660d9c1fd924681ab149427480d486d72484118822b0cba0dac49983fb1f7e09b4774436b887a43dc49e4369846208b41b483671e790da6116822f1e6d0b4e118822f011246bc168c92f03120cdc044879f002a08c411791af0c160b4488187cd0fa627fc438885123b2280c21e929513f50b461178089066e08ac30582a7016249ca00ac3370552177c044927d0029062619b82a9059506063d0923e802b1ce400a8231045e02248d783370456260c10b8181054e17e40c4898b055b18648c54189866e0e1c0c48a06830308c41178089235e00544c1830f02120054118822f011246bc19b8739131618644c189810302476213ec8530faa49ca06ad1d912d646da00ac0d50456008c1178015106202242fc860b12a61cea06ac2ad13d20dbc19b8231045e02248d78a0304f6261c1b4836b04fa2464394801d045608b400a82a51356092c79d8ecd1eb60b4c16882cf01aa52146ef40d58ae20cdc125822104e200cc11f87fd10021eac3fd88cf01aa013430e86c10bfe43f4412858e86d70cdc1168e4f049626aa1b4c089066e08ac11780b1054e17e4305924b14a50ab61b78231045e02248d7833704560da4501898704120ab449e82c914a618643cc96fd10a621541b580b1054e17e44d596610b4a16b452c84478d965b421b5c231045a046c51b8519041208bc04491af1406061419b967d09ce13c45228719113a296435e876706d63cec72d82ab054a111a156c369130e08c41178089235e280c1b78337045608b407680b52c4a393c15382ad0c16294c0c096fc888f0224118822d0fde07940db81590e110da6223822f01121e6c0ef822b06d203b4b12924d24220a9c05a84190c161cea1b4c1d706de0cdc118822b045a1d640c28369123a3b9479d82c9055a262c4b9826d105d1d66118822f011246bc4a98978888f0cdc22380cf0456008c117801512a6247416488730e77085c44b8336888f022419b82a9045608bc39d8759088e0b2a45cc6b328ed1d6619b82c90eb217e410b921109ee225e4c586192d491d661648515046208ac2a7822d0aae08bc15381011b92173c365967706aa05643dc884b24311c261aa84e725490dbe11780890456253c384836f070e08ac011822f002a262c3ac88738bf220c69ed82a68eb30cdc30c8987042e462a1b7c709066e08ac116822f1e6a3b6c418898713560614104826d0742212c428883b11b61ce41b78a530eb243fa418c22f04563b6c1188f75045a3cd419b82a90a9e155c39c82cb0e76268c1368def1ef23e0c08085cf220e395436c8f85006e1cf6180935a8e77254c4b94739845e08ac4a78088831318640c44709846208bc04491af140608c41178089235e0c3c4bc45df859608bc044822b088f182c2ef430f89ee482a0dcc8530741060642888db10a61f5419b822b045e59c44d792728277146428b8a32811304ec4de8337011206044db8999134e06e43c784ef138625cc39e892104264bcc20b9250830326f40c0833705520b2c044813b061e111c52783fb145e10f43844447866e1e3c1c4892f019e255a187c181066e0aa4165822b045a2074384418185920c3a044c9bd066e08ac117830f0cae02244db899905920a9c49080b127e90226187865d0cae04ec115822d045e1c24223844101120a9c0c08deb2c4a21cc281870b8826389a384c9bd0cae08ac11782c9054e1c2452e87390e151c26058870909ea1c2e3859210861f0cdc154822b0a9e157411782cb0c1e08d608482a6830308ac011822d045e005422380890cae197415393db0a06))) (q (ReplayFast.packedGroup 6 0x27c437b8a238e9e144a4f8c9f1144348dc16291a893e307f4290877d0a3e27c41af8355141b44ac23f49f183fa1df4210947491f70f944f8407f91f601fa2dcd4250b71281e5068a0713a6363c23b8d351a860c146b94a0f85ee0d8a506cda1141a35ca03fc033009609ac03f4a0d940e0c1c6a14a07940e283c6af4a078eee07dc14c8381140e368417b857f143d281e50383091ae5281e50389f91a69281e17b8a071ada358c18383091a7a34bc8e494a6940f283c6ac81fd0efa283459a824906a6420c5038a0f1ab219cc17b877d03fa283459a824906a6288c1774a0d941a281c5078d5905ee2884511c77703ee5332510c577143f4d842104a0f9ae60bf417d82f9143a34e46a28a0f2a1928764e98d8f08ee34d250dc6f706c527be1f489ee942b29e453a84a714f9284600792c8941f35b42258d44941b274c23b8d8e941746f41334a098d5a091a503cd3d1a5e0c146b14a05821654824f7c48513de4ec49b34a038592022a500c6510ba927fe01e815693fb165c2e849fb99c2278459f49f9889654324fbd497285126ee1b389ba93eb19448c349f38dee03ba4f8d4a90a42148c6c58d7907da514469249ef890a43824f6c03711d527ae2b983012d2927a668189e1169d279e010846e93cb16ac2d78b7493c755645d549e1895212cc66a49df80725a5a4d3c20f134d27660af932e93a727644e98d7e93b3104c20a94ab1b35274ea2a89d293af199c3348d8528f2357a4e9c51f0a4644946cd84191a5927461cd851d0f421c6c2cc4029841a00a24e7c4f524152736a738d3a8d870e541c48ae682c31b0c0b049cb8022456a4e4c03b2561271e3c784fb016a02224e2ca3d1387553496849c1895233b222bc6690ade1cbc2ee869311c620544138456937b513417a496592ca059424e49b98aee1bdca6849b789ea13bc64349b58f1e59f22dec6190b7926c627a9210935f0c2c74f49ab8d921bfa4d3c15f227d26962fe918a92ef13cc4bb49a38ed243aa4d0d2a30985266630c882e932f11ac0a5847a932b017ca7749938b92170c2b24991816a4412484c78b0d0e24224c6c19d0e4a56ba234c69d08d211e24c5c4f522650076ad882dd0fe20072443d399081e17c43a945cb8b96221a4c3c0e70055260e47e889c9303255c14794110ac925fe06280bd0f8d25e623192e70a0a56e24b7c96f265525de0c391e72aba543a4b7d6d10d4a44ec48c94c892d708548f0496589364b4436682f092b34f741e147598aae165c2ca8063005500a6068815f00e610a401446a389fe14d40f492e68b7b13d48fa45bb8b2e08b43ac45378b7a14dc2dd45998b325bd200bc0170d45255e00b963481f7005c07d494f802e5e3a4a6c0172f11252e00b97529293005cbce4947802e5bea49ec0172f011c7600b871c832f005c0cb4253802e094a49cc0172e3124de00b8c689267005cb80492f802e5b3a495c0172e2124a600b9716924b005c92e4921802e5ce22e3c0170b8d16fe00b85be923b005ca6b462d802e18b248cc01729e5245e00b93389203005c99348bd802e45aa45dc01724a9225e00b91c08c43005c3104293802e0a4a3abc0170ead21ce00b89009063005c8a04825802e43b240ec01722251fc600b908c8f8f005c847402b802e00aa2b2c0170ac9034e27786170bfa1e2c38680d3120e1cd23c1c6cb2aa91e0658e8ab68ebb19e4265846e8eb3005c85a85f32f1d1cee01c935e8e73105c7af4709819e5c12360c26b1c5119067638ddb1b851876835943e8baf172c364944a8abb07d4b0440d58a9603522adc213075114b63c78958898713bc4bb436f8f1e41b21b5c61909850cce3c18780827f084409f42d38e3240e2168c21721e909ee3ca95a4849b0d5c97442218f3614b20edc59d27dd06ee10b979e83131b14b7c413b824a5e8a070c01705520cdc07040d58aa6570a05bc4f30fe1022610781ba804f0634b0f402381ce588a00ec77306a9005604480150a22005c05b802701120054011843d135615842ab854f0aba1e7c30591032df608ac16480d5003a08b432e8439117a372205bc089004e1e7c00a860b220608ac11782a701620b2406a813a8047009c06a8015011208ac011855d045e103491982c90c160a9c05880b7027704ec06a84e9242104ee19b89390f36494205bc22b004e022430582c9002a1574011840d24660354116813b016e269c40e8a448277009c06a822b045a268440e8a24816f005404483fb0a220354a6d9014804f0624168801501120cdc118822b045a08bc09d80c306d60a9c91985f9004e26c44cb89a70c321e6408d83330a2e1c4c4d282d31369009e044801503120dac91980c3027603b416880d503420cdc2b08231004e08ac116822f04423cd479d8ecd1c9e3d4413d8037016e1f1c41381db02360ccc23788f51ea60b6420a82ff06023d5c74c84772049076e0c48221002a030c115822f054e17e409d833713da1e6432081db06dd088606a822b1dfe0cdc12680150312030c115822f054e17e4044836b246604ec07682d101aa06842b08231004e0884116826d0ab6046c199846f11ea252480b8f831ce20ec408e827b006e4f1a2adc33713da18644bf4333802a0224118822d0d960d54288908082770b4419b833304f6062407680d5002a06840448231045608b42ab80c30276092c79d8ecd1c9e) (q (ReplayFast.packedGroup 6 0x16641ef4dbf9d8236fc1f58eb69d0b1b4c3678564942b4ebc50a4e738e3a138e0cb84e29ce30aa419b862f0c56253cac14e5b8be2148272ac6ef0dea14826d9c3ed07ce36ca727c9d72109392e00a881d1b8d2cb602f8b2c9c8b10ac8914e35a8de051270ed0572a5638aa709c92b0df91cae3958ffc9bf33f747ec86df1fa937ce0ed83f68aab371c3b985549bc702aca164ddf8b3e541a6edce012cd23f526e7c2490ff2275c1a48a3b0ac9371e3538dab8f3a1d3a6d4c267126e1fc41004da183e607ac0e74d9b8ee61da437e4d95838e07041004d8f9e8e0d8a6c5c2e300550a4e33e8131052536160b682009aff3f741858ea685d70bac2b24d7992561df26b9c745144535b60098d2e9ad31b7c7394d63a8961c042bd892a820b049401540fd820a03f41004d5f83e607e409945cd88420bbc0b185cc9ab720743a64d59a16e4cf26a9d101156d354605582009a9b007c3be4d45815e00aa6a1c28f0bed095619882549a7b154414b45cd8a820d4c2c985cc9a770bdc1784bbbae9a12e25bdc94f07e527a64f484ad094a2bbc1ca8b5893d32dec1ca89e896f72db45768bb916f604fc5dd4d39894a12a457e4d3586e60a9a697c9d705e134b63b8877f0dfd34962568d0299db192cae34c9fad7a0ea263fc1af26e531b638e84e298d30de414b489b8736226c2904bcda25a48948954b99859217525a6c4f909d62e8a5a2c199166b06540154b2d89324a7258ec0ab081d2b9e2ba938294cb12ccb894a63924e5502530c4010e425dcc21a4a5fa5b6489c8f34a5d8ed614d252dc7a10a0214d252cc8bd14af03841604a558856463a529c05d00b20802528c1310cfa5052527c56b2125293698e816308dd292e181930a83fb0e7c1ce81fd0ff129260548200948f080449b8690948b1b2438149959dea371c0b88e9280ff01fc4ca4a4180fe4ac24e4c07f139116ee03f85ba8b3301fc2cc496f80fe25ba51fc07f2e5128f603f8b98947701fc5e64a3980fe444243ac07f10e928de03f8d5a946b01fcb2344a380fe128a519c07f29c928be03f96f2945701fcaf74a2980fe5c82511c07f2e39281e03f96f684d301fc13449f780fe5b324fac07f2e61277e03f95028e0b01fc38249d780fe4a3a4e9c07f2149270603f92f0825701fc095496b80fe4aaa486c07f252123ee03f919491d301fc48648e580fe45fa418c07f21c51d5e03f87568f0b01fc89d477d80fe20c23bbc07f21691dbe03f90ee8d2301fc856452380fe429a290c07f0f09080603f82008a3f08241c397752365147603f97212a490fce49586fe877b01fc0de90ac858f01fc4ca83de83ef00dc01a8e9283df197497c407f9b1607bc03f83e523dd07be1f9876f03de1df4290851d03ee334c37d807f0dfe0ef41ab91e91a9a4f84045852328a235e428f8ccf193e302c242824b1b0a311c23782c707fb154c2a585d087e7274c90543bd940e28aa0fecc9f0496311a0fbc1f703de36844eb807f00ca281c3b7851d0a421df429181fd18ee33ac5a184af19ee1bfc37d856306ae16941f98cf5182a47a46bc8d4d0f32083c1d49483109e217c40988c304ee15cc34841fd83ee07bc6d089d700fe281c3b7851d0efa147c29183f507e2365437d8d790ad61b7c52b81fd1a1a17641fe84091afd07f61d6869111c623a43fd8893077a12e20fbc1ef00fe1dbc3be81f707ea1bea0fbc07f07ea07bc6d089d7140e14842918d950ad61b7c34888e50f6227dc0fb89c1168907de0f78da11b2a1b7c03f851d0a4207dc08593ac83ef01fc03289d301a225aa0f7c07f0a3a14846c581ef19a60fd4290851d00fe35a46c581ef19a60f94a5f8d4313a6363c23b8d35007211c46c28117140e365459a94970ada09b44ef823d26d62c743fe84af062a21f49b38d5e83df274c6c78d6908ee34d437b8d9511f6525c59a807f140e1dbc3be86d90e06277ca5f8d4280ff362c6928d6900fe07f451181f7145201fc29081ef0eee2d320f7c07f03dd1dde0b88d3483ef35a40fe807f03ee07be0f78d4313a6363c28e85211b4211c431c826b13e907de03f8a230a3a14840fb8b4902e228a469a41f7896a01fc51187770a4207dc6d086b3062a2d3c1bf8b2d071235ca514c3211b41288e503851d0a421e020fecd6900fe281c28e852103fa1e024facd85090a52520fecd6903de350c5148a07006607f46ca94970dbe09c494541fd945e01fc0a983130a3a1a044e98d8f0eee07f43b7877d0a3e0d841aa859713ea288a518c2b3054d28bead4868103de274c6c7847328f20cb2516c54b0b9d287601988ea80ff1b64503807f0dee28740198da113ae23aa50ec1ef1a8501fe51481ef0ede1df437d8a1d02e201fc6a14a2b9632281c28e852118da12a46374a298a3a148c1f283ed272a36524fcc03304d631fa03fca071b2a2cd403f94b683df07bc6b449f18cba46a20f7c2a303fa27c43bb876f03ee1df40f786fb063e2cd4a658249002627e41bf8f7693f31ddc0fb94ce83df07f44f8877703ee1df40f7831f166a532c1af82490026533c1aa41ef93f2274c6c787770ede14740f781f70a3e1d3c1509498944f46a41aa4a25950a2b324f8c9f1063e27e44e98d8f0eee1dbc28e81ef03ee147c15081cb0546288a4f8c57913f2274c6c787770ede14740f781f70a3e091c007801300860a8c14c81cb0702) (ReplayFast.packedGroup 6 0x46162ac95a69f53004c8c24eb5890211fc27f846e9d4b3ad418282f91d493ad67d482ff1d694ebe3c789849e233b9c74a82fb1dfd355e817904b1f6e3e3c8218d57283e23e2724cf111e2e105472453ad8dde28ec4a7539b88fe0cb409889bd08dd07b608a81eca7330b741be5395939600f404289251b2e550a9c6c1e9039534462928d1091371e8c44d49d98952276222bc2fd08ad4e2e0a9895ea59f083c156454387ce150a129c01504a520c63b588309fbb07ec7ee517d8ce626f2234c50508d1265e283899682fb24c40be40d58ab20352530c04522f926e638f92ce8c5318a453047bb862a26e20b2c1650f75076e02f81da8c0f181c3009373802a1592472c24911c907b611281eca6d7042c47845438ad6150a43ac39d10e927de36a95548bcb17944fb5361838e07044e4516b86c2272c00a803f231a451c8b5535f860a0c1c756535b81d647d2175c19505d54d3ea26912aa6974e14147959e8c430054310534186564cfe9c2847ea67b11fc240850708dd4b7e0c292dea6374c6c1c9839517153bb618382fd1dd94ce69ff943d05b13d5e99c8f5691a323442ff5339a32a464c8ca91b6a64f102420585510032443a98dcbc90722324a98bc513099a11fa636cd0f19f2317cac78cb889cb13942398c6ca6170d341a982311d092496ad68924a5e70fa47ef52f1942211fa00bcd79002e34b2175c01505d60e02974c6390dd6127c1e8954ea5b704b41005233a466484460552cf85ca0df22c6c6690b194b265e191a09adb35b412352c7802a2402962cb69072a3042961cbe116d245bc60552b3a5864aca933d26716612e5e5cb94d9072231925cbd4d9172d4b0e1ca838718054aceb648b76a5630b8c1bd52ab882a3882759ce971d663c1417f8fa4a5471e3cbc541fd83fa302a94fcaef095a2ee294ec51308e61c7433f42eb851e0bac1bf529989a6144a94bc7c7093d4a461c38caaa51f0864852c50703a1188631090a4994324bc37b919c8497312c1258ca0a51702a414b527988f604ac6a350f3a1e6120293bcb83072a31d2934c4cb08fd499e1c390ec804b1e34012852aa4bb0b349904ee99dd2148292cc92b2da149563cf8752906308b43b98e85106148ae055840a817f294c88740b9817202fc01547e583261f9267bc2090751225e0c486a52da21dcc363889719ed3db63ba87529e530cfc1964de58292053c01548f19bca23c47b6826b1e513f0602a88c08fcb07d42ae81911f8110a60af817b08521f927eccfd91de209c47004e19a4563bc2708ce1907ce38427f8d1311c05381677a8ff104e23812929c24904c623963fc88e4a48f53dc9235251aa9a1654aca83e0a49b16647d35247aa9a4c741ed49c39386046a39bc78f0e6e49a497b5243a00e48fe707826f1e9948ee7a0826f1c052d366bc91b091af235c5a68bab09da336a919cc11181613e45b4522b9e7e09b47ec522983e202bc3f8522789d213dc5b7519589ea46528fdc381032a34bc1be51f5873a1fc40158201025a0d528f4c36105ea0c928f0c32d238e0bd28e2ce0711bb3fd41388ef68b6b16d446e51c1984a2c2c2548c329b0b23ec6c251b798622ff45b891b38f2a59f28d0cc2709e22dc28cac4fb16e12f965ef8be317ce2f44abf8be48947128cb968564a12705948494ed18da23b428c4cf411de609b47f4517f873608028bdc015002e1d3a8bcc6a52dfd01e60198078901309bc2c3880925c545ae1a9835506220d8a8b4c523025611fa8adc55107c542fe1a990bf06a9451e3f88360a283028c268840aa27f0f440154f4f809a012c7a7513b873a159474289d72b7916361d6858c938b0e7436a89c50be6148289bd7131815448e7ad8e6aa2071e8c37d877f220540361cd83732019446e6058afd0952301a88ad5371865440e3d186fb2ec2440a811c6d502d6408a889d1232a31408e1a9831102353d6e20b8ffe9c373d6c70d826f204544461fd8822a2071dcc50351018b8a0f6ca7b931ca1fb046c2e292d0939b37744e688e504c543d60b586d505ba0d52879c75d08fd43be2c986d6a1db1b0c57a4d0d80c624da67bc79f0e9d32de364816c98bb343467b8cb72b1e3172871ccf92526317a870cb3f15d220cc59b50df87d253a269ccb051a722c0285bca8100e62da285aca9f00e6303a808d011191d42b67428354a14f17c421a50a58bee1592849c46709391186a2784612681423e391871f13253ac65888c5518b90e0e1c1871f1d6142362bb8a230d6d41b689285f6a0d7028c21a5063944628a423f4d119a2213e42758bc0a0bb1dec3b686fe8f871f0c86450398b2a5cb2780c39b0a421dbc78050298efe07ec2505025829a00aa80ac7732029408649586faa02f12b467f50158bee3a12258d54916b62cec2588b54a0232d5409c8bc4a01b08047eec1291a5d3f0651d87269f7f168c2b24fb594464b927d5ca2322a93e9e03f83e09f47294c1304f8584320732134c8e504d13de60b88e0a9eef3a142904f759dfa3b8c1818e929ebf54dc6054f598f3a27d27abcb77161630e4aed8c329ea723941334f518416081c54d4f479cea39fc1f58db09e6b0d0c2904f2d843e0d841a0820092cb07544b24f0d826600aa65ec773197a3c262f38f018e3e1592774d2970da21592768c3cf0b453ac639185649d330e7c2cc91289cc7398c36f8e669d13)))) (q (q (ReplayFast.packedGroup 6 0x3adc50a863901ea3b4cae78f6f0f9e00e4437823f0836200439993809d6f588c7d994eb1d7939c6085808b07e2005450282cb089e4d5c75b4d858cae4eb49e482ca8d5719fc1b1810b01160fc41b092d11396005450286ab234e4e540a995a10ee610e42208657233a493cab482a71d0a42ac147909b0c72243c2738d852b9d1aae33f83630216022c1f8836125a23ea43558eb501aa0cb2355c10b01160fc433f836125a23ea4879836313961aac326865f0e4b3ca429046abaa020b2a33fc10b01160fc47d48015140a19fc3d28441264a0b2c73886ab0dde1ab4a63835913fe540c392950b054d1aae085808b08820b2c3d28fa9002a2814a48970b0df61b1475a961f053a0a2ca37467f8216022c1f88fa9140a19fc37786f50d5a1a6435483590d5600f48d295a92a860b2c210864d0ede3f02355c67f0dde1ab41ac8725140a042c04589cb1f520fc496886ab05961934a4484392882195c31a86d907ca0054153950b2a62160c1ba90a723fe390c182928985fe3e82853c71123fe4a24a7c47258216022c1f892d11f52272c502803b26c2021439295428d571ab41ac86a9002a0b1473895032c4a522438e8d468cff042c04583f11f52272c50295830cfe0d642e592d10596113ca8080e9234e52b4853467f940a042c04593f72b061b641f889cb002a0d5c8c091a5234e0c4c0a9924f00a6230410f80810cfe0b2c32b865f0ac6467435582a728de1b148c8828f23fe243ca0f84e72246361690596588cff042c8d28051062600f41ab8a0501164fdcac183f1002a0b14b0f890b089e0a741458e3f0d5624ac7e08d850cfd4606502810b01164fdcac183f11f52272c8c082cb0872197cbb0919d20c6133499e821f2a7e23ec075518182160b14227950101d238fc36493012ada509c8c05633a136568e85582a69d6f03a475b82a6ab430d8c1b0810b140a0b2cad195a1053a16027dfc2a7056a3ade1598fbe9b8f1a9c9fb8dc69d373dbc75d8eb72e4e3a6a9b0c9cb00764d8406356258596113c71f842d294a3952b11cf631e2a09b4825561f82163ea4502803d0642469c0709583058145168a29554ac130aec1aa5161a2c230c2af7cc1107122fdaaedc3a313f557661c983911755553eaa783e0ab87333c66a84eb199954fe23f94e90a264c5ca9f5347870a0e4ca4e8cb890434d1c4108c74ab7326e40cf55b1a5661f242d68b9aab5f39c416055a9810a01547d480e10dee005445e8e55058217cc7e055a7a4165696b1f8c8aa6af52f41658fa91396005401d829b0fe203849ab88bd0581568e1658361002a469c9ca95a105163a127dfc8bd05820a2c7428fbeab433ea44e58015007a469c18987f101c249c2acac0e1125955fe51d8792a51316cc94495549f63199c7d85577806e5a62520c03d038a06fc5204d8582565a146c24197832e48aa8c0c551230224b2a41c7ad290532be1ca8cae96f3186430b8b78aac30c4c06a55598cd227b2820cfb3208240dc2448f8a85b33e8416c9000aaab505c11f554fa2a21662aa4d7830f5228eaaa0c6b50ac94e360f8938c899b1204266847eaa7f118c6c25531a92a0a5aa74c6ad09011c9623d84811a8e2f34896872529d154ae3bd9014a397151c8e552db85e65704519412982524b6aa92ced11039291e1168341148d459e3d29166aa430d8c1ac87a52a371b2c37d550d97122e445c2863b17191fb63f68b049f0b064c7c247ed8fda2b8aa85d495129d3e162838f8495f751d47f247ed95f22bec3f68b0a9c87390c76184171d712abe5598a6d09522abaa83cc8f164612a4640550384b623022dcc56d0b715406a3e93c6a9f340ec82b84171cfd531e51d94c6a9e7396c20454f1ae262f9aa77d71318dd53a69d39489085a5102a3ec47f090255b4264947ca9cf5834339917f825a04a48bf82eea9cb2adca728be10b5a31c2a72c5b12dd91336266846ea9b3396c20754d788aa1d2c3e254cf8902142c8c28eb4a14f00f4042805100a63ea44ff91a7002a0d649d386cb2a86533c35486990c5a3f048538e54a99f02042c095830df6230421a907908f219f423784012b3d53361c991c08bdb17b42f887851a391bf63ce86fca993209438054c78d4a5e0a72dc5ed1cb552ae3e29782a84b08648e348d591aa15b4a124f599eb20d62a54c9f51ea5529e09389fea9330494b2b54978fce2512a4ac5f30bde3952a48d5830f4a1c049fb89f506b152269d38e54a8ff144423c53d3873a1b2c51d53ad8a8e4f4a322c6f52759128e32284a2a0ff41fc7305475a8ea3fa2a3cc50d2c91384e3068e12a8eb0f9c7ef4e519ed21ce639c8e50a8df1aac810546989ee2eaaa33d4290f2551963b1926ca8c7338cabb8b3ca76710ac9d99514a8ab1e9437d54518f3a1d427bbc39d1eed513e7f494478dbe3fb20c4c18912ad5106af9840d08161c8472a543d8f4a113aa1cc6051d0a50b600f8a38857f377c15f85209aeb0dcc6ba82f4a7630a2c9d854298aa215242e8541fa0b63ee4ab0873ca82f00dc01c8e42a8033c647db873d20b14ff6b898cdca7ef1dcc3b486faa7eb509cbbe93b8945b154c51653ef87122ff29f0cafb07122c2a9eed0f30f091f9610c81d3039607d451c87e4a7af0c4c2404fc1802a02147e08564a7930054bb393c79c7e113a4f2c9e5179616c45b953b78ee642fa9d8c25b0ac9) (q (ReplayFast.packedGroup 6 0x34ba1adc1970cba10e435b85490afe1abc7f28ddd1dea18e41ad8df3221a3eaa6f9cfeb1fce104c7f0435b8872197c32683f7058a0b2423b8df31fd2559c9c9840d08123fac7a08ea91de62514730802122fa0d6c0054df388e211dc1fb83d1002a02c414d94051f9a37cc3b9849f03e23f744bf837b173937ce00a85211be63b448f481c7126e28f28f4c21f232328ac0634ed180260314b06837d17391ade0cb865d0cbe19341fb8ed10d6e0f3cad346b78d6e45060028a228d6f005435b881d0ea53eae7f58fe708323982768c1970cba10e432f864d07ee3b4414c8247000a00445118fab0a0a1d0420585990c413b4623b81970cba10e432f864d07ee37748a086b71da21d041e783d3000a4d5a8a0c00520c53b4600a86b70a0a20748c8829b224a18820cbc65d2282540c32e83f72b5200540cb9141090211e424981530c9a3b4432f95cf1e023f3488d92b2a283197432695a91da2005435a86a10d6615948f48323228147a635981970cba1934ad48ed107ee0f4432f80151bba47a40a681550636054c015940325663f328f4c6a10d6a005423d846709263c048f441978cba065c94e95038486160294ec1970cba1934ad48ed107ee0f4432f8015253a09047f280052a0605340a983170056500c7e694892b9f005440e919caa07005423f832908ce124c7808a34a53b065c32e864d2b523b441fb83d10cbe0054197814d02aa054c01595030d9a56ecace929d03f6275aa81c56505220a9ca81872327a1065e32e864d2b523b4435a86a10d6611dc2388196ab531974ad3cfe5223618e20cbc65d002a15948a08ddd032e3f9431c877f2eed450614c95f11fca3f34854911b128a4f820cbc0150aca197421c865f0c9a0fdc6ee8fe50c720f44ad381970a42396c24f87212ace25fc2894197858a0b2400a87731be64504ab38047032e080405380eaa2830b14164829b147a450431055a78592087c0e39191854e4644ab3541f9222507aad0cc0f15fa12bc603554398122da44198c10aa7f540c0635531851e15929e8c32727a20cba979d2f31c05540e05182910bed540602191b488cb119423f52eb819e4baaa7cd29f174953ae150832ea3230b1400a93b923223c0436694ad8c723f92a48c01507363c043b9862113ae0df2a44d6590d86499e25a8b9a8d871b0c933546f88c6124ca79541f89fe4542a0bc5f30e4d4f26608924518114e5613382c0a2d717148b553818a161d529b0d22f133d4d5e8b293569c3f0fb470f5357a27a0fda9a0c7730d8a1882733c3d100c536be6d78e6704e2391a997c52113be18ca7a4c26f1e914bee8c78e99125948ee0739236a34b277c2b251819d0a0d4a8b5d55f07b653dc2ce83529e3f18c48b54dd19ba20fac78f516b81d20b028a2d2750ac9373e12d8dce86570cac9a082df21e5446e91d8fe89a73446c69c84b3095a307a89ec5210b321b5a858c01900365afc03f50a78032067c52950259d0a0d3a811d5bd21412cf659d85ad167940562bb85ce9fe7264c2f785f30eed3f0e9688ed29c9b399c6d7826f1c993f060f982c09f7f04a417a4f8d833e01fa7c4c373033d3dbe68c84af1a051a561358f3e8d1f3fe470582711df514ee34a853b0d1d251689e8e028fa303d43e889449cd305548124e639cc639a27a5c159265d3bd655b8be7096a2be2770cf4b1df93b7652992369b3b48dc00d8d9c9da7421caab80808b3f42f4843849b093a167caab4eb78d96512a74dc2d704c2553413181692e5939de2ca85d09ce304b41c04d7f9afe3bc272bcef51faa0c1c7f94d5782520bca65fd44d21f532c6215902a95bb34bc0ea812508f90b6651a82f50a9658e215fc01d297e0afc08582d891f35c4cb2c486f88fe1324240481bace60ea43ca8d148f9f12a4658472598ca0e2464946aba11e0df233fd61d166a0dea16cc01d053252fc151822b231a0b641b0836322d6408c18e82430ef640547d489cb28f90de608a81171f850b6600e803f010a01448c6808b053252fc502958327ee0b04165865f0b9611044fa831d2301007600e839d06b20d84356801d057f0e741b0810b0efe0e7c045856305950a568798724803b042c04583f1002a281433f836106c61aac35086b5003a110416593571f7e19fc1b186ab062a042c045801d08820b2c35986b50c1e0a549c1829d06c24d5ca3c82a9107e0bdc1f883e5140a0afc77f95b11e310afe2ec8331282e0de415f87cf08e214bc6ab8a3b0ada0d0caaa8e9b0ffa2014b658815104e1f840a288f905b206a472b47cf8846106c2b69144857f3ffc75c8f891cee0afc7d7441b91f2395c20a8f8c86f3400c7d98f8b1cf63af415fc0931035007633f83630d561acc35a86a1062a20fc085808b07e20d849688a051b0a1c4473886350872193432f82c5003a0a6c85582bf0e2258cc8ff890f1c8618e423896cb1dc25304ae742bfa1560a6c35983150d020bdc1988fa91396019402a9239057e154414b8365131a0de46a388b708e24bec27381a10406106caaa91fe88371ff44018827108e0b641cc920b0f1e569c56e8a1515a642c453c401d85ee042c04583f125a2272c00a82a7007652f49b08085018e550c00e8e85202a17641fc810b13960a9c01d80c7034252f40588a050e22106c77f8f1b1e2e3b74773873306ce32e465f8a631661106e0858a0500ca) (ReplayFast.packedGroup 6 0x55341fb92fcadeb4d3c89656f3825228d28d0d2272341109e3b58426ac130d64b0482caa40b113490284489c7338e4a294bd58c32185c5ea56ed91ca255ab73c0150c1a18143a49021125633b40028a3887d70fac1839330ab53534cad44eef8efe127a0fed20b03f93b267778ec904de371273bc5751ced5b4e1ce82b9068207160e281bf04015b3e18283071d893cf66fb8f3d04d63b9a775cde104da38a2729cf6b281259dc77586c11ca55b361368e52ad930fdc7b096b4a8730e743069438ad7f0fbc031428380960a0ab5ec26b1be15ad61658f1f089d518e6258ce30c32518a823cb5f072a2bca820c2490ff250b451c82bb059540d6823903f1f7612247c94fafa082400a7bbc44f1a8b0f34219842b1a893d8684382651eed14e629c8f6690573ebc81a882b1ffd394e79e8f4d1ec2394c79b56ab93be461ab53cb7923152c6658c8c3b259e31c2b4ec0150c1a20743a856998cf64a9ab4bcc4116424b3c647569584020ddc6ab56818fe20d52b3ed3e72cf559de2b9856d20b159d66268ce5259e2cfaa92c7752a4959b67249409047e15b42114ed79dae34a67a3933107d63e1c04985731a5159ae57e8c0d259e2f4ab32c575002a0a743d087512cca21cc902881d06c259842e1844cacd30df41bd876903ce14d2b32c015053a18343d08751240a20748a682caacc310fcb2bcf1f0595591e52b82caabab5754248530fa61e30da513ce85144d289636192b300ee01c4512563f96520b2aadcc4151ffd553e3928cb987260e1465c4f259e4a59ca799c76b1e6554c658b8389164d4fbe9f78c32a7ff16b431f50ff8b5a43fa96ac9b71925137e0c984de94b30c4ca2c42e385c629627e5c2cb1652113a7b5cf1d1c5a09ac7b54fbd9c4a3d8c1358f149e671dcc3bd8ee89ddb074c8b894929daf1cac7de933092873bb44a14dd99bb23ccc1378ed69f7b0be41838fbd1f965e646ff517f9bb20bf46e2501f816a03d2792d2070c7d39ee81b8f8b0bc639ea791c48920853bae13686df0e7a3cf276fcf251dbe3c8c2448eea9f931a7439f859912ad3f1e2f494d29e0756e42374ee59e064ffc77249bd802a0a7415182a5065a11fc24080d5270a4e6c8f089bd0a26255c8b981f1233517962f287929f4b1bbca634f2f88fe07540784eed9dda3cbc17c8fc89e573e9479582fd25a93cae7e382f91e553e9680f8fa506023c123bfc7730ef61dfc7744b1d8bd22c72597d17f05e12ca678f90871c7d02665948b4916b22cbc04c8b50a7331c8c9cc45f18be24432926c1c7038228f2819cbdf070e2d8a1f5ce2d20660fac82c41ff83e607fc9265233a58a48ca7c6d54f0032006c7c64f818bba176c7c04407880e00aa486c90d2a624512b1ac81d0e9d58be03f8201058e038c01540a580fe0804052802aac4b500c1bd81f30eb129260528a48a28b24348a25623824a28cab0fc6732bb94cce70e8f4708324ccaa05c3db07ba1544a0555d99cf636c41f68e7eab9f4bcc7f250d78d66435aad4c42f0401569e1c98c32aa070dd4a0b53418d8e4d0244dc7a3002a226c519527782d249da914c1f924520904b5354058856243a835c09d20d54d5e1838feca53b0724927527781ce58ba933d5d924ed009627a80248bc33fa42f08e02a3d30c0c7cd50ed95d22e945318ba8812f195c04b4fdd83f248a2053c0a704013a7e953944d2dbd36be8b9944d2455362e7359009083240126b1c2fd06123a7a2d1c7730b4528fe0a581bd00fe00aa301c6510c06358a4a2cb4f16b2129c5af48ddac6e358451f428d851a362c1be468f851a0df41718381005607c40f98062865743b49339658812f025c7f2430d9fd2380c1388ef2812f197404b82c52a9a2bec8f48e9b1fba09243fc82c919a656843d390eb253a193421e830d11ba148419589c714221a3c887854718e50cae8758e9b04921fe4831832b27d64e5c75a910f2396142c0c08d4691bb3a6c36986cf221e003c00d939714223ad49a8868e861b3a6caa68afb19a643acad082490ff24d5c290830d11ba559c347932709aa0c8c27f847891bb334c35b89448d1f1a3cab38daf264e380c20c84ff11b925169278fcd2c3a1b0c4f18b9b095e0e1c652430d861a0a84195d567264e135427f847a861b3a6c186832b0d6643ac7e689450d854d5e87586d3221e4e5cab3932709fe3eaa94eccd3059209841318019272e154421e840d2acd47a63d187af22ba27d49294fdd812e19741fb8ed1858a55324e3d3eb2b6518de34e86af0ac9091617a93850c6d025e04b865d058a3f9488d865d048a1c041648ed108822a4c57e93250d5a1a945b48be1138e3042768c7a30cba1c0c3648701059234e41fb84390d4a0ee48e089cf0f1e2a6c5eb8c150ab6572492d46b78a165b5a04bc0970f4e43ac32e8441058a446c7f282c9048a303c5498bd316d202d43ca827d84fa156a1adc0c5017a249204bc65d012e3f9488d8de6848b3fa41f68e02832f302c5b48c0909da482a04bc65d058a025c16b95a6812f197421c865f07ee065c1ad80970a9216047f282a1048a001488d86392ace51bc206840908f211fc010850702ad025e1ad81970cba10e432f83f7012e0a8463980051fca11fc88d863928de559a04bc35b032e197432f864d07ee377435b80972ace4e4c15340978162025c83746b79dea3f9204bc0972932))) (q (ReplayFast.packedGroup 6 0x4b44007801914a610d4a3e85e920fa1a4214ac189052a00142f24295832e0a541ab82bf07ee421c356935527ee062414e82a3054a17e48c296b5058610ec08680ff22d208dc4de965b06260df426c96590f92482c27b96a689b31b64249ceff2812124a14ac19703120afc00a84d90b364eb48c282950df2264c9e98358852b10ec1618015053a0a8c15283f7052a19d69d38644852b03fc08693f726aa45a414a92a706b21e0c17986cb2b2d0a5614a867526364774a2686799786482a33acdc90cea5c245f34295a6aa0d6433c8d57289a144ca29829525923924802830720a919e608d8f1701e119d66e4900517da2f9c27c8b628b37136414e96b489b3062415f82490ff21364161954d0bca0fda26cc19703120afc14e82a3054a0b2c15c82490ff21b6400a93ad230a179422786452a7a0fdc8de93f72ef6449c1be84d90b36369c24084e7092618ee905954e8b3705440a589371a89136610f916904021334348802d23ba124e77f900b0e7a3e8211bc153046d106e0fe8434832f0d841b1841b032e114407f810d058606249d691870892461417b82bf002a0a7415182a50bf2124c0a98f852a32467c0238d65126e136418a84711386334c7d744d982a60e748b4933d2d3e49da249c513289a4aec66984932c0e56c48254493a466518c82585ad27f9106e0c4819708a203fc08682c306c60afc14e82a3054a0d849d69187230a005420d83152ece270c66989be88370e74b24848108f245a418989c319a611bca26841b2056581caa6936b2565106e8769003209213dcafe42958b36372414a849286570dec0f89624852b4c6ca268bc2832f106c0c481971a4203fc086843b05860afc14e82a3054a0fdc1b1836105ee55342738d7b1a4246149d68015052a115423b84712ece0c5485490bd1f5e18e45a58dc92cce0cac7c2920b18da31741c485ad196618ec6564295873a46143d49169052a054c79487e4852b0e7417b8d21275a1ea4289944d25760f8c14a801921620c4c8728faf0c723724ad88e531e31106e0c481971a42461421d82c3057e0a7415182a50bf2106c9729783062a592485483f72a9a0d8426c811b0c725bf4b7c859a8837065c0c482c3087635ec69087a9057e106a26cc4d9256640148ca911489b323e46e4441b81fe043416180ed07ca0a7415182a507ee11e4240954d06c60bdcb248313274e0d8408d851d2dfa106cb7b944d2cb213dc19544938b36372463f8970832f06246908196868b48a41aa4237804e47820fec0e3130d065e15f83f703120a7415187a905960e7c0cb96b5237a099484391270572377caa4852106c60cb4b6992991e59065e165839f03121ea40cb857b03fa1dccaa441fd85960e7c15f83f7002a0a74b5a91bd1ec2377c51d419785960afc1fb829d08f2120409381970eea07f452b815506c507f633c812705960e7c00a829d054a168415c953d089e0f2423784d91a8a08040a8821e832f0b2c1cf81890f520afc1fb829d032e1dec33a8493227a3a6419f8343068a49c20cbc2bf07ee0b2c1cf81890f521484218844e831300543068605032e1a943ce81890a16590c240871b0e2a40847b294932cc906265a6860d031208dc6768e77032e07f43ce86a5054a043407f96e7113a11e43bc871b0e3214740409081234240148a9d20b2d152d360c48450846f065c00a86050c1a49620fec189032e1144224810d01fe2d3411b81fc8c4b0054bc68151126d08de00a86050c1a065c495879d0d4a1ca415f82a3054a4084b7386251cee0ff444e8479090254ec21a87790e361c646b2851d002202ac968824503a21a4417b8f6b1ade3cf20fec19703121124228810d01fe2d34302860d057e0a8c152841d002a1e7435285f9204216943128e7707fa10d40fe87790e861c648b484791aca11bc05592d103a20d64b2d82f7046e3c94b6141fd913a1e1427381fc969b0054302860d12565b4412487f90c4a165c5a650dd9e9a09ac7074f1794220f8a0c4c197002a1e7435288a7031223f444e86050c1a24ac14e90dd1e2e410682096b49e2f0054b5a892b273a54f478b8d790676582286ec015032e1e7435288a711fa062430282c3087618cc816c0050f093c5e9ce90a1057635e25c9c385172532c611d87fd200e3d34b088e0e832f065c3598362832f065c1b1454d8eda15320cbc2bf002a0a741528f65032e0f942288449058603fc00f8f170baa109c240831306c2270c97e8cd319613d9628587a1122255d423c96432d3a07a40a687190e2a11bc8cd972d07aa48120cbc1970e921d0c302860d057e0a7478b8f6522a65ad27b2c451002a5b2278bc015084750e41b041978c1a0afc14e82a3054a17e42408155029a065c2d291532b56295c21196b49adf50242b9823f26ca27aa11bcf171eca40b4713940904d635bc11b442389020c4cb2482f701da596c1b089c308363c945a5441b9e2a389482790dd1ec5065e14e8481062605340aa82a5084e11e417b82bf054617e40cb8451089e0fdc1e4842b05960aa4724966d137e1ff431c8423102a09c420d8e20832f46bcb2480150586043407f801f06c24e9c4e192fd2d0a08041a087f12dfa5bec21d8403032e334c47856fbadf65bdab7ed0031b9218e2b7dd6f90c725c4cb4556f9acb623c44b88b4b035e5a9ab7bc59b0c72412297ed22906aa) (q (ReplayFast.packedGroup 6 0x394e3a28fc89c93048c8ee4def85ba4edc1be4ded8236491a6f0c4791af611ba6dfc6c3096e2e6a6d3ceaf02e2383a62bce2d060237da62ac1711b9528fe0e18a3e962713c468744a79d6231542538b1298ab3ac462a8c56945f1cfc3a28a2e9af758a4240492992521b9a6b4c1f3086932f665e8a809a532a0c55c8ab52a8e2ab265eca9515422a749228a9889f330e461884f916e92c3e0088246894f129c25a8b0e99672dd405a8a9e99630c4cbbe4cad8902049e23c812722bd32762978a3b0c1d147e3c7851e99233a849b38eba98ff3b7c7824a4d8aa644ac5264c6d802a2d347b2477fa85a1d243bf4c61986630e45318b0a98bb46149d6857b2ece58e421a4c53a56618e47ab4b79817a2d9e062802a969b1cfc3a2869f2dd92cc619d93c082470104ad9948f02460dea07ed5b3138e048409180fc95db31841c38b8293db48bc85e939e93d30e145b349e3962201c45eb49bfa8065a0246cc51103a520e6a2b915f02420d52373c1f303d6072a322d64f03aa11fa2f2d12d291a51fca4745e3a9320d52125d44d2806103a0c4c39d07b6491c50394f707ba154c02d96948107020c15281890a1a4e2c0e941898c8a0bdc14e82bf0312020c2f2824b2c0e0a94aec82a3230a178c36c87a50d5a0d5cb8593f727360c4c1be87c925661b0c2d780771c7a3754aac8dfa8bc70624322829d057e020c2f2824b2c0e17e42f18681062a5e0c8548b9b0f9216ac31f88d911de1b9c25b86c28bc719142f18360905712dc2558aec8d8312dc2558a748bc70a8c15f818901060a742f2824b054a5764b0386c109fe0bdc1f2801510720d949cc961d05ba55f43078d6506fa11cc2b392290ee642f485f922f1f0e4cc4a04823f0ffa20542f1882a90731b0c5cd95b1256612dc03b8e368d831b043618b9b0f9212dc2d5904a8c8b0a7415f8189010617941259607000a00548ee88390a5e4eb41b18645197a5154ac186cb23f523e619e833f11e75a542ae8200907306240028015275a461441c864525c920e614e8189057e020c2f2824b2c0e4774b34847903aa0cfca2a83628cf319e441c45e5a8ce179422193bc8d83120418996688927278c1ca92908497124c041818904961e9499286c10d5a3e941cd91dc8d83020c12593250f4a124c0c482bf053a0a8c2fc86fb2e164fdcac186c50d8e1b2c479939b026a0534189815506fa1f2436192b3192218fc47c94ed0d8123e636182c314ae083c1f58a25193a05d43f3884f2cf523ce3d286fb0d96560c9fb9355264a47ec8ee424b854a092c14e81890106124ca55831528f217e4bc190a9137919d63c885ad11e61b8a29cc53f13d9092e04185f9053a0afc0c484930cea0a94a3c89bf05460a0c96288f92cc223c422686c105863c64a04853928023d9c5cd82dd049523e60c48493054a020c33a947905460a7415f85f9137e0a0c4b392c5275a13fc29882f7049254f43fc88f9089a514c16180ff221e098c8b490a72d3e0cec1b2939928c611cc30785670b5a18fc46c881304e650244158f8f1e463eda4b3cce5072a2e9a47cc2490ff214c421f82cb05720aec1008fc72c7e10d4b4f834325ba48ba141c4ff28f20bdc21b844307ee514c16582a913d20a0c5cd836511f230e41ca8b7491f325c436089671d8e00bc8b688150ffa3c64b3b823e8d833b3c138826d1bc10a0e59892b306ca1b044b38f191ece3e3c1418e7e8d831b0447c8f148d835024b3b823b0ffa205473d86df0d812cc647885391bb21b7c78c49e9a10e01f4239969e937f12041899669137b1f243618c912b6218fa4c3c6170c322de41ca8c528d833e4c74185e3207d14e693285390dbe1b0247cc6df1e3920e618387e59c7a09ac7b94679860e1366138826d1bd9124e00281890bca020c26c84930dde1e9400294c68927020c26c87a50db20afc14e82a3054a4fdcac186fb2e1627d4362867527360c4c2494675aa42020a26cc1891a42062415f82a3230a136497283150642401c8018eff0cf2383c7d088391d5d13661518363054a020c15f867509b20cc41b044d99b92136477f467586c2401cb4f833b0cea3bfc33c900b20061b7c607467984e2383a33ad007086e0fdc1f5807d257611cca2990052006124cadc8d6889b35024b3b8cb087d710dca5d4295870a0e4c59842379db63e0c6f797991efd065e94f84b3094a2bb2041c29507ca0624a3382a505460a7415f8189032e0a541f2845105860fac086918501061ab41ab82372c0e1ab49fb84d9289a0df428993d689b34acc3619659096623c2041c359052a0f940c493ad054a0a8c14e82bf032e114416183eb01fe043400a839d0c8a581c365839d230a4eb407683e50db24fdcac1808309b206849538d570f060d540f88fa71dad1366289944d23b9020e1f28449230a4eb423c848101064e0ca0695ff20564b4431289e881070e741f2843501060d546ab8eed289a19e498d43eb87ca0fac2ba89fc87d7553407680150e564eb4aa68f4704921fe4887864529da003c00d83eb1a5206840d481571b7d0a5614a818928ce0a540cb8189057e0a7415182a50bf24eb48c284510586043426c86ad06ae53b411b9675246637244e795fc89b3114407f810d08924eb400a867527ee560c9aa84d90b364a9c1ac87831042372469c8f5e8b3748cc9338dc889b345a4131910f2a9a) (ReplayFast.packedGroup 6 0x3d961fb93a1237a4eb42bd84771eca0c941a495489c271a7439f87452dd93196418949320dd18f630287491c250ef65598b21041a324c632954f0c7907d60fa83bca07f49bc418494ba72e252a494c01512512afe27b8abe969b08b45a6471f8e3e0dfa74fd0ab1d3d36be8558dae9aeb02a46ba4fc987e24eca7e3c193251d00a62568028951f1b445474fa58f4a29127c3c0c328493e0e273890e820b08c40824f7fa5d2379a6d4d6032135173633985cc9adb08b46d444e58e3a1392214c4ad085111862a5846092b30eb44ac461d8c3a4da24c0d3631ad90ef60f383bc910f028c443490987262422498c931130126ee17c89ba929b15ec4a64949802a25227a1c79d22f5225e00a88968e6f0e4c39b4f2f985613b46184f099062523c8374efd906254b48374e419e124a9a4b1c2e11d0a0d4c45e896285cb35fc0d781ad1c810b8e17282e29d4f0044a504e9382a2052c0154e7185e239c41774dcf839e06340c9846e9aff3a9c7eb81ab1cbd35ee15d8dce9acb086c1294d139fba0d42686c49904012c4e3d0964291331e842808898814f2c740538d6482fb020c0be4757a0ee420468681d08c8b154c36795bc82fb19142f2815302f91916b2085e581060a8c2f2463b84921fe43ab45e5854a05f458985e51a420a74322863b08d25ad48d3830c96274a0410d850d03a22c7483f49b984364a6a322c17d0bca461431d906f29260644a96829d254e49d43b987750f260b2c322821b12d607e48fc4645854a0a740be906f024a5ad48d381510c8923ceb898d148c7705f415281d30a1a1794690817d054a074c273829d10622adc6fc844f2d6a18ec953958b1372526487948319afe4d7c77e83091d25179604182a302fa498c418860d053a179423496b5156e469c8d4944f1c091796165883102fa4bbc83781510bc920c60be82a511b10a0e227825d87de10d20bec2a30506020c0be8831089e41bc12e87a9275a0cbc14e82cb1e3e0e7c31888f3296a34ba479c39f20de1ea41a48521090249a4289483184ba0a0c041817d065e2adc69080831bf20a748ee931b289a30fc905425d85960a0c0be860d0c0a0e7c14e825d089e18c478f88311472120212ec60d054a0a741cf8283010605f4197821f002a23cc837844f01d204a40238f2f01aa09724dcd6b103aa167a479c32f08d223cc70291a91e8523ce1978ab7289e46a4b5a44699dea53c20bec2cb1a2605f4141808308d246143d48d21137253fc28984791af6529c237821f07ee4324479955e9373524c5894469853a344c0be828301060054302860d1d0a28448eb846912ae096cb5a4469873a28b4234959122ca28e44dc8479225641ba689c17d05060a7450891d721ce5ad24dccab7145a3e0a0bec2cb050605f4041832705ba26e47f294891f9926e60be8083064e0b84092801502aa09763068957117a096c14e8a5682fb0b2c141808302fa461469093d129fe144c7f2944f1a263f9a0bec15501060c9c092801523720a747bf89b902fa0a344ab825d14ad3dfe19393d1270a19dc82084789eef41d47eb49ff9e120e02439d3ad270639ca322c0151eee0fda141c2a30c8a3dfc4398283010627fc7d482cb1f0e4324a674f87a30a0bcca7f8a0d07e24b424ffcf7f10e6348414180831f0e21cc1418f7f0c8a020c1658d21230a0fdc240852f0a6223ccaaf89fe91e70e74132834706920ae4479464585463dfc4398d210506020c3228f8781e22adc7c1d44f1fc93dfe14180832c813d961ce8f730daa3272731c34f069a2b763b5964493ff13fc5064283810621cc690828315ba271ca2d8e63024a523c4ff801107ee439483f4e63810641bc14e8ab72cd2398a56ec08310e60a7415282a305960c9c0928add05ba3d944e5803d234e24943bd8a569ecb34842fc89bd1fb237e46598e6a95bb0a7443991850546020c9e8944d05060a947b28d6520fd0a0e4398d21010646149d68283142211cc27f829d15ba42f48eb8f7387ee10dc1f14adda8b654b456e906f1aca2adca278fae850721cc690808307ca0bdc14189cb234e493c1518fe5289e3bcc7afcf5f1fd10a0e4398083053a0a941518d2105063f327b2d071289a14d40f5843728a6425a7afce612aee3d02791cfdd06993b6e7fb8fef0dbe3fd256ed06f28062b72731d1dd1bf12c4e8378adda3ba37e455b4a8981c20b2a439c873010618343d08015053a0a8c1978327024a0b2c76d963b2c86055479191b890e7020c30687a1002a0a7415282a305960e7c439906f12223b6c28581eb0c5e0b0412d8adc90e71e8400a8ab712223b6cb21820303d207ac21b862f0e36466c16088731bf2398cafb903316261e442d68a8927ce0ea2589c0b516c62e34b718b84957f13ec5894a8f879e126a542ca85157e0e1c5474f57abf22ada78ed7231e393d1e894918f05813cb63cc83a92e0a213c0f0949683ff07ac0ff4f29831e02ba791c25b14ad30fe27484f717112c7e6448b1f259e30fa78ecc972dca31f20cbc19729f22e842548ae89e2f4acc65e8b7312b62daa782c9b90cfe097c2b2497788a625da76fd07100553b6e3d0881d2c85106e20d844e957b36fc2494a899db612bc544838715793b6e537838714cd3b5e0098ecfa82a154ca0d4ec7acee3c742b58f189d6300dc9dd4e9987360bb273dc0cf123d252e00a93eb1295)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38662ee89ba9c2b02a47c44e138f0a1752479d71311e527162d593e691e738444e288f29c2316c42d68cdc9ba33e5483484571f89373680d8e1504de3d526c2c01525a645cc95a93ad0ac935eeb8991609a3330342fe8c10990f37441f683e71b99163608a858c98a71de43a74b35980a30349e48b68948338441f683e9201d28f666e8cff095634524e2c5af19bd197e59a84f1190d196e1bd81f303e242a4121867f1e0a018a2e5cc2f0bfa30ca2d1ca4123ad135e85883e2877b43a419f977c80df01bc2e58362873f402c7d083031d5d0d1632d8e5a8507135c20541db8e9e168cb1a406f877a05540a98313068a0bdc00b8015088210e4162865d043e0afc9d383f71da2197c058829b11c24e5c8c88a0b03b6158c1b089c3073e01bc23996d680df0a0c7638dc911e22854b498ceb206a346403796cc873f0e7c629465f802e0ef418983450cba0afc1fb8ed1058a11040a982a727ea197c1ab89c3213618e450a8971016a32f403889bc8cbf005c1de8313068a0b1415393f5057e0bdc1b086d9121e11cc20f91ff2812178e475873d1f610ef600b83450cba1604326865f087211041628481002a0afc9d383f720c63b441de829b065a271419f833d0a42178ca928a3d07a2493251ec21f272e4a6451e49c586c24b2c9cd43bd802e0d1432e85810c9a197c162847f1b0a4e341de832d054e44ac6bd919b138936161a282bf008e19741fb8ed10cbe19349d380170b02110423f8481002a087c153832d293235ec19f833d0a42178c0529525253135ee1b088a72695279e42d87dc868b197400b80150872197c326831d08fe4e9c15f906307ee3b441a2886f28de279c2054345857e0a8414c831104860d141b093410ac5357e7c880931d010d16a9583449a5f48fc675cceb200d34a60a9924e9a3338ac6fb8e0f08ae37c2675d0591f6e3e3c22b90568e1738ac3858e20997b38ac71084171b6132360108467252d259696889648bc70e7429090f302c6178a642ce991a5d31b6318844e979f11fc2829561293211ba5e1cc850952324a4dbc9b725a92e6e28a85190a3633aa39bc6870e6d2dee7eb8ef705f23e7259acc3f17151a6e34d899281e7083407947358f121cd22e0c5c10b420fda56fc9371e1926de4db84e919192b6e38795d6957f569c5f34873a32a21cc5bb413388e204ca522cabf17862f242778bbe94170deca018b34937b2bbc9818af28cab195456b84ef15bd253696c8bcf09ee346246ec4f509f62e2a439c4f7186519d60a5863a8cab13d42748ada8c931b0c0388a84802f005c301c65701050ef62839648873f3724a4488f0850718e47d740178cae0a9414183bd28f20a74151801702fa15ec359860f0bce34849d682cb0bf20e7c505892d1f9a07cc1c089bc873f10dca3c86b31a4215ec307938305960e7c34085f9002a4e64301832520fe13fc2978c9d1af61ae43248e19173619d43e44649a5663c5c73580b51979180e00a815506363c8c86491a707d50ef614e82a505460a0c00b817d0af61acc3508d2127065ad41de8fcb1eca41fa16cc6051af1005e14182a30d5a0cbc14e815520ba0534a4f86510596295c00a85c90b86005c0a98d2d2dba0c9c36c82f7054a0fbc6948fc30f4a31b44fa8f5305b2180c00c944d1e063bcc7f68fe32856398200bc5e9002e4e0a301d639228a0b622f2c92b0e06170c5bd459f8582357c52b43bd87e23612141c283077a167c32a860b0c9200147da459f877a0a0c14e801529ae52ac16587450b3e14d40f58e13122e0b022cfc3bd050652ac14e80151c265ad21dec0150c060a0c35282cb073e0a0c2bd82a3053a5e0c8c296392706179c3bb83bd0bca167c52293d323f62374b1f91dd25f64c946c2459f8bca0a0c15287a510e61e943b585e5077a0a0c2bd963905960e7cbc185e70eee4e0c8c282a3054a0a7400a84e708e25ad46c28fcb0b3e46f41f880471a263b7c4a68fd9241632e24a6cfcd299a4d1a1dec2830af658e4165839f2f06179c3bb9185275a0a9414e85f9002a17941de81d31c821e948b384370a6a47ec0f391dd129a3c747eb4e41854a21ce0e9821f230a4eb4165839f0af60a8c152829d002a361422796b507e201841e49129008e21cc93c43bd850615ecb1c82cb073e5e0c2f3877727064eb436c82a3054a0a741f283bd27a6282c8fd963f1ebe549c8ee8ef0877b0b2c14197830af658e41cf85e70eee17943d2876b0f0e0a0c23884e70af64e0c8c282cb073e0a8c152829d0bf20054b5a8d851f960ae42cf91bd07e2011c6898edf1aae0ef4101852b116a21547208e052ce6541a720cbe9208248822f2c28308ee15ec9c182a520fd0a0e32b85e5002a0a0c302860d0f3a0fca141c2830902179400a91850e02264c82e8283275a0b2c14e8e410f4a4c8c29a93d3142207ac9ca4e418bca1c042e49383059634a61f793c6850746149d685e505460a9414e80150e025b742e4899315ce4154141944d1c8242a428996191ce10a0e41887010b4a34a4380905d0d964ca4b09828304fd41563808ae7002a46144c985c92dba41749d682cb073e4154a268e41070242a42898a1103e239c43d294a90a81415638085a5292641bc82a8d29ac7e3f2ca9384ff23ba543472f80b51a51415682e87010d9609fc994828383f20a0a820cbdf07122fb276fc2e71dbd) (q (ReplayFast.packedGroup 6 0x25b2807c44f11d210327cfcbe50a223eaa756cbe52db134066808d639ac63e7c7564fa188560fda629c51118a5373e00a897f2719314eb6b8be5a4c6182c6298be508a1314e00b8be58186182c04186050a225e3483e907e926737745f249218eaa071483c8c528ea71bac646913e8c4b06ec1d4441b8c4a0a9431280c501861d4c00a92632db215dc49081c91c5e1a9468e85cf0b2a052c23a908b21f6106a490c7530c4a030cb6c93bd24c6373c00a86ed0f3a11442278933124214826e7c7530c4a030cb6c93bd0aee005468e8a2d2b56173c8d48a230b2616540628015017a1bac7d08dcf08f53e8606181eb034f0a6c0d348d98ed656123acc015201d189631285750aee5b62312c7530a22236483b908102a2052c945810b0c4a00643ac85cf22123e82945c51125161a94b6c8da9884e36a4995528b91b21444b2491c90296054484090770ea617542e78017054e0b2c14492f90eb14a2600b8a38a34b0a64b234a238e8e1d0451191a48dc71e5437147538a221d4a93bc60b2db11d4e305879f002a1d4c49785c701dd06360f9818d0eb149d616481c70382272404b526f8116025a781cf031c7d3ae67618ebf08263ae2934c1d1031e45ea3abc0150ead481e2d5967c9ebb0c841ae4f3b8c2e481a2dfc5bf27ed3b367ae8ecd06023cea628c6170c323142932c3632163546c1ac414f829e011a47cc8f9165d191e2a58547297118063cf85770e7e18043238d73234901be164806ea04f270485842218966088265bc9f5196d39d6aad8cbd07d2409c20b8e74a49b14f4621844ca48f27144b64e358cd2045471a524582be12b4970523f841e12bcaa2442981a210a2914c15f095a54a290cc78b0bfa4c224d2c617134948361068073096e1e54b878c8aa40f0344106967b23f3462c42987d510f254e407b51f5ab96156a8f0d1e10f2e56028f0cc2f0f2230c28efc1c901f943b61f7943ea0c356b41a786730ac9406e72d932ea01f24cc6d54fb18bba0a127cad05d2b5520f641e950e9edb0dac90392189e431acc1694e2f8eda3db270ac59507de5e926e8c50323f91a8e27f84630d4614d43b9957a9b7f042422843038606544a6d4c60b010503ae02880ea9ad3265c5bc424b849635a41bd4d2f87aa12825dec4ad1779321e8b68baa979f081c05a81b2966b527461744d7a0c20f9c1f68e2e87b7321c7908dd4815f597c5d440a98152086416480c30586074c7c39519271a0d840578311067e0a9c9068c690a5e14443d440af8152030c0e985110152030c10c832d0482094c14c824306c254648cf938d002a0b0c16494790f5202bc8b0954d07ee36a2057c1931c8a53641a195fe81530b2400a83db088604241b082c301fe0434057831105ba0cec19e833f054e011c100920d015231a47ca87a9201e2f3a057c10d05860f6c1b0843b065a0a6405787552d5e0fdcaa689c308fe141452684d68cb75c4c224cbfd182a2f5cac78c26815f0cb414c8241021a03fc1ed8443021200542408449097a4c5c057444989024c5c87643db85860d841ed8311053211244e182c919a623cc6e8901a88930b0c08483db0622043407f8299048609041b08015087e37b432d8361087e37b422482012aea36fc2498edf1eaa1202224c361087e37b400a83411fba112400f87a103b511261648dbf092634bc4378b3487b70d8408482c3002a0b24196969f2afa0a9c02382df067a0cfc07f810d241a080463480a9251638547d891f50aa20f6c22487a924ee2f3a1edc43f25760f6a6e8cdd120cd36fe3958dbf2055475e65e827123fd46e6a0e8c20a0c341841f48e3ca28b16bc68d4dedaa9a37b258cc2c916312c7e16491452d2e13a458f51a788c6291240bc76b102d45fe10b820f164145ee00a8e92a2db13ec2778ba2a2cb08640e88149029e41c28b0d52b06a9456e1ca8ae8a02f405c5aa50f3882640da807c3d121e53a36833900f1d194516164913da4165a5a790c3e91e4144a65d48ba1095e2ba2891c5fd2a0d43ce3e3960aa1db11fc4e983f6a1bf120423f91690a0e36543e3846ea163355c1aa50a793ae540c2904dad9b5a426a6fec1a91d0136b665e81711c85002e6d6800b1bf928e62ea94290a9e15d4b489467125628e283ac291054d41c696381c49af731d42fe8c7091e723cc6bd9136a0d31db43ba874ea0cb1c6c3d0874ea0c716641f0505582364c741f1503587b658042ce8c68a01f105c8324aed95da2e4e1c88b929e5f170cb3f878498af54ec86f8c568abb3cbc5ba44db8156136c2ae463d8e9618f27e5c71b1b5531a6054855d0be631a26bdc8f31af5153e2ab854f0ba13f16a0990ba9f6b08b4030802a9f63582c7ca49ff802a27fa0dad1df03693ebeafd95c689b7136c2074fa1802a2074a284f3585763cd27cad5cd23e93e267c490590ade415a7c4c5690ad6416a7b2cf651d851dc63b892b69ecb0c2482d4dffa2fe0be41838dfe9cd74a2477f48dd91ba39aa62bcc572a7538866f891571c413d7e6058e1119bd3d56268922a9ea7372c1f68f189adf0c046b74f2391fa36aa78ed1dd1b913c5e00c915a9e1b3b7c20f830723fd3c163b5877328f64a92781d22f05823c7cb004edfa2464022763ce7f20ae10648284bcf8d660cb45e784809d331bdc9ee4e6b972213dc6494e41a416323a61fcc152dca30ba32fcc3f0cbd) (ReplayFast.packedGroup 6 0x4c3c6084fa3822e3f12760c66923a539fe01a8ec0972b2ed41c48b949cdf39fc7374f8fa032407420990129d8300c46d845b78b6e0b2a747c56f201139fe748872f1d1d386610493f8993306a401a81150cd20d9c8a18144931f045401a81a926f24af40a242db88ae0b6c81e432b807e015ca2f4195832a0caa468d725150d21061518841063a3b0a420c8d110820c7c18e8ec50532115c74e48d1863a0c4475048cf8af2263a349c56f11a21a4a420c31d1d5d20061a08fa28dbb1a947914665a3ae0442331c0150a2623f435281fb1b550ac630c82b08a830d5c2a0453b8ae24e8a101c5711c31044e0099414822340ec20b8e7f022200b478c903b00823b04420811320b2401c8258571047e200446785db2e761cbc40188c31b26245429d86650cc61b7414d90a3258e3e3a089cf1920a2044401680411d82210401d8e290ae208fc40287e1022652c40b8904a8223414478c811120b2080c23b8ec110830c148034203800a414410192cb0382071c47d94848407044482c9051040611dc76042039e32044482c9051209615c47148033047e20143f081712962044e08b84712085044681d90511e32176c9648ec106164b3c71481110342401c8a4872f100a200c40087e11186233c0a0853b2e7605c4b3e4111821240ec9648f1920a24b3c7608e2911da1ff440a80c7011e02847c78fb106ca4354154809d013e200446788050fc221641858681000a15c42ed904b08fe05c408890890282044c08a8fb701aa44b49c292d325aa0804101884107fe12fc2898729193217fa420c41d2756113c4208635264217fa96ac33d29d54b4e23f93eb0a623ad48c8849525a14b3e0818ec10d024b3c333866920863edc96990d92c7a3e3c04788ed0ffa20547d88365225a0afca7552d38262005400281c1038e23ec8cf802aa59f23b440188c3122a401a964d0511e32072496492cb82060212964c4732086199c714803327d2401a963c61921a9414681d841320a14b0608a866928e13c6681d84171e320a8473f42db8612045433482daa5630c44896529182124e5a3e0c7c1217a0bc28fdc64d08a1393e397853a8e27054c02844618ab2118209dc13b1c9d062e389818aa12300548484d0d8bde34320fdc74b03f5477e00291de80a300140284f0381d23c0a646c013191943e636796208ef31de496050298ef64a426bac3f121f1291e02c943485071b4469740e381c65c0a0cac195256102ae055828292c704b46ba46098c12020a347c0150d1d0e761ce8a46846308c44b1481ba3b2206a6cecd9d214117362bb85cc85c708c41714d13ab5a344a51fc041147d3d861168f60937f00544df4c5d90163172052c22f0149243600a890c851b0054146439b873647ea251d029094511862b084608c3b01fc30e52c18cf65a5207ec00501f94adeb4e87548d570054355529f845e4ec294dc443002d4a0e10e8eab89fe5bba2dcc5b923fd35fe3c8878b19cd1dc63b88bed07222dda172c2e51afe39940d48eaaa4a745ac96851c38f2a1e6c66f47afa2ba1ebc2fb513b8af227f287cc42b2a29422e87c893ca04333442fe8cd49fab042c22645ed80764a0a1a2c3450bd93cde02693a926d93bd677a84fb09ea2e9277ad46919c13bbe14a95308ff309243fc939700b201746ca4d119a2259726b5d18f069d2d4e27a8b529ac71e8c37f49ef9faa3e647008f3f1fa627bc7e74085a72e02126b0c10b1ac20c8c0458017054e070c0de89c9800a27226b0c29b053a11dc7d5418b83164b02440c26f11024b8a517c82118ea26c463746018af618045174adba3864d721d1cadb074534b627484ef1865347e5f08c1107263b7a686c2b72d6530fe7798d311c062c7e8668f40927734342904465859254dc61f4423ad7a3cda0fdd08b0e92108c2ba81fb002a0b2430285e52351108e00a87430e9207ec47289570c1a181421182c908760b0c47292532b8244ea0fdc7490c1a0054302908b0bca119428287430a16042c16482a305860a7449d832f029a0554a1c83270d1e07ec51682f4927717e4164949b2d5628b41ce8efd163d108e3068605002a1d249329021084511968458015021634b449d84652c8207ee00f8749002a1d0c28584730c0a18340fd96a9295907ee77781fb1dd1119684580151a5a24ec288850b02161194a2d8ddd1fca3f3477a83910db5119684580151a5a24ec288810b08fe11941cd87f91ad6347c6b0938704de358c81944658c1a181423f80150e921d0c285859912ae567c2328d0125331e047f24d2d859215d42ca8f95230e34b416c4dfd9bfa3b0a4c1c015130523e64eb88f8a52f024c01a8115035252cc9e24d51845a04a41a38d51005542465a2917297a32a445f38be921222f42948c76b067e32122aac0170aa94a3e25b8e36a5170b0c00b45558d4e1d642aa521d80ee083c3cc85af193d44fe0588279054d3cce799849aa2130bdc896508b8592020a83ec5e70eed403e04b85d49f3f015486241f5802e5a3a028ca1100a2003c0fa81c311f538b633a95b28f9738b482c83ed209d1dc61ca839316c50da61b48fe488cf0f94228436997ca498c7cf80c3018a02f41b48511002a4a94375929708ce00ac02b83d1012e11421b4cbe506d23e7c05e80c301622f9420d92630f96334c50a85110ee237cc80784391f422d2c0329079a43a))) (q (ReplayFast.packedGroup 6 0xafc14d829d0dee1b6422583730cc210b465e91ff083e3c3450e4373800a365c09d8125062640a44218d0d0df22104a49908506e60cf4165810d29c504ee00286f906261e14b11871b000a0c4c09290290276588c1de90a690870014325889a9083001414382b72c4520b6875844e9033086c286919f19062d9c0e9480f8d924b9a2abd1790d4a1c6438a8de087c30f842ab802a873310aca0542858af608b4339964f0aca1cfc3a288e480070d9c17c85710e6617741cc8843108e20544018285000608fa406c305007221123f4c0010c8e091a3efc6510b1300143a585770b110cb6196800106511f6e00092168f7f48bc0b28fb48f6f00143278a388e07042c33ec0170115189e15d92368b131154690963920f91046356966e866708343f492e0863f161c4404199800a0ccc8ee831f289a1dd41c0819908220df43b6877b002a55fc153890f0af24724b56851308860b2c06a88bc8afb0fd4b5f433386663ebc161844c8667477418f8775070207cc0f881e706fa1dec199854b0b9257ec59782bb217d0cce8ee831f289a1dd41c0819906fa005408482cb249e22f48ac83ef12ca283218fc287051e5aca18ec2a702120b2a188ccbf054d0c0e8ee89ee8453189c636418b8222415a09ecd8129c102be0579311280e2bba089d39d1db902ce2cb9022812b277c381407b8f3233da035c9652de900b6016800120ae0a6404a806b2b163e4415f83591c560cc419d807b1ed101ae00080b300d63ee4896818b08fd01ae11482991f224024000836713aa2f7c80482991f220d9c04a81a101663b0c84e8113057e38ac038806b252d044e08a909d012600d409e87db102a209c2c48284812b044c1148094831700040c5422981663b0c804800105f63d947dc818ba996004c2104095857e38ac089800120120a647c880b3005a415c04a8b8116c608a41b3826f1f723da41618b3082270afc0598ec3053240240169057000238ac0c58dfd06062b9457182fb1eca09bc7dc94cb22b2044c7b4430381663b0c7158171209908a65728b6300e22a0a059c299005a415c0008c730646151c2a4857d045202cca2b830306fa1dcc3b486fb26e24132181d00920ae413436f8ab727ee3d0c8ee40b384520004639857d06460a647c88227201202cc7dc958b06ce0c0c0e48e811abe2f7c4ea8b1708e6411408e943b105a0afc715802f00d61eda181d00920a61d543988c6a81670004639854b05323e44016905714c2191c8428f69066202ca114c00118e615f42a582991f224024016905705fa3ee45308647210a3da41989457016701ec15f8e2a80f70d94971880f101a218440c9157207a3a7c20e842b284240c2018c04b07da1b7cba0917720b100b600095010062112c01681d30452414c804905b0eaa3d943988b90805b001403d82990002112c8048f6520b6540474080b3006246d40168013001e15e49018f911abe0c0c64c8fb886073e4411390091eca38ac7678f6900960c4489683030e464134953817115c90c461289044860744b40ea867d2b3e513419e903908dd09461d8811727e508a60008a1a80f7197403d40b388963b0a03dc579000208ac37b91cd066634745114031800254042258dfd2011000617b831f10820a8c18881151b62000403d831d006206a41c78303105a1f8484482a11cdd02561508dfc806302cc03d88411b6200c418882a3045240c482681712892094404a8e8084530a846d8804d075a02cc42080310622045411482a305ee4fcc14c8d5e863b02cc03d800110820c44151831d05ee0a846fe829920263e42059c2a105ee210418880b300f51ece1648b06875f1cbc809425180020c441518367053e3e420c5c0b1213902564208001035201ec6d880310622045411482a305ee326476081451f220cc43ef9393210e40f47b483af012a012c3d940b38ade36c401880010e5e4b040b88df508ae0a6472c407b863e02cc03d80010622210417b829905423e5c4c78e90816721046d8817100f600040188311063e0bdc15081151d0606a409e87db102a4de47c9407b85460c7c82d4001863e402c6d8800100f63ff41f4900280f700041f282f710820afc1888db105463a3c0189607200616540b88adb17d5000617b8841062236c41518e8f00623f14803857900021654801817115b6412a000c07b07f2000417b8841062236c484c82a31d1e4144018811504523ff41d6804d200638d49f981710e5a024ca24900503163df42c78fa280f742647ad905080030bdc42083111b6242641518e8f0062045411490a31f8a401c56d9213104e292c0009089200500062bc80310fba1f7c3df80010166197446791a90b2a3ff47a783ad0f650006198800100f60944024971f1e993f1617b8841062236c47e290029f473e8c80050a3908236c40b89002a0b309bc52750518546402256dc1150db22b6c0a14db988564432054c2c90baa02a26d8c2a3057e38ac15f8e0f06220afc42082f71b7215bc39782a11bea36c2809c367202537d601a81a91c6936e618f82bf10820c4417b82a11b72263c6fa504b87de174a821c65d1ee140ee29e806f089d163e264942686230c44151858f1f7140660e380a309924e3c345855921bd163e18882a10b1d361e6c380a8a0274fec1814df5853237d204dc36701363ec27e2c11527113e4e14c8f929f6f) (q (ReplayFast.packedGroup 6 0xebc6ae80c5017a030c00a81c1038e3b140988d7d00565d8c3fc807f10ce352c6bb885b0fed089e184872f0a36145c14f8d410072433c9b787fd100a200c6c188590fc2230c2c78145122a35f40049422815734ac006c8611b3e0c042b7800d0a2e146428a8d7d0156360c1d886672eaa221443f87b5103e216c113853d085635dc3fb8d4b0806509c5218cfb1aaa4c342ee95090a8a0aa49bf440390c235f4113800d1b3e0c04055853d085610bc20c8d8d0a76134420185050832363428c85150a0e125c6818bb90bfa02d4bb844979aee360cbaa887f10b64c34ba287f71a9608ac28c8a3b04025c7c3e38d93007e4db46914227860210646c684ff0602367c0558d832eaa221440f88611afa509c6aa937706ca1a2c20c8d8d0a6214bc28d85170a3214342858d5f044e33f46748bb70bfa10f421f88e6844f509c6aa9605217a28cc6ae84571ae102ae18080ab08323632055c53b10c235f40068d9f0a2e145426480ab0a7a335c2158d891aee089c1f48d931a4615e43ed8d66815721846be858f1aaa024c18085dd09925814345853b1b3e15bc006852f0a62362428e84731a6600d4055842b087a35dc1138d93092e44ec6ae858d1a95125e4b2800113561752055c0ab18da125c100453b90c235f4180800d1b3e350420c8d8d0a76360c2c784c91aaa22443fe881526ee0d944648d5d270a44ac968842b0a7a14bc6b948c99b3e350418088611afa14ec6c184191b1a224440188c3099200dc28d85170a2a1cf44f585fd1192342c678852f21d610fc5e088e7816a2b62464cd9f0cba364c36f8d88912323b42398d328a7700dcbaa853b060e35c2430c41706011fde28d85192ac919a620b8d7c86031cc46cc42278a3214541f388e6805f47bc693400d8e6236646cf856f07ca146c28c800d07ea0fbc6c48d231aee01341e0886310be201c3da8891005e146428a97550976360c0b88d671a66112c6a0823f2a2209ac17b83011a9629446ae400d9b26367c1f285190a2a003469183f11aee239c6c4400d9b3e089c0068d4f1a81089e1f29436801b00bc6cf856f07ca146c3348d77075a4e442c2804d10c6359c40f8299000235c46aa9379044e177404993771aba256400683650cc2043c17946699b3e0f94334851b1b121b7c3fb8701082e35f42158c188fef1b7c33485190a2a1fdc6a58a4f2eba23223fbd1270b4201848438d5d221e0cc415487f7053235523fbc5dd21a235c2334c02f0ade09bc6a58d67053200046b88d55044e177404986691aee449caa690871aba0aa419890d08cd314641d693910b0a3cdc43087f7021e198433494151ab92eee1f78d92971333bc5c3c4631735239e36f8bbb272121966aa97631af91cc615182a51a5635c46cf8f91054a1cc400b8d41006e0a74473865708a2020c19788650a5e14c418385e929a6072c69985170a3206a45c386a31711239ebb287fd10fa5d542398d828e630a946cf8d8d0e6235c40d78d2a8e6335c428b85150e6213f445288071a825d9469548659aaa35f46b8886511cd3e461648f8d8106359a7bac7a513553d9629e82230a5e2c5a432c8652ec53d861fa90c684db161428d851904da013c11d94c5078d3d6e21d80169e9f43cc8264f4d9382355a78ccf1920ad3cd683982bb20593cce4b695c929a93cbe10992ac9dd340ac70fce1f07d20f9c7144e1f9c3e40ba6b1c07f07b934fe1fe86c51ac50e2e03f943e85630e2c96f407b8562448403d4601802a1802415c82b225126be7ba8d3f060226ba5decbbd15e53b7609c8eae9d9f5c4c61848018cae113414e9656800b001440040a9800a02a204ac00501293b1600290189d8700147df4ec1800a55e249dc005127535460028d50868b00141a24601800a180274fc00524e9288e0028a229d3300148134e91800a4a22747c0051e653a26002901a9d0700148b24e81800a418a47cc00511f139be00290709cb700148534e59800a3cba72ac0052a15394e0028f348b4700142d140bf800a02fa71ac0051d31384e0028e1285b3001416c40a7800a029a6fec005232128fe0028a3e9beb00147294c9d800a32723bfc0050efd071600281c49b630014b794d97800a56a26cac0051f1936060028d94814b00140524d79800a58ba6b9c00528dd355e0028d569adb0014a6c4d5f800a45a2094c00502513536002949499ef001496d4cbf800a353264cc0051cb531b600294f298d70014a204beb800a52a25c0c00524f12d9e0028ee8966300147d34b2f800a423258bc0051d1109a6002826895b7001472a4a53800a35ca524c0051af128ee0028a52947300146b6451d800a1472163c005058d01fe002807e8b7700142dd4599800a16624b7c00512dd1876002861c946f001451d4a35800a28da519c005146928ae0028a32945300145154a1d800a28a2503c005140d277e00289de93af00144eb49d3800a274a095c005025523ee00288fa91d30014474477d800a1df23bbc0050eed1a4600286908a4700142914521800a1482100c0050401275600b82a6931f0ad4af6496192c23d8244dd2e708c65a1a440c057218908be002822f1fe5211e00295c1145121160028a49052d210e109861701a247e44b6484182ce4f4217ec2fb05fa3b123c2cf31182213d460543bd8592005a1b9c9cb2c7904ee09283132052365c421813b1a1a) (ReplayFast.packedGroup 6 0x360c6c480879a4611d40558d3280a300f41528da2801b0a9401e40079b1200f4003887f10b61fdc0068d331a9602ac0288d23272200ec081805521b6364a006c87f10b61fdc6a58051272200346c94051807a0f941f48f9f1a45001e28d85170a325d2408e845d08b6001c29f83c710ba21a40438d33007a01041f480091aba0ec40288d22810f34cc0048d5d2106021ca4640518636014408242838d461dac14142db89362b7424e41e38af61d14329860e810f002428d85170a32145423b8475265a42f467d8ce9086e333201ec03d1a56021c6c681e31b260f046c6865d00120f9400a83b30aee17a416d93830de6209439f89de8733165c327968e83c7021c01e8d2b03c636646c483ed1a4636341f283e71aee0f042f4842b1aea0e6429e84090b3a1a8c141c7691135078e0438d8d083234aa043c0871b323e3404386571b31021e01e83e51a56078c16486690506348c04383bd085a57ca1dec2c907ca021ca5280571aee00241de8d9307ce36221dec5770cb21ddc180c9df0ba50a0e141865d1b25015e21580571ec9078e01e8d2b03c60c0469183e51fa90c0618082831b250c061f284171afa3d54111853d1b1214c429783e913be0b1c6bb428387da36220f1c03d1a56362420b8d7d085635dc1f383e90a76364a01ec1e3077a10ec00b8d991a5600f40f1830107fe10041de84390506145c28a85070a22343c2fe8d0a85070c040f183bd002a34ac01e83ff00123634a7a914f050619b420a8d7d2ece0eca1dec4011a5600f40f1830107fe10bc28a851b0a2e33bc22783bd1b3210642838d8c885f00f428a84010a3634cc0858b431a4605c46c444019a5600f40f1830107fe146c28b84370882498c94d8d99080633c42fe8cf287ff34cc20084370886110428d851707fe2ebc5d980171b3210642fe8d8d0a022ed2200c51b0a2e14542008cef176202d46c4846315a2360c08597511a45100600a84390012145c28a83ff177e2f147ad8d99083219a42fe8d8d085a10042678bc90e8e14845b38d710afe50446a0830517150c060f18d2b0a321454180842f17722e6c21d80b515a510be28d8519088610dc5d680b5159d0c060f1851b0a2e1464180842f086e140c674442f8a2e146428a8cfb1736142421d84391a06005cbb78cfe860300f41808d8c83c700f4695851b0a2e146428a81e3199a333c660843f158602d45d084038a06064c10d81cc83c700f46998d2b0012146c28b85190a2a078c2178d8d03562e7c5d28ba312f610fc21e8415083235f46cc84010af64e0c3a28719080510be0f18d2b085e146c28b84ff1746330c21f80b5158910be0f1803d1a6634ac28a8ba507ff06a46b841e38a2e14540f1850d0a0e335a0f1cd2b0a3614546c681e3085e0ffc662442f9b1a00f4695851b0a2e086c0e6819319860ffe21583c1882a35f20f1cd8d007a34ac004851b0a2e078c931821b039a07cc0c98cc3087a31741d941e39aee00f4a7a8d2b0012146c28b81e30ebe145466b8cc514265dfc0c98ec116722b1cb8283c10af615dc2bf8d991b263504bac875a87830a0c49e430189ce074a0b7c30521a500f600484771a5636340b783b30cae00242bd803d1b1a10546be842b270657146fa416f9a5600f40b7800907e2348c2688bba82df1ff442c83ff1afa0c046c6816f076710646cc416f885600242bd90e5077a4e0ca298475237d00f66bb8009076615dc0068863100e10bc6cc84970c9e35f42f4938308aa1cfc3a2801513be05bcbb38e39085a294a006c51b0a3200341e08d23009200f47b0442f885e14ee5028d22885f002432e83231a8215c4a88826b1ace352c2cb9106876700246c9939110c6201c2178d990766348c268cd4f06463502217cd932722217c4518497085e35f224bc009082a11dc6c6442f8cae17a4004857b0a2e14549c184550e5236346b881af09f9100e228844d24c610b45b38ba08767364c2b483b31a8200dc13694611a950ffebb184171aaa0a746cc43b3864600221d7c47500110c0623b8008823b19ac08e93c285b717a430096ea853f088c2978520844f179c3bb40ab8a3214540b883e92f52003628d85192e8500260068d2b1b3e1cc46cc80091b1a104c6be872d0156145c28a822709fa068447082da844f367c3988d99001a34ac14f88a5100e0a8411342db8012120214fc0ab002a002400687311b3e145c28a8d2b1b323634691872d082635f40518fc9129635dc0d0829f09fa34cc45088a50f5a201c3fb88ed1a9646346a0429f8a2e14540d081bd038613f447d88a110b221f41d8975501f6360a055c00d0155089ebad8d408157042469540098a2e146428a80ab1b120c041d78d330012040c6918171044e2d442318b48844f146c28b843f09fe2d02004cd9f075e34cc18082270e62366405580091a82010c14f80c71aaa35c404780a307620b6c4368d5d103e3ec41b292b11acd002611380ab272e367c6c483af1a661cc46cc851b0a2e146428a830b11da1ff440288590fc2224c1d8963d1a4605c484484bb00120fb41f48d931aee38546be85db07fd0ec605180a110c90ebe23983019b3e1cc46cc80ab1b06199cbaa887d11c635c448a82a11a81089e6cf87311b3215bc0558517039234cc6b8872f0612089c6c183b32175089e6cf80ab1ae2072469987311b320c240d082271aaa)))) (q (q (ReplayFast.packedGroup 6 0x1a94150864d058a028401787a3002a0f4c21e906b00b20f748628ee90a2e1e140628b7906b23724b4082e710410f7683586ef002a039c21a86a90911016683586ef002a443c13186a900b10f4e16282c90a7a0f741e9910e87bb197401782c901163ba429e86a50542028499283dc87bf2f841c98c1087bb271c9338eaf1b92554a1ecc2c907b2110493743d985361974a2586c522ba02843658e710c9a1e8c1cd86c7054a0b1438086a50d920a8401782c9002a0f547f283f700760f64a9f894e87b3098c74f8d6107b258dc5bd954f1dde0e1427a87ce87b33f348c4904087ab0b2493743d38ff24c8c9cb416d886a38fc91d40a18cba1ab438080a10cba1e8c356970b06ae0a6c196816d289a28320b6d5830f46526451940a18cba1e8c356970b054a0b1415f800106ae0bdc01782c9002a18d4058804102a60c4c0a6939711c2493c130816d0142500c6fe821f1b8e1bec9fb84410a621b14271945d07a623c46e48deb2916190432484930bba21dc34984d687a7550c9598a411f1d055e23c8a1d1bc1016602c825f091210d202dc7951e5d00f601782c901620fc41f78439088200f40ab805b27d60a84768836306c20f4c359903a87a70f64630919507aa0f4a1ecc8f11b9252241eac98d21ea22da1e9d2b3242246da02dc2a1018a02f41f882c902ae005c01e844108720fbc017801501620f541b08363228e0a6c76882c511e20f4c196811b20aa2854253805b2ad21acc06792731b02458479787cd29160fe43cd887121c50f4e017815707a60d8a1eac157018a02f4220802f002a0f541b091470c721b547bf43d582ae0f641e983d487b3055c017836287ab110416481bb018a02f40ab803d005e005419686811da23b3c1b096810d7231ea1e9c31500dd055e1f88096807b0fc404b81ff0592271c190806e805f0b2401e8041005e10e41e9939727d617ec2b197070642055a1e9c03d03ff070c0de807f002a02f4749402f8cba1e8c164803d005e005437d944b064211dc4e381c3037a4c8c03f853d0866148c5bc402f802a1b1c280802f272d00f61e9865d0f460b2428a83d50ee61b243778501165a07fc01e848087ab0a6c152864d0cba225c16483d30a2a22043d180150a121bec35686a907be3c0487483d9272e4fac1ea83dd06b242f423883b70ee2499cb1880750e150f5621e83d5116d0f6600a924d2b160f641ac82e716f10f7e32e87a30df61aa4356864d0a42142415082a5112e0b241e98ed10a2a220400a83e122a20f7c92680bd018a10cc1ac96810fe23604b1343df85924e5c8ee83df1b92581c21e92c287c3005438e83e123ba3724b0392c309fe14621f0d24d017a03144cb83d907aa0f821e9ced107a6146c3d1864d088210e41f882c9002a025c81d86ef0d5a1aa478082c5017a03141ac87832d020f8c00d8a2a87a7146c3d1843907e200542a385510b82229c1e783d30bca36e4356853708f62f349bd905506b114de36381c70592005416280bd018a4d6c1ac451b888210e41f883e50c9a197415287a30db20b2431a939727d60a6c1508ed10bf61c4444b85090a42158c35686a90a360f3c45b84bf289a430c8ee8dc91d5e40241db8111099614dc46288cb10fa201ca078ee48a370054a48871d23ba144c52290048a33124c1db45178542166a28ad44b1f5a025a284cc991b7114063b986c91d0113f66d98e8707d236da272c6070e99134674d8ddc892f067c10044898a421c746b6413382660cb2122d0bd04891176019968288b70314023445989ca517222ad033072227a2217c31528ed104e3d0927e8803042c1fb810d01fe10ec03f845904010ffe2bb89df0ba10f9e00d8a32878f0d8c1b443c1956609f462043bd85520cdc45e4007800e4f521d9c00727b10ec60039348875f001c3fa426d800e1f620f2c00703c9089e00387b8823b001c3b34105aa463ae418283b68207366ca2840fb9ca60d82043cf4f2091010e410958b24cd00f66c09396801b15dc8a08564800f001c6c4400981463f22003c0071aee00f40048d23020617b2004c009001a364c02186f71acd010e004865d00bd003604381710086146c1f6800d1afa10ac599404387ca021c1f88d232ea2360c0b88bbb026a00f428c851501f60ec40068d7d0856449425d8b87112a110c4038d4f1a82010cbca80c681f7021c0b885190a2a5d2c435400d81f600346cc40fb8012021cba88d83082611c46c640879a6600f404380bd007a0284051800908ea3a9c17b831b1b0635f46aa8d5d091235c2043c087001203ec1908d6681f703f401e4087810e00f400a8a3e810f001c6bb405f8aee16549f8402f80be006c02081bd038635e2003cd890012001c6c180871b1200bc6c983e727222174434803d0762001c6c18103002a58f40828d330e2603ea082c02f1b2604146a580091ace52fc6a0856d007209b2082d4bd00790146300873f0eed00be00480510ce2047401786510157005448c80ab0aa2164c9d681e30e7e1482055c9190aee5c541138564805f0474082802f020a36940558050823b014408283f5023a369469380ab875e02ac69b411d80a2146c28b8515002e3d6c2218b8880a304140038050820b001c6c18105007a0fd47cf810b001211c401e85170a2a352c6c687f710be21744518869076258f40d084fd0e6635c2082c0070012) (q (ReplayFast.packedGroup 6 0xe044c780a4845711ec29782db086e005404883cf0a8a0a0c636849f191a08ac0f882450eea19bc39185650d6a32142b1829b06f50916290837f070219ccb0685ef2a8108ae8ee86a1048a0c92048c4430a8a0a0c21b8091054208ac8aa87c52b2210241b08562845702449a982a10a8a08ac16d83cf050610dc94d96ef0f4a4c9434c86c9129e11c423b8c6d093e1f0476f8dad03e202b43614563a536559a1aec8b32456102cb5c87bd0401024600082db079e08ac2bf86a10aca024422082832536421c150835d0d16559a1aec299125a0b2a16dc441088616440b48599151e5e4c16d846d0ac50b6e2cc801506ba1ad4747859103e24b44ac9909305b64ad417a42db8b321104141843705b6102c5479793088640544e583f685b7166400a835d0d6a3a3c24d877b0ee60b6c23b850d0b224a6c24185f70b120fd424d877325361dec2fb801505221f1c14d80468b130bdc1fb871121b247fc72195551dbe1ff4b65887d298239749b38e7886bb166416d97930b2207c422192d10a8a0a0c21b85890f8a102494d835d1392559a2ccc4712dde4b44141843725360d842b34591893a12842388a5c8b1b1db43b480150d5a1a8435a8283086e4a6c000831506c2046c96889c3253e123483682a68b1311c4ac9979323aa0fda2b1d01507ed15162a285628adf0d742b3cfab224a37ca2a2c54525361ada2a2c91103d2466c00a9263253628442a2891103d2466c00a850b0f42498c21b929b1ab6468c2508cad21da16022b1c91103d2466c00a929b2aea1516357881d08250a0e27f82828a7f45444ef42d38f3a0b4a252cb4f094a2d6229dc7950f1e346a232c82b177a44a218dd72f2e690a3608089c883c70b1455240599a5a016461640bf85da5a6417840b9865e0cb4094833d05e9020e04184f1190d020e8b68cda80fb3d641b14031806202e4041807d275a009c152928b051a02fc36595bd06361c042ba938320fd02fe146807d054600c405c8083275a202c8c2815503c602fa146c0310172009ca7441e3802e0a74085949f0d5a0b0c1f7908f2796098c34740bf8d5a4f4205cc2a30062020c00b807d275a461414e810b004e4a6c05c80bf0e025e0c0f18a4511ba5da4a26847523ba44b4b1b41e3a38a1dc480240bf804e01f48c293ad010600c405c880b053a4a6c1f787931232179c3bb80bf00d611e205fc6ab20de477446e8fd68173005c08583e50432030c16190771dda420413f8263017e15f405c40bf81da30fa018c083002e01f48c2810b004e4a6c2fc8031295602fc15182a5251604340f1978d1dda064c83789b7238a11a20f1d65b051a395c77e82d703c50a3655b88dd1db502fe03e8d20806301f469082a3010601f400b829d0216009c94d8031238a38147ec80bf291251345224031802e03fc94582a50106042c94d807d0f524eb48c2829d1eb6009c63080310af65e0c2f38a372c92465480292b321524e646c2831b04c61b5c0f880471cce0a32018c5f9065e054c63080ed232a00c49e582d7256618e4232403184c63fbc7038ff71cca3fd40188f44817f030cb24407d810601f400a8605002e009c05f848080fb005494d8be50c0a3d6c01385f90a760a949458475084e4cac7f2853f12f201f229fd65b03c514ee302801708f202fe05f863683c7129c1568b4a817f042c0f1873f037d01f6204907e804f020c00b843b004e1f7c23882a302160fdc07683e500fa30fa013c0172536009c21d80832cb60a7427385f9251614ec289944d017e3f3229dc1fb002d0f164ab860d1f2a0b6451641bf93be16641fb40bfacb21f244c3951d0b4a1c04ad84027804e005c04183691016461416180c304320a7494d85f9054603fc05f96dd0e024a9c1f78ae71e5206fc9c6930501024cf20dfc4e7038a06fc6ab906f227906fe4208de4817f005c15180270106030c21d858908ee042c07683e5271a11c41e283f7231e30fa013c01701060da408580c3043203b41f280bf29561f7c23b8027233e0a8c22d83f71f6a30fa05fd29b0106005c1b482c3275a139c1519187017e3e1c418832f156e37e49058724817f086408580ed07ca06fc05f8c3e8a6f1ecc5858ae3192a2c1228dc0012369146659185fd164d145e58585fd160d145624f849b02d243b2269c4cb09a6126c03f90ec8a030a2c165405787e2015a055c0ab0d3a4612271c68108f910b63768c9900190f8686483e30b3a35aa1eec7410e8e148205cc2191906005405c926903a50f662d2810b0bc10f4e25b89c482f31e5425b817885cf194400b80aa84bf50645b5417d962605f4228424b9cea426a11bc24b087e08da125c1090b220b2411b968f01de10b4218909b0ef61db4164877507fe1bfc2c8968f27ca159c1618f71021603b48ff8f83197a39d478690cd117e53b4728423785920b0c7d7409996a60262050d5170911016627a8c26805f1e8c050865d07b242c41ec865d005e016415f83f680b30f643268adb0cba1a94150829b054a028401786d9059218d438880590b0623047cf8ee9049614f42f8924d24ce401c11b85b3118a20541db8531283e0d948ab8ffe8497197401783d90c9a01644608f9f1dd202843528adb0d020a8414d82c5059210f4125825f06b1092e2a88707002a0984968833b0496010c8a88a2f1ad2271c77a95db1d6501661ec86ef0cba) (ReplayFast.packedGroup 6 0x2a7c3cd860118020e1c4c446018f36182c1648a9f03ba2dd4243871b0d66495455b8505072230ac0c38e7c8bf713d4b0745f597ca0da406191ab20ee420441f89208be35b5c1b141dd8a4a3b3c4e7920b187213a4615921b0c7106ce3c6948082ef22b445587e7223205dc0ee81b28bdf30d461c8b750bdb0e5410485e589f617f4a3292488bb716ac07685db0116176403992631f6e17942568c230a1a0a0c61584ef1c4d179603987f303c20cca2edc5ab186229942eccb07161216ac57e45d3ad462cf22e0cb07153a01cc60645b380ee29ea18dc31b2e662f822cec19309ce5e322cdc8fb28bd16660c882dd1225164693581d714bd01a603480cd191516360a98f868b130b24220808a8adf0ef4b4d456782a60cb203fc42b0a7a3d5411185310a5e01fc58b4373af361ff2080c10106e5159615389d52361029e0538563a84e0a9a25dc699045d12e6b0d89568933561c9b0449581665772202cafd17c2304439b8c0e879f47741e2c287054d0ede147837c87071e8ca1e4379a812427c6e541f79d5207dc01c8e4686bb1b2c16e899f2bca0b0c059915c86974bb41438fc08653248c3ce86a70ee6164c4a4430199a63f9217fc4091e2e102a16dd1e91fd90b663c795332d8d0aae57b925b15fd0a7e1f6909a848b0aac0f2423ba15617d46cb422daa56344a115c647235107ee6ee8de683a31a54700417d85c20cb20a1c17d03f6142c7f2817d06d2050c0e880150c7a1834302874b19a602bc3bf8d53072237e48b78cde82fb074400a863d04561d0c3a5817c84571d0c3a5919c83a319443a4874313be00543a583c482871d243a183e5028607442ba830083a3050c1f28fe528ea183430280150e921d0c285853d08622d9c6694143802a18f43a4874313be15d400a874b20ba0b62090c76b0ee61dec9538a2a82071a9408140ad81a2057c1d7409ba6f2045495c403d807a0fda02ec657006100ae2b88fea801b42bc006859700ba099c1a5809b265200ac1a38329246e0b0c162944303d207c411684510b9202b440883830fe2467c05240ad813600ac857800d0b2e017413383470652050ca2181f1045a17244088383014a281422d409b805600342cb805d04ce058c0b59237058a28b475a90af00ba026c2cb826702d60d1c015800d06524a62006c05d2e3e0174313857700ba00343798a20801b02b41a585210b2e08b400685f31932058c015805d16f23f7409081d0815b0d2c2908597045a00342f98c9904763f74150834b0a42165c116800d03e20d1c0568577103a08aa11dc577045a165c1a58521103a003409081f1068e02b4115c02b215e0c9405241d1940a011a090c241028500ae2cb805d246e510c09081f903d208b416182c503ea00ac0e89015054e01045bc86ad0d21074602e94430056165c91b82c3058a07d411681e903f242bc0908267068e0a9c0208b79064e1a42071c437053d00ae857859700ba099c1a58323246e0b1489d857923524ca41168121008a00aca2182a11fba0b0c0fa834705761bfc7d5844f07de038c202894708e6205a04dd0af01360bdc779814380ba48dc15d82b30b2e099c1a3834b215e07a40f8822d0af20a848e4838314421df40e580a5a3ba3f3204dc59700ba099c1a39237215e07e40f4822d0576026c2bb82c3058a28842e886f3085a097405284772dde113a052cea905fe0c147cc409ba15e165c02e8267068e08cc8374091850610dc94d852509060f9416d83d1079e024405286d92dde1e9435686a90d3200542388477045615941f890ed217a1f042ec8fa51caa421c0a181d11d2e3af4101809a83a31c4425c81d1040608ec04d83052d2508ee25c8895100e223c43e940f1e264d9c7734143a0063abc1018da71cd6050a052c0a50476091423a8eae848b08ec052824508ee3aba122d0bd08f63d7494d8df3014a0b6c2a28283086e5b7c91596b908121a2c49d87c5040214bc24a847b06423f3211dc2db050610dc09a823b2dbe48acb5c868b12760804297849508f508ee16d83f1048a3f9411d81711c0508ee292848307ca12ec44a8807048a0b6c04883f104064a6c1e8843721da1c44779830d04750916052929b076e11c4acc422b844648acb5c868b1275080e01c953481371c440a1822b048a08fc3fe8815040605c481b8fb3209a026c7c542039c4638ac6f882031bed091662a8c7e84571c447508e951d7626ec74e414382863af425d81d1911e21f46484143828612ec1bc88f11ab231fa0a1c8950fc65b2c0a140a583a20d8405241d1a17a11c429a80a50b1a0d8a052c0a5217a11c414184372536159a052c2db002a02441e880a50a1a43ac3b581d103e2063c0c8849f1d264e14192822a83a3320c5bc81d0814b110c00a809105b60f3c1e885452536029423b8475210614d43b587690eda127c0f8837f23ba1ad435081551cd21594a9f9074814b0b6c00a8091079e0a0c21b929b014a19c423884950a6a1da43b6822b0d6a0c94acf938506ba126495a422b850610dc94d856e814b0b6c1f883d1086e005404883cf0a8a0a0c94d847b0a5e08ac3b9877b0d9a02940f9922b048a2d14023849905360e6a24cc6b5064a1594b5b85f6848b36c412240a585b608ac24c877b0ee611ec2978437088602442a2828304021a2c05293eb0ac502960528a33048b0c948ee40a58402))) (q (ReplayFast.packedGroup 6 0x30da00bc00709f62a8405a8873154212fc32a84e71616005c09c808d030a300c912944d026e42aa09ccaa101a2306c09bcb0b01e7057c5508437087a304461b84ad066502360af820703ca089c13688530f9a1fac44486010362073c09a86ad08b211f40798bf508a605c40b04017840e4acc0d294ff2efa26345ee82cd25d62fd2003c4e704be120c09b91a10e32023454d8f51160a005cb4581a507222274a7f977d17ce073c5eb82cd05ba033c0038bee802f2c140468a9b016a3d4449f8c2f2686488c0ef88530fde1f540d8901f027201cc5f38c0b0d66005c3aa408d960a081438c838d113a0a742fc82c9185e1e6458281cf011a06741dd968b074a213c42888ef11b63d6c6058de70b564c4a046c08d22e60ebcb4595ea871b2c1410282d3039e0e3421d83bb011a48241d790ab111a45cc42a968b0c010eee60a82c9185e1e64582819d2d160e944278853111221e41d7943307f24a4c1618bd6875f114c2319315183d0e360e782c9185e2c146058de7240d04de93e813683ff0b248dc87b283b316ac614413789ce097c24184f1075e07fc305813705062c0457e8425039e176425586bd2c560eec57c413789ce120c27883af0c160a0c12f81ff0e521a4c6068a93133626746038799016a057c21281cf0c4659ec35e827b247e59f483c8f2f027a214c2d4806d00ce032c09b81d90f560e32349c483075e139c278860b084a073c25b87a11fca0d8c3018f20884b1c6444e43bb8d6622620ffc2090c160a0c0ff8afd14d22c0405a8a5b03ce10f49048aff07f203441dd91f1084907fe3058719002a1e8452d81e72b7e1a4c35281ff12dd1a4e0e786931fca12dc311469386c6180c86b460b953202d454c8c090c1610f46148b0300e641e2305ca9918122c0c039801518261134068802901e630743e988510c1618040e786a51eea3284bb0460b870e2fec30592a0875f13c432c8b03040a11042a284431852307421b8a9902be304c05a80d126ea06941d74659a5360602241c25f16e2120c93e81cf0cb22da4540920d15c519665718441088610dc5b98a811e762daa241c25f16e225cc2418b6911fa1962241c25f16e2139cb7781e90abe2a043528ae312e60f94039808b09062db4baf86c9010256ec81c896f103a24bca068b73255641e2241c4830aae1a946d4425f89ce149427b92270e322b8c12f91790db6084492a8b732ade22d442a967a84bf182c2fc8ae304221c645b9869504be12ccab7889d115e236c349425f8e322da412f8b6d08c61384a19843b1bc5097e5b48b730bf20844254843b04bd1a5634a801716d11a5629284668d27279431f8b728d1f2db41418b6e8cab30b41418c248c47302cad0828318111396a87955d2459123e474871b0e0a188c7a144598d961ab41ab93288143073c25a80a083ff1b1c27241d991161f5424781e103b203da0fed14519cd052627d950f072a47b2050c3611fc9026668e8a26804704241278023038606f414681ff07ee0724991802f08a1008e0118149017a072437c86f1005e4c8c00a8451002e17242e180a1010d008e02080bd002a052437881c9264600bc22883ef0dd6005c37b87590b86172437c85a50542070c0de828d016204d40a98c8308f23a4c51d844f0142008c71f908b03fa11645e681590fe2147438f86110132250c5e88e27155e541c03891f3164102664db80590caa026403887d0829302f40e181bd002a01041b191470292080407093588cff113cb5884508cdb0a64197466b941a0cb2334c603054d199e7fd8fe48cb3142c94d91788ca71c8c6a14031859200c2327c79121fd00160f88004812b1b1c04a418d83e20632325c0150db9136e64c84da88c31b3423043b78e460eda29dc7990a750b4e35282d2804f193c0134637888608da303c5792351180610796148bdf192c686401d800200720edc01503b5176e65b85208abb083c79644f985ba19fa222d00d1b61063e2bb8a22831b063c0c643359d065462122d5e91479088600a8a0a84170bdc77e41dd9ea63c520e7c2210416073c0ee8c311612083c61a8c39086e269460c420b839e0774618844303ba30c49318b750416073c00b83910d6e2ada105c1dd1862498c0e78221186a0cd454f8cb326ea10dc60c41cf839e11140ee8c31039e498c5ba87a107220e1c55b8c010e3651cc10581cf844207746188c390bde09144418393156e14340ee8c310322086c8b881cf2f1a02f469444c7a8ca5a92222c221186a0774618926316ea488c42987d516120cd454f90b5203d0cd60ee927d186109166078221186a1e640ee8c31187217bc584820f074e214446d85fd2d4a18fc30b85db183210fc54f422183ba30c41108b7524c630e41628bdb05922a7c0678b09088242d43f9422183ba30c4220822118320b2454f81a11966077461887a7181e0b145ed92730f9a21c4263929518461a8c615422183ba10f4618420b83ba142c61841dd83ba149410584f9187211145ba420b83ba1494303820b29fe1574905420b8c020b2c0ee8b75041645bc55b420b961218040ee8b7504161494303881b10a622c41108c0f1096447c1618bdb0c6e0b0c5ed884f106e214c584827922e646bcb57817f059a2fcc19a815d048918de946843b1831189eaf396af0da61b3c4984607980207745ba838712a518060ee8b750592) (q (ReplayFast.packedGroup 6 0x2d490a846702ed05fe0468c2f096a413c06d8a9d011a30bc25a811f115a20dc2b993bf047a2c944018c21118619fc4f5957117e1056606d8a9d185e12d408f88ad0fce08548e8923517e219fc61040dd81b61142056c08d185e073c25a8fe4811b001c29280db153a05fc0ac85c1015a2dcc931932521d630dc29d8769086e023460b91f517b259545ff92612aba14b2056c17f01b605642e08a9d160e083406e80b50cb2151421b8c291842305c0c380ac82ff1434285817e82b3036c54e8159011607345b99263264a14ec21b8985182d073606d808b2536272c54e81a101ba02d4b1e85451d16155caa8417f81ba2dca0acc0db153a05645b980dd016a36d415296d72542115470b415981b60b2c00a93251c0e4e2c1b090eb03a6368440c82590eda069a06ecc3702b20374614415981b62a7405a8833186d037606d8a9d01ba2ffca7f82ca81bb02d44da40db81b62dcc3d980dd0852110c0e78c0d08fa07fc93e8283186e30a44bb90bc81b7001c06d850d185e12c459a40db800e056406d8bf1043255ac5ff80c32c924b5c5f4835905da0b3c7ce4159a4c6037661784b12e25036e61b878f0f66083c2418bff0712005425983a7109620ec42787e70e1e0864061964917d20b0c06d80dd026a3e1461490f1000e5b8206ec7b317fe0374100817f06da0b340ac89a718421e0cb6a41598852270caa840dd8f6605640b594e10852554206dc21903e6036c06e8e93039912ce61b838909ce1434617919309631ecc25a84b08907120c258c429039d120e36c8483186e14442fa44838b1a1ecc36c8be90d0e0e4c97b884f109a23bc46980070a521d84b638c2f096e110c311447d86c2073c60684b71fc9119e98c813500022dccb46839506c230dc359957c885310a42218c2f08b3001c905442988b210fc60b8429113e1e94992920125062dcc61b84c31851116660687b3185e12ccb898c2e88531ecc1078855075247643c78c2f0abe30da212c20f2baa4fe2157d11f227e0aba20ac6c50ac2152c2a986fd0efa32fc72585552d2110166088bf70a3e2da2201c00f0032096449243b394c63382163c667055b1c040e742ab859200c473b82c307720aac5838bd9041e0ab421f821d22d6305c5f880d924b621ec42a83b302fe358c1638fa5275a073c5f289d12d1a1802156c2c905562c1c61784b31fc90aae2fc82c307720aac10782ad087e2f548c542ad8556299410782ad17ad0aae57b86192ce2237c4588879055610fc5828007042e44ca1ddd3d105dd0ebe17b8c64871b15d48454333859212c2168c59705960acc2b2426d8ada1cea12fc0010fd2003c76b422789f626420f2c3fb1d4507663598b1283631d3c0a18750834b1f946ec40f38b5a25041d487652ef1001e00380f309ce2f94b6b96db078d04e638c8be506d25b5c717807c81e7001c27381d902a653a409c84f5034a06c40798a9b1816073c9068b048363001c0ec84e701e604e427a81a500b206c43c78a9b08723054068964901623cba0ecc1a5027213d455f84e7000e03cc02c81b10f1e2a6cb7488530faa21e41628bd724e6215c20a9293160a30540398439181506c63c78a9b042626b44d485cb185e06c45f38abf2dd25a9442887630c26185446d8909254618fc342868908ce4afa0d8cc2f0b962a6c0d88213231506c6617861917ae06c4a7f93ee836330bc30c8bd71536172c0a981b1039e1ab40ec94ff17f9076654d8c2f0f1e5ba4425883b02a6592419680b1059a4d0c0ef931e8363084c582967b2316213c3b18889075e4cb49f784e32545069609c84ef09ea03cc00381a5011906161b18fe4811b4c940e78789011a0d8c0c281d9041e06c409a81e515322a441418687279d079610785fd264a073c906884323161d8c4848405086e2f8a0ecc5fd14d22be410989090ec6462a0d8d325030a17f40e781d91532483442181b083b33aa499281cf0436064c201828d1fca12dc7bc929b0c4506160e78a9d18522fa41418c212aa24bd2046c153011a5e54614408d82a60234bca8a98811b054c0c28843264a073c906808d0363302421b8c12834b25440034185af2a2c0a09cc0f3000e2a8409c8185188630da0c2d325039e2c2c90688431822058621b8c1a8273001c02c84e701e62a846198139186e06140b08b0b1866470425984b5257630440e783590bad06165858c3302a606148e084b508c6073c356847c830b2a840b0c2150f364a1209ccb0b18662a8463082d11866470425984630d923044ada8843183503ce07980590b3a001a079c2c9000e110c99281cf01e630dc5858c111f6e04da079c007264a073c2738443059213bc09c80f303b2302209cd325039e110c16480f3181230a45818137896e59f2079c1932f1902360a99794802f04d4bca4007800e21cc00b82c90886023427784fb16de1a3c5b98ae316d24a0c25689e52cfa073a046c00710e6005c22182c916ee30dc58584f10f32081461686552506073c35e84af1f6e552c0d693cc802f001c0468b7709de005c5b7408d800e13ec2788c2d002f001c439801715c62a0410984bf0d1e02345b9967b1086213c5b587e7086e49145b4408d897e1a3c5408441087a2da485b842916d500a6906884316d210dc5b54017800e21cc27d8aa1016a005c3b88b0b097e195455080f3183600a49ba8c110882) (ReplayFast.packedGroup 6 0x28413f80910dda100c2bb82a9066e170c0dc80dd05860c0c35685c30aee1ddc38e809108ce1c1ca4382a10de658b415e430381d2097215ec82d29be4fac07e91dd0842351c6ed963709ce2c9c28c926c84ff02842e180dd04fe017415483370aee19cc1178993077a0a9c3298319143d09fe048805d0b8603742bb86ed05520cdc0dc834f04fe0aec2dd8fdd0d560a9c1208045271a068e8ee8ede81bb0aa419b86ed0de602442bb842d19320aec83040a185520cdc04882bd0142423c06e40a1940a028206ec0dd0eed02862bb86ed05520cdc15e85c303720b0c05086f306060aec2dd971f1da61ddc8a0801b0e3a0bd4237971f210e02441f286d90d5a3f9470184051d5205c47778fd31f9e068c7cc4405942219d44ea4303857a02442bb86ed05520cdc2e181b905861bcc35684bb129e03749be8f1f125a3f9470181eb03f210147a38407083624e4181441b9d5205c47778fcc880f11c429a844e880b0fbc04042bd8aee0b0c4fe82bd02ee113215ec0910aee27f415e82e58d5a173215ec0910de60284376932b01223f948f78e030aee17442ca82c313fa14fc15e83251d520c6c0b882952c6d0af609a95cf08a237445129573000e10120f9c0071e61028615483370de615dc19182a105460a64161840701425ab44fe85d107fe50a42db859503e607ac0fc86e70946106c1bd83370de6024470182e5031e0af4267853e88370c644c042e59fca5bbc1728196857b289472f8fd1082e3f6a050c2990586101c150832305520cdc37686f3012215dc2e181b9083602840f986e7057a24347548fe51c0605c43618fcc883715dcb8f800f14110286154833701220282203c2a9066e022ca619353007e3ea4aca869a86a346a40d342d18b8e49520dcc697077a1df20b6c991037104ce37188f727f10266739846b080d024637b80e7012227cc00a86f70c0615dc09982c9021605b48d485cf0b2a10ec1b080992bfe058c45d96328267197450d8321062a005437b85772352173cad58593057e0d84165809903f2069c1608289008e5a02048c65d0121039e00083628123039c0b685770dee46a44f980150122180c50d883f06c2405404c80010d66164c0b38163087604cc45d82a682670d8415f86032156058c0b380151176011c22189bf29123b7a073c5770dee46a415f801514360b2c41f8361202a56ac0008315263a07e416081a70512011c3f8409194361bdc077832101224e3400a83150dee15dc32e82d08123197419080e704365e5428680911b422e02073c1090dee34742bb95ab07de00541908315089e036c1a8850721f610d40fc80e702662de21a8c01526f60b4604c83608407185c88b923083df080c74a416d885e1eea081d1d50f8a4902063c07f2b9d02ce2ba875520d205b42bc854b0b2e106c52380b303de0c9c9e8832f068e197406382c30566040c15388e1008237f412e8531089d031e32e85790aea05b42a480c683df02cc2ba875502da15e42a4841b2a0a0cb4857865d018e0b0c15982a700820d446fe40c7a46e577c18e40b38aea05b42bc854901660b4491b80190cba0a5c18e40b38a9605b420d80b3018e0bca059c5790aea236420d80b305860acc15381ef272e5c7a168c57505861d5420d82d106a314c410f42d1a15e15e42ba82b3054e05b42cb8a470836031c51482012ba21d520f7c00d06a1031e2bc85750026008400d923728860b0c06382a682db165c523871b0aea15247a184870baa41a483285790e5207bc1f7816d05a20a9c21d82c3021a42ac8508875090747fc20f8d6f0bbd05b62bc85750a92042414d844f062205b2081c1030ba902e619680b905be28a424b447d8aa615642a58a4927d9119e847915c823b109491a804d0239115622991e6885356dca7d4397841e0e542728833082e0e5a0a4c0b5029104763c7970d092248fc35e856b1b22161434188c50f621eb43fd84dd118e186c08e439789ca1314260926a859f0b3c4fd436d819e1fca167c4a513c234920ffce851cb642b20f2c50f17ad07360468b6117aa374a0d9c3971db9040e02896dd1b5501463ce81032d1e5a4436380510dfd040e00a863d020506165f296da82ff1a9493b4177850e3c7a0acc5af1331047e9058b7081b707cc94340ab8ca202aa056c1d5225a557c9a740a181ba0b02046cb0701b60234617811f015a028208fc0db039e023461784b5030902b606d81cf011a30bc25a80ad186e047c5ff898d185213ac59a411f871254ba06ec62b20ba18bc4a740db815a30dc06d8a9d011a30bc10a81b3116a215406e950f16e503760468c2f015a30dc00a8b0701ba473c5f4815302ee30a40ac811f12fe059404083d116f105de0a9850729d1037604680dc823f12fc06d8a9d011a30bc10a80ad186e06cc45a8855115221c408f8be902a64e340ac977b02ee02020acc6ad0cd5047e0568c3725ee2c1a056c08d01b6047c056898308a1047e04680ad0d4a036c00a811f1e46114208fce910c7a18243029258815b2c1c04680db08a2023406d81cf185e02b45f486e517e22a7425a811f115221c40ac8c2125764b44b588c2902ef0ee40f28c1682b302b406d8a9d011a30bc0e791e1042a27648d693190d023ab2056c0db153a023461781cf096a047c0038729042a0bdc35980ad00020564036817f1e4e14442828b731852))))) (q (q (q (ReplayFast.packedGroup 6 0xd443d2821d2dde01ec23986030212042c941847103365484000837506f905ce81085fd199631347368cda80f710fc10e83510f4a5bbc941819b02e64c942af860305860424221810b0592426c65e818b07da0e6403d8a071ac636549fb903506ee1ab40218ede8337088c7aa840b2c0a1a2c10080190042176a03dc2c30886180c084843f02160b240768cbd0316066c68c85fd04de332c626807b1755066e301802d1e36558c818417386a24a0c992855f0c060b0c0848443087e042c16480ed0b4a0244a14819b08fe1024225912f0496426c65e91ff219a0e64b78839f02e601ec11e4173961a31340b989a4873f25d45994399998e2e9c66c8c4913423392125c6030212042c125437d9b5a2bf21a8c36300020d8430182c30212110c21f82a706fa42ac1a883131bda270c22182c90baa04240858ee92b420dd68eb866520ad0d4621f81090216110c161860306c6000415390ab06ea0d8416485d506a21a0418a8ded24fa3ba44878dad09fe02da1bec10906c60004301843f2c650dd6084947906c50d46221810b0c0602a41b143098bfa131a03dc0d900f50bf660283fb0c4503860708937040108e6183823885cb168452342d9859e48442758b370952570a15acbc3164d0abe19d83e7283508f68888ba28453083c26341cd859202320dcca63167506ae57d8a052b9d009e0c780270f6d031e73083e5031e06ac063907a83570f943db818f9f56017409cc1951f56195c09c857513fa200209cc18f027106561618fab20fe06ac0ca8031031e06e421f813103e506e67d580310a7a41fca2981ab032a0a8c14e82c9031e17a42fc9281289a06e4186802b11325baa0dcc1cd011a5a2428741ab80620b242f4842b281a481429e87a10c1d0656ae7818f821619f47d541399f563f9c151830d000d04c670182a300ba44c41cc830c82070e7c17e8fbb06123a82050c45d047d026632e929d1b7e113c1f7906a80c7008cad9405f8b660232015c05f05ee02442bb80a10cba46a40c782e5035601741f28a05005611d4098402b8142197401582d90355017e050865d005606ac16c81ab0aee005401580a10cba017c1a7959323aa1514227891d012201748d48471254a12840fc81a71f5500ae1a7818f05ca06ac02e83e5140a028432e85772352024434085a50206537c0318b4b142a026417b86b30272380c015882f13f21d9479f8133208d04e617b818f035601741f28a050142197402f8577235202442d28e03005651ac0368071047a1ff47a094831fbd026617280a1069e018c50a865d0206063c5028577235202443c080991c0601c431c4099937a0e440e8863880c706ac031852f086e028408184770a1611c404c857729a20bdc0c782e500ba0f94502865d23520244098ce031d5200ac0b889f91e8102660c78233140a028432e805f0aee46a40488325165e06644f740638356040c1a7818f00ba0244031809911c237ca04cc43704660652031c063026214cc0d5847b0ce210dc081834f00ba028487780991a8e31b49f5890e8133028433890ef035610dc0c7823300ba0604157944d0bde43a2031c0a10cba017c502813103d615dc8d481e900c611ec0c78233002a02448c08e6306a61544895877b0272011c04c4131835611ec21b818f046601742bb80a10cba46a404889110a6a578c3b5876d064a04c4895819502720a6c0fc835322f90656ad1890e82730d3c050865d0aee0d42081c139043614340818da12f2a2e02081c577014219748d4805f140a04e410d850d032a06ac931805d0122054c0de81031be506560ca81d282730d3c050865d00be15dc8d4844f059608a40dc8e3f056a509c2838139034e59248e6434f835603b40c7805d07ca2814050865d0aee46a40488e0300562c7a175c0151cd106560a88756831f02440c783231de5063e17281ab00ba005450280a10cba017c2bb91a90122380c754817105d60a8476a8299119e34747d58471031e472caf88241032a167c16583370d8627ba19bc18d2a310bae0488ef285cb02447f242d9951e405215ec07101190abe048867108ea4e1419291d484ff0a2452b41ab814203ba05bcae916762cdc59f8209035635fc8ad80b68357438459b8b3f035206ac16c422f80320044a2f41b9a3523c7a050c65d014102ae067855b1e5e0abc42540a181420b2c0dc80ab002a1bcc2e18775085a017404880dc8373028416580ab00ba1bb43798091021210ec744956681bb0424ab340ab8de60ffc06e80a1059606e42bb85d104fe4284356810b0b2a024411787190156173441089ef1fb611c426a94da84ff1bb43798091265614fa0dcc0a10596037437686f3012215dc0dc8ced285243a435680ab0212043407f94e72806103cab3422f8122573a0dcc01501420b2c06e85770b86423c175877703721ab4b0641b986fa10ec2f740dd81421bb437980912b5a03742e195bd0ce608bc4c98a3719321ab41658443087606e48478653254e513433186a5033229147eb41b999ee36740b1835281bb1ab437680910aee27f41a9816302ce17442ca95dd23de50a437983ff2b5a02842e690c30e360dd416588bb01ba0c8c15182471f0e00442078edf0496499a06ec0ab054d028637680910aee02840dc80dd13fa57741a981f905820a1c17240dd8aee024405080dd03730ef415d961e81bb) (q (ReplayFast.packedGroup 6 0x107a054c10900f2012430187550002030c03f80a905a6158a054c07b0092180c000810b17320d8405496030626066a061c0490c06000421d95a2809301e403d810b01860124018843b0eaa139c0c681090586559c6d78e031fd2064c7a0826f039e0734a23865a839b141403c419388760b0c03c8505264d063621d803100f20b2468e96c101b9012606182c90baa012403d8fe51bce0ccc057830f1fd216bc7af4159821200c4153843b215600c4ab340c380f2105419480c282831834358413f82123e0a061d18300f30124061814100f204fc1618b7700f6596c2de8b6082830c3c03c413f839a030e1618079009201ec16480c30f2e04fcb2d881b2416214446d814114c603cc9ff864f0e5a2c520a0c07b129904fe03c920b027e00c4024807b2cb6030c03c810b0592139c97f8a450d5a4764b89848108f2214c42891a71162236c0a0836b0b4a527c1fb810900020d5c658908706a10506254898b18b104fe02480790186482c27a84f715ea2dfc09f8baa818701e4024814102b229940614141821205040c684e7031d063690580788283063421d8031002a042403c82c90282012403d80010326482c2e185c90002344438e8e590639064e0858deb12e21064905418d8282042cbb583f7009201ec03c82c90b8642847e194ed06ba1f240c689b1049506363e4953682b30b24672923d174d050603c82c90092030c0a0923d14c62f2a0a0ca631a35030e1648af1247a2d7203cc2c300f6030c619807916b259ec42888db1096447c42988790092596c0a085f90216317c0ac836b19c210ec67c90e323d60fe4084826f1979030e03c804900f60b240618b71072a0b0c2e581e4818701e4024807b2cb6030c0a0c07b23163c9430b86190b5e0b0c627843b188d030e2fe807980f60124b2d82c9009201ec5e28d1716aa0234a87884b1076214c424884f0fce0e5c685814119ba01e403b922919fe030c651898d06ae432492e8cb4828301ec1648b5500922f1468b950f10a621241cb8d0b1096447c21d8cf5028232d4a7f944d255e316a0a0c4fb2a1e213446988530fde0e5493d836f082e0b0c10e40c3840a05740ba81350d5a11fc2298463098a342a03cc07b05922d540468cdd00ee01245e282050216345419985d51c224c1c0bc8e090d0204d430180a88093086408580c302a64e34a8c8193031a01e402486030002029c1ba404980f2063408580c3029e08640a98253009254640d082f701da0da47548e7f04223fa4701823b01ba050472287dd07b251b211dc10b1c063aa40b88fe4842303fc03d810b059200c4151831f0a7a3774bb58c5c80f3063411d80c302a6074c2738f8700f60b24046807906d24fbc9f0879b042214ac45788db04c617e401882a30c7e57bc20880d884c7546408595672226391421d8ee92bdd01e608580c3029e08640a98253009254640c9938d05ee03b4301800102e6029c65e91ff1b5a01e20c6c0c302a654640c9810b029e0864129919f271a3e1c00a80ff058600ac19b818d065a0fbc2be866b04c60d24375423b8186054c0e9810b00f60b2411d86030062050ca3382a3063e3f643568de7200508ee0618153271a074c10c8edf04760ddc7e6437da7ea3b7a19ad1150bfa40720c6c2c92852042c061814f04320b0c19a8845031a3dc4b47831c86ef00043344351863a37ac9dc8664829f09040a7431f8c06590217ecb3f15d248f459c426980f6199c1618c5129ba462a125c2c916ba341c2548d16847b0b242e584b50a2d088e4a28d091edd087603d82c924162d5462d8cf51a2e083c8a59292832f01ec69c807b032e0b3a101cf2b29dd065e03d878f139e0b24b2d81970752080c27d8395109e131c3f38cdd16aa48a467f420380f60b242fe923d202e33720cdc07b05920a9c16188f327ea3a320cad20b0b9504c627f819a81b316ac2d781ce816f073c25b95d280f704c4085807b016e380c1f680d8826301ec7f240d980f6042c08480b7018e3fa205bc0b70bf20b0c221807b0212042c164818f0a5e050c9d682a32d1e04c42f380d9025e2734b3540d9887e110c03d8fe5016e0b0c08580d8826302dc161844300f604240c7814305924eb4b47880b087e3f9408594c901b304c410e85250592073c0468c0517a62bf417e8791041e03644d2820312223eda0b9d12f069e1c42097d1670d9600ac99440b7816e04bc297807b0212087421f95672506066a05bc12f0a5e110c161807b0212087421f810b059202dcab38e0304463d542ea82691fd23d0413782c92cd6104c68c40b7825e110c03d843f22d64b4419884e70586087416481951fca244428684ff08ca02dc1cc82052de205cc8c5419580f604240ca83f92acd065616484430baa01ec0858e0308861a047c482c300f610fc7f28fe90dbe0c7c6648823189504be084819500f70b0c10e8443087e0d4403d812f0c6e40b411e835913ee4b446f68377071508f610e83512dde0b24221812f07fa01ec364843f0a2a18dc81684d30a9e50a4048860300020d5c488821d021211cc0858047087e088c16187270d1a240484b832d054e1bac4b189d2825f0d4410e96ef00f65d7c23890bd12a901ee10e83512dde1e9403d812f0c6e40b426580ff0a3904be21f8443043a0d443d296ef00f604bc0858ee9047904be5038d63025e1d7211ec43f0886) (ReplayFast.packedGroup 6 0x43407f8109004e007c10083551a6a08d4a4985591089031e013810b003e030c1b183590d9602b4161810d01fe042416480db018e037406f820106aa34d41a840df803e009c08482c301860d6406d80c701ba02b4085836327ee0b240f8833d06fe0d4206ec01f01860d8c1ac86cb015a043407f804b0a4644d48af85470a963a640f8840081b7007c0618359015a042c1b1951b0f0e1b2c9fb810d01fe012c2918135009201ec9b591350532457c6e6854b254e3a64aa78f4b1ddd031e00a80270216007c0618359015a0b0c08680ff0212012403d80c701ba036c6e440dd938605ac4fb8d350401036e167873307261cbc3e588be818f042c00f80c306c60d6436580ad27ee043407f804b0a460b0c084804900f60b2489a8299008a457c2a592a71d3227dc8408fdd059e139c03c920b0bfa3372061c10b004e02b416180c31d36031c3808fe52236012403d823d039d031e7058ff91e920b1a061c0ad0e023f94024802700f60b241808223169610ec2fe8268815b030c00f82c301b6270c1ac80ad0216042406340ad803e0b0c06180db13860d6416480ad009647242d2804900f641bc58c8c71117e31bc63a8c3b0e663db206dc0c3059202b42ea86d90216042400f804b23920de4161807b01b63f941ac86f124a2080c7d9904f0e7a54ea06dc0db015a012403d82cf01860b242ea801f009647241618109004e042c06383590de2494462b91232ab5036e03d80ad00920b3c3c782c90b4a0b0cb3c83a910a2236c4e78cdd06d6311a061c2c9015a0ff400f804b23920b0c08680ff0212009c03d810b2a5a355c69a8201022605ac19e8fe51fe234e2056c01f00964724013843b015a08d4855813b028502b600f804b239202b41ac8158815b0fbc00f804b23920b0c03d92d1015a41bc94c86cb092902b6013810b003e0d8c37c86cb015a14842e185c9087622cc36c8109009647241bc8015046a17cc4c98661083e3c3447591fe815b10ec00f804b2392042401385ef054d012e161810d01fe04240248027003e01ec164847f02561204025836306b202b437c80c308760fbc42392d1267a38d425e81991dbd030e00f804b06c602b437c83590586043407f8237018623e44e140ad815a0b0c00f804b06b2270c06e83632b061b2c07f810d08fe04ac084807b0a7a037c99e8559039607c406d976b06a9037e161801f00960d644e180dd004e1204084804900f612f40cb909a81bb009c085801f00960d8c1ac86cb01fe043423f812b0586042402483f72ed602b44e1835503e210042a98a4d267a21bcbbe81a2815b007c0258359090211fc08680ff009201ec896833d1f0e4c5c100404b8902139c23f82c30092009c00f807b02160b24076804b0e021ea47f280dd07ca10ec1fb976b187e08cc14c80ad1a0211a455b8e410f0216b46b98f1881bb3f9438083011aa60b5c0ea8d008097012c00f81071d5211fc0ea848109ce042403d810b018e0b6c45f404b88fe037c231801f020e3aa47f282c321420754013810b01da0f9421d80dd1e82380c054804b02e205cc77989af1d95037e07f810d08fe04ac08480c30876037c7c2933d0ab210240a1410781fe043423f812b0586042416b80df1f0a4cf4895864481bf1204024807b097a050a061c48101fe043423f812b009201ec16483fd046e133499e861d097a035a060c77710dd02ee8ee8eae80ff499c90897868093007c02480bb06c50126024836900fe139c23b85051d52050c905813881771a9403fc07f004e5c243aa40a98812102c2a48b0e80ff02a400f807b0592030c09a901100fe0634013807b003e042c1b18fcb172e02ec308879d24ca16940848dad241e2bba05dc01f004e0d8c169807b0176198c24040bb803e0d8c3ce835900f614f406f82c901ae1b2c013801f002a3b7c08380c1017623e43df9680831b01fc0a1c02701b901fe013801f02860b4c282836300fd050e06180a9004e007c03d810b284e581409c835906c601f43ce8fcb0d965b7c5cb8d6d087610ac0089787046a46d43954139803e01ec09c9125087610ac0d597868273509c0138fab02723d548b9840b002210242a480271f56139c00f807b02160b0c9938449048e3fc209cc01f00f6042c21d842b2f0e031c2f040c380f602a4b2d8027003e042c16480c31d523a9c07e8fe52ace3eac2738505081610ec21592f318de33745d28cd72ce60e440da40c38152009c00f807b06c63f2c5cb8027003e1d546d58eaf23be3a9ca528ede8153009cb6c407f82123eaa03cc3e500fe3ba2021c3e516623872018c01f00f60b2455f8b051866001c114808c804f00c40848603004d00c6018807b008607cc301810b00f1010e00f82a30c06042c6ee976b1fb20b0c08680ff02120a7401885e10152010c933882105d22702054c143027101e615585e0803f01e4359801e809304240c7401f821202a403c80490c061d5400080150e52042c282801f1e460d840c683ef25a2030c335418d80f201243018015003e3c8c08480a900021ca40858d8701870c4c241401f80f201243018109000202a4394807b02160b2400f912f23fe0dd420f8edf031602340f985ab0471007e03c801f059201ec05480d70092180c084810d01fe0b0c00082a702160de446c801505ee11f42ea8e130df21b641ab871b18d23b0c30e91ff0bc6))) (q (ReplayFast.packedGroup 6 0x37667383b3167d005e00b80ad800a114200bc0ad002e336406e8ba709e2338c0758ce51c32214c3ea87ef030e0014564933b016a0e1c4889273194e079c5c78c4881d703ac06ec0dd015a338c59d820f27f2214c42487d5109e1f9c9318ce50a1a005c66c8a17143203b466890eb0ed603fc3f980f503be07840588175026a53d42778455093d03fe15e8b3a81db083c9fc884f11de22243f38855246a01c408e40ad802e33649928ba7015a139c2858ce501bf082441984e5072a105c93540ada64a2cec06f80ad19c9037e35287a5002e037c301938081bf1a9499589ab0d8a378200bc01501be13fc00b8ce50e321e8407691792dde1a9430181e70e02481404a838c81db037c00b8ce524c62e9c38c8b3b05063344671827b03b231c200bc0df0506334407593251676338c257878902be005c09e40eb815a2cea06fc0dd19ba1e6c06f80eb19ca259c1c483930a0e329c63894ff2c923124058827c81d733742828719113a06e467140df99ba54dc06f8ce501d6254c5d340eba436061412240df9362337206ec005159102b65d3820f0f1e1ca44b383a710a600141138ac8811700140c1829d00ba001415c82bb01ba022c05640dd8cae017406dc005089902b602e86570c06005406d8e3f08a202b49c18b4d11321e841938b1d13ae45cc4ab825b27a102b630185470af618341978327015a0d1caab40ad80ba180c77480ad258a07140c740db80ba180c00a85a1210e48bc24c84b901b615ec19780ad02a64aca06dc6d50cae114464e80d78c06063a063c00500ba2002061c1c9020102ee01188e0815b37e4156405580aa02b41b48589059201944e582c501d6030c05d840b081a1c84a7e40bb802a195cab38df312fe360202ac05514060fd41f286d9058a512c380802f0d8e4d4c91c8d6103ee3fa48c48ef311aa3d02056c4391405015605682c900aa11b432b9461058a52f44e5832524724d34153855105ba0a5a056c153015a0cbc015949f058a0da405d955f0b120b2403280c2817702b419783250ce600ac16282c91f520da45018589002a195c03282f503224ad405d876b07e2030c6e79569094502ee162836914061624164806507e2030c6e784a0815b280c164846d0872014c162832b05320da40568243007e527c2c482c900ca02ec061cfe5142a088c1b684a681770b244e586572e5a128423087730c4253f420540ad87ea280a052c1c3037a0a3203fc7a1036101ee05a919880b32b3455d883d150d012e06780d1188901262b685b480872ae455984eb156100c6b1b8ea9060a0bec77140278042004413f401faabe00041534005803e00140848fc6803f00c4013801f0586012c74d8fe5000a010c1a7810d0212012408584d10646471c9218e031d5205c4777404b8216010c1a7804b07ee10ec17f80270285012e0138043069e01ec085804b1dd25dac7f2911b1a71012e013800500861a04024801f00f63f94167804b10420b6466b84ef0745012e7c381911365009e00f836300861bbc37a8005004e012c273813f2c0a136cbc6404b8062010c34082c3003e01ec164920b009601647208b552cc6342a02cd20b0bfa01645888b210726143a02cd67b041e21348c588d30ec63c3a025c2c3009201ec1648d0f1a2e317c5ac86192cf625f44298ce110f210ec94a8cf88063012403d82c900b20654018400580860d3c0848049004e007c085800503e2012c3b891dd00fe34d4052976b07ee3ba493340a59bba0d8c1ac86ef06a901fe002801f0092012c8ee819d00860d3c084802700f6042c14c915922aa01fc9338ee90a7a144ca02407f8212009c00f807b087602a4331890e8097010c1a78049004e01ec08582c900fe012c1919243011a0cd46d38536809701fc021834f02163724025407f80860d3c0859607000a0b0c0848049004e007c03d976b07ee48cc03f82351fb20d6419d837c80ff0bf42bf8323048e376c757800f06c61bd403f910f11ca5e5c46b400580860d3c161810d01fe012400f807b02160804052976b000a0fdc774923305fa499c7ec83231bb5029608680ff0402010c1a781090092009c00f807b021602b414c857f0646091c00880a5018602ec8ee960724861fb4aa98ddb08760d8c6358ede81870dec1c094d1067a4572052c10d01fe080405682990086012400f835929ce0dec05240ad804e08d4021834f0212012400f810b009637746e48359067a4774bbe942706e9012e013823500860d3c0848049003e01ec08587712c0e48cc1fb93931dbd010e1618027003e042c02580ad01860d8c1ac93f70d96035c06380db03e205ac19e837f008603746f582351d4e34f406f40dd815a009c085801f01860d8c9fb804b06b21b2c06b80db03e20cf41bf80c70212012484084e7008637ac018d20b0061010e00f80c306b2012c013810b06c61b2c06b80db02d607c406380ad021a012489a80dd0a8e037c02188211c35036e08680ff06aa036ca2b89c114c1035e076810d01fe0b0c0618005003e5dac08580ad1dd20fdc0258a59004e0d8cac18109009201ec164823501ae499c1be40d793824ee406b40ed803e030c1ac976b25a20b0c086800501fe012c2918109226a01148af854b1cde3f1c6f040c7818e012403d82c9000e065206fc01f01860d64056810d00f6042c2008b311a723ba489b40db8586) (q (ReplayFast.packedGroup 6 0x87e1c0838705f6180c8b38285043e1c54589421f85f6195c12d821e850b19cc97282850aa2087a06bc3810c060e1c8b380d70ce6244497240d781ae180c1c091ef070e459c32b88310636539470440d787020bec1a3865712224eb48c280d7148e3d3206bc1250cae0e0448893ad05f60d1c1a495b31422443c52382bb0ef2148429780d6816f02dcad043878c0604bc500425b84b607621c1cf771db62ada045c08b018d0e0632b805d01590dfe32b80ac84071b24101437d8cde1c8c9b942ef85da0bbc00d943086ef2cfc608807103190db675f8ef7060a3f5a1aec2bb03b107be22e81ee8223044471d905f07d202be0889066800b0014057407d800a01f2083c005020d037600280dc8177001405d4043800a010a00ac01515bd038600a80e080bf001402f4351802a1d4a04cc00501310c6e002831a83ff00540ff434f802a119a19bc00515110cd6002867e845b00541164333800a0e0a194c0052b110c9600a83f2863f001428042e7800a0b9a18ec01509110bfe00a8b7885fb00144ea42fb800a200217ac01510310ba600294de85b700546f242d9800a16da16bc00511a1069e00281a685a30054b4042cf800a4932165c0150b7d0b2600291a483eb00140fa42c7800a1892161c0050b4506ee00281ba857b001432442b1802a4092156c0051bf90aae00286c0851b0014b1f427f802a351213ec005253909ee00288e084d30014a9f4263800a465a129c0051509092e00a84f8848f00147d44245802a451a11ec005142908ee00a908e847300544c94237802a25fa11ac005249d08a600a848c843f00544ab421d802a253a10cc0150e39084600a8936841300544954205800a58c2101c0150dd507de00a862c83cf0014a9341e5802a245a0f1c0151039076e00a87f083b3001416541cd800a087a0e5c00514f507260028aa88387001455c41bd800a2aaa0dcc005156506de0028a6c836b001454b41b1800a2a020d5c0051575068e0028a6e833b0014551419b800a2a9a0ccc0051529065e0028a728327001453f418d800a2b320c3c0051525060e0028a7082ff00145634173800a2b520b5c005155905660028ab48287001454d413f800a29a209ec00514d504e60028a828257001453c411d800a29d2089c00514f904360028aa0821700145704109800a299a07fc005151903de002844e81eb001453b40edaf0a124a075c8f51a3a46a48c040b3805602ca05ccddd00563b847064085800a0212057c2992cad021601189c680fb0acc16540598cba016401d80af0592021202cc03d00b2142c05782c9272e431407680f5012e016405786b3090e5674164879f0cae0a8401791fb0a7a03ac1628361043e03dc6c780b9086601f207bc4e7062611ccb038ee9138627b466988f122a503d6282805881db016428282c9005e0b1402c84e7016203b455b920b0f2a0f02076c2c9005e03ac16280af00b2139c058920b01da2dc45be8a8b178e01d473d40eda41608241c883a110a61fbc88281b7030e2b5a075c0af05924e5c862804b005e0d8404b40af8a22016203ec58103b5016602c836905924e5ca4382c9272e01f401e82c9272e0164862809680fb016432b9255002a0b4449790c5201d016601780fe80970014057804b01d6537c02c8c0b158e2ce45d2807102121f4c42883a107520e448e1835718dd016600280eb29be012c21e805900fa03b43e9885107424fe4933835701ed03b600280f511a244e45cf407d80b210f400280eb29be012c03e86cb06ae03b408583a110a61f5407ac0f5203d042e32b848f15d903b600294df0cae23445cf8b8322721f4c42883a1091e2e4a03ec65700961adc1b14059887a001407594df0096195c5438ac100b201f456593f910a621e40c08ac5252a078a03eca710d960d5c55583910742214c3f7864d00fa1c1438c8abb158a13c4158405994e22a1c3d38331159a543c27d885301be1fbc56280590d960d5c55582b1157619348744059958a2a1c566950f109e2224538836315960bdc35184ff15864c542299339265a0162075c0af1886302c0028ac7167201c402580eb06c605fc67080ed0fe503ae0578c43181600145638b3900e2012c1ab8cdf01da247a025c0af01d61e540258c43000a302c5638b392e0a03b606780ec8213407c5d2404b81d602bc00294df27f2214c3ea804b18162b1c59c807110ae03b207ac07b166601c4602404b887a03ac36c800529be4fe442987d51fca494c1628465020e02d402540eb81ea00140758109159503ae07a80af01d6042466f40eb81d610f4931932501ed03ae10980f5015e042c66f8ba9087a03ac07b864d0fa61c144288ca9070e0e82085c0f502131e8cbc840f58d961b543b58005060210f407a80f70f2a03747f290eb29be11949fc839510a6089c083ca71095e2b0a07bc005039e2b2c6739197275e332207ac6cb0daa0c043b98657082502be07a810701ee0da4057410781ea041c32e8446820f482c27380ff01e902beb89920b0a4a13dc05740ff8cae17c207bc65d1d6d03d6002879b139e037606e8acc81db0b1462340eb975201ec66440dd81ba30441098b3f00e25c141d4898503c2213c4298ccb0fce1f5421e817b203e03ac1678bab19b61b2423193010a0e10ac26f40eba1ee338206ec0dd182210f459f970501a2332a025c04b01ed) (ReplayFast.packedGroup 6 0x14e4024406f809600b400f8047088201e432e8187027e12b435697610369011e025801f008e193421c865700f219740168dc7058a01640dd87a300020154003808700de5d8437d91c10d721b14363878f139e55a49b995a50752066c60a86531096187c1d88bfc80df007c356802c808f0164016801d0cba01540048657008e012e0168059003a012a023c0d703e5007e01680590012195c1628361008e1e9c03786d525a2270c95d8ed1003e1adc3268e5a80df011c02c82bf00f2012c22080b68097016401680010cba0154004865706e9011e02c82bf005a000403c865d00aa002432b804706ea18e2023c05906c20afc016800100f2197402a80090cae011c1ba8de6808f00b4004865725a23b4400f8059058a270c18986d500021974ab4804704520a441a8402d858a01540048657121e00b402c83630f4601e432e83592a360afc23890bd013610f4298804b0312387a016c05906b20d8c36587a300de1dbc32e951b0d4a0afc016800907ee11043268ed121d2030c28984770cd21aa49c681fe8187002402a93e2813700b403c865d00aa002432b83751a7101be02c835913ee0d8c3d1865d2a3600b40048657054e353414b801900de10e41f2805906c6197436c82bf005a0fdc1f1858300120de432e80550cae0dd42dc818a80df01641b187a30cba0d64a8d86a5057e00b402a80090cae0dd406b8260805b002402c865700aa01bc162865d297e035c04d83f72a9a32f40c5863506b20cc4016856910121ce2037c00900aa195c32e806f23de035c04d406f80de016204dc05900960d6203cc0550012195c84d405980aa002432b956680ab016402a843907a9016632e805500b210e48f7842b1dd1016604d865d058a01e402a843d0872195c6e380590f0a273c3c7817f188e1c2459c407980aa1974215843923de002432b807906b24ccc025407986b2015432e843923de01e4025409b80aa10e432e842b23de026c1b040af8a6204c2052c007010e02d408f409b9dd2012a02ac0092156015441a40979bfe383a02ac055000202a404b8011081a1c84af9836306b21e8c8168c6b2a35025e02a8001299646d41b183590f46546a02ac097001200fc2c48055031e3d540e6859a810f482c0a1406185ee472a017c0cd01f100260178009057e00be32e802e80b333843cd80dc807b008ca4782aa805f025c017803d00b2195c073836106c60cc402582f71dd20774b0380a5087a10cc215809b010e018408d8cd3015e3894a5b87fd2c223d8a030c0610b4248bc6ef953d1b025942043cee90cae021c6698ed10235026e01e802f012e0d840258ee900b2581c052843306c6039c19d8313067a0c5416e809b1b021202052c36306c2039c2e280a505ba0b3c04d40a5a1fa440204dcabd11e24aca049ce0f04e2401a02bcb27038601c45f6404f87c2421a004c0550201000e0018a051c05000e70180030342040473080091d5206a47e640099c06013c00181a10202398402b80091fcd015e7798d310e063fac0808e611f9a51848c495111006230c23b84731fda4d5c8658fe2801306bc7e640039c06013c7798d3100ae39847e680030186040475481c703820c1447d82ff297a043c8c490b880073f3414d8f7b0e063fac7798d311fce1ccc0018f9b297a3d048c48df300123f7c08080a51d520c1440691e3281e0d947f187fd04aa4e1202bce03009e02c40c780b10e060a9c0498fe50e063bcc6988fe920f6015c855858f28ea3f7c20e8fe30b0a1214a3083bf23123ac443140939fca3aa47e68ef301621c0c7f58fe902de0a9c3fe87ad082e3f8402b90ab0b1e51d47ef841d1fc616149d2404f8542380c8f7805d1fd60fc47ef83ad1cc2530c7a08225009e0bc414c8f7b01260c8ca578fcd1d523e6c01a809a85e347bc7f283f51fd2530c02e83f11fbe08bc7f68feb0a863f8cab3818f0992102c21c800485cf197489d42cb84e23d9a158cc1123ee2da206bc0d703150aae75382d0853b1d94417405f80ea017a028c29d0d4a01446d587150e2e0aac16580ac85571a949c080518c06195c028428f93ea14841cd828f0411081e2e985d88337278c0cd40df89e2037a083c2ab020d01ee103807a8283090c0a0414f818a053a151c05d0eb10a7e3188302805b180c016429d80ba192a142c2f700fd098603f8d1e8463039c6c7421f85ee3c220fdc231056107d61268dee83ab34fc9f6412d832601d458540d7853e32f2045c2a50546022a063c32700fd020e78f81d880ff01741bf807f0106195c301929b018e4ca4363968e818f01fc32b929b0ba901fe02e82a30106180c380807f0cae41bca728fe88107020c301874b054a063a041c657295615ec32b8603070246149c185eb00ba0b9c7d280831e06036a041c65703b101fe151807f00ba020c063960d0c060bc42a5865701ae27f4380830101ae020c06382f10cee152c2a982ed03aa259424f939f03e20acc4ff40d78106031c17885532c1a195c30180d703ea1c0206bc07f0106031c17885530c0601748f791b103f63f9203fc083018e0bc4b06867b0cae180c03f9184818f031c096801b0106195c177826704c22e3c9d6408380ba0e04301838722ce035c10d82fb050a47bc14e8657043e4614152949905e6513404185310705020e04195d92c0e07743e582051eae06bc183920d15c9)))) (q (q (ReplayFast.packedGroup 6 0x2adc90680d6809700bc00581570426012c55b81bf1e4a07dc906822a809700bc005815712da214446d831b20f202d402b804b1721015e992800a809700bc8fb85fd285e2e0a017c00b005e06dc10780db02ae070c9928139040a1792021c45f22e100be0db8ab701b659ec1e981bd001606dc10781570386036c21b89a502d5002e061917f0096015c09c802f0016061402181c30b7a067202bc04b0016015c025800b247a01440e1405780ae2ada021c04b030a010c0b281c88087012c00594ff0086482a0b2c04b0016085c0c281c3005e0e24079c70f0bf5030e55b804b0016015e53181b6809703cc028804b136e012c46e80f3005e012c00582150f2e25b4b89884f0fce015c645907903c202c406184e7001605d409a94f5101e13d415a405789ea015a079c00b042a012c55b8165005e002c53184e70f2e0e043aa868101e62be20b2c00b156e298c02580c389ea2c9a025c02f0016476c45a885512d900d68ae802b2db900be06b800b005e06bcb89402f805e2adc005838102ca00d4169880f015a07c40f48169247a044417f90a4806b002c04384e903b500be531800b8372030c5f3896d10a61f54425911f10a2236c12e8c4104261e64123822f13b627741c08b2106b20d8c038855d2e0a41e44c2802f006a032c0588c77203e2e2c9f98251030a0454025800b1c660cec0bb912c84bb186442b836b04de45d2123c2bf045f08bc59041eda2c655c4b3e858703d908be0dc8be700e2000a0c0d75f1ee500fe01f91ee80bf16c402f415782ae1acc28587a1045e01fc0c78df30302221a117c8b902af142c9c087a100ba027c44c92b7084e153429a815703d234ba0fec0650005014e779803f807e0194a5f8002808f0b8c01d403f854208bc0238001007e017401d891b2acd00fe01f94c3048e0772023c03f236a011c15f8700808f0a8414c804706be485c2a4822f00ba014cab6956680a70b0c0c74047807e517c02994c3048e08bc19582bf06a6011c035812125e107960c681e50b6207f212dc28b12590836154803a831b2cfc0c6801712da212c41d88530faa213c409825d041a30441bb91391996096c6738361216609d466a8249257600ec0bb8f1f0236336c6558279059a0dc212dc37704b633843d2818d002e41e405a90eb175509768f783771c05096e292806e80bf036404640098012017a12ac00906b908b6004825a80fb002403e40eb801203aa00bc009002d00160048004832b00240ca422b80121462046c009011907f600481fc8453002419b422580120cd2103c009040d087e0048d1883ff002429d41f7801235ea0f9c0090a2d07ae004831e83cf002430341e580123eda0f1c00905b1077600482c883b7002472041d98012172a0e5c0090519071e004881a83830024ad841bf801253920dac00907f906be0049506835b0024afa41a7801228b20d2c0091a39066e00496ac8313002476a416f80121f220b6c00903cd05660048632828300243d441318012072a088c009171904060048c6681f3002465d40f7801231e206ec00916b5036e004815881af002459140cd80123202061c009191d02de0048af0815b002464b40ab80123412051c0091795027e00480da813b00245ae409b8012346a043c0091911020e004808280f31cbc8034059801208aa01dc00903b1008619d82ee803300640628041007601641c080510542008428292a52dae25e41b192991c063aa47f2836d02e226f40d68fcc80df0024056402180320314020803b00260164150802100125b1402882e91c063aa47f2817100de20c4018960d066a351c11e89bd09ce0e440b6406f95ca0c3c59040218032010402c800900a20d8c1b086b3066a19aa00cc07905360064288929121224f7cb29850500de0164150808708ee1acc357869d00561084018802103ee07942b7893280431d1c3a0838100a20f7402a86d1037e0082043c0790032144414d92912122139c02c8051054202c410f8087001201641c0906900f2006428893db013a0a6cb2994eb08e602b407b906b079609740a081e300aa43e414640798012006428893db013e02749488059070201e423b8f0508e641a40e682ad013628d424d80ad0792012204dc0090682069a03cc0190a220164028807906c61acc19640878012596c40d920b10a62e5c5c59105037101e602881cd055a0cf41b0401980b20e0402896d706c60062010c00919a63acc18d94e51c6d0066037836900b20e043aa802b2dae0a6c02882a1016201e400c8021013e028c7539091241210840188ab70cbe47145b191b317bd01e61b493da80df0a6c02c806f0a224b2a037c00903b20e0471794bd004e295c0d393db03d6320a02cc2a50a16014415093810d6e4a84037801300760104210836300b207ac488406fa702142c95086b724c6014415093df27b603f4210809d045e0d8c02cc009270200ac20987170d5e142c71786b70f4200c40d38e0312c20fdc18d405583c617dc9b9404b8012324c2fe8c8e8093002407b404783b60d3201bc1cd0d2100b617c8fba803f10ac116401d9bb213640d2400980b200b4000865d0cae007c023843d0882012c1628dc700de00245e98c051822187c3c780aa8013012c0168059003e195c02384410cba10f400e86d900020bdc03c8055001218d4356910309ae0f6c08884fd006e) (q (ReplayFast.packedGroup 6 0x28e01580c90532417401a805d0b921e9419285f7086e1e94057818e813b0fd4015905d006a01ac2e185c9013a017414f80e50666275a04ec05120ba00d402e809d001631cc51882a7004e07ac14390ab284e0824acf903f086e100c98581f109c2139c8bd83cf2ae648440ec9008813b017418b8a31054e07ac855959f086e014423c84e71fd63fc40ca406b8056172402e806b00ae033401d8299048200d482e83ef013a02ac3d28325014617da055d05d009238fc051c0c10cd50276bc992d1010205a4149406b805603341f7809d053201ac23f409d8056015a04dc1cb013d009e013803a80f3066c14c82e7058101de2d6826280d300240c3405f85360bfc05f8121080500e63148d96805f0a641598ddc8013044c0178075039e002406c81570072483410981f31e4900e60048137004900be01c807707ca47bc08981570076380c1b0802f01b2079470783950712028c2cc80f8805f0f948f78039039e044c0178e0306c20cc403b80010c06083c0ab81ff00760aa417b80ef193e38ec6ea824900f201a404d805f021501e610783a9109e1f9c914817300be02aa034c6031c76046c18a8e0f0e5e38f202fc20f193e25d403490790b1646ec3ff8256805f0f942928207004a00bc06e82130bfa3c9201cc07707ca47bc08980ef00be00e471e8e030c06000471d8dd500760d84154811700f20094109879500be0f948f78e030c0638ec0ab809d161651ac9238c9f168e41e4255824901d218c420b8b4f04b6009c71892bb081d045e19887951c0612dc0bc820f11da4fe43fe884f212a209c3f388ef149605ec3748dfb02b61aec19d82571bd100e602f807705ee0f948f780ef1c06180c0008321062a38ec6ea8dc11bf615c401c8115047e20143f0928f296101de03b83e523de0d8c70140778016044c0ab800900ea03640e78117004a04b4109868700ed045e25b80732c96043203bc29d026501d603a807700490026004808c82270f940374111850e05ba084cf1f0091041e1438b288203000400540438f1617f427d804281ef0a2401d40f582c6059c17f938c816702cc4f840f3850e00ea072c5c904720ef492f40df846253aa06dc69f02f9035e518803a81a705c40f6405f8db2017a068c6ad00150336680808681930c9c837800a8187054c00540ad85d6002a04ac7af0439021e196800a80f716bc6ea405790620cbc0054043844e237c483921e805f2d7c0ab8b56804b0094021812a804b055c0c9802f01ea009406f81088087482c01780f5004a042427684f30256055c0c9402f8262010c0c9802f027a009408483950bfa492a017c02f0326010e0ab812b0702009408485052dae45bc005402f805e53fc0d1402f805e060c012810909f604c42fe838f2552241446d8131285e04fa017c131005e04ac2fe8025021210dc0cb861705d20e54b52402f804a48f408440258262015c03d8043037600940c28193005e002c1c9812b29fe03cc0d1407b804a06140c98043037604ac09885bd0279015e0128057030a064a02bc1310bfa010c09580f509d61c34021812b005e002c0dd839323c9009602b8131008604ac3cb802f0016044c03d81930d0e17f427a808701ea1c3406980250e6a065c0eb89071162212499a852723ce0fe411e8453079256d424e877b0769021e021812b00f6064c27a81310bfa0e04283905280f7044c098807b0b5a04fa03dcead00561444021838100323b1a02bc06f0087010c0ab8193005e002c0989325022617f4484404382ae064c09885fd005e002c1c98763028d00be0178c53032500be017815703264c94089802f02a604c42fe82f70f16086ca3c850d2f2a015c15092cd01ea04740d1964d09de1af41c4836f032e3c1c7578043120610dc08b826d11fe23bc08386e0805f04ac493802e80af373c10d850d05ea4cdc1e883d7013d012e07282ff1251010e098878b0b2100be098812b0376262a005c00b00ae59ec04a400b90a61f5401780430096002c0ab8087172201ec05640878096002c42888db00ae010c0619219010d030e02b91f7005d02560058157164e015c0218095005d02b621b8c7c812b47dc5724087886e2e1202bc043005e002c0ab80ad02220e54a87822710a5010e025800b086e010a026c2130752213c47788890fce12bc0af92352e1a109498a8643009a01b42d383c313ce4302021c00b02ae010c0618c7c8087025402180f70bfa036a021c057005e010c2fe895a8087015c3c7802f0426002c04a8ab7074a214c424884f1112010c080895d010e140c00580d721d60a0c3b48429019902563c78057001600bc99184e7012a034406480d72e0a0232064c02f04260c2204ac02f04260c2407b40578016086c025802f02ae025407b8c7d16361e641c48c63032217f406d87a5041a015c61e9655050e244c3ba835917c625ac064970481b700bc07b8213156e3c942d68be2812b0254061c00b02ae02b4421802e812b0e243c7802f01a2002c0ab80431dde5c145ef405783224ad41a796552a3e4a9c04a815913ea321419484448087002c10d90eb0a1a1da4021404b8272030c025802f00ae47dc5b1405781b6015c55b41398096002c0ab8bec81b700bc02580db241a2be206dc04b17c1030e046804b805e084c0058157009602b400b878f0186035cb8281df02924c9408840c3805e) (ReplayFast.packedGroup 6 0xce124807f053600b40058007001e08cc948803b01120aa42d2809101660cb489781ff008202ec11a82e90442023c64f8033057a402411f8f7d1f020dca044c029005a08cc388800b00fe001c0498089064202843fe88150d660a6c049800f005208cc04b8365076e0c4471082710315025e01481c1057a38a2044d2910536002c007832d0082088400c81c119d501fe016800b000e003c11982a700fa01fc01d8051050e022405a80910acd0226005800f016a0244196813500da023203fc00b04660a9c03e800f016a02441968153001608cc153807d016a0244046800f065a04d401d836105120a1c03688d902aa0b4203ad6a10075013615e804c80c7094ca3580ae805b001c007802904660bdc031808500ea0244016809704d6035c766407580c608cc17b8085007628c405a4063801e3524031809104e23a92027d1bd009d01b608882530aba1b0a032c075000d018e00780291c1e0c1417c8dbc805b003c183802c80b300bc003402183fe0ea2007c0650016018c015803b0466001c01080ef034e01b4159805900ae003c1d7812305f901b6036800680430194031803b00da0084031803b00ca01fc1198a310056015c0928e2c80db0194031807f001600ac119806d0112049405f4089805208ccb678eaf061624d2036c0290466074418380b88043191c0108f3504760462032c06500da0d840148063005608cc0328603225e0bdc18980a11006230c003803b0db21be404485c3013a0aec816823b055d02760148233011a3dac72780a4811301940368063062600ec04482bb0b2e5c7c769801b1c690226031806500da00ac189803b267e05dc04f406d80c600ac03286030626001c01d82df05c20b7419f833d06760d5c03681570eaa1414112866a80db023401482331ed602943978fbd01de01b4044814f0096086cb5f80e081130af4026914f1d6901b6112822280cb00ec031802b04660cbc032806d001a003c0d383bb050e0bf404492912e3d01b60328007007600a4031802b046603bc0ea8051006a0eecb2a8073031a380c1d582d680cb001c031802b04660cbc16e806d001a003c04e80b300c90276014809c80db0b74003803b0052018c0158233065e03bc028905d0d9604bc201838100da027670182bd1f9901b6092809d00da1502039c02900ea380a031c0cb00e6018c00340938052024a031c00b0c0600ec014823306b20cec6e483050cf23ce4092948d00c60f12065c007019601cc18a803b06c202ae9fb958306260c54a4c847f01aa4e14a7f92ed015611bc0f891270101032e039833b016902fe09d8063054d02d605a826b059502d60148eea814b00a4715826b1ed1023601490dc81130194003407380b6001a034c1a7001a06d2033c1570091019601482331fe1016e014823306190136129816f015e07043eb402980ca0afc001400780ce00a4992804d017e083c02d808d00e64884429800700d22dda003c0bf041e01cc0468007061101ce01d8029017e083c02d808d0ee24acc143808900e60e545b285fd02ba462cb3989a50eca213c5b5883724ae05da039c05b009a019c05f808d16ee02d44219079183601cc21b837680d3001c4c8404d80b601340d8808d0bda0432026c029264a019a014c02900d200a402d810d017e019c107808d134a10dc0cc40298052019c286808d00ce02fc014804d00b647f43b48437007659540528f3b18350296046967b109a234c0038f3b0bfa0dbc5fc404d8052073c04680bf241a016c608806704360684b3d885111b6083c3cc821f2612001c01d8c05098e447407495ef07be01344e09479046e301a014c08d017e073c906805b056202fc02d8067011a00a479d8160805302fc03381cf005247dc046402980520232044c2dd049a07c41bd406788b2019a036c0f5068e009c16d406780ce002c05f820f00b602340ec8c330286001c8fb803b098e2dc49f781910b320a1c1bd8bef059a462c4b6815d0eca122a033c0bf041e016c04682f7000e482c0ec8c33157e131a02dc0bf02ae016c00580c1011a1e64003811f011245bc05a814280b7314c0ab80bf011a01440e78007014a000c5318143135a2dc4b3d806700da02d402d91b7109e214c0ef80cf0196189c41b87ef179e034c5f740a580a202fc6298361000e01440e781570076298c05291b70e360b7448540c180a20f1a05fc0bf08b22c1205fc1571616009404680bf23ee4f8401d8ae31346595205fc02504262c2c04681f3000e131a051d1ef167205fc60580711c0502667f28171000501ae19c934512d900e6a4f800a801f054c02e800d0056003c8e4802b0296002c0d3820b20de0a9c090867506b5003e8e4800d0192069c0799492801b00ac2e4805d00760fbc01c803520ba028c03587a5064a2fac006800f04d101ae01d80a3056600e403585c30b92017404c803b07de003204cc03500564174150827b013203242fb95e0815f32bc5ca40a380564174013803900d6028c11a818e81570d2c01d40a38056417401383ef007601ac13e800c807300e4035803b005600d482e9655004e02ac064812501460bb43658151124902ae01d82a1239224a40f1403980d600ec02e8675007228c2051c15300d5027631d8a308073054c8e4400d80d600ac04e80510192028c0248e3f000a03a40c7800d038a11cc0e680390a25))) (q (q (ReplayFast.packedGroup 6 0x37740178fd901ae002c33a80a10071002e02e8001000e3f640028051006a024c005839307220a540468af480170174000805701a2001600d805d000207f4150800500923e84ab3400580ba006c150800b000a10dc94080010152559a00dc05d00020114005800506d23f94013801f0536012404186750062015c1c9805f00c2088c00d87c304cd009e02e800103fa002c002821b003e001c6ee80550cea00c4094805e803f0174013400580ba002c000801f05423f34019800500ce00ea019c03f07ee0004132908707ee559c0c78a551f42012436a80e2803f017400081fd00ba002c0008007041a3f6401783851c0600dc02c8391072600cc2b485dd0502205446685ff0b5a03fc0388af28017007c005403b80d600ea016c03b005a002a00ac015001501b6036803a805f00bc01d40b781ca00ea02fc2f700be00ea03cc0790075012e005804b007500f617b803c816b0bdcb0b40b185ee0a3a054c2f7015102be0bb803a815719b4005400f801e372a042c2f70109029e1de803a808f011c00540a5807607ec00540a185ee392204ed5610015026617b91c8812f55f40054093801e2652047d27100750236b2a803a81170b7c00540898486002a03fc2b7007501f60a6800a80f70c4c005407586ae002a02dc00f1de501660078ef880ab0ae401d40538482002a027c155001501160078ef08087003c13b4037801e3bea019c00f1db100960078272803f00040fe80010076001c0178033004a054c003911b05424e341208243237a439c00f8d652b1a0c6416f822526790096019824104860a84000803b000e00bc7018025062e007c7f4826f1e81007e1fb91bd21ce007c02740258002380c019824104860a8401d8007005e3f3401b8f1f004a393201bc3f7000200ec003802f05760ae48de90e70b42092c15e815701b6073402a8fa11aa2013a012cea9002206a40128af3016e5b8c575403380020c340034027801e000401d805300b20bf2008c0991d51000615f801100de00cc992800105ee00cc0288027000e00dc0328e0f040a0e441c981ad15ea1afc90e8bb50492001201bc03300020bdc01383590d9600ec0218323008a20e4a9082b9006d010e008803300a2000417b92671c1e0b5c0c680170366010c0124027801e00cc0288001004e3bfc007800700ca01ec0d64027801e00cc028801100020bdc00b9267031a17f47854011857e009c14d805b0022000417b895f0106012202dc011004e008c150800105ee00ec1ac80c5017a0ae41168343068209641a88d8122160412013c01107ee016c03a807d00920f34218802722f501f60a8814b237a5db4108827f009101d6008807500fa0a6407386e72b5e00ea03ec00f00b601247d091fe80eb016c1fb801100020bdc893976d0182074cac584e702da482c7d08cb91dbd016e008800105ee257a008c07507ee0ee4008800500020bdc0738051000e016c92140758076004400082f7006601440038dc91e3a0e4c1c881ad040a05dc57a8969176901ae17b8393072257e40d68205173a1dc42d6817728d62ed202dc393072206b41028f331769004600082f700b600441919135008a0fdc8de8547210e0b940358181039a0e72035c0e70023000417b801100b6477c06b405b80b60fdc13285a104be000417b801101ce014408193510afe2b6c009821908e2566c1f588b680b7003c00082f728b23c42008c05b07ee421c1a0826505ca168412f829900020bdc03580110646049a008c00105ee01d40e6820109024d442bf8adb0022004c1be8219033d01d6028800105ee0a84a9084372cd215fc56d88b3173a3b7a035c0e700b7035c00082f700660d6419d86cb07ee03f407886f50a120412019ca0f000100b616e828703ea07c448940018002001a00ec00f014e47fa000c2bf0001005699f832c8003003c005800100b6003c005801506420c4c000802d1bd637243208ec908ae0072016c00f002a002c00082a7004602c41908313007600b402893f7121600cc77f402d802a002c00082a70082008c1898075044200a400c802c802b003c0058001002a016e03e969280670af4129907902dd00b600782bd0382375200ac00b005a1ab4007800b005a0c54000803b055200a41b08331002a375c6e28dbb1b8604541b385dd050220a416a4015862a000415386b306c200ec019814f017a03d402d8109001e050401d82b900ea377c07d8d81002a548c26a8d6c80b7003c10d969306c200ec15c8075045a28e2019c2bd12164534ab4837c805b002c01d8001065a0a9c0168357015500b6007800b01be5a4a014ceff001f00a4301800f046600cc016802b018d00ce1428028805b002c014860300b6022a014c02d046600a4007802b019100b6003805b005300b4005800700fe0a6c019808900a200ec1ab829b001e00a41249087011a008c0a780bd2b160cb410180911dd2024c1fb8017031a0e2464d81ab00d63292046c02925220ba4133971f21ce15440498ee9002e06340768493072a269487d8107173d00ce03f829b000e00cc044c0b50122003c0148233011a3cf40528f6b08ae108a026c03b1e3e0132019c029005a01fc01980230466002c007832d01221c4405088050fc21acc0f780bd029e068401d825500ea0d8412282b905fe377c1168d811472043c10d8141001655a40a2831d1d71) (ReplayFast.packedGroup 5 0x63400b878b058e214c458898a80070014000800b0012005c0778007000601dc02c400b80a20004002800d031a002c0018045072a4c9416b400f965601c40d5400b800a0144006818d002e00041c0800a801b001c0008072801717f401b4001800a180c00080ef0016112c28d819b208601e4009859503f2020471a400b801e00340058085001a180c000800501de014400593b50de206d406b82a7027601fc0798355205a07a47559416801b180c000800500164ed401580f1067611fc00691088017002c007c00500dd002e00580c30016003c14d860300020014077807504f6026a007c00b026a180c000800501de01440da82a700fe03cc816941701e6001c27f806d1b15002e002806f0c06000400280ef0df243ac30180010056021c00280ef00ea002c00a800d815e027a005c6030002035c9489444800b0044002800b0132003a005c00500560044005800d00ae03342bc81e700d2528c0c4801303c634ec0fc80ea80230014005800d002200640078053031201f40ee4019800a002c00681e700b50046002802b0016003402b80cd0156022402981e7034a02940238014801f016c005c00507ea001402e800b0896003c011866901ae04ec07b80110de2030c9da815105a10046007824f0015003e002800b00221bc400c801b001e010401e93b480370064002800b0896017404280d68033001404880110546002c22585a500ba01ec00c800f0536020c355802900c605ba007c011000e001404882a30016112c02e82a701e600a415e800e803301d422580d72522439a008ca0f000a00440058361005a001c225801b0536006402680288037002c027800500fa08a4008844b00ba0a9c07b804f015a09142be4011800a169412480b305d2001c01096bb0049002e002809100160044150810101ce1b9c9c693b50df20a6400d801d011d006e080809104be040a008c005012200440788a0f0df20072008c011000a0244005808708b60d840d3808b01ea0cfc025805d09024cf46c0835101ee0a9a005c0050036002c04886f90206007600285c901aa526405a80a7047602c200dca0f0017002c008c0050122021c03a85c90b861bc402e847f002a0274acf823b068a02da005c361000a0244043833d0116040404b800705d201742d28481001607340e3884f1026010c01482bd0032141400e400b834e3ad41f792d0800b002c008800500ba000419187008023002c14c82a1000a017400881d3007e00041fb870102da3e841e580948023006c002805d00a20004008801f1f99002e005805d000207f200fc39307222bd200dc05d000200e4002400b800a01740288001000e)) (q (ReplayFast.packedGroup 1 0x98c2d68fe88013000c01f80011c060194150800500a206340048fcd00ca001c1ca838905ae26e40074009800a000c01f80011c06019405181bb00a2) (ReplayFast.packedGroup 0 0x300020014004803f1c06019400b800701de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41375 : (runProg 6 (evenMask 217) (s41375,get4 s41375 0) p41375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h28 h32 h34 h38 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s41375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R (R (R Z7691 u34 34) u94 94) u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4496,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z5256 u84 84),Z1911,Z1911⟩,⟨Z2781,(R (R Z6818 u28 28) u94 94),Z2781,Z2781⟩⟩,⟨⟨Z166,Z3703,Z166,Z166⟩,⟨(R Z1045 u22 22),(R Z4751 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5574,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z2965,(R (R Z6999 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z391 88),Z3875,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1297,(R (R Z4931 u76 76) u84 84),Z1297,Z1297⟩,⟨Z2377,Z5858,Z2377,Z2377⟩,⟨(R Z3121 u108 108),(R Z7240 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4160,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1497 u94 94),Z5103,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2593 u98 98),(R (R Z6546 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3260 127),(R Z7436 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7729 u94 94),(R u65 Z28 65)⟩,⟨Z811,Z4588,Z811,Z811⟩,⟨Z1990,(R Z5300 u84 84),Z1990,Z1990⟩,⟨(R u127 Z2834 127),(R (R Z6840 u34 34) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3742,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4783 u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2240 u108 108),Z5615,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u106 Z3001 106),(R (R Z7097 u34 34) u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3982 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R Z4975 u76 76),Z1330,Z1330⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5990 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3164 127),Z7262,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R Z4222 u84 84),Z671,Z671⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),Z5151,(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32)⟩,⟨(R u113 Z2636 113),(R (R Z6568 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7578 u34 34) u94 94) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R (R (R Z7754 u34 34) u98 98) u108 108),(R u65 Z66 65)⟩,⟨(R u86 Z907 86),Z4692,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u104 Z2073 104),Z5427,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6889 u28 28),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z285 86),Z3774,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1181,Z4860,Z1181,Z1181⟩,⟨Z2300,Z5762,Z2300,Z2300⟩,⟨(R u63 Z3036 63),(R (R Z7134 u34 34) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4038,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1375,(R Z5031 u76 76),Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R (R Z6195 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,(R (R (R Z7333 u28 28) u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨Z706,Z4346,Z706,Z706⟩,⟨Z1787,Z5184,Z1787,Z1787⟩,⟨Z2679,Z6745,Z2679,Z2679⟩,⟨Z3353,Z7611,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7795,(R u65 Z130 65)⟩,⟨(R Z964 u84 84),Z4724,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2108 u42 42),Z5522,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2912,(R (R (R Z6972 u28 28) u34 34) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z3832,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1265,Z4903,Z1265,Z1265⟩,⟨Z2344,Z5785,Z2344,Z2344⟩,⟨Z3092,Z7199,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z531 15),(R Z4100 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5058 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),(R (R Z6450 u28 28) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3237 63),(R (R Z7356 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4410,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1815,(R Z5225 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2718 49),(R (R Z6769 u34 34) u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3418,(R (R (R Z7644 u28 28) u34 34) u98 98),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R (R (R Z7695 u34 34) u94 94) u98 98),(R u1 Z12 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4508,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1918 u102 102),(R Z5272 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2792 86),(R Z6826 u28 28),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z190 u84 84),Z3719,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1052 86),Z4762,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2197,Z5578,Z2197,Z2197⟩,⟨Z2983,Z7010,Z2983,Z2983⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3879,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1307,(R (R Z4935 u76 76) u84 84),Z1307,Z1307⟩,⟨Z2384,Z5862,Z2384,Z2384⟩,⟨(R u63 Z3125 63),(R Z7245 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4176,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 Z1504 32),Z5110,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2606 49),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3265 63),(R (R Z7445 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,(R (R Z7735 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4638,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5304 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z6845 u34 34) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,Z4814,Z1129,Z1129⟩,⟨Z2249,Z5670,Z2249,Z2249⟩,⟨(R u106 Z3005 106),(R (R (R Z7108 u28 28) u34 34) u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3994,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1337 u94 94),(R Z4987 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2477,(R (R Z6062 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3177,(R Z7284 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z688,(R Z4237 u84 84),Z688,Z688⟩,⟨(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),Z5155,(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32)⟩,⟨Z2658,Z6714,Z2658,Z2658⟩,⟨(R Z3316 u96 96),(R Z7585 u94 94),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R (R Z7759 u34 34) u98 98) u108 108),Z88⟩,⟨Z917,Z4698,Z917,Z917⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5470,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u88 Z2889 88),(R (R Z6907 u34 34) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4865,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2326,Z5766,Z2326,Z2326⟩,⟨(R u127 Z3050 127),Z7175,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,⟨Z1382,(R Z5043 u76 76),Z1382,Z1382⟩,⟨(R u113 Z2526 113),(R (R Z6254 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3217,(R Z7341 u28 28),Z3217,Z3217⟩⟩,⟨⟨Z715,Z4356,Z715,Z715⟩,⟨Z1796,Z5189,Z1796,Z1796⟩,⟨Z2687,(R Z6753 u94 94),Z2687,Z2687⟩,⟨Z3375,Z7629,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z148,Z3665,(R Z7847 u108 108),Z148⟩,⟨Z969,(R (R Z4734 u76 76) u84 84),Z969,Z969⟩,⟨(R u106 Z2115 106),Z5530,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2921 49),(R Z6981 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,(R Z4911 u76 76),Z1274,Z1274⟩,⟨(R u38 Z2350 38),Z5823,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3096 u28 28),Z7219,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4112 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R Z5063 u84 84),Z1464,Z1464⟩,⟨(R u49 Z2542 49),(R (R (R Z6456 u28 28) u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3248 127),(R (R Z7360 u34 34) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4454,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1827,(R Z5232 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2732 113),Z6776,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3437,(R (R (R Z7649 u28 28) u34 34) u98 98),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7706 u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z4572,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R Z5276 u84 84),Z1923,Z1923⟩,⟨Z2806,(R Z6830 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z199 1),Z3729,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1059 86),(R Z4770 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2214,Z5582,Z2214,Z2214⟩,⟨(R Z2989 u42 42),(R Z7030 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,(R Z4962 u76 76),Z1316,Z1316⟩,⟨(R u106 Z2393 106),Z5867,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3137 63),(R (R Z7249 u34 34) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4186,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1512 32),Z5114,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2621 113),(R (R Z6558 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3269 63),(R (R Z7451 u34 34) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R (R Z7739 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4648,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R Z5308 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),Z6860,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R (R Z1154 u24 24) u31 31),Z4821,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2259,Z5697,Z2259,Z2259⟩,⟨Z3009,(R Z7120 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z452 65),Z4012,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R Z5001 u76 76),Z1341,Z1341⟩,⟨(R u104 Z2495 104),(R (R Z6130 u34 34) u98 98),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3196,Z7290,Z3196,Z3196⟩⟩,⟨⟨Z692,(R Z4242 u84 84),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5168,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2667,(R (R Z6721 u34 34) u98 98),Z2667,Z2667⟩,⟨Z3320,(R (R Z7591 u34 34) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R (R Z7763 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z925,Z4708,Z925,Z925⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5486,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u88 Z2898 88),(R (R Z6922 u34 34) u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3814,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1247,Z4879,Z1247,Z1247⟩,⟨Z2330,Z5776,Z2330,Z2330⟩,⟨(R u127 Z3061 127),(R Z7183 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4064 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1390,(R Z5047 u76 76),Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R Z6307 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3226 u94 94),(R Z7345 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),Z4370,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1800,(R Z5208 u84 84),Z1800,Z1800⟩,⟨(R Z2696 u84 84),(R Z6759 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3394,(R (R Z7635 u28 28) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z158,Z3680,Z158,Z158⟩,⟨Z986,(R Z4741 u76 76),Z986,Z986⟩,⟨(R u106 Z2168 106),Z5548,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2946 113),(R Z6989 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z364,Z3861,Z364,Z364⟩,⟨Z1285,(R Z4918 u76 76),Z1285,Z1285⟩,⟨(R u38 Z2357 38),Z5829,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3106,(R (R Z7227 u28 28) u94 94),Z3106,Z3106⟩⟩,⟨⟨Z580,(R Z4120 u76 76),Z580,Z580⟩,⟨(R Z1473 u31 31),(R Z5069 u84 84),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u49 Z2548 49),(R (R (R Z6495 u34 34) u94 94) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3252 127),Z7395,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4462,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1851 104),(R Z5244 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2743 113),(R (R Z6783 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,(R (R Z7679 u28 28) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R (R Z7723 u94 94) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4579,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1944 38),(R Z5290 u84 84),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2815 63),(R Z6836 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4779 u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2235,Z5586,Z2235,Z2235⟩,⟨(R u106 Z2994 106),(R Z7057 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z421 1),Z3959,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1323,(R Z4969 u76 76),Z1323,Z1323⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5871,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),(R (R Z7254 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4206 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1525 u22 22),Z5135,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2632 113),(R (R Z6563 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7567 u28 28) u94 94),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R (R Z7744 u34 34) u98 98),(R u1 Z43 1)⟩,⟨(R Z886 u22 22),Z4680,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 Z2062 104),(R Z5312 u84 84),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2870,Z6878,Z2870,Z2870⟩⟩,⟨⟨Z275,Z3767,Z275,Z275⟩,⟨(R u88 Z1161 88),Z4825,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2263 u42 42),Z5704,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3018,(R (R Z7129 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z471,Z4030,Z471,Z471⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5017 u76 76),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2510 49),Z6168,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,Z7304,Z3200,Z3200⟩⟩,⟨⟨Z696,Z4314,Z696,Z696⟩,⟨Z1765,Z5179,Z1765,Z1765⟩,⟨Z2671,Z6730,Z2671,Z2671⟩,⟨Z3327,(R (R Z7595 u34 34) u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R Z7767 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z960,Z4714,Z960,Z960⟩,⟨Z2102,Z5498,Z2102,Z2102⟩,⟨(R u104 Z2902 104),(R Z6941 u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,Z4895,Z1259,Z1259⟩,⟨Z2340,Z5780,Z2340,Z2340⟩,⟨Z3071,(R Z7190 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z512,(R Z4076 u76 76),Z512,Z512⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5053 u76 76),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6404 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3232 63),(R Z7350 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4402,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1810,(R Z5219 u84 84),Z1810,Z1810⟩,⟨Z2700,Z6763,Z2700,Z2700⟩,⟨Z3405,(R (R Z7640 u28 28) u94 94),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z162,Z3686,Z162,Z162⟩,⟨Z1023,(R Z4747 u76 76),Z1023,Z1023⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5563,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u113 Z2955 113),(R (R Z6995 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3866,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1293,(R (R Z4923 u76 76) u84 84),Z1293,Z1293⟩,⟨Z2364,Z5834,Z2364,Z2364⟩,⟨Z3115,(R Z7235 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z589 u28 28),Z4142,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1493,Z5094,Z1493,Z1493⟩,⟨(R u113 Z2571 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3256 127),(R (R Z7423 u28 28) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4474,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5250 u84 84),Z1871,Z1871⟩,⟨Z2753,Z6812,Z2753,Z2753⟩,⟨Z3465,(R Z7685 u28 28),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R (R (R (R Z7692 u34 34) u94 94) u98 98) u108 108),(R u1 Z4 1)⟩,⟨Z758,Z4498,Z758,Z758⟩,⟨Z1912,(R Z5257 u84 84),Z1912,Z1912⟩,⟨(R u86 Z2783 86),(R (R (R Z6819 u28 28) u34 34) u98 98),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z167,Z3704,Z167,Z167⟩,⟨(R Z1046 u22 22),Z4754,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,Z5575,Z2189,Z2189⟩,⟨Z2966,(R (R Z7000 u34 34) u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u104 Z392 104),Z3876,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1298,(R (R Z4932 u76 76) u84 84),Z1298,Z1298⟩,⟨Z2378,Z5859,Z2378,Z2378⟩,⟨(R Z3122 u108 108),(R Z7242 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z620 15),Z4168,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1499,Z5105,Z1499,Z1499⟩,⟨Z2594,(R (R Z6547 u34 34) u98 98),Z2594,Z2594⟩,⟨(R u127 Z3261 127),(R Z7441 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,(R Z7730 u94 94),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4628,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1998 u40 40),(R Z5301 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6842 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3746,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4799,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2241,Z5647,Z2241,Z2241⟩,⟨Z3002,(R Z7102 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),(R Z3984 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1334,(R Z4976 u76 76),Z1334,Z1334⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5991 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3165 127),(R Z7267 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z679,(R Z4224 u84 84),Z679,Z679⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),Z5152,(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32)⟩,⟨Z2645,Z6667,Z2645,Z2645⟩,⟨(R u127 Z3295 127),(R Z7580 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R (R Z7756 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R u86 Z908 86),Z4693,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u104 Z2074 104),Z5429,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6891 u34 34) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z287 86),Z3792,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4862,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2317,Z5763,Z2317,Z2317⟩,⟨(R u63 Z3037 63),(R (R Z7135 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4040,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1376,(R Z5032 u76 76),Z1376,Z1376⟩,⟨(R u49 Z2522 49),(R (R Z6196 u34 34) u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3211,(R (R Z7338 u28 28) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z708,Z4348,Z708,Z708⟩,⟨Z1788,Z5186,Z1788,Z1788⟩,⟨Z2681,Z6749,Z2681,Z2681⟩,⟨Z3357,(R Z7618 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z7806,Z139⟩,⟨(R Z965 u84 84),Z4726,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2110 106),Z5524,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2914 49),(R (R Z6977 u28 28) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1267,(R (R Z4904 u76 76) u84 84),Z1267,Z1267⟩,⟨Z2345,Z5786,Z2345,Z2345⟩,⟨(R Z3093 u28 28),(R Z7215 u28 28),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4104 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5059 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2539 113),(R (R Z6452 u28 28) u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4422,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1817,(R Z5227 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6771,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3420,(R (R (R Z7646 u28 28) u34 34) u98 98),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R (R (R Z7696 u34 34) u94 94) u98 98),(R u1 Z15 1)⟩,⟨(R u15 Z762 15),Z4510,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R Z5273 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2794 86),(R Z6827 u28 28),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3722,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1053 86),Z4764,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2198,Z5579,Z2198,Z2198⟩,⟨(R Z2986 u42 42),(R Z7027 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3880,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1308,(R (R Z4936 u76 76) u84 84),Z1308,Z1308⟩,⟨(R u106 Z2386 106),Z5863,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3126 63),(R Z7246 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4178,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z5111,Z1506,Z1506⟩,⟨(R u49 Z2607 49),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7448 u34 34) u98 98) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R (R (R Z7736 u34 34) u98 98) u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4640,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2004 104),(R Z5305 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),(R (R Z6846 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3759,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1141,Z4816,Z1141,Z1141⟩,⟨Z2250,Z5671,Z2250,Z2250⟩,⟨Z3006,(R Z7114 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),Z3998,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1338,(R Z4992 u76 76),Z1338,Z1338⟩,⟨(R Z2478 u40 40),(R (R Z6063 u34 34) u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3184,(R Z7286 u108 108),Z3184,Z3184⟩⟩,⟨⟨Z689,(R Z4238 u84 84),Z689,Z689⟩,⟨Z1659,Z5156,Z1659,Z1659⟩,⟨Z2664,Z6715,Z2664,Z2664⟩,⟨Z3317,(R Z7586 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R (R (R Z7760 u34 34) u98 98) u108 108),(R u1 Z91 1)⟩,⟨Z922,Z4700,Z922,Z922⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5471,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u88 Z2892 88),Z6914,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3800,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4866,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2327,Z5767,Z2327,Z2327⟩,⟨(R u127 Z3051 127),(R Z7176 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4052 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1387,(R Z5044 u76 76),Z1387,Z1387⟩,⟨(R u113 Z2527 113),(R (R Z6255 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,(R Z7342 u28 28),Z3220,Z3220⟩⟩,⟨⟨(R Z718 u94 94),Z4358,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1797,Z5190,Z1797,Z1797⟩,⟨Z2690,(R (R Z6754 u34 34) u98 98),Z2690,Z2690⟩,⟨Z3380,Z7631,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z149,Z3666,Z149,Z149⟩,⟨Z973,(R Z4736 u76 76),Z973,Z973⟩,⟨(R u106 Z2116 106),Z5531,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2932 49),(R (R (R Z6982 u34 34) u94 94) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z3849,Z349,Z349⟩,⟨Z1280,(R Z4913 u76 76),Z1280,Z1280⟩,⟨Z2351,Z5824,Z2351,Z2351⟩,⟨(R Z3097 u28 28),(R Z7222 u108 108),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4114 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R Z5065 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2543 49),(R Z6482 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3249 127),(R (R Z7361 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4456,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,(R Z5233 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2733 113),Z6777,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3451,(R (R (R Z7650 u28 28) u34 34) u98 98),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R (R Z7707 u94 94) u108 108),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4574,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1932 38),(R Z5287 u84 84),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2808 63),(R Z6831 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3730,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,(R Z4774 u84 84),Z1063,Z1063⟩,⟨Z2229,Z5583,Z2229,Z2229⟩,⟨(R Z2990 u42 42),(R Z7041 u28 28),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1317,(R Z4964 u76 76),Z1317,Z1317⟩,⟨(R Z2398 u102 102),Z5868,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3140 63),(R (R Z7251 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4188,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1513 32),Z5128,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2622 113),(R (R Z6559 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3270 63),(R (R Z7452 u34 34) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R Z7740 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z864,Z4674,Z864,Z864⟩,⟨(R u104 Z2010 104),(R Z5309 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2855,Z6872,Z2855,Z2855⟩⟩,⟨⟨Z249,Z3763,Z249,Z249⟩,⟨(R u88 Z1156 88),Z4822,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2260,Z5698,Z2260,Z2260⟩,⟨(R u106 Z3010 106),(R (R Z7123 u94 94) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,⟨Z1356,(R Z5013 u76 76),Z1356,Z1356⟩,⟨(R u104 Z2500 104),(R (R Z6131 u34 34) u98 98),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3197,Z7291,Z3197,Z3197⟩⟩,⟨⟨Z693,(R Z4244 u84 84),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5169,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2668,Z6722,Z2668,Z2668⟩,⟨Z3323,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R (R Z7764 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z940,Z4710,Z940,Z940⟩,⟨Z2083,Z5487,Z2083,Z2083⟩,⟨(R u104 Z2899 104),Z6929,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3823,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1248,Z4890,Z1248,Z1248⟩,⟨Z2331,Z5777,Z2331,Z2331⟩,⟨(R u127 Z3062 127),Z7184,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4068 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1392,(R Z5050 u76 76),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R (R Z6310 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3227 u94 94),(R Z7347 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),Z4374,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1801,(R Z5212 u84 84),Z1801,Z1801⟩,⟨(R Z2697 u84 84),Z6760,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3395,(R (R Z7637 u28 28) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3682,Z159,Z159⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4743 u76 76),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u106 Z2169 106),Z5549,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2947 113),(R Z6991 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3862,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1286,(R Z4919 u76 76),Z1286,Z1286⟩,⟨Z2358,Z5831,Z2358,Z2358⟩,⟨Z3108,(R (R (R Z7228 u28 28) u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z583,(R Z4122 u84 84),Z583,Z583⟩,⟨Z1490,(R Z5070 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R (R (R Z6496 u34 34) u94 94) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3253 127),Z7396,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4464,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1854,(R Z5245 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2744 113),Z6790,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,(R (R Z7681 u28 28) u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R (R Z7724 u94 94) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4580,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u38 (R Z1947 u34 34) 38) u40 40),(R Z5291 u84 84),(R (R u38 (R Z1947 u34 34) 38) u40 40),(R (R u38 (R Z1947 u34 34) 38) u40 40)⟩,⟨(R u63 Z2820 63),(R Z6837 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3738,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4780 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2236 u108 108),Z5588,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2995,(R (R Z7058 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z424 1),(R Z3976 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1324,(R Z4971 u76 76),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5872,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z7255 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4213 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5136,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z7568 u28 28) u34 34) u98 98),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R (R Z7745 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R Z887 u22 22),Z4684,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2063 104),Z5421,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2880 u40 40),Z6881,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u86 Z276 86),Z3769,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u88 Z1162 88),Z4839,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2264 u42 42),Z5705,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3023 63),(R (R Z7131 u34 34) u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z476,Z4032,Z476,Z476⟩,⟨Z1369,(R Z5018 u76 76),Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R Z6186 u28 28),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,(R Z7321 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z697,Z4322,Z697,Z697⟩,⟨Z1770,Z5180,Z1770,Z1770⟩,⟨Z2672,Z6731,Z2672,Z2672⟩,⟨Z3328,(R (R Z7596 u34 34) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R Z7768 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z961,Z4716,Z961,Z961⟩,⟨(R Z2104 u42 42),Z5503,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2903 88),(R Z6960 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,Z4897,Z1260,Z1260⟩,⟨Z2341,Z5782,Z2341,Z2341⟩,⟨Z3079,(R Z7191 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z517 15),(R Z4084 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5054 u76 76),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2535 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3233 63),(R Z7351 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4405,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1812,(R Z5220 u84 84),Z1812,Z1812⟩,⟨(R u49 Z2706 49),Z6764,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3412,(R (R Z7641 u28 28) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z163,Z3688,Z163,Z163⟩,⟨Z1037,(R Z4748 u76 76),Z1037,Z1037⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5564,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u113 Z2956 113),(R (R (R Z6996 u34 34) u98 98) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3868,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1294,(R (R Z4925 u76 76) u84 84),Z1294,Z1294⟩,⟨(R u38 Z2368 38),Z5853,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3118 u108 108),(R Z7236 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z590 u28 28),Z4150,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1494 u94 94),Z5096,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7424 u28 28) u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4482,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1873 38),(R Z5253 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2755,Z6815,Z2755,Z2755⟩,⟨Z3467,(R Z7687 u28 28),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R (R (R Z7693 u34 34) u94 94) u98 98),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),Z4500,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,(R Z5269 u84 84),Z1913,Z1913⟩,⟨(R u86 Z2788 86),(R (R Z6824 u28 28) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3706,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1048 u22 22),Z4756,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2191,Z5576,Z2191,Z2191⟩,⟨Z2972,Z7001,Z2972,Z2972⟩⟩,⟨⟨(R u88 Z393 88),Z3877,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1305,(R (R Z4933 u76 76) u84 84),Z1305,Z1305⟩,⟨(R u106 Z2380 106),Z5860,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3123 u108 108),(R (R Z7243 u94 94) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4172,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1501 32),Z5107,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2597 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3263 127),(R Z7443 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,(R Z7731 u94 94),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4634,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1999 u40 40),(R Z5302 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2840 127),(R (R (R Z6843 u34 34) u98 98) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3749,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4803,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2247,Z5666,Z2247,Z2247⟩,⟨(R u106 Z3003 106),Z7104,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z440 65),Z3990,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1335 u94 94),(R Z4977 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2454,(R (R Z5992 u34 34) u98 98),Z2454,Z2454⟩,⟨(R u127 Z3166 127),(R Z7278 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z681,(R Z4230 u84 84),Z681,Z681⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z5153,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨Z2647,(R Z6683 u108 108),Z2647,Z2647⟩,⟨(R u127 Z3296 127),(R (R Z7583 u94 94) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3601,(R (R Z7757 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R u86 Z909 86),Z4694,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u104 Z2075 104),Z5465,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6901,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z290 86),Z3793,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4863,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2318,Z5764,Z2318,Z2318⟩,⟨(R u127 Z3045 127),(R (R Z7136 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4044,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1377,(R Z5034 u76 76),Z1377,Z1377⟩,⟨(R u49 Z2524 49),Z6232,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3214,(R Z7339 u28 28),Z3214,Z3214⟩⟩,⟨⟨Z710,Z4350,Z710,Z710⟩,⟨Z1789,Z5187,Z1789,Z1789⟩,⟨Z2684,Z6751,Z2684,Z2684⟩,⟨Z3359,(R Z7624 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3661,(R Z7809 u108 108),Z141⟩,⟨(R Z966 u84 84),Z4732,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2112 106),Z5528,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2917 49),(R Z6978 u28 28),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3843,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1268,(R Z4907 u76 76),Z1268,Z1268⟩,⟨Z2347,Z5787,Z2347,Z2347⟩,⟨(R Z3094 u28 28),(R Z7216 u94 94),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4106 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z5060 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R (R (R Z6454 u28 28) u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3241 63),(R (R Z7358 u34 34) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4430,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1818,(R Z5230 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2727 113),(R Z6774 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3432,(R (R (R (R Z7647 u28 28) u34 34) u98 98) u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7697 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),Z4560,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),(R Z5274 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2797 86),(R Z6828 u28 28),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3724,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u86 Z1057 86),Z4766,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2204,Z5580,Z2204,Z2204⟩,⟨Z2987,(R Z7028 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3881,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1311 u28 28),(R Z4956 u76 76),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u106 Z2387 106),Z5864,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3127 63),(R Z7247 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4180,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,Z5112,Z1507,Z1507⟩,⟨(R u49 Z2610 49),(R (R Z6555 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3267 63),(R (R Z7449 u34 34) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3560,(R (R Z7737 u34 34) u98 98),Z35⟩,⟨(R u113 (R u65 Z853 65) 113),Z4644,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R Z5306 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),(R (R Z6847 u34 34) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,Z4818,Z1142,Z1142⟩,⟨Z2251,Z5683,Z2251,Z2251⟩,⟨(R u106 Z3007 106),(R Z7117 u28 28),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1339 u94 94),(R Z4996 u76 76),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2479 u40 40),(R (R Z6064 u34 34) u98 98),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3194,Z7287,Z3194,Z3194⟩⟩,⟨⟨Z690,(R Z4239 u84 84),Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5166,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,Z6718,Z2665,Z2665⟩,⟨Z3318,(R (R Z7588 u34 34) u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R (R (R Z7761 u34 34) u98 98) u108 108),(R u1 Z92 1)⟩,⟨Z923,Z4704,Z923,Z923⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5472,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6920 u28 28),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3810,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,Z4867,Z1235,Z1235⟩,⟨Z2328,Z5774,Z2328,Z2328⟩,⟨(R u127 Z3056 127),(R Z7177 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4054 u76 76) u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1388,(R Z5045 u76 76),Z1388,Z1388⟩,⟨(R u113 Z2528 113),(R (R Z6256 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3224,(R (R (R Z7343 u34 34) u94 94) u98 98),Z3224,Z3224⟩⟩,⟨⟨Z719,Z4362,Z719,Z719⟩,⟨Z1798,Z5191,Z1798,Z1798⟩,⟨Z2694,Z6755,Z2694,Z2694⟩,⟨Z3392,(R (R (R (R Z7633 u28 28) u34 34) u94 94) u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3670,Z152,Z152⟩,⟨Z974,(R Z4737 u76 76),Z974,Z974⟩,⟨Z2125,Z5545,Z2125,Z2125⟩,⟨(R u113 Z2940 113),(R Z6984 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z3854,Z353,Z353⟩,⟨Z1282,(R Z4915 u76 76),Z1282,Z1282⟩,⟨Z2352,Z5826,Z2352,Z2352⟩,⟨Z3099,Z7223,Z3099,Z3099⟩⟩,⟨⟨(R Z562 u76 76),(R Z4116 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1470 u31 31),(R Z5067 u84 84),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2545 49),(R Z6492 u28 28),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3250 127),(R Z7389 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4458,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1838,(R Z5234 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2738 113),Z6778,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3452,(R (R (R Z7651 u28 28) u34 34) u98 98),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R Z7710 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z4576,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1933 38),(R Z5288 u84 84),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2811 63),(R (R Z6834 u94 94) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3732,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1064,(R Z4776 u84 84),Z1064,Z1064⟩,⟨Z2230,Z5584,Z2230,Z2230⟩,⟨(R Z2991 u42 42),(R (R Z7043 u34 34) u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1318,(R Z4965 u76 76),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5869,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),(R (R (R Z7252 u34 34) u98 98) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4194 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1516 32),Z5130,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2623 113),(R (R Z6560 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7480 u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R (R Z7742 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z878,Z4676,Z878,Z878⟩,⟨Z2029,(R Z5310 u84 84),Z2029,Z2029⟩,⟨Z2859,Z6873,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z262 38),Z3764,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 Z1158 88),Z4823,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2261,Z5702,Z2261,Z2261⟩,⟨(R u106 Z3011 106),(R Z7125 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5015 u76 76),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2503 u108 108),(R (R Z6132 u34 34) u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3198,(R Z7296 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z694,(R Z4246 u84 84),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5171,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2669,Z6727,Z2669,Z2669⟩,⟨Z3324,(R (R Z7593 u34 34) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R (R Z7765 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z941,Z4712,Z941,Z941⟩,⟨Z2096,Z5495,Z2096,Z2096⟩,⟨(R u88 Z2900 88),(R Z6935 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z317 15),Z3826,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1256,Z4892,Z1256,Z1256⟩,⟨Z2338,Z5778,Z2338,Z2338⟩,⟨(R u127 Z3063 127),Z7186,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4072 u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1393,(R Z5051 u76 76),Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R (R Z6311 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3228 u94 94),(R (R Z7348 u94 94) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4375,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1808,(R Z5214 u84 84),Z1808,Z1808⟩,⟨(R Z2698 u84 84),Z6761,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3397,(R (R (R Z7638 u28 28) u94 94) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z160,Z3683,Z160,Z160⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4745 u76 76),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u106 Z2172 106),Z5550,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2952 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3863,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,(R Z4920 u76 76),Z1287,Z1287⟩,⟨(R u38 Z2362 38),Z5832,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3110,(R (R Z7233 u28 28) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R Z586 u28 28),Z4130,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1491,(R Z5071 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R Z7412 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4466,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1863 104),(R Z5246 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2745 113),Z6792,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3463,(R Z7682 u28 28),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R (R Z7725 u94 94) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),Z4584,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,(R Z5298 u84 84),Z1977,Z1977⟩,⟨(R u63 Z2824 63),(R Z6838 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4781 u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2237 u108 108),Z5611,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z2997 106),(R (R Z7072 u34 34) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3978,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1328,(R Z4973 u76 76),Z1328,Z1328⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5915 u34 34) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3162 127),(R (R Z7256 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4215 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5137,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3291 127),(R Z7574 u28 28),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R (R Z7746 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z888,Z4686,Z888,Z888⟩,⟨(R u104 Z2064 104),Z5423,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2881 u24 24),Z6882,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z281 86),Z3771,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u88 Z1165 88),Z4843,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2266 u42 42),Z5706,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3024 63),(R (R (R Z7132 u34 34) u98 98) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z480,Z4034,Z480,Z480⟩,⟨Z1370,(R Z5019 u76 76),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z6188 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,(R (R Z7322 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z702,Z4332,Z702,Z702⟩,⟨Z1782,Z5181,Z1782,Z1782⟩,⟨Z2673,Z6735,Z2673,Z2673⟩,⟨Z3351,Z7604,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,Z7774,(R u65 Z128 65)⟩,⟨Z962,Z4718,Z962,Z962⟩,⟨(R Z2105 u42 42),Z5504,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6961 u34 34) u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1262,Z4899,Z1262,Z1262⟩,⟨Z2342,Z5783,Z2342,Z2342⟩,⟨Z3083,(R (R Z7192 u34 34) u98 98),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z518 15),(R Z4092 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5055 u76 76),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2536 113),(R (R Z6411 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3234 63),(R Z7352 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4407,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1813,(R Z5221 u84 84),Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R Z6767 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3413,(R (R Z7642 u28 28) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z164,Z3697,Z164,Z164⟩,⟨Z1038,(R Z4749 u76 76),Z1038,Z1038⟩,⟨(R (R u106 Z2185 106) u108 108),Z5565,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u113 Z2958 113),(R (R Z6997 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3873,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1295,(R (R Z4927 u76 76) u84 84),Z1295,Z1295⟩,⟨(R Z2371 u42 42),Z5856,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3119,(R Z7237 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z591 u28 28),Z4152,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R Z1495 u94 94),Z5098,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2574 113),(R (R Z6539 u34 34) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4492,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,(R Z5254 u84 84),Z1885,Z1885⟩,⟨(R u38 Z2767 38),Z6816,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3488,(R (R (R Z7688 u34 34) u94 94) u98 98),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R (R (R Z7694 u34 34) u94 94) u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4502,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R Z5271 u84 84),Z1917,Z1917⟩,⟨Z2790,(R Z6825 u28 28),Z2790,Z2790⟩⟩,⟨⟨(R Z189 u76 76),Z3716,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u86 Z1051 86),Z4758,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2193,Z5577,Z2193,Z2193⟩,⟨Z2978,Z7006,Z2978,Z2978⟩⟩,⟨⟨(R u104 Z394 104),Z3878,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1306,(R (R Z4934 u76 76) u84 84),Z1306,Z1306⟩,⟨(R u106 Z2381 106),Z5861,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3124,(R Z7244 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4174,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1503 32),Z5109,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2598 49),(R (R (R Z6550 u34 34) u98 98) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3264,(R (R Z7444 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,(R (R Z7733 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4636,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5303 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6844 u34 34) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4809,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2248,Z5669,Z2248,Z2248⟩,⟨Z3004,(R (R Z7107 u28 28) u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z441 65),Z3992,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1336 u94 94),(R Z4978 u76 76),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2475 u40 40),Z6023,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3175,(R Z7283 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z682,(R Z4234 u84 84),Z682,Z682⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5154,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨Z2652,Z6713,Z2652,Z2652⟩,⟨(R u127 Z3298 127),(R Z7584 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3602,(R (R Z7758 u34 34) u98 98),(R Z87 u98 98)⟩,⟨(R Z914 u84 84),Z4696,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2076 104),Z5469,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2886,(R Z6905 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R Z295 u102 102),Z3794,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1218 88),Z4864,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2319,Z5765,Z2319,Z2319⟩,⟨(R u127 Z3049 127),Z7173,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4046,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1381,(R Z5035 u76 76),Z1381,Z1381⟩,⟨(R u113 Z2525 113),(R Z6252 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3215,(R Z7340 u28 28),Z3215,Z3215⟩⟩,⟨⟨Z712,Z4354,Z712,Z712⟩,⟨Z1791,Z5188,Z1791,Z1791⟩,⟨Z2685,(R Z6752 u28 28),Z2685,Z2685⟩,⟨Z3372,(R Z7626 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z146,Z3663,(R Z7846 u108 108),Z146⟩,⟨(R Z967 u84 84),(R Z4733 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2113 106),Z5529,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2920 49),(R Z6979 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1273,(R Z4909 u76 76),Z1273,Z1273⟩,⟨Z2348,Z5788,Z2348,Z2348⟩,⟨(R Z3095 u28 28),(R (R Z7217 u34 34) u98 98),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4108 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R Z5061 u84 84),Z1452,Z1452⟩,⟨Z2541,(R (R (R Z6455 u28 28) u34 34) u98 98),Z2541,Z2541⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7359 u34 34) u98 98),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4432,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1826,(R Z5231 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2731 113),Z6775,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3434,(R (R (R Z7648 u28 28) u34 34) u98 98),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R Z7702 u94 94),(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4568,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1922 u102 102),(R Z5275 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z194,Z3725,Z194,Z194⟩,⟨(R u86 Z1058 86),Z4767,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2212,Z5581,Z2212,Z2212⟩,⟨(R Z2988 u42 42),(R Z7029 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨(R Z1314 u28 28),(R Z4960 u76 76),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2390,Z5865,Z2390,Z2390⟩,⟨(R u63 Z3128 63),(R (R Z7248 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4184,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z5113,Z1510,Z1510⟩,⟨Z2619,(R (R Z6556 u34 34) u98 98),Z2619,Z2619⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7450 u34 34) u98 98),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R (R Z7738 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4646,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R Z5307 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2850 127),Z6855,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3761,Z244,Z244⟩,⟨(R (R Z1153 u24 24) u31 31),Z4820,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2252,Z5686,Z2252,Z2252⟩,⟨(R u106 Z3008 106),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4002,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1340 u94 94),(R Z4998 u76 76),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u104 Z2494 104),(R Z6124 u28 28),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3195,Z7289,Z3195,Z3195⟩⟩,⟨⟨Z691,(R Z4240 u84 84),Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5167,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2666,(R Z6719 u28 28),Z2666,Z2666⟩,⟨Z3319,(R (R Z7589 u34 34) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R (R (R Z7762 u34 34) u98 98) u108 108),(R u1 Z104 1)⟩,⟨Z924,Z4706,Z924,Z924⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5484,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2897 104),(R Z6921 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3813,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,Z4877,Z1236,Z1236⟩,⟨Z2329,Z5775,Z2329,Z2329⟩,⟨(R u127 Z3057 127),(R (R Z7178 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z502,(R Z4062 u76 76),Z502,Z502⟩,⟨Z1389,(R Z5046 u76 76),Z1389,Z1389⟩,⟨(R u113 Z2529 113),Z6292,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3225 u94 94),(R Z7344 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),Z4366,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1799,Z5192,Z1799,Z1799⟩,⟨(R Z2695 u84 84),Z6756,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3393,(R (R Z7634 u28 28) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z153,Z3672,Z153,Z153⟩,⟨Z980,(R Z4739 u76 76),Z980,Z980⟩,⟨Z2135,Z5547,Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R (R Z6987 u94 94) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,⟨Z1283,(R Z4917 u76 76),Z1283,Z1283⟩,⟨(R u38 Z2356 38),Z5828,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3101,Z7224,Z3101,Z3101⟩⟩,⟨⟨Z569,(R Z4118 u76 76),Z569,Z569⟩,⟨(R Z1471 u31 31),(R Z5068 u84 84),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2546 49),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),Z7392,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4460,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1850 104),(R Z5243 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2739 113),(R Z6782 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,(R (R Z7678 u28 28) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R Z7720 u94 94),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4577,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1934 38),(R Z5289 u84 84),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2814 63),(R Z6835 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1075,(R Z4778 u84 84),Z1075,Z1075⟩,⟨Z2231,Z5585,Z2231,Z2231⟩,⟨Z2992,(R Z7048 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z3927,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1322,(R Z4967 u76 76),Z1322,Z1322⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5870,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),(R (R Z7253 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4202 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z5134,Z1519,Z1519⟩,⟨(R u113 Z2624 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3272 63),(R Z7482 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R (R (R Z7743 u34 34) u98 98) u108 108),(R u1 Z41 1)⟩,⟨(R Z885 u22 22),Z4678,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 Z2061 104),(R Z5311 u84 84),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2860,(R Z6875 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z268 u22 22),Z3765,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 Z1159 88),Z4824,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2262,Z5703,Z2262,Z2262⟩,⟨Z3013,(R (R Z7128 u34 34) u98 98),Z3013,Z3013⟩⟩,⟨⟨Z460,Z4028,Z460,Z460⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5016 u76 76),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u49 Z2509 49),Z6163,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3199,(R (R Z7297 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z695,(R Z4250 u84 84),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5178,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2670,Z6728,Z2670,Z2670⟩,⟨Z3325,(R (R Z7594 u34 34) u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R Z7766 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z943,Z4713,Z943,Z943⟩,⟨Z2099,Z5497,Z2099,Z2099⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6936 u34 34) u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3827,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1257,Z4894,Z1257,Z1257⟩,⟨Z2339,Z5779,Z2339,Z2339⟩,⟨Z3068,Z7187,Z3068,Z3068⟩⟩,⟨⟨(R Z506 u76 76),(R Z4074 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1424,(R Z5052 u76 76),Z1424,Z1424⟩,⟨(R u113 Z2533 113),(R (R Z6312 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3229 u94 94),(R Z7349 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4400,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R Z5218 u84 84),Z1809,Z1809⟩,⟨(R Z2699 u84 84),Z6762,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3399,(R (R Z7639 u28 28) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4746 u76 76),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u106 Z2181 106),Z5562,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2953 113),(R (R Z6993 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3864,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1288,(R (R Z4922 u76 76) u84 84),Z1288,Z1288⟩,⟨(R u38 Z2363 38),Z5833,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3112,(R Z7234 u28 28),Z3112,Z3112⟩⟩,⟨⟨(R Z588 u28 28),Z4140,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1492,(R Z5072 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2569 113),(R (R Z6535 u34 34) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),(R (R Z7413 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4468,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5248 u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2750,(R (R Z6808 u34 34) u98 98),Z2750,Z2750⟩,⟨Z3464,(R Z7684 u28 28),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R (R Z7726 u94 94) u108 108),(R u65 Z27 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4586,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1989,(R Z5299 u84 84),Z1989,Z1989⟩,⟨(R u63 Z2826 63),(R (R Z6839 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1108 86),(R Z4782 u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2238 u108 108),Z5613,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2998,(R Z7095 u28 28),Z2998,Z2998⟩⟩,⟨⟨Z429,Z3980,Z429,Z429⟩,⟨Z1329,(R Z4974 u76 76),Z1329,Z1329⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5982 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3163 127),(R Z7260 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,(R Z4216 u84 84),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5149,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6567 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3292 127),(R Z7577 u28 28),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R (R Z7747 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R Z889 u22 22),Z4688,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2065 104),Z5426,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6884,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z284,Z3773,Z284,Z284⟩,⟨Z1168,Z4848,Z1168,Z1168⟩,⟨Z2295,Z5707,Z2295,Z2295⟩,⟨(R u63 Z3025 63),(R (R Z7133 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4036,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1371,(R Z5020 u76 76),Z1371,Z1371⟩,⟨(R u49 Z2515 49),(R (R Z6194 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R (R Z7332 u28 28) u94 94),Z3208,Z3208⟩⟩,⟨⟨Z704,Z4340,Z704,Z704⟩,⟨Z1786,Z5183,Z1786,Z1786⟩,⟨Z2678,(R (R Z6738 u34 34) u98 98),Z2678,Z2678⟩,⟨Z3352,Z7609,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,Z7794,(R u65 Z129 65)⟩,⟨Z963,Z4720,Z963,Z963⟩,⟨(R Z2107 u42 42),Z5505,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6971 u28 28) u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1264,Z4900,Z1264,Z1264⟩,⟨Z2343,Z5784,Z2343,Z2343⟩,⟨Z3085,(R Z7197 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z519 15),(R Z4098 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5056 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),(R (R Z6412 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3235 63),(R (R Z7354 u34 34) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4408,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1814,(R Z5223 u84 84),Z1814,Z1814⟩,⟨(R u49 Z2713 49),(R Z6768 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3417,(R (R (R Z7643 u28 28) u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z165,Z3699,Z165,Z165⟩,⟨(R Z1044 u22 22),(R Z4750 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5573,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z2961,(R (R Z6998 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3874,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1296,(R (R Z4929 u76 76) u84 84),Z1296,Z1296⟩,⟨(R u106 Z2375 106),Z5857,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3120 u108 108),(R (R (R Z7238 u34 34) u94 94) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,⟨(R Z1496 u94 94),Z5101,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2576 113),(R (R Z6540 u34 34) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3259 127),(R Z7435 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4494,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R Z5255 u84 84),Z1897,Z1897⟩,⟨(R Z2775 u22 22),Z6817,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3489,(R (R (R Z7689 u34 34) u94 94) u98 98),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41375 ok41375)
