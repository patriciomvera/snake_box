import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s22598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530458210348) (lf 57349) (lf 57349)) (node (lf 1433773) (lf 119858847760436) (lf 1433773) (lf 1433773)) (node (lf 66526426865737) (lf 111059801817096) (lf 66526426865737) (lf 66526426865737)) (lf 114248065300118170422165562)) (node (node (lf 11476885643) (lf 1597560) (lf 11476885643) (lf 11476885643)) (node (lf 8120639541) (lf 15033172052) (lf 8120639541) (lf 8120639541)) (node (lf 140752589668572) (lf 945837291514511380) (lf 140752589668572) (lf 140752589668572)) (lf 17248952545)) (node (node (lf 810733704834072708) (lf 1008885487811330064) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 113812943986823) (lf 107758515421196) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957033582792) (lf 127556905664586) (lf 131957033582792) (lf 131957033582792)) (lf 3260743)) (node (node (lf 1826971) (lf 819749695819005996) (lf 1826971) (lf 1826971)) (node (lf 131956429406408) (lf 122607492595762) (lf 131956429406408) (lf 131956429406408)) (node (lf 17248952553) (lf 9003002015344788996178) (lf 17248952553) (lf 17248952553)) (lf 3375481))) (node (node (node (lf 1597579) (lf 981891933230809140) (lf 1597579) (lf 1597579)) (node (lf 133602945179827) (lf 12214501430) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407855819) (lf 9932275724) (lf 138003407855819) (lf 138003407855819)) (lf 68727329235005)) (node (node (lf 9731956871) (lf 123158389522528) (lf 9731956871) (lf 9731956871)) (node (lf 137451504222362) (lf 16107110512) (lf 137451504222362) (lf 137451504222362)) (node (lf 1990891) (lf 127554489745446) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 12416376981) (lf 8855247889082935050268) (lf 12416376981) (lf 12416376981)) (node (lf 57729259986953) (lf 891794096455729172) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 9002776811174164250662) (lf 1941613) (lf 1941613)) (lf 3227987)) (node (node (lf 6912663591) (lf 11543412780) (lf 6912663591) (lf 6912663591)) (node (lf 1089990970954113218) (lf 1004423676336767044) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9224480056519836713138) (lf 3383707))) (node (node (node (lf 4764803079) (lf 1080963977066709046) (lf 4764803079) (lf 4764803079)) (node (lf 64325524332597) (lf 117661166649416) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057749) (lf 5906071564) (lf 68725987057749) (lf 68725987057749)) (lf 1139548161054703836)) (node (node (lf 1224996691971768328) (lf 8264916043329066860560) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 2097336) (lf 1080987063388209236) (lf 2097336) (lf 2097336)) (node (lf 15638241477) (lf 127555295051826) (lf 15638241477) (lf 15638241477)) (lf 3375401)) (node (node (lf 12550627475) (lf 123155772080156) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 14966669354) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211047) (lf 107758045659196) (lf 7584211047) (lf 7584211047)) (lf 3277149)) (node (node (lf 90068884478223274941366282) (lf 9298167914032467279916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672078421) (lf 1004423676739420234) (lf 64327672078421) (lf 64327672078421)) (lf 138554908754148) (lf 1080971122617221136))) (node (node (node (lf 1140924421) (lf 13423370312) (lf 1140924421) (lf 1140924421)) (node (lf 93696104730989123407757334) (lf 8265123239698251857992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295900) (lf 9932603412) (lf 138553499295900) (lf 138553499295900)) (lf 2105567)) (node (node (lf 14161436819) (lf 100065222246416) (lf 14161436819) (lf 14161436819)) (node (lf 125907571875973) (lf 1004410478170505224) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 14093533244) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 120956816408724) (lf 6641611587432091074604) (lf 120956816408724) (lf 120956816408724)) (node (lf 12322920488879339913230) (lf 14764728412) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 945863679793578052) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309933)) (node (node (lf 59926403964941) (lf 9298086850338686091310) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211661586583) (lf 1099000919389798492) (lf 118211661586583) (lf 118211661586583)) (lf 1112522164304265398) (lf 1008895937198424092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213927415852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1974447) (lf 138550545711156) (lf 1974447) (lf 1974447)) (node (lf 12691900407449987498068) (lf 127552476479496) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 16980598971)) (node (node (lf 15944059559947) (lf 1080977173353726030) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515701) (lf 119861129461846) (lf 1515701) (lf 1515701)) (node (lf 942183) (lf 1044916484390453268) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 5838659591) (lf 8855446040869469945872) (lf 5838659591) (lf 5838659591)) (node (lf 118211393151111) (lf 115455096930316) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266891) (lf 134154512400466) (lf 8255266891) (lf 8255266891)) (lf 3195211)) (node (node (lf 2214830097) (lf 102266124582956) (lf 2214830097) (lf 2214830097)) (node (lf 1080987069697294480) (lf 6376063036) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7852679251) (lf 1099008059235991640) (lf 7852679251) (lf 7852679251)) (lf 3473785))) (node (node (node (lf 1089541) (lf 1080962877555081268) (lf 1089541) (lf 1089541)) (node (lf 8929061901273753084066) (lf 12214796342) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675210) (lf 12348489740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672121417788)) (node (node (lf 13892706443) (lf 1135039058432458864) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860085) (lf 1008919572671791182) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 11408998442) (lf 1990819) (lf 1990819)) (lf 3457297)) (node (node (lf 10067542152) (lf 819740899725983772) (lf 10067542152) (lf 10067542152)) (node (lf 57730333745161) (lf 945837291984273428) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091627) (lf 1044926379995103270) (lf 139104396091627) (lf 139104396091627)) (lf 3424597)) (node (node (lf 1035923583015338118) (lf 131952938975276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 909835982755938374) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727597867093) (lf 734172510832263184))) (node (node (node (lf 9597689991) (lf 1135007172595253302) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 13422755912) (lf 101716973740181) (lf 101716973740181)) (node (lf 12839492374438441861204) (lf 990907372917112844) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1056879)) (node (node (lf 5570207763) (lf 95667175669776) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 1135039055815114836) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 107764488110136) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3522857)) (node (node (lf 14698373275) (lf 7896134290838605381660) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691862294538) (lf 778300) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449927727) (lf 108857557303356) (lf 7449927727) (lf 7449927727)) (lf 3440993)) (node (node (lf 129204361732267) (lf 810743596075876398) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327403610133) (lf 115455096979538) (lf 64327403610133) (lf 64327403610133)) (lf 1135041812513980596) (lf 878296495806578716))) (node (node (node (lf 13490004103) (lf 13826023502) (lf 13490004103) (lf 13490004103)) (node (lf 101717107859607) (lf 1008916275747618888) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 9932832788) (lf 778327) (lf 778327)) (lf 2023663)) (node (node (lf 10182981046450943836164) (lf 9297978747454954586128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1026930679425286276) (lf 945830694914506760) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032805) (lf 15838576700) (lf 8121032805) (lf 8121032805)) (lf 3359035)) (node (node (lf 270363) (lf 7895990184446622285868) (lf 270363) (lf 270363)) (node (lf 16040714439) (lf 15838576735) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723048) (lf 990899676335767620) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408241)) (node (node (lf 1433647) (lf 7896026217641687826484) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 74772696367112) (lf 999917328870719638) (lf 999917328870719638)) (lf 66528305946681) (lf 1134996726765027356)))) (node (node (node (node (lf 1335429) (lf 13087653934) (lf 1335429) (lf 1335429)) (node (lf 1974417) (lf 1135006070466052148) (lf 1974417) (lf 1974417)) (node (lf 51133398278219) (lf 8560036922513145774088) (lf 51133398278219) (lf 51133398278219)) (lf 16846250171)) (node (node (lf 9887652997285959254020) (lf 13087211604) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 94905178124558541550600218) (lf 138552827412566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 97867675353126) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 1499287) (lf 6641602571436743295004) (lf 1499287) (lf 1499287)) (node (lf 8486466154191170060422) (lf 127550328922124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 16375513176) (lf 15906726091) (lf 15906726091)) (lf 3342667)) (node (node (lf 352291) (lf 109962706092076) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 1004411581708681284) (lf 63228026216531) (lf 63228026216531)) (lf 16846332147) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1135014320561684532) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 100063611879478) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 720908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719085)) (node (node (lf 7600842263877932630150) (lf 6641530507245635469328) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661785629) (lf 8265123242996786741326) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 129753781469226) (lf 7315726437) (lf 7315726437)) (lf 3326229)) (node (node (lf 1946378259) (lf 8265042150715703230492) (lf 1946378259) (lf 1946378259)) (node (lf 15638012103) (lf 990873288258060308) (lf 15638012103) (lf 15638012103)) (node (lf 139104127590573) (lf 990893079265771576) (lf 139104127590573) (lf 139104127590573)) (lf 3178841)) (node (node (lf 7046897703) (lf 9298086849239174463532) (lf 7046897703) (lf 7046897703)) (node (lf 48933972369429) (lf 1004423676470984774) (lf 48933972369429) (lf 48933972369429)) (lf 68727329169461) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 927848738104918074) (lf 11208351879) (lf 11208351879)) (node (lf 101167217918100) (lf 981894675970031688) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709890977949) (lf 127550328864780) (lf 123709890977949) (lf 123709890977949)) (lf 1007711)) (node (node (lf 10134659219) (lf 6862999522521609830416) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 1008926171352268890) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 12348751928) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 33537050976269) (lf 85769960718364) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509461643) (lf 13288333382) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 1098993765584617532) (lf 16175194287) (lf 16175194287)) (lf 3162467)) (node (node (lf 6862972516324592599178) (lf 900815588623450158) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135043605) (lf 1062964968028889170) (lf 64327135043605) (lf 64327135043605)) (lf 8121147447) (lf 819744752848519196))) (node (node (node (lf 1138699) (lf 14362894422) (lf 1138699) (lf 1138699)) (node (lf 1107986675685277862) (lf 117661569302606) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827031) (lf 134150351650836) (lf 1827031) (lf 1827031)) (lf 8658067569)) (node (node (lf 10182981059645553156100) (lf 900799098364952592) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 47834057990151) (lf 122605478772748) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032777) (lf 13154058308) (lf 8121032777) (lf 8121032777)) (lf 3195205)) (node (node (lf 221207) (lf 98967589650476) (lf 221207) (lf 221207)) (node (lf 15101190345) (lf 91265841168422) (lf 15101190345) (lf 15101190345)) (node (lf 16175194349) (lf 9003002007648207601732) (lf 16175194349) (lf 16175194349)) (lf 3506545)) (node (node (lf 11745452199) (lf 900818887158333492) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 8559955857719852957704) (lf 53332287348821) (lf 53332287348821)) (lf 113643749955258445950943288) (lf 819749701120606252)))) (node (node (node (node (lf 1335431) (lf 878304193998700596) (lf 1335431) (lf 1335431)) (node (lf 30240126951443) (lf 109963377180726) (lf 30240126951443) (lf 30240126951443)) (node (lf 138003542139091) (lf 882780299661443080) (lf 138003542139091) (lf 138003542139091)) (lf 68727732084845)) (node (node (lf 5301723147) (lf 1080983770423492698) (lf 5301723147) (lf 5301723147)) (node (lf 138001260044443) (lf 138553095848026) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 111061815083046) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 12282159239) (lf 783712102706954268) (lf 12282159239) (lf 12282159239)) (node (lf 57729259987013) (lf 1004396185324437524) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 129757942218856) (lf 16846250187) (lf 16846250187)) (lf 3490127)) (node (node (lf 1466531) (lf 8265042159511796252716) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 1004418178778546244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880243) (lf 3416479))) (node (node (node (lf 13221666949) (lf 927848737836482614) (lf 13221666949) (lf 13221666949)) (node (lf 33538661834773) (lf 123157785346106) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 16375513100) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345131228)) (node (node (lf 10035172900632860393480) (lf 6641602564839673528336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 516155) (lf 117655797940308) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 108863597101106) (lf 7315693637) (lf 7315693637)) (lf 3490077)) (node (node (lf 10537361555) (lf 113260167282716) (lf 10537361555) (lf 10537361555)) (node (lf 13490495625) (lf 1099000914557960212) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399415980) (lf 8707854095871248138296) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3359067)) (node (node (lf 1333122668064718856) (lf 1135001672419541036) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 64327135158341) (lf 1004418179181199434) (lf 64327135158341) (lf 64327135158341)) (lf 112434676543674628493180980) (lf 107212048072720))) (node (node (node (lf 13356032135) (lf 102265521111098) (lf 13356032135) (lf 13356032135)) (node (lf 134152768102548) (lf 1135017065582329928) (lf 134152768102548) (lf 134152768102548)) (node (lf 123160135155868) (lf 91269397528596) (lf 123160135155868) (lf 123160135155868)) (lf 115457138689183988937637950)) (node (node (lf 12013723795) (lf 810727103401459728) (lf 12013723795) (lf 12013723795)) (node (lf 11953868501719538221060) (lf 1004384089891045384) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257831) (lf 134152767569976) (lf 15638257831) (lf 15638257831)) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 9298167905236374257692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173196812426) (lf 14093639762) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 1098999263142838332) (lf 16040911023) (lf 16040911023)) (lf 3309929)) (node (node (lf 8633913991695749628042) (lf 123156980039726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151174) (lf 127550328922200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577880247) (lf 10469531676))) (node (node (node (lf 5033271307) (lf 16107462768) (lf 5033271307) (lf 5033271307)) (node (lf 1515577) (lf 13825409102) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095537184) (lf 7748515297854340235284) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8657969249)) (node (node (lf 10537312389) (lf 131951059927056) (lf 10537312389) (lf 10537312389)) (node (lf 98531217821732469624815622) (lf 93464864047116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 13288276038) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342661)) (node (node (lf 778255) (lf 9297969755648862617644) (lf 778255) (lf 778255)) (node (lf 15101190289) (lf 93464864423978) (lf 15101190289) (lf 15101190289)) (node (lf 16175177961) (lf 990907372917162066) (lf 16175177961) (lf 16175177961)) (lf 3277173)) (node (node (lf 16040452263) (lf 9298059832039456702516) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 101164197019656) (lf 66526963769431) (lf 66526963769431)) (lf 113643749955257345633878072) (lf 13087637548))))) (node (node (node (node (node (lf 155653) (lf 1080958479508570156) (lf 155653) (lf 155653)) (node (lf 11745468561) (lf 123157382692916) (lf 11745468561) (lf 11745468561)) (node (lf 66526963769417) (lf 115457848393736) (lf 66526963769417) (lf 66526963769417)) (lf 16980599027)) (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (node (lf 12416639157) (lf 16107044948) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 8117513229723985657876) (lf 843877) (lf 843877)) (lf 2105585)) (node (node (lf 1237015) (lf 79172890951696) (lf 1237015) (lf 1237015)) (node (lf 127008023060679) (lf 108858027065356) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957033566408) (lf 134153975529546) (lf 131957033566408) (lf 131957033566408)) (lf 3293511)) (node (node (lf 1237135) (lf 8264961094718503436332) (lf 1237135) (lf 1237135)) (node (lf 123159128375440) (lf 909828286174543928) (lf 123159128375440) (lf 123159128375440)) (node (lf 1974505) (lf 9003074072938827055186) (lf 1974505) (lf 1974505)) (lf 3408249))) (node (node (node (lf 1335443) (lf 1008905283517022260) (lf 1335443) (lf 1335443)) (node (lf 102816485367955) (lf 117659958689846) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410684874907) (lf 81369766199308) (lf 120410684874907) (lf 120410684874907)) (lf 68726792364093)) (node (node (lf 11745239183) (lf 1135030262339436640) (lf 11745239183) (lf 11745239183)) (node (lf 1126002723126591642) (lf 138554572243056) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925315) (lf 129753513033766) (lf 1925315) (lf 1925315)) (lf 3326221)) (node (node (lf 12416376969) (lf 9297969746852769595420) (lf 12416376969) (lf 12416376969)) (node (lf 57730333745221) (lf 1004411578487455764) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 801731997163995174) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 100617059360903) (lf 117659287601196) (lf 100617059360903) (lf 100617059360903)) (node (lf 981902380672499858) (lf 1044942872669577284) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007157) (lf 3473791))) (node (node (node (lf 4764852231) (lf 1080971125167358006) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864341) (lf 119860189937736) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555767837) (lf 107758045659148) (lf 53332555767837) (lf 53332555767837)) (lf 1153060609204256988)) (node (node (lf 1187983) (lf 774698308798349328) (lf 1187983) (lf 1187983)) (node (lf 1597507) (lf 123153356161108) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 129754318340146) (lf 16443613413) (lf 16443613413)) (lf 3424553)) (node (node (lf 14698111123) (lf 131951865233436) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694914) (lf 14966734898) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 990899676335603772) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 90068884532266470469812234) (lf 1135001672419835948) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133264076821) (lf 1044946171204460618) (lf 51133264076821) (lf 51133264076821)) (lf 1135041812513980596) (lf 107212048367632))) (node (node (node (lf 4899086345) (lf 109962102210632) (lf 4899086345) (lf 4899086345)) (node (lf 101717107957927) (lf 8855419050058031251528) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 2056439)) (node (node (lf 1220629) (lf 819734302656217104) (lf 1220629) (lf 1220629)) (node (lf 125357748953282) (lf 891787499385962504) (lf 125357748953282) (lf 125357748953282)) (node (lf 15503777959) (lf 720956) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 120956816408724) (lf 6862972516317008347180) (lf 120956816408724) (lf 120956816408724)) (node (lf 13893198023) (lf 14967079004) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 8117513256112264724548) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342701)) (node (node (lf 59927477723149) (lf 7379517383576880857140) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164759) (lf 9126903816) (lf 135804116164759) (lf 135804116164759)) (lf 66528440295513) (lf 1008913529384468508)))) (node (node (node (node (lf 1106053) (lf 1135001675037114412) (lf 1106053) (lf 1106053)) (node (lf 16174669969) (lf 963869282075836468) (lf 16174669969) (lf 16174669969)) (node (lf 12691900403601495457864) (lf 129751499767816) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 16846315739)) (node (node (lf 15944059559941) (lf 1135020368882270286) (lf 15944059559941) (lf 15944059559941)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1098959680724205588) (lf 942187) (lf 942187)) (lf 3195139)) (node (node (lf 5838921751) (lf 9298167898639304491024) (lf 5838921751) (lf 5838921751)) (node (lf 8486466157489772093634) (lf 122609640030220) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 14764703832) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 6509830173) (lf 837764094328520748) (lf 6509830173) (lf 6509830173)) (node (lf 131956429357200) (lf 120952655151164) (lf 131956429357200) (lf 131956429357200)) (node (lf 7852679219) (lf 8707908158857985982556) (lf 7852679219) (lf 7852679219)) (lf 3506553))) (node (node (node (lf 872488965) (lf 1080962874132160564) (lf 872488965) (lf 872488965)) (node (lf 8929043885775664726162) (lf 138550679928886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191345281055680184474) (lf 491532) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067245805)) (node (node (lf 11745222791) (lf 1135039060579942512) (lf 11745222791) (lf 11745222791)) (node (lf 33539064438813) (lf 113257751412814) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 11409227818) (lf 1597603) (lf 1597603)) (lf 3490065)) (node (node (lf 12349259924) (lf 9297978754052024352796) (lf 12349259924) (lf 12349259924)) (node (lf 12101532535098123534344) (lf 1004418175557320724) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 139104127639725) (lf 9003001993354556440618) (lf 139104127639725) (lf 139104127639725)) (lf 3408215)) (node (node (lf 1035927981061849222) (lf 11543707692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51133264076883) (lf 1004413780866187334) (lf 51133264076883) (lf 51133264076883)) (lf 68727597867061) (lf 878287698908119056))) (node (node (node (lf 10134560903) (lf 1135014320695902262) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 138551887888456) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839366271999406669852) (lf 1044950569250865164) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1056863)) (node (node (lf 5570224147) (lf 7895990169053459496976) (lf 5570224147) (lf 5570224147)) (node (lf 680003) (lf 138546787582036) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 108863999754296) (lf 1892455) (lf 1892455)) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 981870486714220572) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233317385788735498) (lf 1826876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 1044943972181000252) (lf 7449731119) (lf 7449731119)) (lf 3473761)) (node (node (lf 102815948431499) (lf 9297969756748374245422) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045637) (lf 122609640079442) (lf 64327672045637) (lf 64327672045637)) (lf 138554908639412) (lf 878297595318222876))) (node (node (node (lf 13490004101) (lf 688163) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669479) (lf 9298167929425630068808) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 120956211920916) (lf 778319) (lf 778319)) (lf 2023647)) (node (node (lf 10182981059645553156114) (lf 837748701165731856) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 125357547602052) (lf 74773166751752) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642313) (lf 16375513148) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 270359) (lf 6715425585324827770924) (lf 270359) (lf 270359)) (node (lf 13893165199) (lf 15839518828) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200706664) (lf 1044942872669519940) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3441009)) (node (node (lf 11142112669538808283150) (lf 8264961099116549947444) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1108007568553951382) (lf 1044909887320064008) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926621024345) (lf 1135014318951071772)))) (node (node (node (node (lf 1597573) (lf 819754099167117364) (lf 1597573) (lf 1597573)) (node (lf 131953073684624) (lf 8265105214304626065460) (lf 131953073684624) (lf 131953073684624)) (node (lf 67626206978123) (lf 882780298319200264) (lf 67626206978123) (lf 67626206978123)) (lf 16846119099)) (node (node (lf 1171471) (lf 138551552344148) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 123159932829786) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 101166210285606) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 1761431) (lf 94568469331996) (lf 1761431) (lf 1761431)) (node (lf 8486466157489704943750) (lf 9932890132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 127558113624156) (lf 15906726059) (lf 15906726059)) (lf 3359055)) (node (node (lf 417827) (lf 900814489111822380) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 909834883244310596) (lf 50033618214931) (lf 50033618214931)) (lf 16443662547) (lf 3309947))) (node (node (node (lf 4630683653) (lf 837769597188259894) (lf 4630683653) (lf 4630683653)) (node (lf 33538930286643) (lf 1135007169977974838) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810525) (lf 14764703756) (lf 1810525) (lf 1810525)) (lf 141304224719069)) (node (node (lf 1187857) (lf 7379400270195359711248) (lf 1187857) (lf 1187857)) (node (lf 68723570810925) (lf 981902372551442516) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 101167015591986) (lf 7852597349) (lf 7852597349)) (lf 3375389)) (node (node (lf 3959660571) (lf 8855337961075482624028) (lf 3959660571) (lf 3959660571)) (node (lf 13490512009) (lf 1004423673115541524) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399416036) (lf 1044936275599523896) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211609)) (node (node (lf 7046750217) (lf 963864884029325356) (lf 7046750217) (lf 7046750217)) (node (lf 51132995625029) (lf 1044943972181205062) (lf 51132995625029) (lf 51132995625029)) (lf 112434676557187077582389332) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 1008908582051905594) (lf 13355835527) (lf 13355835527)) (node (lf 134152768102578) (lf 1008916274136907848) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053766813) (lf 134148203937804) (lf 139103053766813) (lf 139103053766813)) (lf 974959)) (node (node (lf 10403094675) (lf 7379508356586416799760) (lf 10403094675) (lf 10403094675)) (node (lf 1728707) (lf 1135039055815180400) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 120958627840056) (lf 16040927463) (lf 16040927463)) (lf 3440943)) (node (node (lf 51129237020685) (lf 1134992876326518812) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173398212802) (lf 14966898758) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 120952453791804) (lf 16040943823) (lf 16040943823)) (lf 3309923)) (node (node (lf 8633913991695816810658) (lf 9298059828740921819182) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102762974726248130400632852) (lf 1099000918718709842) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798647) (lf 878301993364799516))) (node (node (node (lf 1006739467) (lf 14631329882) (lf 1006739467) (lf 1006739467)) (node (lf 1107986675685277846) (lf 119860592590926) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827023) (lf 882786895388966932) (lf 1827023) (lf 1827023)) (lf 8658067553)) (node (node (lf 10537312403) (lf 113259361976336) (lf 10537312403) (lf 10537312403)) (node (lf 98531217821735768226848834) (lf 778252) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487820872) (lf 127556503011396) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227973)) (node (node (lf 221199) (lf 810742496564248620) (lf 221199) (lf 221199)) (node (lf 16174932169) (lf 93464864194602) (lf 16174932169) (lf 16174932169)) (node (lf 16175194345) (lf 9003074065242245660740) (lf 16175194345) (lf 16175194345)) (lf 3539313)) (node (node (lf 11745452175) (lf 7896107282434980642868) (lf 11745452175) (lf 11745452175)) (node (lf 48934106603593) (lf 91268592222216) (lf 48934106603593) (lf 48934106603593)) (lf 113643749955258445950812216) (lf 878301994438541356)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 900819986669961270) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439131) (lf 891787498916200456) (lf 121510733439131) (lf 121510733439131)) (lf 68727732084797)) (node (node (lf 5301723143) (lf 1080987066810892384) (lf 5301723143) (lf 5301723143)) (node (lf 102816283967642) (lf 131956428636256) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990887) (lf 115459861659686) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 14429642887) (lf 6715425576528734748700) (lf 14429642887) (lf 14429642887)) (node (lf 40136939708425) (lf 122605479100436) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 134155988795496) (lf 16846250155) (lf 16846250155)) (lf 3539279)) (node (node (lf 1368103) (lf 900814491527741484) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 107758515585092) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846315731) (lf 3506557))) (node (node (node (lf 107762072748165) (lf 981884785264377910) (lf 107762072748165) (lf 107762072748165)) (node (lf 64325524299827) (lf 131953878499386) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605909) (lf 891803990382395404) (lf 68725718605909) (lf 68725718605909)) (lf 1153060609606975724)) (node (node (lf 1224988445433233416) (lf 7379472327789397770256) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516151) (lf 1135024762163740756) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 111062620389426) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 10537361547) (lf 10469670940) (lf 10537361547) (lf 10537361547)) (node (lf 15638012041) (lf 11140849702) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413930598572) (lf 9003002001051137835064) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3391835)) (node (node (lf 162734700691464) (lf 8265105209906579554348) (lf 162734700691464) (lf 162734700691464)) (node (lf 46734814781461) (lf 111057050468426) (lf 46734814781461) (lf 46734814781461)) (lf 112434676557187076642734132) (lf 981891930814890000))) (node (node (node (lf 7305658333200028598407) (lf 1135009371618508858) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 8043744296414825070664) (lf 1499191) (lf 1499191)) (node (lf 1135030266232520860) (lf 93468420816916) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105595)) (node (node (lf 14161207443) (lf 7896017190651223769104) (lf 14161207443) (lf 14161207443)) (node (lf 11953940559313576148996) (lf 9127583752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 13153894460) (lf 16040911047) (lf 16040911047)) (lf 3227955)) (node (node (lf 85837127663781805736280076) (lf 1080949680529866780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8634058124478159274122) (lf 14966997074) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1099005860212703292) (lf 16040714415) (lf 16040714415)) (lf 3178861)) (node (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 129749620613208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781975) (lf 13087506460))) (node (node (node (lf 5033517067) (lf 16107724912) (lf 5033517067) (lf 5033517067)) (node (lf 3825655861) (lf 138552290541646) (lf 3825655861) (lf 3825655861)) (node (lf 12987084341976450695200) (lf 882786896731209748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249050865)) (node (node (lf 12147990677) (lf 9664659472) (lf 12147990677) (lf 12147990677)) (node (lf 98531217821735768159698950) (lf 101161445556236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582820) (lf 127556637229126) (lf 131957033582820) (lf 131957033582820)) (lf 3162439)) (node (node (lf 86441664369572614215221262) (lf 6863008545114027376684) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16175079625) (lf 1044928579018416170) (lf 16175079625) (lf 16175079625)) (node (lf 17248952557) (lf 1044950569250914386) (lf 17248952557) (lf 17248952557)) (lf 3309941)) (node (node (lf 131403384971407) (lf 113261777895476) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882121) (lf 9127297032) (lf 66526426882121) (lf 66526426882121)) (lf 8389615707) (lf 927848737165393964))))) (node (node (node (node (node (lf 90119) (lf 1080971124496269356) (lf 90119) (lf 90119)) (node (lf 16174669997) (lf 131953475846196) (lf 16174669997) (lf 16174669997)) (node (lf 103972048137830297584173128) (lf 9127526408) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 16980599019)) (node (node (lf 13624500363) (lf 16913031292) (lf 13624500363) (lf 13624500363)) (node (lf 12416639157) (lf 983124) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 9002956945263654748180) (lf 876645) (lf 876645)) (lf 2105569)) (node (node (lf 3691175955) (lf 1134986279256752144) (lf 3691175955) (lf 3691175955)) (node (lf 118210990497927) (lf 122608834625548) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 14093582418) (lf 7315742795) (lf 7315742795)) (lf 3424585)) (node (node (lf 1826967) (lf 819749698234925100) (lf 1826967) (lf 1826967)) (node (lf 131955221397648) (lf 107758515421244) (lf 131955221397648) (lf 131955221397648)) (node (lf 1990771) (lf 1098999263142838360) (lf 1990771) (lf 1990771)) (lf 3424633))) (node (node (node (lf 1597587) (lf 1008913530995081268) (lf 1597587) (lf 1597587)) (node (lf 102816619585683) (lf 123157516910646) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855771) (lf 11140382732) (lf 138003407855771) (lf 138003407855771)) (lf 114852675792889672658419804)) (node (node (lf 13892722831) (lf 1135030264486920288) (lf 13892722831) (lf 13892722831)) (node (lf 33539064504365) (lf 16912449656) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925283) (lf 134151559610406) (lf 1925283) (lf 1925283)) (lf 3375377)) (node (node (lf 12416360585) (lf 7379517370382741323804) (lf 12416360585) (lf 12416360585)) (node (lf 48933166948361) (lf 909808494965243924) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429734148749317144620) (lf 828753596807315494) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293523)) (node (node (lf 819750800901554310) (lf 119858310889516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089988771729391762) (lf 1062957271447494724) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528306159669) (lf 3506559))) (node (node (node (lf 4764917767) (lf 100066497855542) (lf 4764917767) (lf 4764917767)) (node (lf 64325524299797) (lf 123158724870216) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057693) (lf 1044942872669356044) (lf 68725987057693) (lf 68725987057693)) (lf 1056891)) (node (node (lf 1187977) (lf 9297933711458680799248) (lf 1187977) (lf 1187977)) (node (lf 565315) (lf 1135030259721961556) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 134152364916786) (lf 15906676933) (lf 15906676933)) (lf 3457321)) (node (node (lf 12550627467) (lf 10469965852) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500754599946) (lf 12348809272) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 1044942872669356092) (lf 7584210991) (lf 7584210991)) (lf 3375457)) (node (node (lf 102816082665643) (lf 7379508373079091216430) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327403610181) (lf 1062960569982378058) (lf 64327403610181) (lf 64327403610181)) (lf 138554908754100) (lf 1134996725959720976))) (node (node (node (lf 9740205138888510980100) (lf 1135017068199903304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101717107957911) (lf 981894677983346760) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 111060607123476) (lf 794719) (lf 794719)) (lf 2056431)) (node (node (lf 29139004465171) (lf 7896026197850478526480) (lf 29139004465171) (lf 29139004465171)) (node (lf 109964384813188) (lf 909801897895477256) (lf 109964384813188) (lf 109964384813188)) (node (lf 1908841) (lf 14764703804) (lf 1908841) (lf 1908841)) (lf 3473719)) (node (node (lf 14765236378) (lf 95669054717996) (lf 14765236378) (lf 14765236378)) (node (lf 16040714443) (lf 15570108511) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171752) (lf 8707809066472044118084) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3285391)) (node (node (lf 15906218155) (lf 100067638165556) (lf 15906218155) (lf 15906218155)) (node (lf 135804116066455) (lf 747672307484426248) (lf 135804116066455) (lf 135804116066455)) (lf 66528306077785) (lf 1080953531236483100)))) (node (node (node (node (lf 1138821) (lf 1135014320024813612) (lf 1138821) (lf 1138821)) (node (lf 1417361) (lf 1008905279020630068) (lf 1417361) (lf 1417361)) (node (lf 12691900407449987498056) (lf 134149546344456) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 16846315707)) (node (node (lf 24740957921293) (lf 117653516222499) (lf 24740957921293) (lf 24740957921293)) (node (lf 33539064487979) (lf 131955757547606) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 9003001981259928535060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 1237139) (lf 1080943083460100112) (lf 1237139) (lf 1237139)) (node (lf 7896134315035445444742) (lf 6376062988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 15570108504) (lf 16040960235) (lf 16040960235)) (lf 3260747)) (node (node (lf 6509830161) (lf 8264979109117012951084) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 129749620613180) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 9003074085033454960744) (lf 7718199347) (lf 7718199347)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 1080971125033140276) (lf 4630585349) (lf 4630585349)) (node (lf 8929061900174174208146) (lf 9298086854736732602422) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675162) (lf 13153894412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067245789)) (node (node (lf 13892706439) (lf 138549404860536) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860077) (lf 8043744299713359953998) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 120957688315946) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522833)) (node (node (lf 12349259912) (lf 102265050841116) (lf 12349259912) (lf 12349259912)) (node (lf 13490512069) (lf 81370236518420) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 9003001997752602951730) (lf 139104396091621) (lf 139104396091621)) (lf 3424599)) (node (node (lf 8486322024707295297670) (lf 138550008840236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972369477) (lf 945864779774967878) (lf 48933972369477) (lf 48933972369477)) (lf 66528306044981) (lf 810737552788455440))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 7896134315027861192776) (lf 134702322573461) (lf 134702322573461)) (node (lf 105181121531399715726983196) (lf 1098993765584617484) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 1007735)) (node (node (lf 5570256915) (lf 9297942718657935556624) (lf 5570256915) (lf 5570256915)) (node (lf 1614019) (lf 8265123247394833252438) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 111063023042616) (lf 7047274567) (lf 7047274567)) (lf 3244331)) (node (node (lf 1286173) (lf 1008892084881096732) (lf 1286173) (lf 1286173)) (node (lf 129207314800843) (lf 13154115652) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 1098989367538040892) (lf 16175194347) (lf 16175194347)) (lf 3490145)) (node (node (lf 129205167038635) (lf 100067235512366) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995510293) (lf 1004423677276291154) (lf 51132995510293) (lf 51132995510293)) (lf 2023543) (lf 810737553593761820))) (node (node (node (lf 13490069641) (lf 1335380) (lf 13490069641) (lf 13490069641)) (node (lf 135801968320663) (lf 1135017065582624840) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 127553281785876) (lf 1843423) (lf 1843423)) (lf 1153058960071049438)) (node (node (lf 10182981059645083369476) (lf 109960827043856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1630279) (lf 1044909887320743944) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 108864805060676) (lf 8121098345) (lf 8121098345)) (lf 3547567)) (node (node (lf 270351) (lf 6862999537914772619308) (lf 270351) (lf 270351)) (node (lf 16040714383) (lf 16375513183) (lf 16040714383) (lf 16040714383)) (node (lf 132507192107241) (lf 1062957271447437380) (lf 132507192107241) (lf 132507192107241)) (lf 3457393)) (node (node (lf 11142328850567594852366) (lf 102266661453876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 81372987424776) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 66527500640313) (lf 810742501865848876)))) (node (node (node (node (lf 1138823) (lf 878301994975412276) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 8855446060660679245876) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 74772696760328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9298289549712696230074)) (node (node (lf 3154255887) (lf 1080981571400237142) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109995) (lf 131956025983066) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 11140562982) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 12282159251) (lf 6641611578635998052380) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 14966489108) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 129757136912476) (lf 16040943819) (lf 16040943819)) (lf 3440975)) (node (node (lf 1368227) (lf 7896107278036934131756) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 1004413780731969604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16443662515) (lf 3375485))) (node (node (node (lf 10000343173) (lf 12215148598) (lf 10000343173) (lf 10000343173)) (node (lf 31339638579221) (lf 113262180548666) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555817045) (lf 15570108428) (lf 53332555817045) (lf 53332555817045)) (lf 141304224653533)) (node (node (lf 9346855575561) (lf 85771570872336) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570810909) (lf 1008923970718318676) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 11945869362) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 6107144219) (lf 900805695434719260) (lf 6107144219) (lf 6107144219)) (node (lf 128106595147913) (lf 1044916484390510612) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368016167084) (lf 1062950674377441336) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277145)) (node (node (lf 7046897673) (lf 1008900880974118956) (lf 7046897673) (lf 7046897673)) (node (lf 64327672045651) (lf 1062958370959122502) (lf 64327672045651) (lf 64327672045651)) (lf 112434676557187077582258228) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 1080966176089964602) (lf 11208417415) (lf 11208417415)) (node (lf 1098979476296319124) (lf 1080973869248577608) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218653) (lf 1098999263142838284) (lf 139103322218653) (lf 139103322218653)) (lf 974943)) (node (node (lf 12013707411) (lf 98965710602256) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 1826879) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 127555697705016) (lf 16577798375) (lf 16577798375)) (lf 3506479)) (node (node (lf 51131384569877) (lf 8855446047466539712540) (lf 51131384569877) (lf 51131384569877)) (node (lf 981897982089117834) (lf 13556768842) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 127550328864828) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 8633859947400709554314) (lf 113261375242286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1761367) (lf 120952655151192) (lf 1761367) (lf 1761367)) (lf 7986667575) (lf 10469269532))) (node (node (node (lf 1812045835) (lf 15033720928) (lf 1812045835) (lf 1812045835)) (node (lf 1107986675685179542) (lf 123159127523406) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843297) (lf 81369766526996) (lf 1843297) (lf 1843297)) (lf 8658034801)) (node (node (lf 12147925139) (lf 9664364560) (lf 12147925139) (lf 12147925139)) (node (lf 98530627489893313900199942) (lf 1826828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 129755526299716) (lf 132506789404873) (lf 132506789404873)) (lf 3260741)) (node (node (lf 778267) (lf 8264952087519248678956) (lf 778267) (lf 778267)) (node (lf 13893181585) (lf 882798991828877354) (lf 13893181585) (lf 13893181585)) (node (lf 1974511) (lf 945864779305205830) (lf 1974511) (lf 1974511)) (lf 3178869)) (node (node (lf 16040452267) (lf 8265042163909842763828) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 93467615510536) (lf 66526426882133) (lf 66526426882133)) (lf 113643491687329514818043960) (lf 837764099630121004)))) (node (node (node (node (lf 1204363) (lf 927848737702264884) (lf 1204363) (lf 1204363)) (node (lf 92487031319405306755432466) (lf 9298059833138968330294) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 9002956938666584981512) (lf 138003542139083) (lf 138003542139083)) (lf 68727329366109)) (node (node (lf 5301985295) (lf 1080987068958376032) (lf 5301985295) (lf 5301985295)) (node (lf 137451504287914) (lf 15033368672) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892547) (lf 11140792358) (lf 1892547) (lf 1892547)) (lf 3178765)) (node (node (lf 14429905047) (lf 98966515908636) (lf 14429905047) (lf 14429905047)) (node (lf 57730333745223) (lf 882786897200971796) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 134156257230956) (lf 15772246187) (lf 15772246187)) (lf 3162451)) (node (node (lf 3691372583) (lf 9298059827641410191404) (lf 3691372583) (lf 3691372583)) (node (lf 102158438020456222074355730) (lf 122608700555332) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846315699) (lf 3539325))) (node (node (node (lf 1105927) (lf 1008906383028650038) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 7896134307331279798330) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398294557) (lf 1044926379994693644) (lf 51133398294557) (lf 51133398294557)) (lf 1153060609606975708)) (node (node (lf 1224996691971784716) (lf 94567664025616) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516143) (lf 1008926169741606996) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 11946098738) (lf 15906709733) (lf 15906709733)) (lf 3440927)) (node (node (lf 12550643867) (lf 117658213859356) (lf 12550643867) (lf 12550643867)) (node (lf 1044945627757707400) (lf 14966636582) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135039063399366828) (lf 9003074058645175894072) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3490139)) (node (node (lf 1400875) (lf 963864886311043116) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 122609103208522) (lf 64327135158293) (lf 64327135158293)) (lf 139104664576181) (lf 1008895936393117712))) (node (node (node (lf 1122313) (lf 1135014320964337722) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 8265105225299742343240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135030266232520860) (lf 97866467393556) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105591)) (node (node (lf 12013756563) (lf 8264952072126085890064) (lf 12013756563) (lf 12013756563)) (node (lf 97926681115941660810297348) (lf 14966390792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 13288128572) (lf 16040911015) (lf 16040911015)) (lf 3309875)) (node (node (lf 121506572230805) (lf 9298239962830412316700) (lf 121506572230805) (lf 121506572230805)) (node (lf 1695823) (lf 778328) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 7453376426261984362564) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397)) (node (node (lf 33538124898317) (lf 11677925422) (lf 33538124898317) (lf 33538124898317)) (node (lf 103367511432038939215052822) (lf 134155384815704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577781943) (lf 927848736091652124))) (node (node (node (lf 11476787339) (lf 983075) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 14362001492) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450662432) (lf 8117450179329202356244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 17249050849)) (node (node (lf 12147925125) (lf 138548129792016) (lf 12147925125) (lf 12147925125)) (node (lf 118211393167559) (lf 122607894986764) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 134153707094086) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211591)) (node (node (lf 1269911) (lf 7379517379178834346028) (lf 1269911) (lf 1269911)) (node (lf 15101141137) (lf 1004410480989077554) (lf 15101141137) (lf 15101141137)) (node (lf 17248952557) (lf 1062964968028831826) (lf 17248952557) (lf 17248952557)) (lf 3342709)) (node (node (lf 131403384938639) (lf 12080283700) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287332425) (lf 107761266884616) (lf 53332287332425) (lf 53332287332425)) (lf 8389615675) (lf 107213927120940))))) (node (node (node (node (node (lf 155655) (lf 94568939716652) (lf 155655) (lf 155655)) (node (lf 1433745) (lf 12080578612) (lf 1433745) (lf 1433745)) (node (lf 12691792317210438565960) (lf 120955406614536) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 16980599003)) (node (node (lf 909820593553129611) (lf 1008919579315667022) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1515703) (lf 16912449620) (lf 1515703) (lf 1515703)) (node (lf 942181) (lf 990873288056700948) (lf 942181) (lf 942181)) (lf 3162371)) (node (node (lf 5838659603) (lf 9298122862643030704144) (lf 5838659603) (lf 5838659603)) (node (lf 127008023109831) (lf 111057050353676) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 127557442535506) (lf 7315742763) (lf 7315742763)) (lf 3162443)) (node (node (lf 122056126677134) (lf 7379535393577343860780) (lf 122056126677134) (lf 122056126677134)) (node (lf 131956429406352) (lf 111057050353724) (lf 131956429406352) (lf 131956429406352)) (node (lf 8255348851) (lf 1099005860212703320) (lf 8255348851) (lf 8255348851)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 1080962874132037667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6863008549520194945170) (lf 131953610063926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003407790235) (lf 11408850956) (lf 138003407790235) (lf 138003407790235)) (lf 114852675792889672658288700)) (node (node (lf 11745222795) (lf 131954482544752) (lf 11745222795) (lf 11745222795)) (node (lf 33539064504349) (lf 963883575726997582) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 101166478721066) (lf 1990851) (lf 1990851)) (lf 3408145)) (node (node (lf 101165137297544) (lf 100066027552796) (lf 101165137297544) (lf 101165137297544)) (node (lf 57729259970569) (lf 1004413777510744084) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590572) (lf 1044926379994873894) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342675)) (node (node (lf 1035927981531652258) (lf 123156845821996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089990970752647314) (lf 1099000917779185732) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 68727329415221) (lf 1597475))) (node (node (node (lf 4765048839) (lf 107214598504502) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950966136882) (lf 131954818023496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718556701) (lf 115454627168268) (lf 68725718556701) (lf 68725718556701)) (lf 1056887)) (node (node (lf 3422724115) (lf 6641611572038928285712) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 131949449314388) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 12348522552) (lf 16443547845) (lf 16443547845)) (lf 3506473)) (node (node (lf 14698111115) (lf 138548935098396) (lf 14698111115) (lf 14698111115)) (node (lf 12175328513094792527882) (lf 14966784056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960495) (lf 1098986069003108412) (lf 7449960495) (lf 7449960495)) (lf 3408225)) (node (node (lf 96218878664843) (lf 98967723868206) (lf 96218878664843) (lf 96218878664843)) (node (lf 48933972254741) (lf 1099000918181838922) (lf 48933972254741) (lf 48933972254741)) (lf 134706416615604) (lf 774708756574732316))) (node (node (node (lf 9731907719) (lf 13825761358) (lf 9731907719) (lf 9731907719)) (node (lf 135802102669491) (lf 8855446071655795523656) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 115458653700116) (lf 778331) (lf 778331)) (lf 2056415)) (node (node (lf 46732801187861) (lf 819734305072136208) (lf 46732801187861) (lf 46732801187861)) (node (lf 1026930679425286276) (lf 1004413776705437704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032807) (lf 15570108476) (lf 8121032807) (lf 8121032807)) (lf 3506487)) (node (node (lf 14765236372) (lf 783720898799976492) (lf 14765236372) (lf 14765236372)) (node (lf 13893197967) (lf 15571083368) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723052) (lf 9002956971651933814852) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3375473)) (node (node (lf 15839109290) (lf 819754093865517108) (lf 15839109290) (lf 15839109290)) (node (lf 1108007568553951430) (lf 882780298318807048) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 66528306077753) (lf 1080971123422527516)))) (node (node (node (node (lf 1204357) (lf 11678277678) (lf 1204357) (lf 1204357)) (node (lf 1974445) (lf 1080962874132299828) (lf 1974445) (lf 1974445)) (node (lf 1794139) (lf 747672308961034248) (lf 1794139) (lf 1794139)) (lf 16846250203)) (node (node (lf 9887652990688889487364) (lf 123158389325908) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 94905178124558541550665754) (lf 14362280022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 93469628776486) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 1237127) (lf 1134986279257047056) (lf 1237127) (lf 1237127)) (node (lf 8486430125394151096454) (lf 14965997580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 15838576728) (lf 16846266603) (lf 16846266603)) (lf 3293515)) (node (node (lf 319523) (lf 837764096744439852) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 891820484734795844) (lf 50033618231379) (lf 50033618231379)) (lf 16577896691) (lf 3187075))) (node (node (node (lf 1409392645) (lf 1135006073083625524) (lf 1409392645) (lf 1409392645)) (node (lf 8929061901273685835922) (lf 963870381587464246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 14093533196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067180253)) (node (node (lf 13892968591) (lf 138551552344184) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860061) (lf 9298122896727891165262) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 127554758180906) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 12349243528) (lf 109961632350236) (lf 12349243528) (lf 12349243528)) (node (lf 110514274869385) (lf 122605479329812) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 101160975827000) (lf 139104396091565) (lf 139104396091565)) (lf 3490135)) (node (node (lf 3825524745) (lf 8043708252224643252268) (lf 3825524745) (lf 3825524745)) (node (lf 64327403610195) (lf 108858027212870) (lf 64327403610195) (lf 64327403610195)) (lf 66528305913909) (lf 837759150552727568))) (node (node (node (lf 13355786375) (lf 13087752250) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025301) (lf 963880277192114248) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218715) (lf 120952453791756) (lf 139103322218715) (lf 139103322218715)) (lf 1007727)) (node (node (lf 5570453523) (lf 6715425569931664982032) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 1080981566367072342) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 115461069619256) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 33537319477261) (lf 1080949679992766492) (lf 33537319477261) (lf 33537319477261)) (node (lf 120410416439435) (lf 14966882372) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 990907372917112892) (lf 16175194319) (lf 16175194319)) (lf 3514795)) (node (node (lf 102816082649227) (lf 109962840309806) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 1044950569250971730) (lf 64327672045589) (lf 64327672045589)) (lf 8121147479) (lf 878300893853155356))) (node (node (node (lf 900799099506311300) (lf 1597524) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 828762948696850582) (lf 13825114190) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827035) (lf 129752305074196) (lf 1827035) (lf 1827035)) (lf 8658067577)) (node (node (lf 83418980840616371454885892) (lf 900799095949033488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 47834058006599) (lf 81370235961356) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161865) (lf 115461874925636) (lf 7584161865) (lf 7584161865)) (lf 3178821)) (node (node (lf 778273) (lf 7379508371979579588652) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 16376389748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 1098986069003272260) (lf 16175194349) (lf 16175194349)) (lf 3482023)) (node (node (lf 11142328850567594819598) (lf 8855274923874838855732) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 6124985639985762959368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113643749955258445950943320) (lf 878300894926897196)))) (node (node (node (node (lf 1204359) (lf 837768497676632116) (lf 1204359) (lf 1204359)) (node (lf 32439284441139) (lf 9298239976024551850036) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 1044909887320457224) (lf 121510733439179) (lf 121510733439179)) (lf 2072701)) (node (node (lf 5301739535) (lf 1008926176385433690) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109979) (lf 14630715482) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 107763280150566) (lf 1876131) (lf 1876131)) (lf 3326211)) (node (node (lf 14429642899) (lf 95667980976156) (lf 14429642899) (lf 14429642899)) (node (lf 48933166964805) (lf 765693306889125908) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 134155183489116) (lf 16040943787) (lf 16040943787)) (lf 3457359)) (node (node (lf 1400995) (lf 8043681230626878980140) (lf 1400995) (lf 1400995)) (node (lf 102157552558725185994768402) (lf 945863680263340100) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577880275) (lf 3391869))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864371) (lf 117660227125306) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057755) (lf 15838576652) (lf 68725987057755) (lf 68725987057755)) (lf 139104664527069)) (node (node (lf 18143082815497) (lf 702640712344371216) (lf 18143082815497) (lf 18143082815497)) (node (lf 68723570745373) (lf 1080981565829988436) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 107764085456946) (lf 7852630117) (lf 7852630117)) (lf 3473693)) (node (node (lf 6107389979) (lf 9298059818845317169180) (lf 6107389979) (lf 6107389979)) (node (lf 15638012101) (lf 1062930883168428052) (lf 15638012101) (lf 15638012101)) (node (lf 1080994218402152620) (lf 1098979471933276216) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342681)) (node (node (lf 162734700691494) (lf 94566053740588) (lf 162734700691494) (lf 162734700691494)) (node (lf 51132995624981) (lf 945866978798223434) (lf 51132995624981) (lf 51132995624981)) (lf 112434528969722038816768052) (lf 927848735286345744))) (node (node (node (lf 13355901063) (lf 1080971125435793466) (lf 13355901063) (lf 13355901063)) (node (lf 134152566751380) (lf 109959216529480) (lf 134152566751380) (lf 134152566751380)) (node (lf 138553499295962) (lf 1099005860212703244) (lf 138553499295962) (lf 138553499295962)) (lf 909407)) (node (node (lf 14161191059) (lf 7600869285471334072336) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 74773166129160) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257863) (lf 129754720993336) (lf 15638257863) (lf 15638257863)) (lf 3522863)) (node (node (lf 51131384569869) (lf 1008892086491807772) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053955576127045770) (lf 14966931530) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 134148203937852) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 8633913990596238000266) (lf 11677630510) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106587207) (lf 122610311200856) (lf 48934106587207) (lf 48934106587207)) (lf 16577880279) (lf 10940022812))) (node (node (node (lf 2885787659) (lf 15033983072) (lf 2885787659) (lf 2885787659)) (node (lf 1107986125593821334) (lf 131955220676686) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12987084341976450695256) (lf 1098959680723976212) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 8658034785)) (node (node (lf 99516339626131) (lf 123154966773776) (lf 99516339626131) (lf 99516339626131)) (node (lf 98531217785703672605851654) (lf 122606686879756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 134153572876356) (lf 132506789388489) (lf 132506789388489)) (lf 3293509)) (node (node (lf 188431) (lf 8855247897879028072492) (lf 188431) (lf 188431)) (node (lf 16175079631) (lf 891806191083634730) (lf 16175079631) (lf 16175079631)) (node (lf 16175177961) (lf 1044943972181147718) (lf 16175177961) (lf 16175177961)) (lf 3195253)) (node (node (lf 11745419407) (lf 8855337974269622157364) (lf 11745419407) (lf 11745419407)) (node (lf 53332287348809) (lf 97865662087176) (lf 53332287348809) (lf 53332287348809)) (lf 113643749955258445145505848) (lf 11544059948)))) (node (node (node (node (lf 1335435) (lf 107214463991860) (lf 1335435) (lf 1335435)) (node (lf 102816619602099) (lf 113261912113206) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733373595) (lf 1044909887320686600) (lf 121510733373595) (lf 121510733373595)) (lf 68727329366077)) (node (node (lf 9731956875) (lf 123156242038880) (lf 9731956875) (lf 9731956875)) (node (lf 137451504287898) (lf 138553498501216) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892515) (lf 120957419880486) (lf 1892515) (lf 1892515)) (lf 3244301)) (node (node (lf 10134659209) (lf 810733700471226396) (lf 10134659209) (lf 10134659209)) (node (lf 48933166964745) (lf 1004410478975811604) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 765703200144965670) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195219)) (node (node (lf 3691307015) (lf 113261241024556) (lf 3691307015) (lf 3691307015)) (node (lf 133605361344659) (lf 990899676537126980) (lf 133605361344659) (lf 133605361344659)) (lf 16309182643) (lf 3359103))) (node (node (node (lf 2617319431) (lf 1008913531129298998) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286613) (lf 13422461000) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 1044932977064558604) (lf 68725718605853) (lf 68725718605853)) (lf 1153060609606910172)) (node (node (lf 1224996691971784712) (lf 7895981161854204739600) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 2105529) (lf 119854821228628) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 120958225186866) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 14698127515) (lf 119857237147676) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 11409285162) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 891820483057057852) (lf 7584211051) (lf 7584211051)) (lf 3178845)) (node (node (lf 32438747504683) (lf 1008900882584829996) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133264076869) (lf 990902975072010314) (lf 51133264076869) (lf 51133264076869)) (lf 139104664461493) (lf 1008913528579162128))) (node (node (node (lf 1140924423) (lf 13423108168) (lf 1140924423) (lf 1140924423)) (node (lf 93696104730989123407855638) (lf 963880279473832008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 101165002326036) (lf 138553297944732) (lf 138553297944732)) (lf 2105583)) (node (node (lf 14161240211) (lf 9297969740255699828752) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 882780300131205128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 13556596796) (lf 16577781959) (lf 16577781959)) (lf 3375413)) (node (node (lf 10537353364) (lf 1134992876326813724) (lf 10537353364) (lf 10537353364)) (node (lf 12322920488879339945998) (lf 1826904) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 891820484265033796) (lf 1974385) (lf 1974385)) (lf 3260781)) (node (node (lf 59927477723179) (lf 138550143057966) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804116164807) (lf 1044956066809110620) (lf 135804116164807) (lf 135804116164807)) (lf 16577650871) (lf 107212853379100))) (node (node (node (lf 13624270987) (lf 1335416) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 14630469716) (lf 8120639543) (lf 8120639543)) (node (lf 17248821469) (lf 9002893894868871446548) (lf 17248821469) (lf 17248821469)) (lf 2105597)) (node (node (lf 99516339626117) (lf 963849490866536464) (lf 99516339626117) (lf 99516339626117)) (node (lf 127007486189767) (lf 6375833612) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541542600) (lf 13556711498) (lf 128108541542600) (lf 128108541542600)) (lf 3227975)) (node (node (lf 1269903) (lf 100067101294636) (lf 1269903) (lf 1269903)) (node (lf 16175079569) (lf 97862910935090) (lf 16175079569) (lf 16175079569)) (node (lf 1974509) (lf 1098993765584666706) (lf 1974509) (lf 1974509)) (lf 3252619)) (node (node (lf 1071952929991475342) (lf 117659824472116) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66526963769429) (lf 108860778528776) (lf 66526963769429) (lf 66526963769429)) (lf 8255135803) (lf 1008900885470511148))))))
set_option maxRecDepth 524288 in
private def p22598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea62cf83a89bb306646ec4deb858e37aa173c2cd05cd369e2298da686df11cc1b741d1832e07420eac19703a9074e0cb81d2885311bc21442e3859a0b8a1adc2d106b50d56168835486a70b441a945cb8332172a1d0c2d3074106ae0ca81aa834f06540d341ad832a06b20ebc19703ad24060cb8900844f0664113422b833208aa1d1c2d3074506960ca81a486230b3c18843ef88e20fba1f6c47107d90fae23883ea845f06641174229833208a2116c199045907660cb81d886270b3c189430f859e0c3a185c2cf06150c36167830c86af0b441ab435985a20d621d3c2d3074d0f9e23883e687d311c41f4448188da1202218c46f086110b6237842c885711bc215442f88de10ba72dc2cf1cf539461698e509c77065c71d44ab8956396a6ebc4711bad37be0cc8dee9d2700e43874e9180a206a2747cda50356136419e4e0781ae03447188e069d1b00cc16e4e8b8936170a361c7870d8539860898e6102511cbe3a7872e8dc71e1c3714dc79b8e086a744c1c505353a1e09e815e8def16dc16e86f70ef53a160638e209d0707cc03e81d49d03057c09f84568a5314a429684ac9cff051c6e84e7d809a016419e41fd8cda07f40c34e7b80b2138c18940ab8156029c01342dd858a0b7273cc49d003606a26cdc1451b35320664083af07920f1463c4c8199020ef41dc8c7a990332041e88d60874b0b4c1d2430382260c0a73bc13302b139d633b8469082a0e3c39c873b0f421e643a2872b1c3605ac1ed4e73897a13fa35dc6ed0d75105609b85ff071e1052738c609053911f6232847c85d300dc1744e6f822209ba736c18b0886119433b8e1b0bde39ae3a487858f0e1e12734c4650316110c23c4bf1982e2fac0a88bf09ccf136427d4e6598fe35bc1d88d669c430b1401980ed1c420b721d2c59f0749398e09d815e860711c42ed830307d939862388da51ca6176c1f64e5f98ee35441dd8d46874b03841d24e5d85a214742564e5b893a006c0d54c0f88da19f42404bef82fa049a5f2cc0f17de05445f24e5981ae0e9a72bce5707660eac6784e579a0a0efc6774e55828a0a82729c04d0355394623784710741393e27084dd0cd9086e0c9821a9c9b0b4c06b83a49c97182414f4e498cfe0b02723c2d3074936563358d949c8b044413a4e43832a13640d34dc1812a0aec2a286791bf215a4368cdc10da1390604a81ee9c7f18241504e3d827a059271dc51d010a075a71cc455071538de33785ab0c4d38d61eb840a85b30b1416c4d7791da24bc04689909abf35dc6b583211abd38a60f08e289aef0c9c18d8d769c6719c43134e3182260faa717c0311c5538b60be81288387064403d81c29c5712e416f4e298972141c162819100ee00c40e186cb05bd1bde3a186f69c4f05f409646af8e861aba712c5810ae619b2711c199021e03640d5849b0455388637c86b18dd61ac270fc499093618526d2c4e31b49387607381589c370ffc23c4e198d0a0b0270bc67f0c7d38563cb87990ed1384e232867908f5384625b861f0a4d383e167847308e20c4a706c07b03811b663c786d89c17269c2918a9e8de333d425b8cf6875303841d4425f8576097a34cc02d05b6019434c86f09c1300b416d4e07859e014c05783129c0b1e843684e038e8e1ad63cc86b49c03044c0964df58ba237d26ffc5691b821c4a6fec6050c0612b20d4c195035136960ca8da4803f14641ab8353003e182c2564969897e13ea465c173017922fe45f8207041a25a245fc8cb040222fa6fdc5450ad137e62a2819d03dd37de25e85110a6d1d363a7874c9beb0aec0ce854503de05dc1304df382220a1c096454d8c2215343364df188de184c33642e780720b9a6f7c59f01c208aa6f6c58f0b8d37ae268804705f11a663c886989bd318742934de78d121bba6f2c2db0a4e378e379875d8efe1d726efc61f0b711b2e6ef86ca9bc3031403747078e0e377e3c786ee9bbb0054006806e9bb7047c0c34dd98b3a184c11640ef877a03240774dd78bbe04741f54dd58e0e1e3c34e4dd38bee1b843d087809ba3181c2164dcb85a2372a6e7c121030d373628285269b97147404283569b93184414e40d181a603440c34dc78db21e3c3ba4dc588e6156c1b7464383be32b2172c2cd05c91906320865b0c8536860cc824d1b411c0e3a187029b6736cc3654dc38cb215a43cf8dc18f421d9a37dc78f0e0d1a2634486fa9b7f1e3c3654dbd803a0402175c4c505d51d5e37e87088e47044c0c346918d221c8a346c68d0ead1bf634686fc9b771c2c3bf87209b730b341744db7859a0baa6dac5270e0e36ce3c7875a9b6319c42b4470f859a131c17546db81aa040234ac6950e1d1b3636d877f0d9936be06b81009b5b03046d5c74b0d531dbc354453d822e046c01345398a7a124429c4115823204540134da9821e04340134da78c0e04fc2164da580b206aa6d1c6e90f421e52480c07d03e607622e5c24901aa08aa05cc08d017117162e584930b8923fe481890107f223fa6d0c0d50b2a08aa6cfc17d02c93676088812c9b2b05740c34d9382fe059260dc319064e0c8c60d4d919b22364c6ca8cea9b37196c0e582a09b2336441208233198936661c788709b2f196c09e829e9b2b08dc65a4d4d85a60b446a68d511ab210444394d93998e364666c823b1965363e0288055030d320e1d683bf1905) (q (ReplayFast.packedGroup 6 0x147404281d89ebb08c41144f5b801e36da7acc49906ad3d5e0058db69eab12cc11e8f5489130be424483988d171bf43454f558b163d127a9c0fb08b13d461eb8ab89e9f13341794f4d86460b6a7a5c04f06213d2603c80909e8f15e429c4f458bca0f242db4f43866e0b8a7a0c4c105c53cfe070859f045d3cf628885329e7701dc0484f398c6e171279bc321099a010417c42e9898e0ba279ac58d019e0e62799c6af01d93cc601b8db69e5f130474b4f2d8b263962795c04d03493ca62a285669e4f0ae42fe86be8b3316742cc425d8ba2085c13e825c8c5317f43144f258226120432e83ec9e47173c1fd85ee86bf02741af4e23822604a2216c1490c2610b2050c6731c45027e04f80a1004d3c86339843708f53c7e0c68ee29e3b063423e4ebd8baa042c1304e0b856e06fc75e492b92be09fc495479d855e1e722b0c7490e961e143b685f70ca61582611ce0b153505560aa815718453a762768e9c9e3704741f74f198b9e17ca78bc13902bd036e06f80db030d3c5619c8ef09e270cec2804f11827a061a787c13d05413c3628981d49e1704f47254ec58b2a171a760c4551c79140e09a843d1c391406280848f0a05232e338818d08823b42359c545012a1acc35b8e050d521db476046b983121aac35c88ca9b573b146d580bc9e073c0c0a182269e13130c2e14f039bde3c0c1144f0783163b12782c5fb0c513c0e2ce842c9bb3198c6ec82728e2f1c5c3a54f0181aa089a77fc11d07d93bf608983ec9c4711e471186269df70b4c168842a9df319c40c485230ee702343b94ef79d1e02fa6dfc6bb02b51e7609985fd0f3a056a308c6a30df103960728dbe839b18440e682a0809700d402580269deb355c63a83d11a813bce71184789de300dc1724eef822204aa776c13f08a20592775c1d51dd3124425085c69dcf12fc2e34ee5850e3862771c09701793b862a28df90da2159a76fc1390276009a76ec13f02c93b6e2c98e4c8d5b13bc03185650d5a030276cc4ef00c6399276bc13d1c7d3b5632e86630c7d3b4e29387638d461d8a768cec31cf53b3e304863e9d9b175c336435f8a960d7a2ccc5990cd907b62a581ec9d9700c40484ec98a360762763c61105411c16303844f0c7d0cae382832a8a930abc2a44ec5888a19cc23d4ec38e961db435487451c0a02542a28ec19bf61dbc0d980be9d7f37446f78e4a9d7b04cc2fe82909d77144c0e9472388e21c8a75cc0f901e6009a75bcdab08f91a9670286a49d6b02741b04e038c2610c26dfc13102b11e860c5808d1cf6380c3a581730d5202f22e9c5d502160f722a4c5fd02660ae42228673031611943a287470dd21ad43b28291051e05640ad86290c4e1e8403b85070b16031c292875b1b7e1b6424681c10436174c2a486be9d6704441394ea38a863a8a39cc7390d651e7631486bb8d761e72720c15b1c8202f2758c18302513abe02681a89d5b13141714eab827e10ba754c54306bd3a9e27183109c07062c70147378d621cda752c1490c2610ba2b5c66907d915962b586490ac9380e73d8e0302b53a8e04b835e9d43181c2174e9f809601ba74ec5430ad13a6e23d8e998e9a1dc2747c7130d4939d62a581ee9cdb13647294e65817e398635685689c831aa435b4e2b8d221bd2711c7650e8d386e73d8e0d9b5602fa025c0490096061a704c6930d7937d625e84fa9197232c0ad4dad9b5a39ea3b9c0bd0ace1ab635687728def12ec37b4de9812e02fa6f2c0e10b3e08b23d2c1290f47002c00b81008f43189c25b86288f3f0b146f24799832a3a3a3cbc1951cc11e4e2e78e748d330b1434c479184fe37d23c7c3ff1cd91e1e6408e648eff19dc70d4779896e37a205cc1890171105623384148edf0af4720474f8222388a3a1c2c51c551cf61628e088ddb142c706401f85a2007a0f6c2bd03d907060c881c086970b241a5447b88ca11ea179c2c705e50be616382f884c30aec13041ef857a07ba0f5c2bd03d50d1e164834684bb0aec12e421d8326087216dc2c505b50b7e16282de87330b2c1cc42f5858e0bd217bc2c705ed0bee16382fa872b0b2c1ca439d85960e721cbc2cb072d0d7e235835e8daf1bb436b46c98dda1b22356c6ed0d5905ee3a7817a8d731d3c35c47198e9e1c62375c74f0e791aae3a786aa80131bac00446a38dd61a8a34dc6eb0d351a4e3a186928d431d0c35047258e861c923b6c76f0ed91c5e3b787168d8b1dbc36247298f0e1ca2396c7870e591c163c387048ecb1e643cb473b8f321cea35fc7a10d7d1ce63d087388e271e8438946e98f421ba2370c7a10dc11d4e3b287788e831d943a047358eca1cd2385c77f0e151a7e3bf869e8e671e44399448d8f1e1232343c78f0d0d1c763c7871c8cb31e8c32c47518f4a196235fc79f0cb118063c98600891b1d4424646bd8ea612320bdc6bf02f51a5e35e817a80131a5c00446938d260022347c68f00111a2e34580088d0f1a1c0044e97807236da147c2b9051d0a4615c829087b311a41ec43db88d20f6a1eec46907b90d862358360868b0b241a2434985920d221a1c2c906850e6e165839a88f3119423c447788ca11da641c3c719053a0e0cb8e8285d70b341754e7f88de39fa174c2cd05d137462378dd09ca706547294e3188e238c272ec1971cb939661698e589d2b0a241604e7b831a384a0e1c50b0385) (ReplayFast.packedGroup 6 0xd6c5a0850703c212c404d8b4f00622d7c191879f0c2e3e921c8c50703c201dc01883908ec30b141e587791bc638ba35fc5af15911a860a6810085e30bc418c8b228cc3033c10e44cb85be1844048439188da11bc35f403d807a11bc236839109962dac5ab866100f214145b384b1157e185c29387610d4202440a68458957f3e9401e46bf8df21bcc351875d0122149c0a68fa68cc300ac0188b4f1e2a2b72265c39116d6078c5a544118ba21afa1c8c391007a3eac2658abf16563e645ad8b671f562c9c5a58fad08222dbc37a83b90b121d4c33085b7056616ca595cfab169d2c9e25a8b4e957f00c45a744cb807a0e445b38fad1f563e6455f81e509952b9e28981d6882310445b34ad9818a0e0a55fc47108e62d3c5b78b5b16ae2d0416284b5006216241dc82df0322142c377848d099f133c266877b967a396c5a944cb969e2dbc5ad83b9134110467a68b9d17ba2f2c1dc82de8727184416d43919f2a00f2178c47108e60c54193830d009e2b6201ec181007a0bc4599816116722d9c2368b2f0bca0f043bd8ac308722542178c03d05e20e4457384cb1f3211bc1c98b2708220eac55f4b2797a60f04542439388de2f745e583b50725132e178803d07222b9c7cc846d08e211bc5938bdd17a60eac2654b2796ce199c2f28bcb076a332a573cb67178e2b9c2f28bbc95cf2f1c7cc8bb9076a2d9c5de8f9917722c9c52b8329063a2b9c7d78baa964f11c41968f5117552ace04b818d12973adc05f439185e200f45b38391172a2e9c5ce85e507821dec208886b9f322e623bdc46f157d0e4601e82f116ce2dbc1c886618bca2d7a265c411157a0fe4559439187222f1c5ee83bf1f3211bc5e9839388222afa1c8c6670cc211b423783cb157e2b0c21b863d15950d0606a822c85e300f47cc8bcd17c22d9c5eb83af0ef500f64a58e9316562c9c5d0803116ce12d47cb8bcd00f20b24238846f08e62ec453e8a7f14de21ac16f839107260d043778687091a00f417884ca97633e5c5e683ad17ad2c9e595866717622f047dc8b269c1f11b4237843d1c1d3ee67cb83bf1795383e2218a9297830ecc6654bb19f2e199c236818108de2e642088ccb1526110c0b2893e96573e5c5dc8bc1172a0ecc593c46d030211bc53f8a810872059449d494b9f2e06042378b33164e058459584111762252c1d58b2e97632ec45994b1b8c462c6a5d8c1571635132e2658e0f17613ede2ca80d5049a08b27dace6b0bed3ece38387429f63199c330846d08de18ec22b4faf88e211cc027832f06193eb631b8fa49f57131474b4f9588da06042378f948ef307843bc4f899f121be27d4c28705810d6e2378473010a14741ad4fa78c2e116a7d2c46d08de115a04dc46f08e60d541a9800d092236da04cc09901361a1a7d1c47108de0ea20f6c09d03d93e860c58f9b08f53e7e0c281289f3b19e473d8f9b9d3215a2585cb0b1f3311c42378b049f2f164c7284f9582be1162582c0d707450ea616983a895ef2c1472d8af69f2711bc2398f918a220d4a7c7c04f06193e364d689a7086e26927c2c67d08aa12027bac61302920a82241c48305b93a9e02c8ea69e8b01e47ba472589ae0c3a36ec7250db93cce00382f899970e342198cca9bbf181c2144ccb8852104453f4cc38a2614da65cc57f0a6d1df628883568ef7179454242e18bca13ca076c51d06b1002601b8039098e131417084c1001203b41d882cb877a3442066c079011d01d616580cd00ea1a1a393c457027e1182357c45708c203be09f843081db31c41d78c6880133e140048bed147e0ca46344009895e00a4005800901da302c5f180ef17f503b625780ed0d5e162406484af091e1dec393848f0efa1c843858cb899771334190804105ed32e62478a3f064232e41878f7f06ba32ec1a3c0790a0a0d1a3bec39907aa0c443be8cb88ef716240648cc30e4f08f4665877b0e4d332e0648f328d5f123c0da81b30d5e335c7c78ca28d5f06cc0da8589019212bc24780ef0d5e1df464a82630352332c0f481f106223dfc65383d5199a06440f086ed07321c9436746af891e06ac64a40ef848a377c0a8877b0d5e03ba393cf450e4e1624064839907aa0c4467c877d864228fa076c0ed186e3e343be4f8f84c606aa3bec77d1bbe30aa7c6c0ed01923e227c5c6090c7503b61228c2a801330e468e8c0d0926123c014800f001603241658a3f10d60c8467e830f06220d8c1ae83d51a0601e428283470e221c3435880090d2200fc1cc8ca501da163466282310456098c66c823f19d53e16249848f0052003c0058c6d1f0a3432393c7271f131ac40764f85871a3e1418883d51bae346c064858907321c9c35880ed046208f41158cc09f0b33ec7c28f87863e30227c2c3d7071a293c7c1c11307d13e06331865d0b7e18ea78dc5df1e353dfe248848f06c60c3c7bec01506ad36d603c85051b6a0d1a762c24d1d893dee2c981a1882e39620cfc18f033e0684704439b819e16341cd497b8c6e3c224b1c97b033a258a7bcc491094217027bbc5070a49377e1de85891bbd1de628387789eeb10441a44f738ec637327b8c757068d3dbe2c98e469edb12840ec46bd8e061af2365c6cb05b53dae37186969ed312642994f678986170425085329ecb03541174f299e521b443b74f63829a1182742c3d11d093d8625085c29ebf))) (q (ReplayFast.packedGroup 6 0x302a60ac4db06d21572609cc1318292b1e27884ef158d39fe73f877ca0272f8c808c1dd17e9403e6b681dd201938260238e08a01b30d40d98c249feb344c0d98c9e9a0312ec68d4c999a0206cc64c4ed3994606cc68c4ca181920eec7104bf3994230245f981b117f1328676981b5035e3282769cc93036633526c4c4b9096a346264bccf3192e06cc5fe4d8397f6339c0d98c949afb093c0944a5d87ea29726b9c4f109de2a826b6ccaf0366323a6b2cda9025930761d683c5183930ee61d8d6d1ae60ebc6b24c3b98760eb41e28d82987736241dc8d7c807f010401f8c3a8def00cc1e886f68b3f167c7fa408f8a0e078403b8ed3011d402e25c86f0a013199432f863ea00f10e453f500587fe24ea801c0db0745400627585689d333a642b24fd99ce23f647254fff838a3c3a7f6c6691fd9394633b83f91ca21ac27fec22b094e36a25d0c51506ca0d4a147cba102e20a3a050c5a907fe11040504159856a05627fdc6bb1fca171a7fcc50d0a653fde29884ac9d1b19dc2e783f91d193fd607083a69fe7113c31c4ff181f6096217dc04705f5307e0c68c1e9fdf0c2402d4fed86d23bf27f5c5070f3d19862c586609f7b19943348fbc8c5311143144fe781023f9a7f4c5c70c71305e2ca822a9827305c19183291825305e6a28325182d30566aa8d41064e30527f3c51703b13f962478fe49fa312f47e84fe5892215721eec00b001a02c21b0c5cf05de0d841ee4fe38a2e07527f0c081030d2d5e32f86691dfa120426d8b569e4f173c7934be9864e2fa20acc5fb087e04d40ac4fdf886e28027eec52314113f6e0ce8ebc9f4b06746084b579f4a2d5a110c28504411aee24d84a10ab905660ac82718d7638da08cc27304e204640d44fd9828a07527ddc4471f75387609982a71c393f5e0ca819904e13f56332865f0c753c9e79385fd055e1e543134fd389a613ea7e8c4d309f1155e28685368aa7155c2a94fcf87e63f364ca899b07ea264a7e5c2d3059e0f9a400c7ff100212b2110c2211d653f261228d109f8f08f465e46478c8e26fc1fb89bc8c8f100c1fd89ba87e7191c1fd83f3136d191e4d98401137917e667d831b19e517d62fc86470be92d5e6e6830b061e388c00b8b5702ba04027e2c13f074d3f0e22089ac9f5f0fb47d783e69f8301f40ea4a5994da29642d789f89f7f2a942d78a089f7b10c40be83ee9f77189c35d81589de716c450346299de618a2755c4531d5511f633b847c9f73007400b80b09f6b042c1ed4fb198da346c11e8cc09f5f045c1d3421f843e392a7d6c17d04ed3e96005830e9f2b396471847838eca1e0a7c9c67908f9357e371826086c305dc1b04c199abe306269dc327064233b2311c6230c3e34ea17dc4d105f53d6e0a48141074d3d5608e82749ba7374c75e4f518dc20982782c0db074d36fe09a8dbf1e093d3602a81aa9e673464605832719e93ca65418523150d307e33b8eb6983701640d4471580aa1c5235fc5ab0d7d306660f8c1b18311c5613481aa86570cac38a4f1981aa08aa77fc973137216ac4db4eb788063a367da847c9cb717442fb4725866a013c3924e519cd611f2717c7850ed537e62d885af13853736027830e9b8f00540ea479f89721e7a6d6c0311e99369e2a28f288f270fe43c94bc1878a2f02472c43911c9102e25a840a818f08f40634ccb80620b7a5f0c4b91b991dfe232877e97af0af46fc41c183c20702376c2c51c5d06460c886ec979b19fc74a4bc788de369a0e0c0770a0e07025e0c4bb064a0b725dec41706b12ee606881009763177c77f4bab89a61354336424b8b2a092c2e34ba18ba2097a38bc47b0e2e0d825cac49d092a13e25abc66908e2046c1f68b3380a6061a595cc69047232f2593ce4f1b1e06aa591c59904591ac61fc86b08aa7154c2564b1b8a4619c42b34b19812e150c1b04af78d0a1202564c083083e0d6255fc5431f390ef61d883c9078e0ef45d348e5826a062c0ad4099812e026434e808e8d6319dc78c45eb8746124c7ad45e3847a2d0a205c3191d19010e02183b7898e3a4c0c28f310251010e272839100862d7a17cc24b045503a6236847315b1010e564805d169e0edc55f835b096a00cc16e86f50e6a1be435886ef0d12031402183d7008b3e5c5ad4043876e038c55f84cf08e211bc17c840b080e001c02280430bd6178c2f680e90316239421c8a8891cb0614238847b0e921d2c37186a904c202fc4728af1850e04aa1decf971731000600082dc818f031c2c58dc71ea90ede1db83bd169e0f445b743bd877a0edc7cb8b991f2e0f1c5e543b795e2124c72884c7076e13147d84af188e211bc5788f5b07452bc65ad83bd87622d7a1dbc3b717c20ef45e643b7879e0edc5e9477b88e211cc3bd4abf89ca2afc1cd8ac981c63e7a1cdcb5306660e6a55fc03d08e211cc57b44cf88e211cc26747618d123cca1cdc47108e63e3a1c8c03d15e90d6e18e831917390bc60c68dac81372bc401ec03d1f2600f45b38b6b07361d841ad8b190962026c58f803105e20e4416d476196ce2dac1cd803d06b62c64599876101362c7a3b0c50703c212c401882f116361e7a1cdcb6b007a0d6c5b38b41157e2d8c1cd809b169d0e6e28381e100ee12c416280310ec22dbc7cc8b5b076638bc71486ef0df21bcc145871d0d461d747db80910a4e2d0c21f839a957f) (q (ReplayFast.packedGroup 6 0xcae1958c1a9cdf0a1c737416b8ba205aa52ec28714b91436286850f0cd943366788d05077631a2865c593074d147e03e807f0a3d36266c48cf5096233ca77acd0d0bce344263bd039025531ce77a90cb18e60f1463b50cb878e0f246a350c9814e020c0c34c7f8cfe3e2a629cc7f078231f2626cc4d188e0ee46294e158a360a7a312cc6d04723302172ccd50bca3362004c2e500120b8a23ec18d08f9158e3128e150ac5431e82583a6a0af415c38050c580fe0d9c1aa441d883a13d2861c41f02ba11627bfc5830a0136e67bf83631b72002c0068f59061d43062c990bf882e0e9a819c5cf07f640ca6d9c1df0a4e36cc0e14f6182660abc0ad4dbf887e36fa7a1c4911ec113062608f4292c70a344b150bd897a15dc29950bb8796332a766c4711d9942e62498532a09f07dc0d4416d87ca0c4a060c035209d02ee05d816d01813bde04b8ef71631409e2919026a16f182470b50b5a05e37d2745c48f1d15371e0d381a50932371a74cce991cf542ce0be815e848f0aa412350b18afe14e2857c13f08a60592782c0af20963c127f0c1d100fa3f82856c00d03a11a960ce80950a8a1dbc35280bea1571514854c6791f3640fa853c4190741411624c84a1045a04627dfd0451de63efa852c4ed0371086e067821a9fcb3f947fc50a38a220d62850c4a5092e14ea84fd07704a542760f18c289a0312d46804c4d875a0f14626509b897a14cc84cc499092213ea84bc49d092a13ea84ac49f092e13ea849c4a5092e14ca848c4a3092a14ca847c499092213e281bc197206d42365d8809914b9422e76f815e9ea306744b54eb7805e05440484e5b806a2ee40ae8dda82d7100c33b84f104fe067472d8eb70f0205ac7a84f3b92762a1c2228a808ec71d8c79d4e09831e3822844c3d71e6d1cee1998f8e8dbf12f42bc8534851f131479e427d84120e12123c27d042e17f42d5828f0dbe091a147c6e10dd20a3a39cc13f08a2058a21dc43b0829140e21e85030e721052395c73b0e5515662ac866ca10f135c18550858b2638c2838c14720e1420e03f8356a103130c299507f84f2386283ec2831c3141ee234893ca0f30524309829e974b2f441dd8ba4a0ef125c25485c0a0eb131c1715073897e170259acbd907922cd2838c143004d41968319064a0df41bc1e283c1075e2e7c20b8b96a0df2e6c1dc83cb1792105c5ea506d97b20f145d1506b83060fba701c1491c05417625d905ca0d307c404c506787962f52832cb3107922f52831c3c1079e2cb2830c031068a1c1c16d450b8ae219b203dc46b08ce01ec285834aa0bf126429b434588d6119c1a2444988ce1194224505d87724172715ce2b05b9417616e8e2b20b7119c234858907291d0e23384690772162482d874288931874224505b9c560e5282cc68905e90d0e23584670a0a0d0a7a7c46b08d23d3a82bc735080d0d1603c8344a0ab00cc1dd82d91c564142829c15308954146233846901920e5a39fc3450df61cfa827c0d7004d086e2c6821aa09b106c1d383a30bae3bf2033c0670259363e28283489a7716a40f7c5c51b0d027604e81ee81db021407641ad9b1e06b22fcd04d1a7617e2826cc0917fa0c645ff4a598bb60fb24f8c499092213fa449c5990451224652c8ef313e216ac52b481f903e224c45785af1061207e77988910b56207a779c5a91de5412e2cd85970cd941262eb866d0b360fba823c3cb07a231aa822ca8713fa16ac5424da389b206aa148cda305211e0e3c18e36a08716442c7866ca083062415b808d02b51dce0c487729ceb027473a4ff78a9606743b74e2f8a563fda6eace2f06bd097e0668dd5068d086610c825ea07f19e478e434f869e0dba368c4ed0cea02546fd86d117ad17be33a8f1d0e921d2c3c2876d0bde194c2b4439f873e10c276cc545012a3b6281ec4df0cd93fa624884a11fd105867168160a07713146dc503981f203cc055818702763ae27d8c4ed1f613fa63028fe8a06f06540ff4e3b9c7607fa800c0fb02cd0d7e33a900083df152c1af80eb03dd049e0888126a06b164c1d0503389d617da818c595045d40be24784990a6940b665781df19cd3ff60cc810d02223ff2815c04f00dd409e0c482b7011a36fa27bc03905c913d628c835283db13d427b8dfc81e307b41af80eb8e321b52021c04316cd000e078800301d50cd626b833509f9402e25e849909f53f460f28cc29f4319e47d04f558e4e057c2304ee1859e409a75ace2f0bdd36b625a8dac8f2710d43c94e5583963952755c521201515b62b68fd09837152c75a4bc1805a2f02110c5d90441297e3038eaa94bb177c7aa409989c6306a039c07301310af615e8ee094a7294c52e8a6907e2297a814cd0d03623272813c4db095911e633b8478993f06c464f501b984e33a252eca5307fe2972529ca5314ae0fe45274c27984e406a812c51506a5309e0f181df184d406e80d8c2aa047048c0c344d389a61572810c2fd176132163c38c81078e0eb46425019806e0baa80bcc2d02a2318a647cc2503ba323a7fad0171a1d3a6e80c8ed2956f10041fd8ab6929b05446364931929a24c42008956980f3fd460344dd89ba069a2b3c6791d36159a80fce2d02bd406680c9014a03b335c60581af1945406e0f081e3195140666b681e12019405680a8be2a02f32ac0f08c30a02b07845fa4ed39da6) (ReplayFast.packedGroup 6 0x56e09b8881059e0b4c442886f0cde0abc2d486270f2a381437481331022382c3fc820d041e1ed443d86a10f822f5c3dd81371102221443788710cde16a42348f26826f04dc1698bc70fb604dc873843302b62204255886f10ee19dc0c58e690e8e1ad470e87b8826f0ae4440841110e6119c2ff880906c21a7409b85ff08ce0ae444082cf05a621bc3da843d03121a841bf837b10f61d44375817b082a040c1f4887086ff21bc25582cf05a6218468a8871071e0bbc6ba436189560dfc1be887b10c21f043a8872f0e320d8424e469d8d3a1042404c8730bfe119c20882b911020b3c169886921b60ddc1b8881110f621842a2867509d620246e147518cea0b3c16987c10ea220262e785d10f7621c2208c87310ee2204208813310de1e4c10787f91cf2008414584a303b20b3c169881110e206fc78d8837033a323c68f4745886a21ba35bc38f1f69104640c82b911020b3c169856710de21dc43d87c110e61ed43c98465086a17fc73d88711e361d1420888368acf12ac35b40a588e602945e68566900b13c413f8c1e900315147d047fd8d060b023fdc2af1ced1fce14e87ef8cb60b023f5c27b1fb51f76304863c8fa7320c63e83b11ac51f0e1d58c78838716340e147bf82be1b660be812a8d9b02941b746a1812e02543df469d9f0a1f6a255c881093a0fd4437449d9a2a21c2242c20b00dd08760c0866c8387033c146821d0d9a070a1cec13d05350b666a483191aa9096e23484670739011e0238315093a031400dc49d0036004c037421b8afe14ca023c04704b6338c1698d0505a233fc1668cf1004a128c0098c3100f2086c75b80910d4231a210dc69d0d461bec37c82db090a3d1410d8d0a84b70b3467880311861086e25d87d31a21011e61882d31a0a1f0c11882cd0062011c63490cd01923e2416c404790de0b4467f80790f8600c41678cf905a6341411884a305860b3472b83b91a1634441268cbd0326033c3e982db0dde1b64343821b008e096c2558c9c8fa712e425a8d0f1a1a18dc85e47c3859a33c235bc0c5093913fe68681b31939127635b8c05092a12740998e79193a13fc0d98d0c8f8315142a187bf9022436c43447b78b9a173c7e588708f3b379c16e46b7859e0b3419e8583212d172664583bb1afd16c6331863a8acf00840098f0b1ffa3c420adc44f21cd04ce10387b70266056c2b382090fb6206c253849521be11542e4909104021adc43d888510de148c2d88d1c8d6f424416682d3101a20143fe86b71875159e104825b0acd1ade29187f88acf2f343da84330ace129c012828901f60944728815e8acf436c3ee87eb0fce0a2435b447b8cea025c2a184ed1cc9056e3db813308f61ed421990db02b6159c41c82890412211c70c884321ba20fa2b3c28302661edc3da843321b6159c3ee87eb04121f9c35bc5430d6e08043e446b796361dc43a68e7b1c321f8a2b3c283094e12542e08ff088f7056c2b3847a8d5309ac0d545678402159c14384a7092a212c40a82b30b86211c353c5ab19d5159e14387f288f71ed421990db094e1254251849d0412080429a8e190d4e159c23d87fa8d4f0b3c16988ab105a22744538843031a16ac1408f1b110d159e353852305e20acc40e88250a8606342b346a79116229486e88ae85e3148c674415b82b61f4c155c2871c91056e86d8455026b08241c341338f6e056c10087f904121ed404681890866436c16882d3026622244558097017a1a9c35a90411ec204d442b8e03113104ce3da808d031210cc86d82f10d52222c42e809702660aac72046a9811a062433885230f3a439442842f185a60b4470187b5011a062421990db0d6e0bc415b888b012e02f4354874b1cf61e8445242f18f6a436c17887a18512386235bc08d031243a441888210ce2148c15b8dbe85e3023421982f10f42226445586b711c90bc644e88a5112e19c4813415b8f6e1ed4219815b0402082472490db094e1254251849d05e21fec402847b90022afc276880885e3062486d808d05e2222444e8f1f0d521d2c40c847a85e3023400d849d050e2f3484b81ab201a0bc4450882509da0ac467347bb9e3620da0adc7b521b608043fc808d089e0624219887310d204d404b80bd0d4e1ad40ad82b10f732f3440d47b78fde08243e187c109da1f0486d87b70f722bdc3df47b98f721f0c33a854307fe1eec7cd84768f77110c21a87ab1df61eea3f7c7ef185d206640c88a10cf2229a40cc6750cee22723f7c8951c92080425380250036125424e82c10cba196c2e087ef03e206ac7878eb31fe208b23f7c65d1c8a059c07d84a7092a1704012881f0456365c6c887ef103220c41568cea9ca304f4117489584120afc84b816721b60b341678481024a0cf41c44887913a229c72888948d6f062435b86b50d521d1c7838ee3110d43ae35580bea1d30ac461550e785a20b4c6ef4c2f859a0b4c3ed82010ff202346198c2f185a0ecc43750e5812e150c77c488fa1ca111c222888ea1cb1f7c22087e2a1c7039c2d88fbaa1c3114477d50dfa1b60e1a86ec4ed157d436e2ad82cf05a202bc1b750d99af235a41dc8d849a2b0b3c1698f828c87190c68a4efb827e3bea6e2c0af1b89435e2238940a1ab130c29b50d3a1a631c411d8c5ca1a708e41228cc4a1a318d4317866c8efb0d8c3be50cf84ea3d2e26f85df1e95)))) (q (q (ReplayFast.packedGroup 6 0xab41ce82a90fa221243f882b705e10ab624b84a5002208441068535088e1fc421d82d0818f125c25280110422083429a8023032e22a440180c7033a21041548855055a406a154c199032a065c14e829b0cc63eb2063c199032a065c0638855073a1f9415b8c94818f008c0ca8197037e0ab468f4011818e083c00887c51152008c45686d1088e2122008c2cf018e083c0088497093e13ec0cc819705a60dfc41482a9056a21541ce87e480230b3c063801107b20af416182d306fe104215ec0230ce606347618e7b1e0e3c842198023012a065c0f38521057a0f6c76e84470fa10f6e223883a859f031c107837f088e425424b84a90b8606641ed8d91059e04944568fb111510f6e1ed87ac859f008c0cc81951b2204948698ceb0b560b3c42243db804620a4083c415140d031e01181e904261a0c00c81070d06008c2548199092e12940ca819707b62fec1bf82c10b86049480d8ce30dbe33ac64a8cb519ce31840ce80c6888f06640ca8e6e87b70f6c1bf836088772124156883287b7008c0cc8195032e0e7414e829b0cc605f4647827707b6067442443db80460adc0ce87d0820f1a0c0cc819700320f6c083837f105e0d84158839d0fd10f6e02e819705a615e480d42cf833a3252083c2b7056610ec1bf87cc8033008c2548497032a202c1bf82c1100e170c3f682870b561fc40ce8ca48023008c0f4801907b6084c405801106f6041c85082ce8587083c84a401987b6111c01181e904260044169802303d2160c1094011803200441614447804606540cb844708ee0adc1598c8f0f9a067483e87d088ef0f6c2238e190f8e0ad414487ec888f0f6c342843b8332065c1ce8e9506c11056368881287b7083c1ed44118332065c3d682a9056a1ebc1ce87a887b7125c25281970a66079a1ecc8a307b20f6c1bf882287b706640cb82a9056a214c1ce87e087b306541ec87ff041e226c1ed889f212a13b469343db804606640ca819d1cde20f21ecc7bd07b20a443f043d9804606640cb839d10a606fc6544023901e081c01143d3a05233421d5c1af19390e3e2768568841706540cb820a86ff06641448bcd213d082e105901303ba35b21b0c3610fda205c156882e86c30d8415482b30fe90d8640582a510b50b4e0ca8d82859b15fc80d41358cf2150c7308f1e8047203c166802302690b460cb901a859f065c010420b832a08168068be28047203c24b84a5032a127c0cb80230416080c29b87f706fa031427e8e9a8047203c011885f0f6600640cb8011059e121410287f700c640542bf8c0a859f0b341c240238f66008c16782d10cea21fa168c7d7101e0b344338543012e065c16887f7184e1dca168c201101d008e57b845506f6424c43c84510952008c1d38011092e36dc4368883032e41dc61d852303ce1fda167c37b10f10b36057855b206d0b0e1bd806e8573181c31e4291811a30aa10fc55503fd05ee14485c482d3062c222847882b73d2c722413799021e1c64285c8826706cc64d410989a23822083c7c500c62192060c3c5075e358a052c3c1077e0eac6b340a3886210ac30384608143004c0c180a9015a04b4060812a808f12ec16e4021a02a302a00dc6650c79004e00d831502b6004c44084ab05860b3416882d3109e21bc3d38877026e380c3a28d1510e205a42e785670f6a06343bf87490e5a1ca401083db0fb6116408381091ac63124018808d01121a3c343869f0dde353c16d8eb709760f4a010c013109e04f409988810b9e056c43b81370e8a19dc43784ab094e1254169872d0e521e1435b8837043e171c40d85af1aa217cc11f83d28037056c0098881092a128c16782d105a6006c010884f10ee04dc43087db1c061d1422c817b1e36044c41b83ef0ba21974148804703b6084429b40479d9e04ca010c01b02b604cc009888109560084251884f10ee04dc4308ed7027a02943a2886901421d24396804703b60754051872310e205a43db82ef07b1011e2558046803712ac00d42918266004c427860902b621dc43788810ff218f431f85a30a5e1e3c275887a82f712ac16981691af1056e68a888109560b4c0ad816910d20ddc1b8887b172a21842758d7a82b7056c0b4c86f1b3204da0adc1330026056c427886102d23b043ed416986fa1ed425582d3008e0234623415b82b60bbc438415b89560b3c1698d74826721bc44081330b52221209bc01305a20b4c4278e0310e504ce25384950b8212ac68840a18cee11da012c6630c79004e440817b094e125409b85c109560b3c16980a10026438443788730b52009478d8871071e35fa012c86f02f6028400988810956438443988370ba20ae424e401381421e840bd888102b61f7c2d484a7092a04dc2e08025059a004c16981010f9e0aa472f40a186c2056c440817b0fc61f7c09987cb0b52223c33785fd08220dfc3e482ad0142189c0b482908823056c0bd87e30fbe04cc3e581bf0f920dfe107820d0fce232c3d5436190ee0d8477d817b094e125409b85c105162204012802109460b3c169886f10e61d142d48793026621c40ec8f1b1a5608bc696828d1a990d8616882d3026e115c077865b004a0d840888e95050e37621b0c2d105a604dc22b80ef0cb622040bd8837048e3a5440d42b98d6e1cac21d417b826e22120adc13702b617f4442415b826e056c442844710dd) (q (ReplayFast.packedGroup 6 0xf478840db807a036a025c03d0095066e01e8e06830f00f40fe4185807a393a0b4c03d0a9903a601e8dce81a300f4068409b807a19b2032c03d030d010e01e84ab061d00f601e831501d100f601e8065042a010c074833b16ce12d404d8bcb1942061204dc03d1f322cbc0328f971f462f740b48b80807b00f403282e1073101162c18f12807b0e640cd83d7008a026c01e8b0a808b01941cc831703360f5c0228b6700862dbc2f2835a87330e6c10a419b83360194170c31708da11c41d48a528337019410a8b670336026c01e8f99024a2bf42f682e1075a2d6a170c4711571066e03284b5099e0c5c16a8043077a102c71087610ddd02760ce809c80cb019410a846d08e60ce456c406580ca2e72074c0e9042906064fa83f913e501961cc819b174e170c10a805d008610e4236847108e606045b384b30bca01942db8ac31556294c3bb806d0d1a23fc170809708ed06061cc819b042a0cec0c0846d08e2166c56183f787ee2ae21dbc4d109190ea619d821487330edc5a7435b8b161bda10acb5f042a010c503835b008611b4238839187fe0fd4509435b808611b42388277941a0fe4505421588722d8c236846f1ea63e7a0efc49309f5066e1de819b174e2ce41d68f9917a5066e1de83c5075e21ac58f418188da11c45294169897618fa065c49b0b8d01d62a4816880cb0c54191835a8087019406581811686165411880750722066c021843916c625ec1db8b5b16be0ec423884730e762d6c5a98b6b169e0c5c2f184b900661e72065c0cb15b9061601e8b0e819701d45b380650366010a03ac065030a060425f824b168501965b78b4b048a0e4410a8b4f048a2c540c08b43030a2d7c06586ef0d1201d459e84d904c6394c03240cb830a2f040928adc80eb2d7c0ef8215169e11cc032872516a60c5c2f1406595ba077c10a8b4f005a0ee40c08b4315aa16240cd81850c5211b4238846315ea2d7c5e083250dde1be437a86890e3a1a6c39a82770ef62cf434f80411c6a098c4468a2f07320bd455a807500ca1744065820b012e06347b542778bc6184a10ac245162a2bd4797803c83bf2d6c0cdc38d1f2e3e641d441858c522d1a0c0c231169608ec11c8b6f072212fc0c085ff1679060610a866b030a066c13b843916c63ce45b584bf0b8e128424d866703020a7c4b48209041e074c5a081df12c5184e5a983310c2518a634c8279030a19ac314819b04ea1a72314c69904f2010c25f86290d3209e40c2866b0ce63b14139469f96b60f5c3bd469d8ce604aa34ccb6f04822d2a347c035020119ce6d08b4304662d2a332ce7d035518fe11e8e848c532d1c58a823f16950b8626782e08c2711c4239908686b70d6c2388473173a2e441948f8f15c1178e1eb8dea875311bc23885e307522d6a2c5c5890b16184c5ad45b98b72122c70846139f462d0a2ffc5831ccd166e236847114a6100c1fd8ab4887f0fe456544398b3610cc0c08164886f10dc54f8a93087e250221bc439128e10dc49f44398872111454c453d8a7a28222f1cb150bc62dba2cdc46f0b3617ce2f98443200d17ce49f84351275172625084930a6d032602080c88b8716242c58b991f462df22cdc46d128211b47078a808afb0e9c2c986030c79159e2ad84731e0915566478c948a1717547da44898afa142a223c081204503261eb80c9080e1cc4344871d0911045e223811707d102160a486131eea0a7c04285539bde380a29ecfdf140514a60468daa89b71ad482044ad85a204a2255c057166512a60a48ebe810b021428e81d4894f2fbc0af44a5845a3642251c26b0bc1127e675823d196912760568026892b0a1477744858b2611e67ad8e4a88ef063470d444787ce2ec42eb822a85ef1af417b443b893e136426b805b004d1056303863a8823136c81e4013802631da1edc0131c5d0f660099070873f004c845439d80263b7a1bfc013207107b600981ec86c3004c6b2432b8026154a04fc013013d0bc60098eb88097004c02542ef802614a2169c0131bf90456009811485a3004c6d442cf802614f2013c013004d0b3600984ac857b0bbc19542ad89721a62154cd6d17e9031e0c580c681830f0406042a58ba2201210cc6752065082e082821882db137c0b641bf8b36429a0a1c4bb2175049e143812680cf043c033410782860e7a055c32d1b71008e00981e9004602aa063c6730c5100667f68b568023065c0638011059a0062063c2ad003300440838195212a0062008c2a50fee00442af82a50046125c25282a9037e14dc0cb8c27018d0046152801110f203142c1820b0fed0a9610680118022041c33d820f059e008c0ca8197054a06746478023033a06640ca8e950fda085c64842a5857a0a9474a844710250b3e00881070332065c7388023032a083c22387f5106606746474107820e008c0cc8197002239c43d78855088e20cc3688858820f004433f8e95020e0b3c2238834859f085c0118199032a0674648410780461eb44148447020d0b0e33e8704857b111c3f842ad841e1fda154c199032e0044738884c818f065c6584019818a360a008c199032e004410682a9018e0a7432d8018818f004410682a90046031c0ce8199032a1fd41bf83610fda085c69142a9818e008c0ca819d192a008c063819d032e065464740c7818e125c25280110422083429a8199032e) (ReplayFast.packedGroup 6 0x59a3e9cc2502a2316234cc29d053e073c34c47c383ea079a36ecc830fa60f0c3e143cf8dba0f3a453c3bf078233da29ac4a10a69228e68788a3186122961d783c918cd0b2e68282cb18d1228e0f18ce29023309c40848a199ee08ec65b489f99ee33c41d78cee893f434c24f489d878e336a3d9c3d908611dfe3d9877e913719f42e2435389420d4a44ccbbd094242fa212c4251091225e60b80d981ba03640324895940e13c427689f690ef35cc43b40ff8cfe03fa28cc6bb0871145628a8518912725a433f862b06b5133e20b83a2830f133c38a8186911f10f4685456b891e3da2237c56b08dd1f9e84787e6911b0d8c7ac8dcc9117313c0a88c869113114c0b34887a0161f9a442c2931eda08ba2eec5dd1d5d220e6b58c8907a2361a40bc031102d220609e852c90ff03b483c8f5e90f713b44db41df8936077a1d9c3b31afd1eee1e790470f7631c229ac4930a6921e627784f112b521de52484ed148d21ce4a184ed128921c654284ed150521be0c4847a90db123c82f486b894242e2434c4ed11f5219e65b8c630472336a40ec91112f20abc4b6439f80220e7a3eecfdd12e10be62ca82f88c1719fc3ee416d8b3a207202bc05702d9041e305810690cb105c2488359003a124c1d3486189c2026a42fc6710ac5158633a856090bb0ad4871485b818a13fa42cc6751d39140e15385028f2b037c82640c7941227b450180c712391b761df86dc879f0f3c3ca8c52879f35a46b783cf18f5111e03e84468dbb0f1436e4273847632fa08ac2731fae045242bc01105e2057a40cc81900c921561fc8a8090a7004404f40f581ea04aa428cb2b19c5213e320841508b1213633785ab0be1212e20a814a8a5b02040ec43fd88ea14b21fbc47514a60ff420183f69093036c2a6452d9e761104221894685df14b433d82ef05a63b323dcc7b90135211e15780c6908b020c1aa484380aa06a2416c82d13691f5e09f87d6908310e4773483f813213fa418c831107e266420089be907f0ff41ff899a907b02645f940ff8c0e026a07bc0f701fe009a27fc4ff18091f5e10e813d0fad20d65fd81af192920ce4198835137e0fd44dd4835906a0fc44de4833936e20cc4da483b81fa03d401348399c021a6a41bc099219d20d61ff883387f226ca418c993136e100c4da4169893212842f08168905f10443e5482d9f862682414c01102ca059c01a839c904b30cc0ee8cac9047360c410d00f2025207e1d28136903b0a5c06e822e82830a840a086a10539206e6718c3103ba32aa40cc3d90d1917ce0ce8e74887b17cc5498a81087a25023d7c4a10f5d203e40789ce88df11bc52c82cc902f00cc610481580ae044c189481399323002408d01b186e077465845c1891e126c2e047ff859e04543ff480f833a2862406c2d1004e03440954109858e0422405c1b5205a3462404c459082a1182403cd0d036a30120f0ccd71852078465348059b063b4c0f182049007075424882e28fff13542f047f98cf618ea3fbc439042a095a3fac59d04a51fc60c1812a8fdb0f7c04d47e98102075a3f3c4bd0a6d1f961ad89688bef19d42fb47e389763aac68e47e18872171a36ec7951919198633086dd1e691f7e1f485e08fb7036435047d78a1a18523e8cf0d0a263f0422347cf807a0c4a3e6c4631c8d1f2e01e83108f93007405847c78872171c24785e08f8b01540d247c19c4617822ecc5d9013508f666c8cb3047a317a3dec1850355045e6f781168f770f341e88d168f733b342ed82cc8f6f31a47e38d108f6b12840eb47b38f6633b418e8cf28f670c8c18b8cfa8f5f124c29d47ad920a236448188e3048e23aa3d5c3e100c91ea606d8e468f4f2b0c565844512a11e561e383c9078635c23c7c411061d17662ee85d9059910be1ec842e8a33146404d47878cea19dc533477f9a1a33c418c8cf8864f3014686832719e11dee28982cc8ee708542e547498e921dcc6ad85e91aa91dce2f385ed1aad1d863b08d45063a34fa3b0c3170646352a3a8cc5117d2310a3a4cd371a66179469747458a1a152429d473b8bc21522354c4e10d51088e11180268e5b18c421c472b86de0e1a394c4c50a6d1c9609180648e0b090c67546f7873a0192375c0d5004d1ba6168812a8dbf021c01346bd859e0fa235bc735080906060c08a068d6b020c03f839a8cd7174433546a1842a08aa212c425043919b633688b885330a640eb469f8a0e36ca34ec607029506060c0840307f6284a34dc647133626541fc8998828b051434cc141004d1a3604183588ce73bcc1ff84411b0919b64ba896b054a25ba335c19d04fe374a333c11100c918fe07a80fd0045127e24f8c60866b15dc25e83348c5319f422784808c3735f409646139de213dc09445ff822604aa2f1c66f0c9a186c2f845c3804607fa02ac05500a201922cdcded07d9166604080648b23130c7848f430b1e1644244853489570ccc1f6403d807a12aa208c03d0821111e01e8446891300f4244458b807a224a2acc03d2191143601e850c8a9b00f48634549807a4342009c03d0025134601e8fe0899f00f42ac4473807a396a238c03d200511be01e904888db00f4591437f807a0dfa231c03d209510e601e9042835b00f40d643bd807a3a7a1d4c03d17710e6e01e8dda873300f4593435b807a2eaa170c03d1c49085601e859883fb))) (q (ReplayFast.packedGroup 6 0x207a2d0ccc1192206cc5fb432b80220794298862f08a6152476b836d06560ecc23885a091df0574032455d8c5e1524208855c8fdb27444778a570da2286a26ac4d50a91030672c84190fda03020e1c1c31033206444f42cf8cea19aa043c087059d070e0e18ce28dbf0e1c180836b06c61b7a40cc3c513d91f361ad8df48f571eac40c82728f572bd450a4425884a19a41ef87cc884b143460a87cd084a1eaa585c59d1e1d182e435838506d6284a14bc065052e22ba1dacaf70c150ece113858b045203641b686ba8183118c72640a5818202941d983cb07690ece05283b31add229e500843514052066453881895fb3a9c60c4af595ea0efc1e08d4695eb355c1e58d4095bb044c1f58a178cba1b72060d0d9018235c41d68d80942b354c6ac83c51a8528362768dfa885704fc215456189da15823d3c59b070d18f64b183868c170a2430542ff85fe0cf21f7c099034e1f1426e84e102fa05fc21283ee8c170804106860b140e0a1c447460b84020afc106824b050e1e9c31e860b0c06181c114849f04e6207c72c80a5129d209e0b2813b05e10bfe17f83868f4f0a1c435909b0fae27bc24f8121104e004457e8d83141a1e9c0b28d9302760bc402d8309070d283656e843e93df172c115810d0251248657a859e916f059c71e83409057279c50689c9141e23640ce86791b4d209e45b84fe80eb2854490882b142e27bc41380748faf069c3e281a509ba138424d8e2d0fae1e8a45bc8a7180d22b678c87db02511e9e60388b70f4e055c4564afd903e2aac27f4af59eea379256ecc071b0618844f6427384e63392555c1a70f8a05b40c249ed981a346c0d98ca48747303411d8bf684970e8c12589ed0c6e18c424049ed9ece0e8a437c8d5140a27ec437891c9107282448e82af13d90e8e12587a10745159624f813713f90e8e1d18125041a080414385010aca2254503892911061004455c9e313ee271436888d28acb127c6f78137129d0e8e12587a1074511be63682451a350e8e092806b00d20e7c0368123049600440f28279057e08041438af706e20ccc48c849f140e0e8c298852b089e11bc494813707421aec4d243a3873e246424f80110a42117c4fe8f7507b231cc09b8065155602c400e83a31dfa173433a88ab09da15943b587850bee0f142f84919923218bc4a8c95104521aec2c54951854205040bf86bb14252466435845f1eea08a20e1cd05195633fc0e18cbc915b30e42f28c3487470e8c3e6844f1fc922ae4558921122a246c36888b0911f271c4f288d50da22812139c2731a2d207e67188199a2208ec65e46dd8cc619a43dc468d8a221a32125c287049603141c5459b92c636946e24429870e20646e2424b824a092a1dac3b51ac1092e14480c506660174008812300d601a41cf83870496206436e817b1e72130c2e3859b0c56164c13b8429111d1b760088201073e1b74219845907b2019404988ac903314441b388188dbb1eec4a7424b857e08041cf8011123214c4295846f129e207c79c85c70496164c36e8850903f207c24f494f93ae23d45108a850da22a0a48cc2011ece3d5424f8117123124a64e48a0f13ce1b4446c4919893e207c45b8add087e0ad46758ce50b561e9a45bc951129e24a448c86d1116d2b8620882cc957733946308153185510fe55d843f15892b766718c3102ae342a555c921142e0abc4f745259556149234ec1a7030a18240d381a50f8a061400a80170d390a6604082988e2f152c33b871695b323dc04689408a53063429443fd87fa435c54f438384220e0a56ac34d08b10b4e169863a959700f403280430152009a561c03d00ca01f4013459980fa166255cc97b140e09fc4b54a31850209ec51847cb81aa11b20a5c3110f9600540a54ab586160c3424c8f7c8ea31d4455a8beb06462f9a55ac32506523112559c36700c9188e3118d3d0c4234e230ac2950c29115e83c8456815b046c05647f58fea0e42056c0ad1fdd2aae6f182da89eb3c3c7ba84f4953319dc55942239caa088c14e49a588c60e824c4c43920e50e461298f6504b1028e22c87cd014509de503839104ed140e45e89a3122626944d0897113120624281497f935609fc4bf40219c32008252cc93b011a23d230ac51b0c2928be0c2884287c70f8c3d44a1381b208aa4fac1130f7211bc33490851dc126f601c83a8930b392429c48cb9196334241cc7c70135201e0898bb114b206aa0d7c30500b500864c281af1be604b43fe89bd12063d340108e49205d00864038021107126f65f989859efe06be6f9812d021e06bc4038da3075506be70081af106525ee140827b130906be0d78df3025a043c3fe8bf312061e647a684990e5200820d7c9bd025a043c6f98da30b0625ec0d7427784ee281a4dec58312f616ea4ddc55b1b8a02bc71d49b3812a38324bdce4921690eae1d58cd090373c3440d49638ab60782403c80719a10c86602832119f1078605781fe804300840f0490383e2371a41ac09b082217820d7d01d106a078c5f181af184916ee2dd8cd691ff036411746b78dea179435b45bba13a331a2dac5bb090e16d2475c4c30b92171a405c1f51fc50086405802091cb375c6d283e707d213847a648e38a46159227ec4d709f90eae1d58c049197338c1208d10915f036411648ad9406281423b88d49157405c66d48a99d02) (q (ReplayFast.packedGroup 6 0xe644438fab1c920494143833d1e3236940cd82b91cb208ec4b884ff040a1e9452c419b80ea14e4724828707320494443886d0cfe3eac19e8da5042617241c884290cc618bc303819b0afa02944fe442980ea17241cc8f19024207844368539067a0e1c17e855b0aba258c2f080650a9202041398ae7095210f21ccc1e100ea14e44438473140e392433f8287042610a460783710c5e158426290190e52330c7168eb10732087a2b0c86d0a1e0174437450f9c5a0cf471187ce885310a42628537198614443d34429910e143c091806b00d210a2287c33d1c46369413b84fe88e701d42e48539093e0a74143821301ba07cc509442980220ccc2144391867a0e1c1b482fd10690376115822901ba38fa15cc67d089e0ae2180c08d12e107ee0fd8fc0851f229c4fe41e183c23eac03a85391f0a004444382131c920484092833d06fe0c041c3422386823c6408881fc83c3182c85981fd00ea057c09d8ae70a7222243468f850426392414387a680eb0784144807483c3088c03a41199f22428c2ad839103c101d603a828f0ad621ac08c8071104e1314299828711521a1428690190f810ece034839e8233386403a828f10d61efc07980f90ad600440f282c10402197432d909b1e1e0d0408c81a717e601a44148027070e02a42394391802a06aa14ec29d05430a843828c608543090411f8c70853b331c66c824518bd0a3e03a81419c9201c441390b3203204a2063c06b00d2009a03ac50f03ca0ecc06384c5053a21ac2998ff9051e209c15f81410fbe127c5038521140609e436f8a0703b61f5c03a856108f90a3e06384c5053a3fe4147909b0ad608041d983390e563a445f9429d908e3922063c2a10dba426c435856b00e2143c0f2820107661484160865d0cb60e447578e451e320a746c880c7140e1b7c50140c78682364406342a18dba21ac2b580710a1e079410083b30582197432d82a10256060c45787ee85431fcc150817f17de284c7578e448fdf127c230888e8dbb01c4724450f8766088c423886b050615ac15f8071098a14cc7fc88270a1e095a111c2591f561fbc1114391907a0cf2111cbcd213621ac2b5825304b203540f282010766004407e82c10cba088c71386dc8447096407e811f00d23abc11182750721223e3dd89fc8f9b156c1c346df87fe27f236ec0110dbe0cf2298c33d06e20c4a1d9c3b310d615ac70c8af71dca01c441384c50672388c2f086dc876719f470c8af700e2209c14483390a6201c46db800b0c5e1f340f28201050e388c3de83b3140e27f427f83f513fd220e06c8226908f0a1c423485799c63f246344847851208040f2867f104e01c442b83b3893e406442383b290af223c503423b8476360a42acead00e1211e7168e3e907f2294417cd09076231c23efc82f0451143e14781e50a1e0cb4395817f03060a842868f3f0fbd05062878dc9028220be133850c90570ffc1fa8a8a904f3eac038472b8e560e2a40cc32d17611d860b08d9300b51cae196872a85b31d8416c8d40884b036c212481594aa13b452b47e5852a1f2a3ebc8dd11be22c442388d08aa7154c114459d844e167415047c98c561f922b0c561140d0586008882702c11cb61d081368e4f1e8c1d487c90201030623180c08dbb11fc28685328cbf1c9c42b84608c232a1442a8a7c8c1705fc0af455d86d60cf214bc26504ce0a5c10e80648a57091463644a394da0ad449a423b93da08ec1d18c910366330224ec8e50945115667185e519d50ed60d28e431cf90d6e054849c818f220c063401b8cbe006a012c65d0049092e21e8c06829739fc7c8407180e2052c57b807109860a242e381df0b8a14ac125820d04021cb41c58c150679052e31b8f6681a70d6c208833c80e308041448287076a1574038824b03ca140410682bf07160e1436e85f906d2034c30587d7103d034e00885310a5618bc22a844f0c222b744178411028238b4069814a8faf0cac3bec3250646302236ec501140e24a4200883f1831157610082bf00e20a1c144824b0a02157444887d713d91576144828700e20834100855d076a0e2c15f81e5089e184404c87ed14a91846490849f01ae2c1400c854c8abb22ac50344d58da2278a17fcac915650b3e36e83ea8387282c4e48a0f059e279a038c20100e1041e477812881331e946788d0507723442048c107044d01c617f8315050e0a241da824b03ca076c1be847f06e202642288f851f22426c2b5886b1fca0cf40d3814d002222b440a812902ba03e407980c1007a009c03881c3129e207c44f8d01189a307401880910c221cf20e1ca07038624a204cc3b5013212f46fa8fd307b7135484d4099850e0a240f283b505fe0df41b8847f1232092c00881db067a02641ed856b10d63f9440a81290f460304189894f0aba1444564877d00fe1c8a2aec55d103e1e9644f83ad078a34222aec1c313f90f6e298852b0c5e30542ae84110f72015c3d283128657228466d42ff876a0afc17f8df5213618bc1ad42ff84960bfc10683b5070e0cf404c836906d60d8c17e832b1eaa0484477432b85120a1c10683b5070e0afc12581e503b614842298ed7065626941d988191056127c0908d9485ff0a2414382bf041a0ed412581e508c21164317869d1eea0ecc3e6852b070e00440ed833d05fe30541b183db08c6253c40cc1c31032) (ReplayFast.packedGroup 6 0x1404033833100da00a41068021018602140328129020e04ec09c80f90ec210ec1474085805204848594067818a021416784f700520b3c07d80850146080c061808f00ce38040658310811f00a407c80f301f6048404f8065027604fc0ca8f2d005207f403281610b8a3e1410384d10f6a204476a8e31011d080e05182cf040600a407980f901f6048404f876101960a3e103816b850e069a0b0c21100e23ba418540a38146021401482cf01f203cc14780c30422048404f81fd00ca04ec09f8161032a0834143820715ee0afc268830506120c4c052882302d50c4e72c86bb0a990c1604287de851f0b3c061828f04073674713802104061f145f9428f9be600a407d80f901e6048404f876103fa3c040428211040e2bdc15f83ef063a19ac529881e835b3c2c22b409f90a623ba042c28f013e021474b8d9d1c4e00842478203035a2fca042c09f01090a3e04f84a70051027e01482cf01e603e409080fb06fa0c141968fab1d2e3a4c2488493092e027c0fe806511de088c09f8761074e239418587e9102220cc416881f051d0c2e1018826860b00a416780f301f204841be833d041a030c0fe806511de04ec0b08195060a081c04784d110450b8e2e4886d0e750b3e80f802881eb043407a426f8c9a17c2125c26f0bba3aca0e1cfc11c2a1342099c0cb12d100a6062802881a3182433e863a805300a4051c20d00410216033812d02221e645f94029805213040628029010a184c089818305c6124c3d4848f0e2a0024099408580520a2404280c313790216143828906ea0df410680290422388c0948e2d021a043c10382bf034a1f0404780a3010a1ca43da8539004a1432014c0c5042200a42808029041a030c14482bf0022070c1bc8af70496304c06881131c460064391816d0f460c3c060848f09320b3a125c20705120afc143830b07521e8c00681a51b06092c4c8430b842203647118e2d0f8a360c42d8fcd064220841cc85388387081c1438289018600a410681c318260c2c7118e2d0f8a216c323827707ee0ac449841c3840e0a1c144821103860c2e1d487a3001a06946c1885b1062092e1908f0d1041070e71181290cd6294c086885705f221420b6cf250f2a3e0a068c751042203441f981e30efe3ccc436830a81a32bf442d40b3902a20a4073889480530a24108820d0052221c272837506fa030c1438207057e077c84c80d91dce02cc09087a307520344032800d1002075432f88110f5625c2059ce23093e1ea45038277026e070a014c2890051023e419885a80530cf41ba837d041a084422c81210f46030c1d48065001a00a41438207057e1e640b6808f0a7221b478687b5084a0c4c71880250866208c11d87ee811f0a1c3cc8207011e13440a4824a811f36241438799040e0844059881110b6081476982a910660c0c1f2817b0c2e023a1f2cd8310220b4c11d865f07ca190a22cc3751c4604a4758850f021a044424d822b0f52032c2b2424b88b2092a169c01109920b4a051c8a3102209dc24f84c70b8a36dc72590ac810b11642308085108e1ca426285570c6a144405148479146204413b81d1093e0034387482d9066342a3d5c64104e61eac41644279cd617da10eca6509da298a041c36f0106109c10e483d80f2363a414c879126a13b449948278a5a079a40acac7102905ae4c9816b13691f8e7798df912f11bc63f186f0832b065402c80268c87190c3f742e7898e0b9a412c1e317f5109e213835882d7259c4c0816b136d032e24780ca900331fc42547ef940e24444bb896112ea13b440047b5842223aa040c08105261ed445740dd8b2a037206cc0d90fdd201614387f39c8a1e1e32e82c08cd7281c44a89e313e627140c087870cd51fbe50986bb0d411f263e48a688c4b189467347df90461a6c42d47db854e360a3ebc41f10891f3e19089908ad72ff41948cf2863b0c742b547a79b8a03b44b145b3896616ca18ec31d0f4d15ae18e8d0c82db08441438207057e05b2056c8e5015914ae29589ec82db15ac0b689508f9313c42768a668b3b16744f747c783c630d2190c8111206201218ec32106520c745ff47c193de1aec3ed45b38bca16ca3d3cf8719f515ae03280d90ad51e966f8826720f1045e5d881168ef7207c2e588568e57143457041339a0e04cc6014705930226dc4dc8973048e262a36fc08d12bd18f621e857f0e0a1cac36f863715ee0a1c144843d098615fc109877b0b9218f23bdc4c3019518f6332855d0c791cae2bf80748e0b15fc375c43d0a711b7e44990b48dbb0b141638d5c895b01a4256468d875a319a26ec1a709ba387c430462f886e09ca220ca0313fa1104504443d8c5e083c15f80710d1a3a4c26282011b6e3d9c00580370c6e1f240b38af705123d9c31b85c70936164c0d48c07087a38b46e8468d841e01d231fc1830c7e04aa317c57f00ea39247b34087810e0fa22bec2af146d03261d880c889eb372c27a456b8102221228bc333111907ee28b81fa8ac30664375455d832e1dea2a0c65d0f8d14fe0c48e4085ef0b1c17b44a98c2e34ea246c53f0a821232239c82519c9021e0be8183010d10a68088bfa82cb0e740b243e592f2244422289748337035478c8b0b044d01d60cd8075179a14e208cc0ed02310e662898fd91d750e461f2806483c30e1c6e28212833701d429c85c903c2))))) (q (q (q (ReplayFast.packedGroup 6 0x15d400b854d08da17142b2419580a601240ca81c9024a2bdc228825d1f0a00a400b82130d0a05ec143822704fa159c2b241c980a601240928e86832b012412e819500a60124092802915ee3a1c228825d1f0a182c0f3830d094207243a889f11ef204dc4eb820f102a1a1474a828705c618943d68a0713ce1b44507430d80a6079c0248123024a3a1c10082928093014c1868183009204ac07c8de0861b014c57b8413061a1efa209c0110016005408788ef0dd10c3600880f9023e1bda12ecef100a7014c57b410785a20192029c10708a200a40088df300a6386480f812101e603e427b88ef04ba0d6c1c28f7f041e15fc60c87ce820f041c70c425d8022048407980f902ba23bc1ad803d0619041e22880531be600a4008901f024203cc07c88ef06b60e141078f7f0afe0c847e7405384ba044c0088129020e03cc07c815d00a60d6c56588210936396212ec11307d20fb42eb8750833f0dc419883330a1d04d62e882bb09da063423286750a8604d442c847b157e370c015876b0ee2017c37187850e32082c2f8884d1d4616b42d28079082614240cf869304ba1802050c11307d202841b7488f82260d8c1b3816d00c904ce0998573111b04cc33dc67b1081222e77e88328bb3176435046db8db630a23f4c20f0c251f9668c81b119451b6e61a81b1184914ee61a894d19cd134e45a894512722a644a04463849a1b6a170c6bb08c50a4e2cc81d884cf00346de41d3806a1b6a084c513005210f429d408184920354133810904ca020415f87e903a6077c84c8341052a0a4c04d806506da134a0e9c5730fca0b82084c2bf03a5020613280810b323a0c0f981090b0242623f4c1c503ea1f2a0e9c5cb0ee615cc0ef40a783ae074c3f480a701d116f62de85bf059922260888012809f0d8c55a4037806e013a443c3c5078e31c2442c1e31c211b2e45b86da832312e4365819085b712e416d486f8aee1402435c0a3104908fe61c8ceb03c63472119c233047e3172434ca59134121862ba8c1485cb0b9477a8cd0821307ec08447cd8aa21f3242dc0290f6a0e2a1a7c5c1069d0e963168633030901de03b83a48d3f12e434f45b983c616e242ac1bf026d16e630f84b70b71214e43488f885b3031418a902b05b120962888cb88a2f00a431e432f818a377428b404f809e0cbc6f043b7858e0eda134c2690f891e466af86d28eff381437087908c8b2f8c4128c0a871f25c415a89ac84df19d41c742218c8a09ba0d5c49b044206aa27ac8651b6e003400788988447035436d834109ea0d6c11146dd88fe18cc23045418cd21502345c0110efd0b8e14482e2844703ec11140c9863e03222edc67d10a5099e3348266869f0ccc345405180a2413a123c5db048d02a6054834e85930b2436e4525897214920cbc19715851f8626387e087c7060c1f1469980221a62429c6071fe5196615d866f0ba21962425c59903a9211e01c8dae904f19d43388a6c9047028c7e841dd986a32bc0ee8ce690430fac1f484df061d206e1ff89529003080448943fd87fa3cea3f7c90103cd1a2e1b18dcc8adb031421e4553814614da27cc209050e3caa048cdef0aa6380c04844bd80821a2c79b40ef9f7a03bc1b7866320d50f6e25e856d07b613e23efc28d1a4101b6036899a8fa70a344b646239c7a08040ec45498c4634dc698861d1a69132e2a48212874b00c42654117822e0e923e0c02907091ed6731815f8022057c78b80c71c590ec61d890cc86c300440258360833704f40cd829a87230e4404d42f78b120bda3d5c7d319290a5e44b8850842b085414b47298a221ca23bfc1451c7d094e2e082528ea300a41d383a11cb2005c71142678cba099c350473b8ffa084a330c66100e11cb604a87158cee100c031894a87cf285c1f3468d803a00340e785c2850b0a14729466b86c60cf2075c0eb183519863218eac8cbf165412682228c9b23bc32045b18cba16c21d9c06b0765191e014838a8c8700a421e46399f5e1cb22eec46908ce2a222a4c43d070912767968e590c0618e2214c8b900c625ba171c2871425028e26484c50052177431e8289085215fc26184bd09261244247853907160e1457b86290c7a14e433f80af0ab60a5c2b385650a920a1c1718119093a0f54391859b0fd20a2c0928099102a08ec4b88a590145177601485dd0c2b15fc309ce19071517762bf8029098601d22e4ccd3193e344a172c2e50bda17a468d44c98afe125e014821288b3391c052445782ae244a214c029085110ee3348f4b06dd10a62bf84c5084a18f42148af7071510a671c8538884b15fc4c24297852e284a061c1670186244a1d8c3b1078e1a321d8ccef0762318a1fbcdef085a3c0a1f9c49f04ed0e0e240868107090e061c1838087cb0a1c84643998d063ea21c9c51121a90c763a88c13064e07742148329195d0426084809a86270cc4280430b9036228a182cf5112c10b3e01883931d950a3e06d90c080df065c16881d703aa008c0fe4017801e005c03740b1809202c2123c30707d9081e21e885484073eac31e41958afe01c20b0c0550d5105562778ad28213146c0ea40c38186055444540c398ea31040a98d528147312c61f866118ad027e1318a12810309940408064811f01e42828108810b2a942918aa080db25bc4ce897d048e261a033c2150c2a026a014c21100ce) (q (ReplayFast.packedGroup 6 0x28c084814320ca13dc5cf41098066000c5b681e506960d4c27b80d7075e2e4c0d08109099e165c77e43af88d614141a386fb0eb622145c2435396ba0f24589434b878a0f4459680d7069600c416a84b708d60d4c23f83af1b6a2eec20b8ba10a990ebe30f8b8886a712dc235846708ca2a4c8378bbb068e1c443518db51e92185c7b1434b83c62e220f2c1e5069600c41e287431791079627b800903ca0f245e4434b97360ebc5cb433588d2119454542fb88d611a417d431f9e6e2eb20f2c0091651028e5b6800307820f2c83184f7173501ee03c846b08ce1cfc16e404188d611a4232831f0082415c17a403380022da2001c00116d2000c18a8b6d08d611a403d80a3169a0cdc19c8bb317b22bb402082f50e021bfc39a870b068e2f0c0f28033075e0f0474b8bcf10ca2f7a0f2cbd908d2119459a840681470cb41988ba280f7000c18a8b6d08d611a42328b5d0bca028c196803307920ebc1e08b1d172e2e7c0848b93068e01ec386410986c641bc1a981a081472db45a88b5d0bca0c5423484651e9e1c0403dc7350819014e5aa8b6109ea2d62023c07705b5000e001831516da12ec830846b08ce119401983c502862eec20b8a7306e22a4a019c46500660dc4540403388d629ba001c31516da00c482e800117a20b6c377868900062eb41988bcf008e2f22001c3151e9e0c6c5e7833b15d100065b680030002014c01981090afe0c540f2863d15f611a423280a310462c3429b8af9078a17a42888405160e1cc437d807a83cb11ac232837d06ea2aa41e28b0c8213000c000810903ca14442a941e588d611941b9837b14e904265b68053006612ec000831520c22d52023c3c5008d014e2628001062a000c5b6832d066e0424412805282130cdc19684c5062a11ac233846908ca07945d78b03176601e42f28335080a1cc439986fb0eee01ec1a58b770916042430b85b2866b0f247d58b2083cb1314798846b08d207947a782f500822bb20f2c7010dfe1a2439a870b0eaa01ec1dc81e5066a2dea0f2c4cd03c90ee65bc83358afe208a0f2c4b3098a11a423285e5080a13cc1e4855f1f56330c58b405388d211945e18ba9177617947a787010e6a10141e48fab164900ce0008315000611ac23480a300660cec1988adf171e010417a86ff0e1615dc6618df716ea01ec5c94033973600045b6846b17461794019837114f100ce2328a9c8003014c7568b6d000200cc25d814304822bca0a1c3c520cd00ce233846516022e6c5cf83c1068a1c343a0844b02ae2e12000c00316da3ab40298033169a050c05184bb03ca2c341e28317000201ec2368af8800311ac23487090df61bf4377800105e9079625d824120c20c64437906c82872e3c5d78b0309760f14120403380060ee4051833500a600cc7568b6d081203040a18b9b172e0ebc82d87210e1601ec2368b748287000c1dc80a3066a2db4756803300a61024060874509be050c5868b09189a416c0f287210c2e1c2c3d7807b0aba2be2204cb1d02862bba1dcc57b0c6a14e219ac56f0aad07965b683c50b12416c348871d0dea1dd45e085b315ae0cd458841438976028c12083b9078a2f24596857f0a72155c31a80c080a710245b68003160e3ab45c98033164a050c5df803117760f1402380531785050e0a183cb0dde1a242098ba906362b9409281e488270f2c01880a31776011c5e1857709f900ce756840900062db42268033005e104c5c983d11776011e2348465008d104e5b68ead0006102422684b30066104c5a6446d8afe330a16ec46708ca414a019c44d16020f4401984b308da1bd416e8323161911b62bf875307a214e430b8aff048a16d42f28b0c889b11b42268b1088db123c236844d1785123e1e883c9173511b623684bb048111b65d1844d8aee1f9a209c3d104811026001886a84830d143838cca83cb11a423284bb00620b7c37786f50df61cd41a28b8317762ea42f48317080901de6f38f4e808f0c8c35b804680072bcc5b68029087a01dc75681e508d211945a68b3f169212ec2bf807116ba2d141e282410bd2000c58984090e621ccc37d871d0eee01ec82d85b716aa2d642c281a0800711a4232815108121cdc0014077887a2db47568b6100ee0f041e58b9a80ef07940ed80771692055c579407788262e1457f8b73097601da209c46708ca188422687410dea2bcc0a18b4c87b7119c2328a92876711ac2328a74874300c416d431b88d611a4020831b05e90c361ba843c85e31e443b742e380d601a417886e8832f1f7450240ef827e044c39182ff06d603ba047c5eb0741014e2bc83da802b002c00a84ac8093012402980fb0f69014e02487b500a600a4024837b1f0a1bac0f380f301f22bdc0ae8107038e0b8c77680ed1c323b942e281210f8a065c19e81df01020e9c1868fbf0de2023a186c5c51f7e34720e3c1251c31041e0088023038e041a171c04900a600a41bd8f850dd6079c57b815d01f236dc24782e301e63bb424983a7095e3cbc38780ed1dca0cb478c8ed31f7e023e6628c0d1a12340c61c8cfd194a00ac2c680cf011d0b8e0f8884280a72bdc02980f901e60b8c4778023005201241bd821285c7014c13ec121023e008212ec05301f63e142e241c9876604a20caca310479014e3da804980920a240e480530092049457b845104ba3e1401481950d02) (ReplayFast.packedGroup 6 0x2ea2002c45307660dcc18a8433029a012c57980c9006211ac234846506c6105c02184b905b6308c37781db0d120b3c00282f5164241545d640438096032416a80010b46195c328864b08ca2cdc5da8ba500862b042b18ac4809f0f1c5dd404b8002014c2c98e4d014201fc027846b08ca29d402580a91d4205f40bf80ab06de0f7c07f40ab8b263934334836907d902a603f84650142013c0258ea514722a0407180010b4619440ba816f0c962a7c055800100a6164c03f846510ea11ac53a80d71c9a028409f80a88097000402985931c9a035c03f846b08ca29d443a80a10836012c23080a98e4603e41ad404b80a6028420c841b00fe119443a846b14ea035c00085931c9a013c57986370c66297c7f6809b0182177c1f1836f01521b346d0804b15b211e430d89a71dd21fba029c0a100fe013c071800108ca0cd454080fd01de18b4218817d08ca11ac53a83e9153a0bf40298a4481df038c027807f0142119454080fd08d629d419a86af08c2183c07740fd9c06119451c80010b4619440ba816f0c96377c2158a9f015706644a040a180fe119c2328abd00fe11942338469159a00047968ad108d62ac40278af31f06375c17e8da114c210045dd8bc916fe0d146dd810880ff11ac233807f14e601fc02480e30002168c328846b02ea05bc3258629127229bc53d885d1f760abc4fd8a35049a41e203fc07f06e2013c02480010c5202ac7f6814b01ae171408982470022093c07e80a115960c241ec414b80223e0c71885c50612198c07e87b28157038c00085a30ca205d40b7864b08d23b6c53e907b1522380c2be8fba80ff0dc42338a7f14862a5c029c40116b9013e02980ab009e0d8c1bb83710002168c32b86550c9611a47928a7d14822a3454784eb08023ad41af404f815601fc02780e30002052c12781a105863bb483c821b04460d3c700422381c601fc05581a105863bb402790790436014c792421b8002168c328846b02ea05bc3258469154e2524557819914790686235846701da20440f389ae829702ac0298001181e1712055c465015611ac53a40ab86c60d9c06482d5000202ac7968423069a119443a833500023bf41cd8a17097e19ac2fc8a4481570d8c7c1833480ff000428880ab098601fc2c98e4d1e5a10840088a170e563bf203fc0010a2202ac029814b00fe0dcc18683928157130c318857b0a6501fe000805302960d9403f83350a22130c055862b00221ee20a5c5110986052c10d407f8002032416a837706f20e4c03887e880a700047bd807f06ca0d8c111837106ee014c5b486370a224202029cb5d019211fc00081a1075a014c5d6844f008e26245e7422388d21194545807f06c600047bd8f8280ff038c02780011ef6088c7c1807e844701fc20e87d7076611fc11190c517420e42111c0010fae372c20e82a30b461944235817502de192c228844f14de24e451a8a7b03330abc7dd407f88d611a4538404f800211a423281991b4216541268fb7009e01fc7bd8223001a096c16f836306e23c6c54542df8fae0d5c6e58ec684b700047bd846b08d2096c6eb8a4c84b700047bd846708d20d9c1b18f1b14b6107c333407f800236847db804f08ce11a416f807f085a0c7c12d8a5a80ff01fc00042df800236847db82df001a09342ca83431c9a177c1a3831907660d1e0008da10b2a3edc1a190211c990d0e233846908ca10b418f836306e20d0a16fc24d0b2a1b2a027c3150002032416a804f05bd0d0e78d8acc863f11ac23384691bae2ab216fc0011f6e368416f807f863e003403f865f08c50c7e12685951b4239342ef811d063e0d8c1f6431f87020c661ab889b0a290b7e2358467085a1774539825b86c63c6a027c315049a16546d081991ef6088c01a8ee70bf2375c0274245800a4162023caf3019200c418c804680f72d8403d8b54819303245a6424189b239ca0afc6370dd5050e1b587228193050c064800120ea1c3c006814302bd07967bc83e681930794589824100021c3c007800b066e0cb42328b6516a22d7402080c907862d645b090cb1ede1b7420c881903661ef459d42418002131c7988ada83cb41d40004143969a3a4c00041098b1a033c12d40ab8002130c2bf8f3c81470c8c25a8e2b20a101de18c804380ee102a000c00115e500ce18a8325062e2bb4571836309ae1f5c02140039f660d0a000cb6d006612dc051800100621d0c120800300122eda029c46b08ce290c539831706c62eb2004c46503422a02001c0a300022db401984b70482000c00480ab00a62c9451f8bbb096e0904192831715ca2ea401a80c5205502ae01884b705be1bd43a0844916c100265b6803301460024000405388ce014a004c031096e0b7c37a87410892119c0048b6100a7105c53f4009806212dc16f82410de61d7437a8753001216e45c34009848a2e1a000c109028600245aa838d00a6028c019800116da119430e84490e821d7c3bc8b3f01da2a1c2ed8a80801304245aa81430212028c019800316da02ac0f284691e823bc40048bcf063e2ba20f2c7010d221d0482d844900a5050e0f280a302850796051810917260686235846914fa223c537414388ca2a02084c0a316da00cc23583470e1a1d04224800302122e7c233846514fe2a042278a870c3e2e12084cb5d09823bc451f8b6506522b6a051c00316da))) (q (ReplayFast.packedGroup 6 0x24e42e88113021204b4439885904fe0a243b5891d12761e142d785f0822f0fe481f4001928a157c04f83711272150c3d0891d10e60a0442c876b0eda045c3c285e31dca000449341178abe1a144a2809f06e2120421989390f4224742d587710ed21c643b28b191d4638cc176833f0bfa17ec496893f20f2045c70141399286250481f874b0eda21cc471409f925e027c09c907f1281027e497894309d60504497894309d600a445a8287124e1744031809f0f1a1b240dd409f89d6027c2fb41418a02335209cc029116a05044a18139050224720a0c18d04121cb448b4139979a251c33b8029116a100c78e874b0eda13ac6fd88e30257200448b410980d20c0c4a2812b06f6250410489170352042452e892704fe06748028d24825701a40958333100d04ae4a1894500ba2974493812b04fe245c3bf819d0d824292095c1391286251401488b500ba09fc0a0812b08ee25020a0c94300ba0dc449c894510e621643b586c3037504e601488b500d201ac0088093012e1c8c49c83d905fa1e9a095c945005222d4034806b00ba00442198af712820634095894310e611ec49c82fd2042201c4938dc1122e02bc6e289630e460f64076412b86060824757891702124234493819d192504261048917041e244c1438927033a30942aa8c950fa2078c651409f880224ea028c859127101364a0837b125d0076308882b151e0fc454e4013802603fc729801d179a170412c401d802604ac0c180ff0f2e394c24d87a902fa39b41048a13019608040f8801d04ee027c4528194803b032c3db8a071c920a6c3a4902f1fea2072009c04d003a004c02881088027013401a8de1024a047c0148011002604e4171401d809a00d40088165024a047c0268141003a092c0d2401d809a00d40928011003a07dc406401d806a0074080812502822f34160865d1d66094c7294141809a00d46f08125023e00a400880d50ac2074c35a8599179a06ac160865d0cb610bc1d3843707d611cc08a882c80a3013401a8de1024a047c014805103ee13840d280070273166439d8115887a079a084c03500220ea41cd8bcd07b2117a04fc0ff1e56394c24d81f70f2e0424144809f07e504263d480ff04b209dc509882f032903fe0888af081fb25bc4fc852313ed03be7478c1a81931df42b540c398d20f4468840ab8a9225e2054c8b912ea25840c68403136611f2051c67b0b8902862cf848480ff26ec109407b9146030a03bc1f303a101be2ca806f0b7e01dc114822d02723edc0b186331f5101de74382ab1b4101be762860b216607f42ca85c71d8a3c5c24a822e80a718ac318804f0136122402984c30aad014e315804f09120502027c6372002163c26185c6809704841bf400180021962021c0011b85010600086968067166403740098c5a026a003c5610229001610a849e800712fc21c82cc80032bcc064804b000a00240008003165a0eec82880770e3e1a445ec86fd0dea0c6c17d86ed15d62dc45ed833b0481000e000800500122bcc064803108d6119c23483ad062e000c1cb8395000e121c3ce82f4800703240028009062e00041d68af3006211ac234871f0d221bf437a848305e5000600280090002000c0278043009603245948bc9078e010403b831715d22f3c19d84bf00650016001804f000a11fc02580c905aa0d8c3eb841d007a10440cf878e80130004001804f0086012c57980c900622c845d78009175a0f1c0518bb28087105c862828e801303240258b21078e00240028001097e010c019c46714a200140278003000211a4227841710c6079452740098006013c02580c9062a0c8c019832f16420f1c004404f95ee0012021c46b06e229ba001c04b0192000c021804f078e0efc598404f95e6000c025807b1625010e5dd800315e60d143868741009603245798bd5165a0f3416e400396ba0014021844f08660324579804f068a1bec3778dad00060f1c0258b1280072bcc0648005006200042d186570ca211ac0018a6f150e217c1bb8a82809f0014021844f00961ce421980c915e600042d1865108d605bc0bc864b164a013c49d8a6f150e05441b883790c4e28fc47a879b064a43aa021c04308ce29fa021c0050002119c021825d127d013e02580c9009e2c92021c14d08be012c0218c6115e6000430b863700a62cdc0f1807e808703240218af280ff012c57980c9006211ac592825f166d014e002804b01922bcc2358467011a29cc1b88a4305ae014c0a88b251b6a2cda029c46b171a36d45c3400588ce11940028a92808705441e38b88800b010c235846514ea00141ba837311ee2a6c029841708ca11a4545846b14ea0bf46e289d9204228943688a9c80a711a42328a8b08d629d4023c2fd1f0500162328a45000a012c5798a81153a100459681511711001600284651281010e0028af308ca2504021804702a62e2a023c04b18c1010e0258af302a2055c59840058096059c0008005009618dc7aa4005876611941ed813f066a2a0400281430096032459083c7175d001600280c908ca2a0452280430096011c18b8bd90b06216a021c04b01922cdc1e38bda800b119c2328a9307660dcc18a8433029a032457980010b46195c328846908ca114c0028a8b15362a7c17e8043178a217c25a906080872bcc064803108d611a425c82db0a46418437782cf048a) (q (ReplayFast.packedGroup 6 0x364413b83aa8067006c01180f301f203ec0f3820100a6220401981d880a712640d382870f0e4112019c1070b3204443e2402381e603e409e80330046006c0e680fb00920a1c107819b0396014c14a81ad0c45014e143801101d20d6c092829f13de124c35d82bf0bb100ce00d813d01e603e41608d9b06c1009601483868047006c09e80f301f203ec0118fff1d12199c3068a12803703cc07c827d004a006c0fe80230331006e13e80f301f2006c0328023004a066200dc02501f200441ce81990582197400d81a31c89006e02980fb0b8a00943fe813f02ba006c13e80f301f201247808d91140e14f403a88110b76016411f80330bce42643e38d8a80eb2ae40554059827e05740298025003609f407d80f301f20124408803309423d0c08b853d19c9014e724802580360a1c0298025027a088a012c2bf00a642bc1438125003609f407d80f301f2012400880750dee23bc3269009093a00947f480cb111a1f847188033102208b402c86650bf226544cb89871332266c3c9899280eb0a1c07d8f01057e014c092801b01e603e4024801102fe008c3e284970abe01dc0a6881112e201d477480cb1d26086c0018ed3040a0aa46c4809a80eb1fe440f823b03da20c2029c2bf050e049400d827d01f603cc07c80e30b8a014c0bf80230f8a125c02d812b1022066c0d0824719d601d42c1823a80eb25b418287de80b705fc0fd86a10385014e07d85c5057e0a1c00d827d01e6012407481fd11de04fc78080531206027c40881f91f1a06842a682731b0a239413b405381d204fc13e88ef01f6171400d804900a620447c681a11a2d014e092827d01f200a400886f700b60a1c0fe80e9027e04ec15f80f3009200cc268880b0942146c104854d106a02b4025c11b0711006e00d827d01e603e42898032803709f407980f9002201d415f80df00a615fc24b8023009603a44778025003614342e180590106055a06fc07503ba03ec143819b057e03cc095812501c616447a381a10e0a091c06f8209013e08ec67587d30551037e07d859104fa03cc07c84970a6a008c07488ef01be3eac0524075805201d430a41dd843a077403ac0fb005239243fe859100e908760ee82038052080a0eec0f9207605bc264812504fa03cc07c80490412008c28080e911de0c7409f847303ba205410e84350f9109a60248646840f103c41e4187831a1c520b0c161030d06be29782068237046c0d7418f82fa09a203ec18f076d00be40b802e80ef01f403b41e184220782161c51905990af66cf876085470b1c25e429183b60c2a0e1c1c300c9020e0bf8082851f1dec4654187830e28ba13fc7e519ad092e008883a8487044412540c981920c9a11bc23704863172138c4370b91097e62f8c6d0362316212ecc71198a08d411e425b91fe095a129c08d11f2148c47e424d86022352123ccc51e0231c20b9c5291e0e05cc26d8746848b19d4506424185220002116c9ab134e268c1fc84fe84570d8c1c087d7083a11fc01e878e845333441e38c5e844731fc6d08e4a800715cc001421b805a2ff40158c2c842b1ad441d40c5818a005a017cc2d005e318a0f2c2e1074d036e7dc80da83c315442a78fb883a326a410888bc835717f413887fa83431f8c77f419980521cea0cacdcb0a3a0bfa0bcc59903cd05d66308cc7046a32d20b7c0291c321ff41c5416b99ce05963e38d1882c7128c503415f874a17020abc02902ae132c100886d1ca60a1c0af41578cfe058c248850d02ca1aa47ab815682cb132c100802082c7132c1008537098a055c0afce19070d055e31e838482a703fc3f88896822b08040ec8114829701a403581448287048442541418b8a3bcc6384139932213c44d541358afe0474756401f803e21141aa90250a3e0192096c7571b1d037e06f8fc48257089c585822a800b08c4002829c823b190c1968729021200a40f0411784621292084c37d0afe2bdc0af8074813f1f1409f84dc81371d8c7bb40519ee232ea027c02903e21cea016c031005a2f8a012ced5009e0092026c62d0c66026a000c0510422027c0268945022e13c4497812d128a045c27484e709e2014410489170422027c4a0804d116a0004084893d0b9e1f5402f81b30732249c0858ebd05e21b9c370854b0a8e1cbc3c0850b0ba60bdc358411780a2084445a809f128206344a2800102123a3449e409f809a014410888b5128a042449e837b125e13c40318209122e027c15e8938813f0ddc028404d80a2042449e894507f60fe40264051821224f44a2811d128a21cc4a18001021224f42e785f70f161e243a6876d005222d408b8941013e0dc4028411d87ea24ea000c11d1286042449e8945005222d41408873123a2f344a3800112820fe485581390255047613c87fc821304d449385df023a04244a282871dfa027c7008209106d04d6084892f128a00a445a8135041213c4152806304fe245c4a0819d06ee06e449c86c11c0a3fda09ac109013e2512096c37309a5042609681130606042410782091be63804489891702d6249c0ce85551096144c6128ca303c63252096c12d128200a445a89450faa1f644a18113021237cc700812910e6249c13c82891b82247448b813512720bf40578dc51f061c8c2ac884708460cf484c8358825b04b4493811d0bbe12ac6f9412d928a0dec4a1867506e2) (ReplayFast.packedGroup 6 0x275c355820110d202f2054c02911ea012400081890da211ec510805d1be5028e0118e22801f15fc02d8023041e00a4092828900f61a0c143800f014602a40ab8da105ce204448982090276171473880c90fb6261a054c20905120a1c0d380f91d15028e0b68289041e016c014800f1022049403d82090d060a1c05182870512082402d80230f460692051c13b047615d43b9400f80b6008c10781210512003c104828702861344250851b0b960a7c0bf83a880b702a42bf88110afe0a1c144807b00b6028c054820f041200a448180b9024642cc45186450652055205ccee91095028e02d807b050e00a405182f9021a005c09440a3814601ec7bf862481470a24503805b0b4601ec104828704f2028c4f189c50ba2067405c85f10f1a1b240db40b9850e0a2403d80a313c608244e2819d0052234c13c86490ede1b4c36181b681470a2450380a900b6168c007807b04120a1c13c80290172028c2fa840111b1028e14380290512233c10488c7033a281c2e880a900b61a0c13c87810f1a381437086c91cea3af413081b911ae236c0bb805d0a9e07ac05181bd07de03ec74d40b9940e168c03180c1017206e436287890be2174406e40b98182281c2d189c700c602540ce80dd0f161aac05c891b0092061c4f540dd80523c8c2f889e90b9a388c8158efc8183281c2d180c1138e06744f240c18c92018c0dc86c10d8a38143c4876f0bea10044eb40a980b6168c03d8209041e0a241438279005202a4503896f11722584182896b085213c40dc85d10d821b1470287890ede19242f840a980b602a4060820f001e01ec341802910a215d421c817b1f9e18a40898e230ea240ac1f440c184120a24143802905f2225c1bb8fb88153016c14485c500520a1c144820f00f6057402d80a90d3603040c182968183083c03d80a90d3600a4143828902ba016c10486830256037442840a980520a1c144820f00f6057402d8e23002e0be4418885080b702a4144820f00f60a1c014816901520a24107807b04121a0c14380290182228c09f81231bba005c02d413f91463ac47118181000a15cc19040c181520a2403d82090d0615c42bc80c102523ac4711818f000a060427f40c180f6083c1448287005204fa054c289041e01ec14380290152030409fc1231bba005c09f40c1815205b410782870afe0c82054c0490512083c03d82090d060a1c01489130152030424f8aab02da360c102852b02a21eac0d98bec82db01ec7bf40c1940e25bc182842909e22f947218bf081530124144820f001e01ec1048683050e00a427c83bd02fe3dfc2ba8005140e25bc18280db09e230f2007c07b0412083c3418289050e00a4006800f01820494091813f015205a41bb857507ba00144b8416982ba20c442b415d8cda281a054c683051202a40abc573108102a6007828705f200a4144820f00f60034104800b034a03040928123027e032c05483dd061e1c940ab88511f9e05b44184157940e25cc4b78305080213c469440a980520ddc4188851015104fe1048683052204fc2bf8eeb102105566bb880f184904fe2bf805b902208fc40581d500b627c40028a070bca05aa09dc13b140d0306104828700f6083c09f857f018220440a189f10641030603d8209050e002c0d2813f0242083c34180291efe15d427f8fcf10620ddc1c183dd104203a40608794827f01ec14382890d06003c01d8029041e04fc2ba86a10fc2127a09fc03b0412002c0d2800d140e15fc7a0813b1006204209dc96f060a10a42788c1081f715c4144801102f6032c17740a9940e10a4054896e80f703ec10180fb00460824144802900f600e41b9872680f7082407d8289041e01ec1bd86830abe160c1b9833d05da008c000813b1dd2050c40881d1135626844d3899f12ca02540c684430e2d04ee404884f07fa3efc68b412b89a205a442540fb80f60dec104820f050e160c2bf80151c460694190822c80f7049409181c900d6048c092820f06f60824144802901f6171423083fd027601ec09583cf10d230ca095c5c51b6e345c24881a11096204207dc06b024604941448287025604ec341820f04120dec034806b109e3ba442588110d1603ec4b88851134e0ffc4d0412b80d604ac09dc2eb0a2d04ae1448a07041e13e4035806902460dec10486830022213c0658ee90006212c09588110d1604ea09ec2a7131d04ee4c782a7122503e61048683050e13e40c780f90d3904ae0148d83024a01a4035839f1356090447d411b8092000208bc0230d1d03ee07d858a820f11140b941018ada01a408f8179107503ee11381e1110503e6011812881e7146c14c40d581aa008c08040df836a06cc13040db849a0002056c23d046e0972055cf291341027e06d81e48137008c253408380461ed203ac15514d90056008801480e310cc011816680b31b4410089c68067008c3da803280a731bc62d8c6118ba3194146869e80131504004404b80461efa019c20f04d1008e01480f90036083c011843d207601c40b740238052004407980f900460d6c00d820f00920e1a011c01b0402006c0f38029002203e4029839d027e04ec0ae802301f600cc4028f010036083c0248fe70a5a3b2425090991dd2385c02c8125057e0af441a8309009501666c8853d0b91014e01180fb006620147808049073603a43918e490b8a)))) (q (q (ReplayFast.packedGroup 6 0xdc4143802b133e053c0ba402b84f202ec3788287051200ac05a80490002022405b831500be010c43e8a0714520aec039832b07421bbc3438131020a010410540738b9a175477e8a8e8087150c33a885901f21dac3b885050d861e1438c8b190086279403985cd0b9e3bf45114073825617c2021c6750576174402185f10c32161c293875b00fa06da015c1a902e605b40b386750ba221643b586e30f0a082c426807300560372075c1c7001e0dec1b880eb02ea050c143817302da070442c8ce70ece078c3bf81350402061a075c0ef024a003c19e82ed00920dec0ee80b50002023414382091352289c10089db01d617ca104cb190e361c4c36b876710b226ac514820117ae27720eec04900020234007837106f629dc4cf8287029f080450f8a790da22752077c00f06f601240928371067a0bb40e382090002053c1438bfb03c6077410080ef02e607047d2818681df03bc53b8a1f0d4a2752077cef71bd203bc4ed41dd9352267c0ee847b0269053e0a78bfa8413003c092833d09c60a1c3324207824a2fea0e3c125001e071c19e8207050e3692103c125001e071c05d8ed2838f003c05d8107038e343c68e83c500e1071e00780bb19e905fe143820107690246048907881932b2417f908300c901665028167050e01644f2400f801e071c27b8f7f0191003e70c800f012a291c0bf8a49050e3dfc43b8a190da2273c100816b1321003e0078e18840713b40fed0a91f26194c21341f9913a338a0fbc1071e2604ba0f5c1eb1f1507b60f08e1683d73e140df41c983b60c8200fc511003d06ae15781aa8037006c0e441e590aa1eea02dc2690046016a0f0c1bf012a38620eec001135602340b641bf8afe191c05dc57f017606fa0ecc00b19b505e62d5878b0f3604061108e36818f0ffc0bc403d8a6200f419e40118022031a055c011020100a601480aa813f00a404f41d580220b0a0e8c0110b7907360088214839700a41294115805204520a5c0110295036e01480da80ff00a403f41c38022222207bc01101ed07060148852828b00440a241bf80521baa058c0290161021e0088086837b00a43f641bb802227d20dcc0290a0506d600886bc835f00a46ee41ad80221ffa0d4c0290f61069e01488d8804f004401341a5805223120d1c0291171066e01488c0833300a4461418f805223320c3c0291191060601488ba82ff00a44764179805224120bbc029121105d601488f282e700a4470416d805223ea0b4c02911e1059e01488d482c300a4458415f805223a20aec029121d055e01488b282ab00a44734151805224320a1c02911f104d601488bc825b00a448541198052241a08bc02911f9035e06b811680f301e47a4814d0a0a1bbc37986fb0eba0d245f0840f1f4d033e00787fc802f16540148287182e005c4f740cd9dd2171472581d8811f02542124051886e116c603402b9ee60332005c00b026a33a2005c00b19c613dc83a8c61028633aa005c5211e2a2fec19b8ce718560cb466e81b50052331c0aa86cf0016157c0ab802b00a23382015cf1517f630ac0158ce719c60f5c04780ab023232d443f8193019e337c03c82a2811f3c546c140519e2a2fec19b8ce718560cb466e81550d9e055c005855f036a331c0a8802909ea337c03c850500a20d741c3847f011e027c79b840f0259055e0f481c1036632a40f88c94811f3c541ea808f037e106c0b08d8282ab054478a8337065a33746158ce719c62fec38186951e6e42241ea8ce109ea337c103808e80173c5419b8ce718560cb466e8151099a12c418a86cf0eb213cc6c184550e1e002c0af81a903d207c40e08ca882a333940a88e9702a9054667184c702a233aa0aac167157600020a8c3c100e1050e1e4807082833c5416c413f80220b4209dc1750466317c11c8cb280831b8c0204113907e0b2a061c113018633c2099c265112d04ae2d78070823b0c5411585f880cf019c12b40d58f4607dc0d240398072035208cc263057e2aaa089c88718c60f2467b41098a3a087a001c003179a04ca083c58303be0a2477340fb8b064262001c011097e17047bc800309f503e604b80dd8a8637fc75440a588b2029406b87ba81830a0c12d40bda16e02ee04a8e488173008c74340ab83ce084a054c2490f9502561438029015602540d782890afe23ac054838510da084c15c81191046166a055d0b10afe1982054c109012b15fc014838b023a145a03dc6170281000e2c0800280e301c451f80a9042223d403d8279012902a6038864720fe01ee03d8071147e00a447a80630152003c1438a21150a21c415281bb15021b1c02486ab10d202ea054c0710052184c0388a3f005223d404ac2091c32275c5408095031a1c54542407b80e228fc106820f040223d454189d700c600cc00081891db21a943388a2105562a1a038ca8501522a0401488f501722a1c03d820904022a0c43889a10156041c74c8071000101ee05c8a8701522a0433b80bd0d0601ec74a89fd1f7e17141408cd8817b275c01488f51502063454182131d8600cc7838000817300a405c820f1c920804143894e817300a405c821300f6392205ccbcd13fa0a0433f802911ea02a4540818d04121f3443883871d1a02bc53e872305fa3e0c6e28423109102a601488f506f60124541800106e2062453780970a862a1413780a90ee2) (q (ReplayFast.packedGroup 6 0x7b43038a0081271104043c04d007a021c0d1803302c1021e02b8a030cf20634768404d940e01340138a0307fe062c02b820302cd016602b803d1406080c0d1404d807a0534501844308c201340c580571c261d2c3b6820100b209144e540598b8a19cc501404d8b8a036c0d08c54807b281c50181bf01ba228a013c2791c9100666ea8218801b07a404840098012303c007800d004e0064227867d1f0a2f341338c7f007a16c431d8e310c0a04540dc400d981e002470c844f1f0a18b47498f2d049e041c00781250f4603ac19e800d1bae36941024027804e002200cc0090032009e05d800e8033303c0388009089e19f401e802702d6000c00c403d9cb23cb4301863a804f13940388009102200647498e19001e049419e80eb20d2081200cc00903b6204433e8f8501a218ec04c807701e63c544de80e91b3a1fd2004cbcd0011003633e80d30a61002660781e1089e19f47c2801900123c540978eb11c4604a47168111004e18b4774870f016a20e40068e4b0f86075c40881b8804f303c227805880130064607844f0cfa009c084855b0ace00f4711812902220024077403d8032303c227867d004e04242b380ef008a0424057855b03c2007402684390876284c0e3820119ce05943128970804f0064607844f0cfa005404380cb007a067c0358027012601c2013c62d01421a2c0e781450d323e0c0e2813f004e019411281fb1071024e043803d00ba303c33e80cb033e07841b88019089e3e1404f866901ae3e0c4248093040201dc4088913026a062405f86ab0ee2077c4cf88591355035e607844f010e032c0cf809f1dca150204fcefd206a0ec2043cc0f03c2113c33e85b10c76180c038813703ca18e41f084ab1c4500f67168e23019607dc01e40198cfa006404390751dd2032c263837103a9021e60780191e2a388c2278eb100b311c408980708033078433e801903ee011431d8e23021d006633e81e1023e0b4c00c80871c32005c02c4087981e18b433e837103ba3b9441c4019981e19f40f080d7023e0b4c00e844f0bfe00641b8806b0666027c0da8447010d0066607867d03c2047c1698ee90c5a06ec249844f00321d447c14019981e078433e811f05a6006402685df02123ba431681bb092617fc1b58a1300b302440e3862500b2281a08fc1e1019616c408f83031dfa0c1c084411f83c219f4065863b021f079403840d7981e113c7588e2308e2035c06580ef826e01c206bcc0f0252043c711844f1d6211c47168667007a0c442fc81e3076206f205ac1830265029e03e82a105ca0964503407d80e2017407780d700ba01f405d831500d2073408f824b015616ec2cc80a70122329c66b80b51999035e02e80ef00fa33441d680d7199d084608e808d02a1083e525852303c501d652584f100e908360f1820f042209e41438a1d14da209c2e884ed112217c410687810efe274a106c1e314da13b47bf820f13f208345358049126e080467382b1133908461068e1914d5083e10687a114d5083623a813084170a240b7416989da05a20ffc2890f7d033e0ed8090816f033c05b4043819e010a02cc0cf00b102ce06780b283ef033c0fb41e3819e291a03ac0cf00e9027e067809e83ab033c0ea41df819e26a2042c0cf010901fe067807e81fb033c07e4197819e065a0eec0cf1ff50746067882881b3033c06c41cb819e20520e3c0cf10ed07060678894836f033c0ef41ab819e21e20d4c0cf156d065606786be830b033c4aa4177819e05da0a8c0cf02a105f60678a2682eb033c5674173819e257208ec0cf12b5042606787c081db033c4ed40c9819e2a8202bc0cf140900a60678a76804b033c551401f819e2b4a00ec0cf0c6e05cc00f801d089e03b486281ff005100760678e4900ae00941b383630c8e000c00f8725067a13d47c1801d09fd015e067817d032a18dc0128ac9003e0d9c084805583ce024200fc0cf0c6618b40c280c903a205cc21c804d003e01bc7c2802506a20154128826b1ca6028c2f04055a186015200fc6330c5a061406481d102ea007c0b984390c6e01347c08e5d03ce047200fc0cf089e032431b8173009a3e0473386330c5a06140e887c106aa007c006826d00ae1c3c729833c823b033c31b86330c5a06140b98439019201347c08e5d102207440ba8e6706e241d40d4811d132106a6142816e82eb033c56a802481933ba40b9804d0c6618b40c280c904da3d320b9c0cf06ca2e84227802482db187c673415992260a9c15a898f18fe270a0a7c9c30dbe05720a1cc7f0cfe0a1c2c54131819e191a095c0cf004903e607c8ed2816302c4392410583b233dc30f8cf48203116c13840f98c3e27b207bc00f1c45030e061807081e30e3c15b82b1141103be114807c81bb0ffc03840c18fee030205bc501102a339a05ac1e90321029e0188c288123033c24b407d99923c545fc405580aa03da039c20113bd010e15a8433046205640d58041152a024451d40418cde13b402086530c9e1e0c2f840418cde15a43b587690f0a1d94080402b824a03ac10d810709ca071c0248001001e02ec1bd8315050e0a2484c81df06260dc478c8041005629dc4d48a0506561494283850501e208044ed402b86e20a2414380bb0de209e4015804300bf0e8c5fd404382ce27ec0218a068083076c0f181cb203631fc053402b8592) (ReplayFast.packedGroup 6 0x21ec0ef401986720012005c1d702961c92002c083000a01440058315006a05ec30b801d003202440ed8ed3102614147498c97005a1e7a00cc051006a05ec316808f046200740048ee9050e0afc0058315040213fc76981c91026081441981bb098e325c00c83a0806b0a1c00282bf0016023c11880350476172c3b980390942218419e4035850e0afc0478231040200d47ea8143047500d604782311da608ec4f6820503921dcc78080391bf207d41458c971c520aa2002c2bf0016023c1188eb1050e388c002889700ed0016094810d1c5a3ac40478231093e215c0028def0b3a3f5408981f501b200d41b8843e80a301e457b800b050e048403f80511c2e02f4302829300a90146005808f04621714118823b07ee014203fc2870402360c60381c908ae081203ccaf70016023c1188eb1100a01dc1fb88970c82014203bcd830c4a168411c80768017023c118800b00f20cf46f98da480f30a1c06a89bc802b33a4654819119bd002e0478057046238b40948287002a1f143a78799040207c414d86250016077c48984ed027901de5f681b318b101d668c816d1a3501ce0f4887e80cb0804014405d80ba02ac07f403b825600dc046807300ae01d4102805703b6130419880cf015e156c6e2868d004203ec0db8359057e05243d28df120f201942e5803b035901d601b805703b601d4198807e80eb01cc0468057040901ce0468057008a1b6c144808918550166408867f0c763f542d88c7f03b601dc07980e900b1019e1ff83f102e9018e08c83f902b9014e0138851077e185c1d88c5918d612140d9801d17da014c091829280bb0b0407a816f002202ac6cd80728087392402e81270fe63abc745804280bb37cc12180910066074a014c187012600040c4802913b227744eb80ed09da061c1ff81fd0bde0a042d48027179a277a014c187012600040c480ed13ba003c4e7837113aa11ec02e8df30f422734013827b0051016602c800518fe37c40338026808308043e2403581f2360a018c1e319ce2fec0e8803d02d1006637c86a3006201e2007c315010e006407b8097006a009c00c80870092002418a8f7f001e01d415a81aa806b0c547bf8141006a02dc6308f1503f10066043804900120c5402080750f4200640e580b300f500660438049008206ac18a800900ea1e8401382b5003213bc0a88063040e3862020c0871dca021c02087a1004d010600c808700120c5401b8a2913560324547804104022772020c54504f6042c3f5819d0baa1b94178876d1b62057200cc08700120c547bf84f100321e840078027032a06a40f74019810e046c33a84f1010e002418a8f7f0032062476c80410f42080404d89de808313c404383151efe00dc04b809b0081003e70c800f0132388a020c009135900662788087062a3dfc01b80190f42002404d81a4803319d4278808700121e841008041031e006408c8dfb0ece1dfc1f2815e8033151401382810031010604387a1004e13c418a8f7f0081026e02080268133339c1448125004e189400b846e812f0c54105407380e6010a049c0330121021e18a813080e740c40394037806e021c2788f7f03c205aa047c289004d0226158802680c304b42918176806f021c0f080611efe00dc14488a3004e05ac19181d10562076201bc061050e00dc7bf81e1039100de0308f7f010e015c0ed8289018a024402482870046009c743822710a20e0431289bb064600dc433406180ae076c06780891c9238640118e87013606bc062838112c626ec0eb815b094208bc7bc8060811339247bf81e100ae076c13f86db0422148c0a740878262021c004820f03c2015c7bf827e810f04c40048a4b041e078467482890566009a02bc05703b607c4048407384a204ec013406184aa02b4013405980860afc00280c1004d015e0ed808f102101360f9809080870a7412c802680830ad4673403d850e09e4020837100532bdc2198027009a015c0138af7086601340148027007a002453d8a2b10b21b443b889df0d72023410089ac80532bdc219804d0312002402e817d004a00a42e885ab012e016404681df040203b404e819d0a960cfc17880430206038c09440598ba21ae429f86e702f205c406f40578012009c15a8025004e0ac415a805710b21d9c0788a2b0efe01ca02bca2d13621b4410089e0809b002402682b5154901360048aa5019201840c4867114f228a443e80970a863be44d5820113ba1acc5eb820901ca1b4c36a8e050dc61ae43b387eb01120a8c2b4404195ee10cc0048279004e018c0f1820d056a292401ec5ab0081009e038802700122824013804d06e200f402b8a0702ce00044fd8189012e150c77c89710402271c23d86d100ba37cc4f2404d804e386402c8027009a3bcc00481e100ae17145038167050e3dfc0e084d51b1a271410080fc80b30134503840100ae13ac7bf84a8809b00f40138a0700ae19d40b380091496248c0c48ed91396080406d81970d5900f60248027804e069c0138057009a281c01e8e49050e1b444f3403d807a009c508404d809a009c4eb403d809a009c4eb803d0066015c2a280590ee209bc503405994061d347838027123d0136100803d804e00f44b94027807a013450181a3031a015c50383ff09da17bc02c802703410136043804d0066080448a40879406021c21984350126))) (q (q (ReplayFast.packedGroup 5 0x6fc022800a800f000418a800d004201f4036806900d603fc08882c1008e19740398275000e0ad402786b503b230ac0458014802f06fc006800f1efe01bc02a800b05023352006c08f0019004e40d89588023343c671861f1a21003670c800100ba00dc010833b00ae00dc01a8021002200c400b807d037e004c1e9827f0db203fc0268723001a0184291806700e10186031803b12550036030803b0019017602e80450041017600b8021000200d402e801100ca004e018802100460e6c009814702010196010807d01fe019202ec06f00ba3432006c1bf030a25644ab85230bda3462000c001001901e60008158809f000402740778002077a03ac001111501ce000891280df000409c406d800225ea032c00112fd0086000802080bb0004418405b8002069202ac0011335014600089b8808700040cd40418002270201fc001138500e60008198806700044c1402d80022632015c001137d00a60008180804f000409a40058a46006a000c005000205ba002c09500163dfc000c005067600140018005000238640198e491c0206dc2608461014a01c2000c0050676009c047800501f6041c32181e70102017c00284c10c86041c03281e7010201cc1958315006604840bf8001007231fc83c8029005600f41988c37007e0ab2014c45d0c5d009e0478005020e127c0db8287005d0016014800500fa009c0328043050209ec5144027804e0144014c00517e600147138df30081009e032800500aa029c03e8027008600a4016825f046a32440d88cc0804f00140138055825e00163218004804f01740134043846207a4021403d846200f2029c231028501460558026809b07fc01340298462054a009c0130051011e0e18028807307a4149403581ea009a018c0290c7e009a017c23113dd00b60f48f2a803b08c41a04017979a009a005c00f000a016c0058005024a00dc0478231050e007400c80170c4a04e41008f2b05d2219c05981cb1dd2014a00ec005050e08340bd800b000a04940478231093e01d46f781d102260ad405b400b801e0014047800b003a00dc0118033003204e40378624803b002c002808f0462083400e8287006602e4036401d841e006e1598ce8803308c47ea8143093d002e00580050261002e002808f001208340f18231050e00dc0188163056a244c0ab892504021b440144005800a002c09180330035002e002808f062a08c40928019003a111c0168ee9005e0134005402f9dd205ec2238011050e0afc10081150296182439280b1019a0db40708047107100b60028019024a030a00ec81103ce244c29d802f046200740738c6f18c6316c03d8fea803b) (ReplayFast.packedGroup 4 0x3e000828703c2002c0db8003001a008c05c8f5d093d00060078001002e0a040064001801e005c003800100ae003413d880502a9000670c800f001a0054003803b0022003c0068001004201f4034827b1c92257c0238a3280233864008401780fa0082008c00f001a004400ac0170041004600880070076012c08e4011800e0784002800c801f00dc003c00d000e003c04a800b000606dc022802700920a1c039802f007a017a007ce19000f00340df80070086003c15f800b0002000c0db80390022016c7ea85b1082a31fc01583f9117e3e5400c4011800e003c0df800b0072000c0068001008600442d583f919d622fc15a8015014601ca007c007001a008400780390052005e140807c800f06fc0038131002e09e415f800b09ca000c0db802d003a00c42d8833100e900c60df8007002e09e415f800b09ca000c0db802d003a00fc1ff8050803b01dc0c6800d19c6215c40f81fd00f200740f5803e805b06fc00b800b0006003400380411faa31fc0168019050e014c011803300e6085c1538cb48057215c054881e802f04c4003800d004201f47248281007d001e0df8077001a005c18a8007001613942608003036e041437882c5050e0054017805f093e008c03982b519d233ac65a873d0b4e16ac30e81930dde12347ce802a802b)) (q (ReplayFast.packedGroup 3 0x1c0f0800d000a00540a84001800e0784000800b000601640f08001001606dc001800d050e0a3c007815d018e04b2007c0110026005400780090049003e00880150026001c0f080010016000c01d800f00b205ca00ac00703c200040058003001a0acc35340138022001c0f080010016000c00680050026002402280490c8a08fc01e85af12a5004e00381e10002002c0018059000e0784000800b036e000c0068287051e003c01d80050026004600381e1001a004400a8009003e021400d40158022001c01d800f0239004600381e1001a00140088009154900460068007000207840058005000600ec007805912bd) (ReplayFast.packedGroup 0 0x780030002002408b4003801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22598 : (runProg 6 (evenMask 217) (s22598,get4 s22598 0) p22598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h70 h76 h82 h84 h88 h94 h96 h102 h104 h106 h108 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4300,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z5554 u38 38) u102 102),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2256,(R (R Z6756 u18 18) u82 82),Z2256,Z2256⟩,Z3149⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 Z1409 20),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7158 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z510 u106 106),(R Z4885 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1798,(R Z6063 u70 70),Z1798,Z1798⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z7269 u18 18) u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3647⟩,⟨⟨(R u79 Z750 79),(R Z5345 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6432 u108 108),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u88 Z2903 88),Z7839,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4404,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1265,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1265,Z1265⟩,⟨Z2338,(R (R (R Z6884 u18 18) u70 70) u82 82),Z2338,Z2338⟩,Z3196⟩,⟨⟨(R u79 Z331 79),(R Z4716 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R (R Z5814 u38 38) u102 102) u124 124),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378⟩,⟨⟨(R u76 Z594 76),Z5112,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1828,Z6135,Z1828,Z1828⟩,⟨Z2753,Z7306,Z2753,Z2753⟩,Z3701⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2130 u106 106),Z6556,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z2961,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4458,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1301,(R (R Z5755 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2360,(R (R (R Z6987 u70 70) u94 94) u108 108),Z2360,Z2360⟩,(R Z3228 u94 94)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4795,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R Z5847 u106 106),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨(R u113 Z2570 113),(R (R Z7224 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3508⟩,⟨⟨(R u79 Z656 79),(R (R Z5161 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,(R (R Z6176 u18 18) u82 82),Z1885,Z1885⟩,⟨(R u63 Z2811 63),(R (R Z7692 u94 94) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3746⟩,⟨⟨Z1046,Z5414,Z1046,Z1046⟩,⟨Z2148,Z6616,Z2148,Z2148⟩,(R (R Z3012 u106 106) u124 124),Z4040⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z4556 u38 38) u102 102),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1366,Z5779,Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R (R Z7042 u18 18) u82 82) u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4829 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1754,Z5992,Z1754,Z1754⟩,⟨(R u113 Z2635 113),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z5313,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R Z2002 u40 40),(R (R Z6219 u18 18) u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),(R Z7754 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3816⟩,⟨⟨Z1086,Z5487,Z1086,Z1086⟩,⟨Z2230,Z6700,Z2230,Z2230⟩,(R Z3068 u124 124),Z4174⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4308 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5558 u38 38) u102 102),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2265 u12 12),(R (R Z6761 u18 18) u82 82),(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R u127 Z3154 127)⟩,⟨⟨Z249,Z4640,Z249,Z249⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5802 u38 38) u102 102),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u49 Z2515 49),(R Z7164 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩,⟨⟨(R u15 Z530 15),Z4898,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1809,(R Z6079 u70 70),Z1809,Z1809⟩,⟨(R u49 Z2717 49),(R (R Z7282 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3663⟩,⟨⟨(R u15 Z760 15),(R (R Z5354 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2081 104),(R (R Z6515 u94 94) u108 108),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2920 49),(R Z7848 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3862⟩⟩,⟨⟨⟨Z35,Z4410,Z35,Z35⟩,⟨Z1283,(R (R (R Z5623 u38 38) u102 102) u124 124),Z1283,Z1283⟩,⟨Z2342,(R (R (R Z6905 u18 18) u70 70) u82 82),Z2342,Z2342⟩,Z3201⟩,⟨⟨(R u79 Z341 79),Z4726,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1507,(R Z5819 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2538 113),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R Z5120 u106 106),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1838,Z6147,Z1838,Z1838⟩,⟨Z2781,(R Z7389 u108 108),Z2781,Z2781⟩,Z3710⟩,⟨⟨(R Z966 u84 84),(R (R Z5387 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2135,Z6571,Z2135,Z2135⟩,Z2977,Z3978⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4466,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1317,(R (R (R Z5759 u38 38) u102 102) u124 124),Z1317,Z1317⟩,⟨(R Z2369 u38 38),(R Z7023 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z4804 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5851 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),(R (R Z7228 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3515⟩,⟨⟨(R u79 Z660 79),Z5166,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z6191 u18 18) u82 82) u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2824 63),(R (R Z7700 u94 94) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3760⟩,⟨⟨Z1053,(R Z5424 u106 106),Z1053,Z1053⟩,⟨Z2152,(R Z6655 u108 108),Z2152,Z2152⟩,(R Z3016 u106 106),Z4128⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4592 u38 38) u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1375,(R Z5784 u124 124),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z481 u12 12),Z4837,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1762 u106 106),Z6007,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u20 Z2662 20),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3589⟩,⟨⟨(R u15 Z726 15),Z5321,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2009 104),(R (R Z6227 u18 18) u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7759 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3827⟩,⟨⟨Z1129,Z5515,Z1129,Z1129⟩,⟨(R Z2237 u108 108),(R (R Z6726 u70 70) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3087,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4336 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5571 u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2300,Z6776,Z2300,Z2300⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z272 u38 38),(R (R Z4668 u106 106) u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1471,(R (R Z5806 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5074,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1815,(R Z6091 u70 70),Z1815,Z1815⟩,⟨(R u113 Z2732 113),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5373 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,Z6536,Z2095,Z2095⟩,(R u113 Z2943 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4420,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1288,(R (R Z5636 u106 106) u124 124),Z1288,Z1288⟩,⟨Z2347,(R (R (R (R Z6912 u18 18) u70 70) u82 82) u108 108),Z2347,Z2347⟩,Z3214⟩,⟨⟨Z349,Z4754,Z349,Z349⟩,⟨Z1517,Z5828,Z1517,Z1517⟩,⟨(R u49 Z2542 49),(R (R Z7200 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3420⟩,⟨⟨(R u15 Z619 15),Z5153,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 Z1850 104),Z6155,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2797,(R Z7639 u94 94),Z2797,Z2797⟩,Z3725⟩,⟨⟨(R u20 Z979 20),Z5396,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2140,Z6588,Z2140,Z2140⟩,Z2984,(R (R Z4013 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4484,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5769 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2378,(R (R Z7028 u70 70) u108 108),Z2378,Z2378⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z434 65),Z4814,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5864 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨Z688,(R (R Z5176 u106 106) u124 124),Z688,Z688⟩,⟨Z1913,(R (R Z6199 u18 18) u82 82),Z1913,Z1913⟩,⟨(R u127 Z2841 127),(R Z7722 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3765⟩,⟨⟨Z1070,(R Z5466 u106 106),Z1070,Z1070⟩,⟨Z2156,Z6667,Z2156,Z2156⟩,(R u63 Z3025 63),Z4138⟩⟩,⟨⟨⟨Z194,(R (R Z4600 u38 38) u102 102),Z194,Z194⟩,⟨(R Z1389 u95 95),(R (R Z5790 u38 38) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7052 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z485 u12 12),(R Z4866 u124 124),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1783,(R Z6032 u70 70),Z1783,Z1783⟩,⟨(R u20 Z2667 20),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3633⟩,⟨⟨(R u15 Z731 15),(R (R Z5331 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2061 104),(R Z6275 u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u88 Z2889 88),Z7765,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3831⟩,⟨⟨(R u88 Z1156 88),(R Z5544 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2243,Z6745,Z2243,Z2243⟩,Z3093,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1238,(R (R Z5608 u38 38) u102 102),Z1238,Z1238⟩,⟨Z2327,(R Z6843 u108 108),Z2327,Z2327⟩,Z3182⟩,⟨⟨(R u15 Z315 15),Z4700,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1493,(R (R Z5810 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2530 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3352⟩,⟨⟨(R u79 Z555 79),(R Z5095 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1821,Z6112,Z1821,Z1821⟩,⟨(R u113 Z2743 113),(R (R Z7290 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5378,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,Z6548,Z2107,Z2107⟩,(R u113 Z2953 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4440,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1294,(R (R Z5676 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2352,(R (R (R Z6916 u18 18) u70 70) u82 82),Z2352,Z2352⟩,Z3224⟩,⟨⟨(R Z374 u24 24),Z4785,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5841 u106 106) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z7218 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3456⟩,⟨⟨(R u79 Z645 79),(R (R Z5157 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 Z1857 104),Z6168,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2803 u102 102),Z7683,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3733⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5402 u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2144,Z6608,Z2144,Z2144⟩,Z2990,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4506 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5773 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z7037 u18 18) u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z446 65),(R Z4819 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1734 u38 38),Z5960,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2624 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3553⟩,⟨⟨Z694,Z5189,Z694,Z694⟩,⟨(R Z1922 u102 102),(R (R Z6211 u18 18) u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),(R Z7729 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩,⟨⟨Z1075,(R (R Z5477 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2210,(R Z6679 u108 108),Z2210,Z2210⟩,(R u127 Z3057 127),(R (R Z4155 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4610 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1394,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1394,Z1394⟩,⟨Z2477,Z7131,Z2477,Z2477⟩,(R u63 Z3272 63)⟩,⟨⟨(R u76 Z496 76),(R (R Z4873 u38 38) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1789,(R Z6043 u70 70),Z1789,Z1789⟩,⟨(R Z2694 u124 124),(R (R (R Z7260 u18 18) u82 82) u108 108),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3641⟩,⟨⟨(R u15 Z739 15),Z5339,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2065 104),(R Z6331 u108 108),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2898 88),(R Z7833 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3847⟩,⟨⟨(R u88 Z1162 88),Z5550,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2248,(R (R Z6752 u18 18) u82 82),Z2248,Z2248⟩,Z3097,(R (R Z4280 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4302,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1211 88),(R (R Z5555 u38 38) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2259,(R (R Z6758 u18 18) u82 82),Z2259,Z2259⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z4618 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1421 96),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2509 49),Z7159,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z512,(R (R Z4887 u106 106) u124 124),Z512,Z512⟩,⟨Z1799,(R Z6067 u70 70),Z1799,Z1799⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z7271 u18 18) u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3649⟩,⟨⟨(R u79 Z751 79),Z5348,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6463,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7842,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4406,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1267,(R (R Z5619 u38 38) u102 102),Z1267,Z1267⟩,⟨Z2339,(R (R Z6896 u70 70) u108 108),Z2339,Z2339⟩,Z3197⟩,⟨⟨(R u79 Z334 79),Z4718,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1499 u95 95),(R (R Z5815 u38 38) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2535 113),(R (R Z7186 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3380⟩,⟨⟨(R u76 Z599 76),Z5114,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1832,Z6136,Z1832,Z1832⟩,⟨Z2768,(R Z7321 u94 94),Z2768,Z2768⟩,Z3703⟩,⟨⟨Z960,(R (R Z5384 u38 38) u102 102),Z960,Z960⟩,⟨(R Z2131 u106 106),Z6559,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z2965,Z3884⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4460,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,(R (R Z5756 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2361,(R (R Z6996 u70 70) u108 108),Z2361,Z2361⟩,(R Z3229 u94 94)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4797 u124 124),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1659,(R (R Z5848 u106 106) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R (R Z7225 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3510⟩,⟨⟨(R u79 Z657 79),(R (R Z5162 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1892 u38 38),(R (R Z6184 u18 18) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),(R Z7693 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨Z1048,(R Z5417 u124 124),Z1048,Z1048⟩,⟨Z2149,Z6619,Z2149,Z2149⟩,(R Z3013 u124 124),(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4562 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1369,Z5780,Z1369,Z1369⟩,⟨Z2401,(R (R Z7043 u18 18) u82 82),Z2401,Z2401⟩,(R u127 Z3253 127)⟩,⟨⟨Z459,(R Z4831 u106 106),Z459,Z459⟩,⟨(R (R Z1759 u102 102) u106 106),Z5995,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z5315,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u104 Z2004 104),(R (R Z6220 u18 18) u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2881 u24 24),Z7755,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3817⟩,⟨⟨Z1096,Z5511,Z1096,Z1096⟩,⟨Z2231,(R (R (R Z6714 u18 18) u70 70) u82 82),Z2231,Z2231⟩,Z3079,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4310,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1218 88),(R Z5566 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2266 u12 12),(R (R Z6762 u18 18) u82 82),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u127 Z3162 127)⟩,⟨⟨Z258,Z4648,Z258,Z258⟩,⟨Z1447,(R (R Z5803 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z7166 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3319⟩,⟨⟨(R u15 Z531 15),Z4900,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1812,(R Z6080 u70 70),Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩,⟨⟨(R u15 Z762 15),(R Z5356 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6519 u94 94),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u49 Z2921 49),Z7849,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4411,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1285,(R (R Z5624 u38 38) u102 102),Z1285,Z1285⟩,⟨Z2343,(R (R (R (R Z6906 u18 18) u70 70) u82 82) u94 94),Z2343,Z2343⟩,Z3208⟩,⟨⟨(R u79 Z343 79),Z4728,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1508,(R (R Z5821 u106 106) u124 124),Z1508,Z1508⟩,⟨(R u113 Z2539 113),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3397⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z5126,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R Z1843 u40 40),Z6148,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2788,Z7485,Z2788,Z2788⟩,Z3718⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5388 u38 38) u102 102) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2137,Z6572,Z2137,Z2137⟩,Z2978,Z3980⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4468,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1318,(R (R Z5760 u38 38) u102 102),Z1318,Z1318⟩,⟨(R Z2370 u38 38),(R Z7024 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z421 1),Z4807,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5852 u106 106) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R (R Z7229 u18 18) u82 82),Z2594,Z2594⟩,Z3517⟩,⟨⟨Z669,(R Z5173 u106 106),Z669,Z669⟩,⟨Z1897,(R (R (R Z6192 u18 18) u82 82) u94 94),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z7702 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩,⟨⟨Z1057,Z5430,Z1057,Z1057⟩,⟨Z2153,(R Z6656 u108 108),Z2153,Z2153⟩,(R (R Z3017 u106 106) u124 124),Z4132⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1376,Z5785,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7049 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z482 u12 12),(R Z4842 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6011 u108 108),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2664,(R (R (R Z7247 u18 18) u82 82) u94 94),Z2664,Z2664⟩,Z3613⟩,⟨⟨(R u15 Z727 15),Z5327,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2010 104),(R (R Z6228 u18 18) u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7760 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3828⟩,⟨⟨(R Z1150 u24 24),Z5517,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2238 u108 108),(R Z6728 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3088,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5573,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2303,(R Z6829 u94 94),Z2303,Z2303⟩,(R u127 Z3166 127)⟩,⟨⟨Z300,(R Z4672 u106 106),Z300,Z300⟩,⟨Z1490,(R (R Z5807 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5079 u38 38) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1817,(R (R Z6103 u18 18) u82 82),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R (R Z7287 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5375 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,Z6539,Z2096,Z2096⟩,(R u113 Z2946 113),Z3871⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1289,(R Z5652 u124 124),Z1289,Z1289⟩,⟨Z2348,(R (R (R Z6913 u18 18) u70 70) u82 82),Z2348,Z2348⟩,Z3215⟩,⟨⟨Z353,Z4758,Z353,Z353⟩,⟨Z1518,(R Z5838 u106 106),Z1518,Z1518⟩,⟨(R u49 Z2543 49),(R (R Z7215 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3451⟩,⟨⟨(R u15 Z621 15),Z5154,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z1851 104),Z6156,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2800 u102 102),(R Z7640 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3726⟩,⟨⟨(R u20 Z980 20),(R Z5397 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2141,Z6591,Z2141,Z2141⟩,Z2986,(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4498,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5770 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2384,(R (R Z7030 u70 70) u108 108),Z2384,Z2384⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z437 65),Z4816,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5872 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3539⟩,⟨⟨Z689,(R Z5177 u106 106),Z689,Z689⟩,⟨(R Z1918 u102 102),(R (R Z6200 u18 18) u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7723 u94 94) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3773⟩,⟨⟨Z1071,Z5472,Z1071,Z1071⟩,⟨Z2159,Z6672,Z2159,Z2159⟩,(R u63 Z3036 63),Z4140⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4604 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1390 u95 95),(R (R Z5791 u38 38) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7118 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u76 Z486 76),(R (R Z4868 u38 38) u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1786,(R (R (R Z6035 u18 18) u70 70) u82 82),Z1786,Z1786⟩,⟨Z2668,(R (R Z7254 u18 18) u82 82),Z2668,Z2668⟩,Z3635⟩,⟨⟨(R u15 Z732 15),(R Z5333 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2062 104),(R Z6307 u94 94),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u88 Z2892 88),Z7768,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3832⟩,⟨⟨(R u88 Z1158 88),Z5545,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2244,(R (R Z6748 u18 18) u82 82),Z2244,Z2244⟩,Z3094,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4388 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1259,(R Z5610 u106 106),Z1259,Z1259⟩,⟨Z2328,(R Z6851 u108 108),Z2328,Z2328⟩,Z3184⟩,⟨⟨(R u15 Z318 15),Z4710,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5811 u38 38) u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2531 113),(R (R Z7182 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩,⟨⟨(R u79 Z556 79),Z5102,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1822,(R Z6128 u94 94),Z1822,Z1822⟩,⟨(R u113 Z2744 113),(R (R Z7291 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3688⟩,⟨⟨Z917,(R Z5380 u124 124),Z917,Z917⟩,⟨Z2108,(R Z6551 u108 108),Z2108,Z2108⟩,(R u113 Z2955 113),Z3878⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4450,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1295,(R (R Z5677 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2354,(R Z6923 u70 70),Z2354,Z2354⟩,(R Z3225 u94 94)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4789,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5842 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z7219 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3458⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z1863 104),(R (R Z6171 u18 18) u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2804 u102 102),Z7684,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3735⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5404,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z2145,(R Z6611 u108 108),Z2145,Z2145⟩,Z2991,Z4032⟩⟩,⟨⟨⟨Z139,Z4510,Z139,Z139⟩,⟨Z1341,Z5774,Z1341,Z1341⟩,⟨(R Z2397 u106 106),(R (R Z7038 u18 18) u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z447 65),Z4820,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1735 u38 38),(R (R Z5963 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2632 113),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3557⟩,⟨⟨Z695,(R Z5190 u124 124),Z695,Z695⟩,⟨Z1923,(R (R Z6212 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z7731 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3810⟩,⟨⟨Z1076,(R (R Z5478 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2212,(R Z6683 u108 108),Z2212,Z2212⟩,(R u127 Z3061 127),(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4612 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1396 20),(R (R Z5795 u38 38) u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2478 u40 40),(R Z7132 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1791,(R Z6055 u70 70),Z1791,Z1791⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z7262 u18 18) u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3642⟩,⟨⟨(R u15 Z741 15),Z5340,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2073 104),Z6339,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2899 104),(R Z7834 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3848⟩,⟨⟨Z1171,(R (R Z5551 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2250,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2250,Z2250⟩,(R u63 Z3127 63),Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4304,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1212 88),(R (R Z5556 u38 38) u102 102),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2263,(R (R (R Z6759 u18 18) u82 82) u108 108),Z2263,Z2263⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4620 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1423 76),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2510 49),Z7162,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u15 Z524 15),(R Z4888 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1800,(R Z6068 u70 70),Z1800,Z1800⟩,⟨(R u49 Z2706 49),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3654⟩,⟨⟨(R u79 Z753 79),(R Z5350 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6495 u94 94),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2912,(R Z7845 u108 108),Z2912,Z2912⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1273,(R (R Z5621 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2340,(R (R (R Z6901 u18 18) u70 70) u82 82),Z2340,Z2340⟩,Z3198⟩,⟨⟨(R u79 Z335 79),Z4720,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1505,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1505,Z1505⟩,⟨(R u113 Z2536 113),(R (R Z7187 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3392⟩,⟨⟨(R u76 Z605 76),Z5117,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1833,Z6139,Z1833,Z1833⟩,⟨(R Z2776 u38 38),(R Z7338 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3704⟩,⟨⟨(R Z964 u84 84),(R (R Z5385 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2133 u106 106),Z6563,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2969,Z3885⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4462 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,(R (R Z5757 u38 38) u102 102),Z1307,Z1307⟩,⟨Z2364,(R Z6998 u70 70),Z2364,Z2364⟩,(R u63 Z3232 63)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4798,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5849 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3512⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u38 38),(R (R Z6187 u18 18) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),(R Z7694 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩,⟨⟨Z1051,Z5421,Z1051,Z1051⟩,⟨Z2150,Z6623,Z2150,Z2150⟩,(R (R Z3014 u106 106) u124 124),Z4046⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4586,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1370,(R Z5781 u124 124),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7045 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨Z465,Z4832,Z465,Z465⟩,⟨(R (R Z1760 u102 102) u106 106),Z5999,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2647,(R (R (R Z7244 u18 18) u82 82) u94 94),Z2647,Z2647⟩,Z3577⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R (R Z5318 u38 38) u102 102),(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,⟨(R u104 Z2006 104),(R (R Z6223 u18 18) u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7757,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3823⟩,⟨⟨(R u88 Z1106 88),(R (R Z5512 u38 38) u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2235,(R Z6715 u70 70),Z2235,Z2235⟩,Z3085,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4312,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z5568 u106 106),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R Z2267 u12 12),(R (R Z6763 u18 18) u82 82),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u127 Z3163 127)⟩,⟨⟨Z261,(R Z4649 u106 106),Z261,Z261⟩,⟨Z1452,(R (R Z5804 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z7169,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4901 u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1813,(R (R Z6083 u70 70) u108 108),Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3666⟩,⟨⟨(R u15 Z767 15),Z5359,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,(R Z6527 u94 94),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z7852,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4412,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1286,Z5631,Z1286,Z1286⟩,⟨Z2344,(R (R (R Z6907 u18 18) u70 70) u82 82),Z2344,Z2344⟩,Z3209⟩,⟨⟨(R u79 Z344 79),(R Z4730 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1509,Z5823,Z1509,Z1509⟩,⟨(R u113 Z2540 113),(R (R Z7198 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3399⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R Z5129 u38 38) u102 102),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u104 Z1845 104),(R Z6151 u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2790,Z7629,Z2790,Z2790⟩,Z3719⟩,⟨⟨Z969,(R (R Z5389 u38 38) u102 102),Z969,Z969⟩,⟨Z2138,Z6579,Z2138,Z2138⟩,Z2980,Z3994⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4478 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1324,Z5762,Z1324,Z1324⟩,⟨Z2371,(R Z7026 u70 70),Z2371,Z2371⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z424 1),Z4812,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5853,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z7230 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3521⟩,⟨⟨Z671,(R Z5174 u106 106),Z671,Z671⟩,⟨Z1911,(R (R Z6195 u18 18) u82 82),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z7711 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3762⟩,⟨⟨Z1058,(R (R Z5434 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2154,Z6660,Z2154,Z2154⟩,Z3018,Z4134⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1387,(R Z5788 u124 124),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7050 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R Z483 u12 12),(R (R Z4859 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1765,Z6019,Z1765,Z1765⟩,⟨(R u20 Z2665 20),(R (R Z7248 u18 18) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3620⟩,⟨⟨(R u15 Z728 15),Z5328,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2013 104),(R (R Z6231 u18 18) u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2886,(R Z7761 u108 108),Z2886,Z2886⟩,Z3829⟩,⟨⟨(R Z1153 u24 24),(R (R Z5523 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),(R (R Z6731 u18 18) u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3091,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,Z5581,Z1235,Z1235⟩,⟨Z2318,(R (R Z6834 u94 94) u108 108),Z2318,Z2318⟩,Z3175⟩,⟨⟨(R u15 Z308 15),Z4684,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1491,(R (R Z5808 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2528 113),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3326⟩,⟨⟨(R u79 Z550 79),Z5088,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1818,(R (R Z6104 u18 18) u82 82),Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R (R Z7288 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3683⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5376,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,Z6540,Z2104,Z2104⟩,(R u113 Z2947 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4434 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1291,(R (R Z5672 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2349,(R (R (R Z6914 u18 18) u70 70) u82 82),Z2349,Z2349⟩,Z3217⟩,⟨⟨Z354,(R (R Z4759 u38 38) u102 102),Z354,Z354⟩,⟨Z1519,(R Z5839 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R (R (R Z7216 u18 18) u82 82) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3452⟩,⟨⟨(R u15 Z622 15),(R Z5155 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1854,Z6159,Z1854,Z1854⟩,⟨Z2801,(R Z7641 u94 94),Z2801,Z2801⟩,Z3729⟩,⟨⟨(R u20 Z990 20),(R Z5399 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2142,Z6595,Z2142,Z2142⟩,Z2988,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4502,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1338 u82 82),(R Z5771 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2390,(R Z7033 u70 70),Z2390,Z2390⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z4817 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1712,(R (R Z5886 u18 18) u82 82),Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R (R Z7235 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3542⟩,⟨⟨Z690,Z5187,Z690,Z690⟩,⟨(R Z1919 u102 102),(R (R Z6203 u18 18) u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z7724 u94 94) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩,⟨⟨Z1072,(R (R Z5473 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2189,(R Z6675 u108 108),Z2189,Z2189⟩,(R u63 Z3037 63),(R (R Z4153 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4606 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1392 u95 95),(R (R Z5792 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2454,(R (R Z7123 u94 94) u108 108),Z2454,Z2454⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1787,(R (R (R Z6036 u18 18) u70 70) u82 82),Z1787,Z1787⟩,⟨Z2679,(R (R Z7255 u18 18) u82 82),Z2679,Z2679⟩,Z3637⟩,⟨⟨(R u15 Z734 15),Z5336,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z2063 104),Z6311,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7782 u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3842⟩,⟨⟨(R u88 Z1159 88),Z5547,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2245,(R (R Z6749 u18 18) u82 82),Z2245,Z2245⟩,Z3095,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4392,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1260,Z5616,Z1260,Z1260⟩,⟨Z2329,Z6873,Z2329,Z2329⟩,Z3194⟩,⟨⟨(R u15 Z320 15),Z4712,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R (R Z5812 u38 38) u102 102) u124 124),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3372⟩,⟨⟨(R u79 Z557 79),(R (R Z5106 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1826,Z6131,Z1826,Z1826⟩,⟨(R u113 Z2745 113),(R (R Z7292 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩,⟨⟨(R u20 Z922 20),Z5381,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2109,(R Z6552 u108 108),Z2109,Z2109⟩,(R u113 Z2956 113),Z3879⟩⟩,⟨⟨⟨Z88,Z4454,Z88,Z88⟩,⟨Z1298,Z5681,Z1298,Z1298⟩,⟨Z2355,(R Z6929 u70 70),Z2355,Z2355⟩,(R Z3226 u94 94)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4790 u38 38) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5843 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3463⟩,⟨⟨(R u79 Z647 79),(R (R Z5159 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1868 u108 108),(R (R Z6172 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2805 u102 102),Z7687,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3739⟩,⟨⟨Z1023,(R Z5406 u124 124),Z1023,Z1023⟩,⟨Z2146,(R Z6612 u108 108),Z2146,Z2146⟩,Z2998,Z4034⟩⟩,⟨⟨⟨Z141,Z4512,Z141,Z141⟩,⟨Z1363,Z5775,Z1363,Z1363⟩,⟨(R Z2398 u102 102),(R (R Z7040 u18 18) u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z449 65),Z4822,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1736,(R (R Z5964 u18 18) u82 82),Z1736,Z1736⟩,⟨(R u113 Z2633 113),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3560⟩,⟨⟨Z704,Z5191,Z704,Z704⟩,⟨Z1977,(R (R (R Z6215 u18 18) u82 82) u108 108),Z1977,Z1977⟩,⟨Z2855,Z7733,Z2855,Z2855⟩,Z3813⟩,⟨⟨Z1084,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1084,Z1084⟩,⟨Z2214,(R Z6688 u108 108),Z2214,Z2214⟩,(R u127 Z3062 127),Z4160⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4613 u38 38) u102 102) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1398,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1398,Z1398⟩,⟨(R Z2479 u40 40),Z7133,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 Z499 76),(R (R Z4875 u38 38) u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1796,(R Z6056 u70 70),Z1796,Z1796⟩,⟨(R Z2696 u84 84),(R (R Z7264 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3644⟩,⟨⟨(R u79 Z747 79),Z5342,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2074 104),Z6412,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u88 Z2900 88),(R Z7835 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3849⟩,⟨⟨Z1174,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1174,Z1174⟩,⟨Z2253,(R (R Z6754 u18 18) u82 82),Z2253,Z2253⟩,(R u63 Z3128 63),(R Z4288 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4306 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z5557 u38 38) u102 102) u124 124),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2264 u12 12),(R (R Z6760 u18 18) u82 82),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z244 u70 70),Z4636,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u49 Z2511 49),(R Z7163 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3317⟩,⟨⟨(R u15 Z525 15),Z4893,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1808,(R Z6071 u70 70),Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R (R Z7280 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z5353,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6503 u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2917 49),(R Z7847 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4409,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1282,(R (R Z5622 u38 38) u102 102),Z1282,Z1282⟩,⟨Z2341,(R (R (R Z6902 u18 18) u70 70) u82 82),Z2341,Z2341⟩,Z3200⟩,⟨⟨(R u79 Z340 79),(R Z4724 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1506,(R Z5817 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2537 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3393⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5118 u38 38) u102 102),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1834,Z6140,Z1834,Z1834⟩,⟨(R Z2778 u38 38),(R Z7350 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3706⟩,⟨⟨(R Z965 u84 84),(R (R Z5386 u38 38) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2134 u106 106),Z6568,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z2972,(R (R Z3938 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4464 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1310 u18 18),(R (R Z5758 u38 38) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2367,(R (R Z7022 u70 70) u108 108),Z2367,Z2367⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z414 1),Z4799,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5850 u106 106) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3514⟩,⟨⟨(R u79 Z659 79),(R (R Z5164 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1894 u38 38),(R (R Z6188 u18 18) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2821 63),(R Z7696 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3759⟩,⟨⟨Z1052,(R (R Z5422 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2151,Z6628,Z2151,Z2151⟩,(R (R Z3015 u106 106) u124 124),Z4126⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4590 u38 38) u102 102),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1371,Z5783,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7047 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨Z478,(R Z4836 u124 124),Z478,Z478⟩,⟨(R Z1761 u102 102),Z6000,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u20 Z2656 20),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3578⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),(R Z5320 u106 106),(R (R (R Z723 u70 70) u80 80) u94 94),(R (R (R Z723 u70 70) u80 80) u94 94)⟩,⟨(R u104 Z2007 104),(R (R Z6224 u18 18) u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7758,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3826⟩,⟨⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R Z5514 u106 106),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨(R Z2236 u108 108),(R Z6721 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3086,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4334 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z5569 u106 106),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2295,(R Z6768 u94 94),Z2295,Z2295⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z270 u38 38),(R Z4660 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1470,(R (R (R Z5805 u38 38) u102 102) u124 124),Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3321⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4903 u124 124),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1814,(R (R Z6084 u70 70) u108 108),Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5361 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,Z6535,Z2084,Z2084⟩,(R u113 Z2940 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4418,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1287,(R Z5632 u106 106),Z1287,Z1287⟩,⟨Z2345,(R (R (R Z6911 u18 18) u70 70) u82 82),Z2345,Z2345⟩,Z3211⟩,⟨⟨(R u79 Z346 79),(R Z4732 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1510,Z5827,Z1510,Z1510⟩,⟨Z2541,(R (R Z7199 u18 18) u82 82),Z2541,Z2541⟩,Z3418⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R (R Z5148 u38 38) u102 102),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1848,(R Z6152 u108 108),Z1848,Z1848⟩,⟨Z2794,(R (R Z7638 u94 94) u108 108),Z2794,Z2794⟩,Z3722⟩,⟨⟨(R u20 Z978 20),Z5392,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2139,(R Z6583 u108 108),Z2139,Z2139⟩,Z2981,Z4002⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4480 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,(R Z5768 u106 106),Z1330,Z1330⟩,⟨Z2377,(R (R Z7027 u70 70) u108 108),Z2377,Z2377⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z426 1),Z4813,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5860 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z7232 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩,⟨⟨Z685,(R Z5175 u106 106),Z685,Z685⟩,⟨Z1912,(R (R Z6196 u18 18) u82 82),Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R Z7719 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩,⟨⟨Z1063,(R (R Z5464 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2155,Z6663,Z2155,Z2155⟩,(R u63 Z3024 63),Z4136⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1388 u95 95),(R (R (R Z5789 u38 38) u102 102) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7051 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨Z484,(R Z4861 u106 106),Z484,Z484⟩,⟨Z1770,(R Z6031 u70 70),Z1770,Z1770⟩,⟨(R u20 Z2666 20),(R (R Z7251 u18 18) u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3632⟩,⟨⟨(R u15 Z730 15),Z5330,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,(R (R Z6232 u18 18) u82 82),Z2029,Z2029⟩,⟨(R u104 Z2888 104),(R Z7762 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3830⟩,⟨⟨(R Z1154 u24 24),Z5529,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,Z6732,Z2241,Z2241⟩,Z3092,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4374,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1236,Z5585,Z1236,Z1236⟩,⟨Z2326,(R Z6836 u94 94),Z2326,Z2326⟩,Z3177⟩,⟨⟨(R u15 Z309 15),Z4696,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1492,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3327⟩,⟨⟨(R u79 Z551 79),(R (R Z5093 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1820,Z6111,Z1820,Z1820⟩,⟨(R u113 Z2739 113),(R (R Z7289 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5377,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2105,Z6547,Z2105,Z2105⟩,(R u113 Z2952 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4436 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1292,(R (R Z5674 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2351,(R (R (R Z6915 u18 18) u70 70) u82 82),Z2351,Z2351⟩,Z3220⟩,⟨⟨Z364,(R Z4761 u106 106),Z364,Z364⟩,⟨Z1520,(R Z5840 u106 106),Z1520,Z1520⟩,⟨(R u49 Z2546 49),(R (R Z7217 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3455⟩,⟨⟨(R u15 Z634 15),Z5156,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z1856 104),Z6163,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2802 u102 102),(R Z7642 u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3732⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z5401 u106 106) u124 124),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2143,Z6607,Z2143,Z2143⟩,Z2989,Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4504,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5772 u106 106) u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7035 u70 70),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z441 65),Z4818,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1726,(R Z5955 u70 70),Z1726,Z1726⟩,⟨(R u113 Z2623 113),(R (R Z7236 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3543⟩,⟨⟨Z691,(R Z5188 u124 124),Z691,Z691⟩,⟨(R Z1920 u102 102),(R (R Z6204 u18 18) u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z7726 u94 94) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨Z1074,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1074,Z1074⟩,⟨Z2191,(R Z6676 u108 108),Z2191,Z2191⟩,(R u127 Z3056 127),(R (R Z4154 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4608 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1393 u95 95),(R (R Z5793 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2475 u40 40),(R Z7127 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3270 63)⟩,⟨⟨Z491,(R (R Z4872 u38 38) u102 102),Z491,Z491⟩,⟨Z1788,(R Z6040 u70 70),Z1788,Z1788⟩,⟨Z2685,(R (R Z7256 u18 18) u82 82),Z2685,Z2685⟩,Z3639⟩,⟨⟨(R u15 Z735 15),Z5337,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2064 104),Z6315,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2897 104),(R Z7788 u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3843⟩,⟨⟨(R u88 Z1161 88),Z5548,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2247,(R (R Z6751 u18 18) u82 82),Z2247,Z2247⟩,Z3096,(R (R Z4278 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4396 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1262,(R (R Z5617 u38 38) u102 102),Z1262,Z1262⟩,⟨Z2330,(R Z6875 u108 108),Z2330,Z2330⟩,Z3195⟩,⟨⟨(R u79 Z328 79),(R Z4714 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5813 u38 38) u102 102),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),(R (R Z7184 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3375⟩,⟨⟨(R u76 Z593 76),(R Z5108 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1827,Z6132,Z1827,Z1827⟩,⟨Z2750,(R Z7296 u94 94),Z2750,Z2750⟩,Z3699⟩,⟨⟨(R u20 Z925 20),(R (R Z5382 u38 38) u102 102),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2128,Z6555,Z2128,Z2128⟩,(R u113 Z2958 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4456,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1300,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1300,Z1300⟩,⟨Z2358,(R Z6968 u70 70),Z2358,Z2358⟩,(R Z3227 u94 94)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4793,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5845 u106 106) u124 124),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2569 113),(R (R Z7223 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3465⟩,⟨⟨(R u79 Z648 79),(R (R Z5160 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R (R Z6175 u18 18) u82 82),Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z7688 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3742⟩,⟨⟨Z1025,(R Z5413 u124 124),Z1025,Z1025⟩,⟨Z2147,Z6615,Z2147,Z2147⟩,Z3009,Z4036⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4554 u38 38) u102 102),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1364,(R Z5777 u124 124),Z1364,Z1364⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z7041 u18 18) u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z450 65),Z4825,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1737 u38 38),Z5991,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3563⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R Z5192 u124 124),(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,⟨(R Z2001 u40 40),(R (R (R Z6216 u18 18) u82 82) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R Z7736 u108 108),Z2859,Z2859⟩,Z3814⟩,⟨⟨Z1085,(R (R Z5480 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2229,Z6691,Z2229,Z2229⟩,(R u127 Z3063 127),(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1403 20),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u104 Z2494 104),Z7136,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z502,(R Z4883 u106 106),Z502,Z502⟩,⟨Z1797,(R (R Z6059 u70 70) u94 94),Z1797,Z1797⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R (R Z7267 u18 18) u82 82) u108 108),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3645⟩,⟨⟨(R u79 Z748 79),(R (R Z5343 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2076 104),(R Z6431 u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7836 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3854⟩,⟨⟨(R Z1181 u95 95),(R (R Z5553 u38 38) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2254,(R (R Z6755 u18 18) u82 82),Z2254,Z2254⟩,(R u63 Z3140 63),Z4298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22598 ok22598)
